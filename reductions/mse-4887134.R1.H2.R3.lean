import OMAReductions.R_mse_4887134_R1

namespace OMA.R_mse_4887134_R1_H2_R3

theorem coefficient_of_half {power target smaller larger count : ℕ}
    (powerPos : 0 < power) (smallPos : 0 < smaller) (ord : smaller ≤ larger)
    (countPos : 0 < count) (sumEq : smaller + larger = count * power)
    (identity : power * target = count + 3 * smaller * larger)
    (assumption : target ^ 2 < power) : 3 ∣ target := by
  have largeEnough : power ≤ 2 * larger := by
    have := Nat.le_mul_of_pos_left power countPos
    omega
  have twice : 3 * smaller < 2 * target := by
    apply Nat.lt_of_mul_lt_mul_right (a := power)
    nlinarith only [Nat.mul_le_mul_left (3 * smaller) largeEnough, identity, countPos]
  have targetPos : 0 < target := by by_contra! empty; simp [Nat.eq_zero_of_le_zero empty] at identity; omega
  have targetTwo : 2 ≤ target := by omega
  have sumLower : power ≤ smaller + larger := by have bound := Nat.le_mul_of_pos_left power countPos; omega
  have gap : smaller ≤ power / 3 := by
    have bound : 3 * smaller ≤ power := by
      nlinarith only [Nat.mul_le_mul_left target targetTwo, twice, assumption]
    omega
  have far : 2 * power ≤ 3 * larger := by omega
  have best : 2 * smaller ≤ target := by
    apply (mul_le_mul_iff_right₀ powerPos).mp
    nlinarith only [Nat.mul_le_mul_left smaller far, identity, countPos]
  have smallBound : 3 * smaller ^ 2 ≤ target ^ 2 := by nlinarith only [Nat.mul_self_le_mul_self best, Nat.zero_le (smaller ^ 2)]
  have countBound : count < power := by
    have lowerProd : 3 * smaller * larger ≥ smaller + larger := by
      have := Nat.le_mul_of_pos_left larger smallPos
      nlinarith only [this, ord, Nat.zero_le (smaller * larger)]
    have countLe : count ≤ target := by
      apply (mul_le_mul_iff_right₀ powerPos).mp
      nlinarith only [sumEq, identity, lowerProd]
    nlinarith only [countLe, assumption, Nat.le_mul_of_pos_right target targetPos]
  have congruence : count ≡ 3 * smaller ^ 2 [MOD power] := by
    have equality : count + 3 * smaller * count * power = 3 * smaller ^ 2 + target * power := by
      nlinarith only [congrArg (fun value : ℕ ↦ 3 * smaller * value) sumEq, identity]
    simpa only [Nat.ModEq, Nat.add_mul_mod_self_right] using congrArg (fun value : ℕ ↦ value % power) equality
  have countEq : count = 3 * smaller ^ 2 := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt countBound, Nat.mod_eq_of_lt (smallBound.trans_lt assumption)] using congruence
  refine ⟨smaller * count, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left powerPos
  nlinarith only [congrArg (fun value : ℕ ↦ 3 * smaller * value) sumEq, countEq, identity]

theorem offset_rank (power small large index exponent : ℕ) (powerEq : power = 2 ^ index)
    (smallPos : 0 < small) (largePos : 0 < large)
    (factor : (1 + 3 * power * small) * (1 + 3 * power * large) = 3 * 2 ^ exponent + 1) :
    7 * index ≤ 2 * exponent := by
  have powerPos : 0 < power := powerEq ▸ pow_pos (by decide) _
  have repr : 2 ^ exponent = power * (small + large + 3 * power * (small * large)) := by nlinarith only [factor]
  have prodPos := Nat.mul_pos smallPos largePos
  have squareLe : power ^ 2 ≤ 2 ^ exponent := by
    rw [repr, pow_two]; apply Nat.mul_le_mul_left
    have := Nat.le_mul_of_pos_right (3 * power) prodPos
    omega
  have enough : 2 * index ≤ exponent := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by
    rw [Nat.mul_comm 2 index, pow_mul, ← powerEq]; exact squareLe)
  let quotient := 2 ^ (exponent - 2 * index)
  have factorPower : 2 ^ exponent = power * (power * quotient) := by
    dsimp [quotient]; rw [powerEq, ← pow_add, ← pow_add]; congr 1; omega
  have first := Nat.eq_of_mul_eq_mul_left powerPos (factorPower.symm.trans repr)
  have sumDiv : power ∣ small + large := by
    apply (Nat.dvd_add_iff_left (show power ∣ 3 * power * (small * large) by exact ⟨3 * (small * large), by ring⟩)).mpr
    exact first ▸ dvd_mul_right power quotient
  obtain ⟨count, sumEq⟩ := sumDiv
  have countPos : 0 < count := by by_contra! empty; simp [Nat.eq_zero_of_le_zero empty] at sumEq; omega
  have sizeSum : power ≤ small + large := (Nat.le_mul_of_pos_right power countPos).trans sumEq.symm.le
  have initial : 2 * power ^ 3 ≤ 3 * 2 ^ exponent := by
    have joined : 2 ≤ small + large := by omega
    have key : small + large ≤ 2 * (small * large) := by
      have left := Nat.le_mul_of_pos_right small largePos
      have right := Nat.le_mul_of_pos_left large smallPos
      omega
    nlinarith only [repr, Nat.mul_le_mul_left (power ^ 2) (sizeSum.trans key), Nat.zero_le (power * (small + large)), Nat.zero_le (power ^ 2 * (small * large))]
  have cubeLe : 3 * index ≤ exponent := by
    by_contra! below
    have larger : 2 ^ (exponent + 1) ≤ power ^ 3 := by
      rw [powerEq, ← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at larger
    have : 0 < (2 : ℕ) ^ exponent := pow_pos (by decide) _
    omega
  let target := 2 ^ (exponent - 3 * index)
  have narrow : quotient = power * target := by
    dsimp [quotient, target]; rw [powerEq, ← pow_add]; congr 1; omega
  have eqCoeff : power * target = count + 3 * small * large := by
    apply Nat.eq_of_mul_eq_mul_left powerPos
    rw [← narrow]; nlinarith only [first, sumEq]
  by_contra! tooBig
  have smallSquare : target ^ 2 < power := by
    dsimp [target]; rw [powerEq, ← pow_mul]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have threeDiv : 3 ∣ target := by
    rcases le_total small large with order | order
    · exact coefficient_of_half powerPos smallPos order countPos (sumEq.trans (Nat.mul_comm _ _)) eqCoeff smallSquare
    · apply coefficient_of_half powerPos largePos order countPos (by simpa [Nat.add_comm, Nat.mul_comm] using sumEq) _ smallSquare
      simpa only [Nat.mul_right_comm 3 small large] using eqCoeff
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow threeDiv)

theorem cubicDivisor (prime exponent : ℕ) (primality : prime.Prime) (eight : prime % 8 = 1)
    (divisor : prime ∣ 3 * 2 ^ exponent + 1) : 3 ∣ prime - 1 := by
  let : Fact prime.Prime := ⟨primality⟩
  have primeBound : 3 < prime := by have := primality.one_lt; omega
  have two : (2 : ZMod prime) ≠ 0 := by
    change ((2 : ℕ) : ZMod prime) ≠ 0
    intro zero
    exact (Nat.not_le_of_lt (by omega : 2 < prime)) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 prime).mp zero))
  have three : (3 : ZMod prime) ≠ 0 := by
    change ((3 : ℕ) : ZMod prime) ≠ 0
    intro zero
    exact (Nat.not_le_of_lt primeBound) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 prime).mp zero))
  obtain ⟨root, rootEq⟩ := (ZMod.exists_sq_eq_two_iff (by omega : prime ≠ 2)).mpr (Or.inl eight)
  have numberZero := (ZMod.natCast_eq_zero_iff _ prime).mpr divisor
  push_cast at numberZero
  have rootPow : (root ^ exponent) ^ 2 = 2 ^ exponent := by rw [← pow_mul, Nat.mul_comm exponent 2, pow_mul, pow_two, ← rootEq]
  let imaginary := 3 * root ^ exponent
  have imaginaryEq : imaginary ^ 2 = -3 := by dsimp [imaginary]; rw [mul_pow, rootPow]; linear_combination 3 * numberZero
  let unity := (imaginary - 1) / 2
  have relation : unity ^ 2 + unity + 1 = 0 := by
    dsimp [unity]; field_simp; linear_combination imaginaryEq
  have cube : unity ^ 3 = 1 := by linear_combination (unity - 1) * relation
  have nontrivial : unity ≠ 1 := by
    intro equal; rw [equal] at relation; norm_num at relation; exact three (by simpa using relation)
  have nonzero : unity ≠ 0 := by intro zero; simp [zero] at cube
  have exactOrder : orderOf unity = 3 := by
    have split := (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one cube)
    rcases split with tiny | full
    · exact (nontrivial (orderOf_eq_one_iff.mp tiny)).elim
    · exact full
  exact exactOrder ▸ ZMod.orderOf_dvd_card_sub_one nonzero

theorem prime_rank (exponent index prime : ℕ) (primality : prime.Prime)
    (divisor : prime ∣ 3 * 2 ^ exponent + 1) (proper : prime < 3 * 2 ^ exponent + 1)
    (within : index ≤ exponent) (rank : 2 ^ index ∣ prime - 1) : index ≤ 2 ∨ 7 * index ≤ 2 * exponent := by
  by_cases small : index ≤ 2
  · exact Or.inl small
  apply Or.inr
  have divEight : 8 ∣ prime - 1 := (show (2 : ℕ) ^ 3 ∣ 2 ^ index from pow_dvd_pow 2 (by omega)).trans rank
  have remEight : prime % 8 = 1 := by have := primality.one_lt; omega
  have three := cubicDivisor prime exponent primality remEight divisor
  let stride := 3 * 2 ^ index
  have coprime : Nat.Coprime 3 (2 ^ index) := (show Nat.Coprime 3 2 by decide).pow_right _
  have combined := coprime.mul_dvd_of_dvd_of_dvd three rank
  obtain ⟨smallOffset, eqSmall⟩ := combined
  have smallEq : prime = 1 + stride * smallOffset := by dsimp [stride]; have := primality.one_lt; omega
  have positiveSmall : 0 < smallOffset := by have := primality.one_lt; by_contra! empty; simp [Nat.eq_zero_of_le_zero empty] at smallEq; omega
  obtain ⟨cofactor, factor⟩ := divisor
  have both : 1 < cofactor := by by_contra! low; interval_cases cofactor <;> simp_all
  have numberEquiv : 1 ≡ 3 * 2 ^ exponent + 1 [MOD stride] := by
    apply (Nat.modEq_iff_dvd' (by omega)).mpr
    simpa only [Nat.add_sub_cancel] using Nat.mul_dvd_mul_left 3 (pow_dvd_pow 2 within)
  have primeEquiv : 1 ≡ prime [MOD stride] := (Nat.modEq_iff_dvd' primality.one_lt.le).mpr (by exact ⟨smallOffset, eqSmall⟩)
  have cofactorEquiv : 1 ≡ cofactor [MOD stride] := by
    rw [factor] at numberEquiv
    simpa only [one_mul] using numberEquiv.trans (primeEquiv.symm.mul_right cofactor)
  obtain ⟨largeOffset, eqLarge⟩ := (Nat.modEq_iff_dvd' both.le).mp cofactorEquiv
  have largeEq : cofactor = 1 + stride * largeOffset := by omega
  have positiveLarge : 0 < largeOffset := by by_contra! empty; simp [Nat.eq_zero_of_le_zero empty] at largeEq; omega
  exact offset_rank (2 ^ index) smallOffset largeOffset index exponent rfl positiveSmall positiveLarge (by
    change (1 + stride * smallOffset) * (1 + stride * largeOffset) = _
    rw [← smallEq, ← largeEq, ← factor])

theorem primePowerPass (exponent prime height : ℕ) (positive : 0 < exponent) (primality : prime.Prime)
    (proper : prime < 3 * 2 ^ exponent + 1) (divisor : prime ^ (height + 1) ∣ 3 * 2 ^ exponent + 1)
    (pass : 2 ^ (3 * 2 ^ exponent) ≡ 1 [MOD 3 * 2 ^ exponent + 1]) :
    (8 : ZMod (prime ^ (height + 1))) ^ (2 ^ max 2 (2 * exponent / 7)) = 1 := by
  have primeDvd := (dvd_pow_self prime (Nat.succ_ne_zero height)).trans divisor
  have notTwo : prime ≠ 2 := by
    rintro rfl
    have divides := dvd_mul_of_dvd_right (dvd_pow_self 2 positive.ne') 3
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right divides).mp primeDvd)
  have baseUnit := (Nat.coprime_primes Nat.prime_two primality).mpr notTwo.symm
  let modulus := prime ^ (height + 1)
  have full : (8 : ZMod modulus) ^ (2 ^ exponent) = 1 := by
    have projected := (ZMod.natCast_eq_natCast_iff (2 ^ (3 * 2 ^ exponent)) 1 modulus).mpr (pass.of_dvd divisor)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_mul] at projected
    convert projected using 1; norm_num
  obtain ⟨index, within, orderEq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one full)
  have unit : Nat.Coprime 8 modulus := (baseUnit.pow_left 3).pow_right _
  have euler := (ZMod.natCast_eq_natCast_iff (8 ^ modulus.totient) 1 modulus).mpr (Nat.ModEq.pow_totient unit)
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at euler
  have dividesPhi := orderOf_dvd_of_pow_eq_one euler
  rw [orderEq] at dividesPhi
  change 2 ^ index ∣ (prime ^ (height + 1)).totient at dividesPhi
  rw [Nat.totient_prime_pow_succ primality] at dividesPhi
  have rank := ((baseUnit.pow_left index).pow_right height).dvd_of_dvd_mul_left dividesPhi
  have alternative := prime_rank exponent index prime primality primeDvd proper within rank
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [orderEq]
  exact pow_dvd_pow _ (by omega)

theorem shortPass (exponent : ℕ) (positive : 0 < exponent) (composite : ¬ (3 * 2 ^ exponent + 1).Prime)
    (full : 2 ^ (3 * 2 ^ exponent) ≡ 1 [MOD 3 * 2 ^ exponent + 1]) :
    2 ^ (3 * 2 ^ max 2 (2 * exponent / 7)) ≡ 1 [MOD 3 * 2 ^ exponent + 1] := by
  let limit := max 2 (2 * exponent / 7)
  let value := 2 ^ (3 * 2 ^ limit)
  have valuePos : 1 ≤ value := Nat.one_le_pow _ _ (by decide)
  change value ≡ 1 [MOD 3 * 2 ^ exponent + 1]
  symm
  apply (Nat.modEq_iff_dvd' valuePos).mpr
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro prime height primality divides
  cases height with
  | zero => simp
  | succ height =>
    have primeDvd := (dvd_pow_self prime (Nat.succ_ne_zero height)).trans divides
    have proper : prime < 3 * 2 ^ exponent + 1 := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) primeDvd) (fun eq ↦ composite (by rw [← eq]; exact primality))
    have powerPass := primePowerPass exponent prime height positive primality proper divides full
    have valueOne : (value : ZMod (prime ^ (height + 1))) = 1 := by
      dsimp [value, limit]; rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul]; convert powerPass using 1; norm_num
    exact (Nat.modEq_iff_dvd' valuePos).mp ((ZMod.natCast_eq_natCast_iff value 1 _).mp (by simpa using valueOne)).symm

def H1 : Prop := ∀ exponent : ℕ, 12 < exponent →
    let number := 3 * 2 ^ exponent + 1
    let residue := 2 ^ (2 ^ (2 * exponent / 7)) % number
    (residue = 1 ∨ residue ^ 2 + residue + 1 ≡ 0 [MOD number]) → number.Prime

def H2 : Prop := ∀ exponent : ℕ, 12 < exponent →
    let number := 3 * 2 ^ exponent + 1
    let residue := 2 ^ (2 ^ (2 * exponent / 7)) % number
    ∀ left right : ℕ, 1 < left → 1 < right → Nat.Coprime left right → number = left * right →
      left ∣ residue - 1 → ¬ right ∣ residue ^ 2 + residue + 1

theorem separated (number residue : ℕ) (one : 1 ≤ residue) (free : ¬3 ∣ number) :
    Nat.Coprime (number.gcd (residue - 1)) (number.gcd (residue ^ 2 + residue + 1)) := by
  apply Nat.coprime_of_dvd
  intro prime primality commonLeft commonRight
  have first := commonLeft.trans (Nat.gcd_dvd_right number (residue - 1))
  have second := commonRight.trans (Nat.gcd_dvd_right number (residue ^ 2 + residue + 1))
  obtain ⟨multiple, equality⟩ := first
  have rebuild : residue = 1 + prime * multiple := by omega
  have cubePart : residue ^ 2 + residue + 1 = 3 + prime * (3 * multiple + prime * multiple ^ 2) := by rw [rebuild]; ring
  rw [cubePart] at second
  have dividesThree := (Nat.dvd_add_left (dvd_mul_right _ _)).mp second
  have equal := (Nat.prime_dvd_prime_iff_eq primality Nat.prime_three).mp dividesThree
  exact free (equal ▸ commonLeft.trans (Nat.gcd_dvd_left number (residue - 1)))

theorem binaryRun (modulus : ℕ) (residue : ℕ) (steps : ℕ) :
    ((fun value : ℕ ↦ value ^ 2 % modulus)^[steps]) residue ≡ residue ^ (2 ^ steps) [MOD modulus] := by
  induction steps with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, pow_one] using Nat.ModEq.refl residue
  | succ steps prior =>
    rw [Function.iterate_succ_apply', pow_succ 2 steps, pow_mul]
    exact (Nat.mod_modEq _ modulus).trans (prior.pow 2)

theorem smallObstruction (index divisor modulus : ℕ) (divides : divisor ∣ modulus)
    (miss : ¬ ((fun value : ℕ ↦ value ^ 2 % divisor)^[index]) 8 ≡ 1 [MOD divisor]) :
    ¬ 2 ^ (3 * 2 ^ index) ≡ 1 [MOD modulus] := by
  intro full
  have localPass := full.of_dvd divides
  rw [pow_mul] at localPass
  exact miss ((binaryRun divisor 8 index).trans localPass)

theorem smallExponent (exponent : ℕ) (positive : 1 ≤ exponent) (bounded : exponent ≤ 12)
    (full : 2 ^ (3 * 2 ^ exponent) ≡ 1 [MOD 3 * 2 ^ exponent + 1]) : (3 * 2 ^ exponent + 1).Prime := by
  have cases : exponent ∈ ([1,2,5,6,8,12] : List ℕ) ∨ exponent = 3 ∨ exponent = 4 ∨
      exponent = 7 ∨ exponent = 9 ∨ exponent = 10 ∨ exponent = 11 := by simp; omega
  rcases cases with primeCase | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at primeCase
    rcases primeCase with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num1
  · exact (smallObstruction 3 25 _ (by decide) (by decide) full).elim
  · exact (smallObstruction 4 49 _ (by decide) (by decide) full).elim
  · exact (smallObstruction 7 11 _ (by decide) (by decide) full).elim
  · exact (smallObstruction 9 29 _ (by decide) (by decide) full).elim
  · exact (smallObstruction 10 439 _ (by decide) (by decide) full).elim
  · exact (smallObstruction 11 1229 _ (by decide) (by decide) full).elim

theorem main : H1 → H2 → OMA.R_mse_4887134_R1.H2 := by
  intro pure mixed exponent positive full
  by_cases bounded : exponent ≤ 12
  · exact smallExponent exponent positive bounded full
  by_contra composite
  let number := 3 * 2 ^ exponent + 1
  let limit := 2 * exponent / 7
  let raw := 2 ^ (2 ^ limit)
  let residue := raw % number
  have short := shortPass exponent positive composite full
  rw [max_eq_right (by omega : 2 ≤ 2 * exponent / 7)] at short
  have form : 2 ^ (3 * 2 ^ limit) = raw ^ 3 := by dsimp [raw]; rw [← pow_mul, Nat.mul_comm 3]
  have exactShort : raw ^ 3 ≡ 1 [MOD number] := form ▸ short
  have reduced : residue ^ 3 ≡ 1 [MOD number] := ((Nat.mod_modEq raw number).pow 3).trans exactShort
  have numberGt : 1 < number := by dsimp [number]; have := pow_pos (by decide : 0 < 2) exponent; omega
  have residueLt : residue < number := Nat.mod_lt raw (by omega)
  have residuePos : 1 ≤ residue := by
    by_contra! small
    have zero : residue = 0 := by omega
    change residue ^ 3 % number = 1 % number at reduced
    rw [zero, zero_pow (by decide : 3 ≠ 0), Nat.zero_mod, Nat.mod_eq_of_lt numberGt] at reduced
    omega
  have smaller := (Nat.modEq_iff_dvd' (by have := Nat.one_le_pow 3 residue (by omega); omega : 1 ≤ residue ^ 3)).mp reduced.symm
  have exactFactor : residue ^ 3 - 1 = (residue - 1) * (residue ^ 2 + residue + 1) := by
    obtain ⟨previous, eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : residue ≠ 0)
    rw [eq, Nat.succ_sub_one]; have expanded : (previous + 1) ^ 3 = previous * ((previous + 1) ^ 2 + (previous + 1) + 1) + 1 := by ring
    rw [expanded, Nat.add_sub_cancel]
  rw [exactFactor] at smaller
  let left := number.gcd (residue - 1)
  let right := number.gcd (residue ^ 2 + residue + 1)
  have free : ¬3 ∣ number := by dsimp [number]; omega
  have coprime : left.Coprime right := separated number residue residuePos free
  have large : number ∣ left * right := by
    have divides := gcd_mul_dvd_mul_gcd number (residue - 1) (residue ^ 2 + residue + 1)
    change number.gcd ((residue - 1) * (residue ^ 2 + residue + 1)) ∣ left * right at divides
    rwa [Nat.gcd_eq_left smaller] at divides
  have equals : number = left * right := Nat.dvd_antisymm large (coprime.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have leftDiv : left ∣ residue - 1 := Nat.gcd_dvd_right _ _
  have rightDiv : right ∣ residue ^ 2 + residue + 1 := Nat.gcd_dvd_right _ _
  by_cases trivialLeft : left = 1
  · rw [trivialLeft, one_mul] at equals
    have whole : number ∣ residue ^ 2 + residue + 1 := equals ▸ rightDiv
    exact composite (pure exponent (by omega) (Or.inr whole.modEq_zero_nat))
  by_cases trivialRight : right = 1
  · rw [trivialRight, mul_one] at equals
    have whole : number ∣ residue - 1 := equals ▸ leftDiv
    have small := Nat.mod_eq_of_lt (by omega : residue - 1 < number)
    have oneResidue : residue = 1 := by have := Nat.mod_eq_zero_of_dvd whole; omega
    exact composite (pure exponent (by omega) (Or.inl oneResidue))
  have positiveLeft : 0 < left := Nat.gcd_pos_of_pos_left _ (by omega)
  have positiveRight : 0 < right := Nat.gcd_pos_of_pos_left _ (by omega)
  exact mixed exponent (by omega) left right (by omega) (by omega) coprime equals leftDiv rightDiv

end OMA.R_mse_4887134_R1_H2_R3
