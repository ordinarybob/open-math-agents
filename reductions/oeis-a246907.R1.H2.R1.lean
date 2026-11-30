import OMAReductions.R_oeis_a246907_R1

open ArithmeticFunction

namespace OMA.R_oeis_a246907_R1_H2_R1

def H1 : Prop := ∀ exponent root : ℕ, 0 < exponent → 1 < root → Odd root →
  let weight := 2 ^ exponent
  let part := root ^ 2
  let aliquot := ∑ divisor ∈ part.properDivisors, divisor
  (∀ prime : ℕ, prime.Prime → prime ∣ part → 2 * weight - 1 < prime) →
  (∀ prime depth : ℕ, prime.Prime → part ≠ prime ^ depth) →
  part = (2 * weight - 1) * aliquot + 1 → ¬ (3 * (weight * part) - 1).Prime

def H2 : Prop := ∀ exponent root prime depth tail : ℕ, 0 < exponent → 1 < root → Odd root →
  let weight := 2 ^ exponent
  let part := root ^ 2
  let aliquot := ∑ divisor ∈ part.properDivisors, divisor
  let spent := (2 * weight - 1) * aliquot
  let deficit := part - spent
  let total := 3 * (weight * part)
  let outer := total - deficit
  let band := ∑ index ∈ Finset.range (depth + 1), prime ^ index
  spent < part → (∀ factor : ℕ, factor.Prime → factor ∣ part → 2 * weight - 1 < factor) →
  prime = outer.minFac → prime.Prime → 3 * weight ≤ prime → 0 < depth → prime.Coprime tail →
  prime ^ depth * tail = outer → 1 < outer / prime → outer / prime + 1 ≤ deficit →
  band ∣ total → sigma 1 tail ≠ total / band

theorem aliquotSplit (value : ℕ) : sigma 1 value = (∑ divisor ∈ value.properDivisors, divisor) + value :=
  (sigma_one_apply value).trans Nat.sum_divisors_eq_sum_properDivisors_add_self

theorem memberBudget {value divisor : ℕ} (divides : divisor ∣ value) (proper : divisor < value) :
    divisor ≤ ∑ entry ∈ value.properDivisors, entry :=
  Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_properDivisors.mpr ⟨divides, proper⟩)

theorem pairBudget {value divisor : ℕ} (nonunit : 1 < divisor) (divides : divisor ∣ value) (proper : divisor < value) :
    divisor + 1 ≤ ∑ entry ∈ value.properDivisors, entry := by
  have subset : ({1, divisor} : Finset ℕ) ⊆ value.properDivisors := by
    intro entry mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
    · exact Nat.mem_properDivisors.mpr ⟨divides, proper⟩
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun entry : ℕ => entry) subset (fun _ _ _ => Nat.zero_le _)
  simpa [show 1 ≠ divisor by omega, Nat.add_comm] using bound

theorem evenBound {value : ℕ} (large : 2 ≤ value) (parity : Even value) : 3 * value ≤ 2 * sigma 1 value := by
  obtain ⟨half, eqn⟩ := parity
  have budget := memberBudget (show half ∣ value from ⟨2, by omega⟩) (by omega : half < value)
  have total := aliquotSplit value
  omega

theorem oddSigma {value : ℕ} (large : 2 ≤ value) (parity : Even value)
    (hit : sigma 1 (value + sigma 1 value) = 3 * value) : Odd (sigma 1 value) := by
  by_contra falseOdd
  have inner := evenBound large parity
  have outer := evenBound (by omega : 2 ≤ value + sigma 1 value) (parity.add (Nat.not_odd_iff_even.mp falseOdd))
  rw [hit] at outer
  omega

theorem geomParity (base count : ℕ) (odd : Odd base) :
    (∑ index ∈ Finset.range count, base ^ index) % 2 = count % 2 := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (base ^ count) from odd.pow)]
    omega

theorem squareOfOddSigma (value : ℕ) : Odd value → Odd (sigma 1 value) → ∃ root : ℕ, value = root ^ 2 := by
  induction value using Nat.recOnPrimePow with
  | zero => simp
  | one => exact fun _ _ => ⟨1, by simp⟩
  | prime_pow_mul base prime depth primeOk indivisible positive ih =>
    intro oddValue oddSum
    obtain ⟨oddPower, oddBase⟩ := Nat.odd_mul.mp oddValue
    have oddPrime := (Nat.odd_pow_iff positive.ne').mp oddPower
    have coprime := (primeOk.coprime_iff_not_dvd.mpr indivisible).pow_left depth
    rw [isMultiplicative_sigma.map_mul_of_coprime coprime] at oddSum
    obtain ⟨oddGeom, oddBaseSum⟩ := Nat.odd_mul.mp oddSum
    rw [sigma_one_apply_prime_pow primeOk, Nat.odd_iff, geomParity prime (depth + 1) oddPrime] at oddGeom
    obtain ⟨root, rfl⟩ := ih oddBase oddBaseSum
    refine ⟨prime ^ (depth / 2) * root, ?_⟩
    rw [mul_pow, ← pow_mul, show depth / 2 * 2 = depth by omega]

theorem normalForm {value : ℕ} (large : 2 ≤ value) (parity : Even value)
    (nonpower : ∀ exponent : ℕ, value ≠ 2 ^ exponent) (hit : sigma 1 (value + sigma 1 value) = 3 * value) :
    ∃ exponent root : ℕ, 0 < exponent ∧ 1 < root ∧ Odd root ∧ value = 2 ^ exponent * root ^ 2 := by
  obtain ⟨exponent, part, oddPart, shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : value ≠ 0)
  have exponentPos : 0 < exponent := by
    by_contra! zero
    have same : value = part := by simpa [show exponent = 0 by omega] using shape
    exact oddPart.not_two_dvd_nat (same ▸ parity.two_dvd)
  have tooLarge : 1 < part := by
    have pos := oddPart.pos
    by_contra! onlyOne
    exact nonpower exponent (by simpa [show part = 1 by omega] using shape)
  have oddTotal := oddSigma large parity hit
  have coprime := (Nat.prime_two.coprime_iff_not_dvd.mpr oddPart.not_two_dvd_nat).pow_left exponent
  rw [shape, isMultiplicative_sigma.map_mul_of_coprime coprime] at oddTotal
  obtain ⟨root, rootEq⟩ := squareOfOddSigma part oddPart (Nat.odd_mul.mp oddTotal).2
  have rootLarge : 1 < root := by
    by_contra! small
    interval_cases root <;> simp_all
  have rootOdd : Odd root := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (rootEq ▸ oddPart)
  exact ⟨exponent, root, exponentPos, rootLarge, rootOdd, rootEq ▸ shape⟩

theorem coreRough {part weight aliquot deficit : ℕ} (partPos : 0 < part) (defPos : 0 < deficit)
    (charge : part = weight * aliquot + deficit) (account : aliquot = ∑ entry ∈ part.properDivisors, entry) :
    ∀ prime : ℕ, prime.Prime → prime ∣ part → weight < prime := by
  intro prime primeOk divides
  have eqn := Nat.mul_div_cancel' divides
  have proper : part / prime < part := Nat.div_lt_self partPos primeOk.one_lt
  have divisor : part / prime ∣ part := ⟨prime, by rw [Nat.mul_comm]; exact eqn.symm⟩
  have budget := memberBudget divisor proper
  rw [← account] at budget
  by_contra! small
  have contradiction := Nat.mul_le_mul small budget
  rw [eqn] at contradiction
  omega

theorem geometricShift (prime depth : ℕ) :
    (∑ index ∈ Finset.range (depth + 1), prime ^ index) = 1 + prime * ∑ index ∈ Finset.range depth, prime ^ index := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', Nat.add_comm]

theorem noPrimePower {exponent part aliquot : ℕ} (large : 1 < part) (oddPart : Odd part)
    (account : aliquot = ∑ entry ∈ part.properDivisors, entry)
    (unit : part = (2 * 2 ^ exponent - 1) * aliquot + 1) :
    ∀ prime depth : ℕ, prime.Prime → part ≠ prime ^ depth := by
  intro prime depth primeOk shape
  cases depth with
  | zero => simp at shape; omega
  | succ depth =>
    let coefficient := 2 * 2 ^ exponent - 1
    have factor : prime ∣ part := shape ▸ dvd_pow_self prime (Nat.succ_ne_zero depth)
    have sum := aliquotSplit part
    rw [← account, shape, sigma_one_apply_prime_pow primeOk, Finset.sum_range_succ] at sum
    have pieces : aliquot = ∑ idx ∈ Finset.range (depth + 1), prime ^ idx := by omega
    let rest := ∑ idx ∈ Finset.range depth, prime ^ idx
    have formula : part = coefficient + 1 + prime * (coefficient * rest) := by
      calc
        part = coefficient * aliquot + 1 := unit
        _ = coefficient + 1 + prime * (coefficient * rest) := by rw [pieces, geometricShift]; dsimp [rest]; ring
    have divPower := (Nat.dvd_add_iff_left (m := coefficient + 1) (dvd_mul_right prime (coefficient * rest))).mpr (formula ▸ factor)
    have powerPos : 0 < 2 ^ exponent := pow_pos (by decide) _
    have eqn : coefficient + 1 = 2 ^ (exponent + 1) := by dsimp [coefficient]; rw [pow_succ']; omega
    rw [eqn] at divPower
    have small := Nat.le_of_dvd (by decide : 0 < 2) (primeOk.dvd_of_dvd_pow divPower)
    have bottom := primeOk.two_le
    exact oddPart.not_two_dvd_nat ((show prime = 2 by omega) ▸ factor)

theorem compositeBudget {part weight outer deficit : ℕ} (large : 1 < outer) (composite : ¬ outer.Prime)
    (total : outer + deficit = 3 * (weight * part)) (short : deficit < part)
    (account : deficit = ∑ entry ∈ outer.properDivisors, entry) :
    outer.minFac.Prime ∧ 3 * weight ≤ outer.minFac ∧ 1 < outer / outer.minFac ∧ outer / outer.minFac + 1 ≤ deficit := by
  let prime := outer.minFac
  let quotient := outer / prime
  have primeOk : prime.Prime := Nat.minFac_prime (by omega)
  have divides : prime ∣ outer := outer.minFac_dvd
  have splits : prime * quotient = outer := Nat.mul_div_cancel' divides
  have qpos : 0 < quotient := Nat.div_pos (Nat.le_of_dvd (by omega) divides) primeOk.pos
  have nonunit : 1 < quotient := by
    by_contra! tiny
    have one : quotient = 1 := by omega
    rw [one, Nat.mul_one] at splits
    exact composite (splits ▸ primeOk)
  have qdiv : quotient ∣ outer := ⟨prime, by rw [Nat.mul_comm]; exact splits.symm⟩
  have bound := pairBudget nonunit qdiv (Nat.div_lt_self (by omega : 0 < outer) primeOk.one_lt)
  rw [← account] at bound
  have mulBound := Nat.mul_le_mul_left prime (show quotient ≤ deficit by omega)
  rw [splits] at mulBound
  have extended : outer + deficit ≤ (prime + 1) * deficit := by rw [Nat.add_mul, Nat.one_mul]; omega
  have stricter := Nat.mul_lt_mul_of_pos_left short (by omega : 0 < prime + 1)
  have lower : 3 * weight ≤ prime := by
    by_contra! below
    have wrong := Nat.mul_le_mul_right part (by omega : prime + 1 ≤ 3 * weight)
    rw [Nat.mul_assoc] at wrong
    omega
  exact ⟨primeOk, lower, nonunit, bound⟩

theorem rejectSquare (firstCase : H1) (secondCase : H2) (exponent root : ℕ)
    (exponentPos : 0 < exponent) (rootBig : 1 < root) (rootOdd : Odd root) :
    sigma 1 (2 ^ exponent * root ^ 2 + sigma 1 (2 ^ exponent * root ^ 2)) ≠ 3 * (2 ^ exponent * root ^ 2) := by
  let weight := 2 ^ exponent
  let part := root ^ 2
  let value := weight * part
  let coefficient := 2 * weight - 1
  let aliquot := ∑ entry ∈ part.properDivisors, entry
  let outer := value + sigma 1 value
  let deficit := ∑ entry ∈ outer.properDivisors, entry
  intro hit
  change sigma 1 outer = 3 * value at hit
  have weightPos : 0 < weight := pow_pos (by decide) _
  have partBig : 1 < part := by dsimp [part]; nlinarith
  have valueBig : 1 < value := partBig.trans_le (Nat.le_mul_of_pos_left _ weightPos)
  have outerBig : 1 < outer := by dsimp [outer]; omega
  have oddPart : Odd part := rootOdd.pow
  have coeffEq : coefficient + 1 = 2 * weight := by dsimp [coefficient]; omega
  have coeffPos : 0 < coefficient := by omega
  have powSum : sigma 1 weight = coefficient := by
    have geom := OMA.R_oeis_a246907_R1.geom_two exponent
    rw [← sigma_one_apply_prime_pow Nat.prime_two, pow_succ'] at geom
    change sigma 1 weight + 1 = 2 * weight at geom
    omega
  have coprime := (Nat.prime_two.coprime_iff_not_dvd.mpr oddPart.not_two_dvd_nat).pow_left exponent
  have inner : sigma 1 value = coefficient * aliquot + coefficient * part := by
    change sigma 1 (2 ^ exponent * part) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime coprime, powSum, aliquotSplit part, Nat.mul_add]
  have times : coefficient * part + part = 2 * value := by
    calc
      coefficient * part + part = (coefficient + 1) * part := by ring
      _ = 2 * value := by rw [coeffEq]; dsimp [value]; ring
  have outSum : sigma 1 outer = deficit + outer := aliquotSplit outer
  have outEq : outer = value + sigma 1 value := rfl
  have ledger : part = coefficient * aliquot + deficit := by omega
  have actualDef : part - coefficient * aliquot = deficit := by omega
  have actualOuter : 3 * value - deficit = outer := by omega
  have defPos : 0 < deficit := Nat.zero_lt_one.trans_le (memberBudget (one_dvd outer) outerBig)
  have aliPos : 0 < aliquot := Nat.zero_lt_one.trans_le (memberBudget (one_dvd part) partBig)
  have spentPos := Nat.mul_pos coeffPos aliPos
  have rough := coreRough (by omega : 0 < part) defPos ledger rfl
  by_cases primeOuter : outer.Prime
  · have unit : deficit = 1 := Nat.sum_properDivisors_eq_one_iff_prime.mpr primeOuter
    have account : part = coefficient * aliquot + 1 := by omega
    have obstruction := firstCase exponent root exponentPos rootBig rootOdd rough (noPrimePower partBig oddPart rfl account) account
    change ¬ (3 * value - 1).Prime at obstruction
    rw [unit] at actualOuter
    exact obstruction (actualOuter.symm ▸ primeOuter)
  · let prime := outer.minFac
    obtain ⟨primeOk, lower, nonunit, budget⟩ := compositeBudget (weight := weight) (part := part) outerBig primeOuter
      (by change outer + deficit = 3 * value; omega) (by omega : deficit < part) rfl
    obtain ⟨depth, tail, noDiv, split⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : outer ≠ 0) prime primeOk.ne_one
    have depthPos : 0 < depth := by
      by_contra! trivialDepth
      have same : outer = tail := by simpa [show depth = 0 by omega] using split
      exact noDiv (same ▸ outer.minFac_dvd)
    have cop := primeOk.coprime_iff_not_dvd.mpr noDiv
    let band := ∑ idx ∈ Finset.range (depth + 1), prime ^ idx
    have multiplied : sigma 1 outer = band * sigma 1 tail := by
      rw [split, isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left depth), sigma_one_apply_prime_pow primeOk]
    have matchTotal : band * sigma 1 tail = 3 * value := multiplied.symm.trans hit
    have divTotal : band ∣ 3 * value := ⟨sigma 1 tail, matchTotal.symm⟩
    have bandPos : 0 < band := by
      by_contra! fail
      rw [show band = 0 by omega, Nat.zero_mul] at matchTotal
      omega
    have equalTail : sigma 1 tail = 3 * value / band := Nat.eq_of_mul_eq_mul_left bandPos (matchTotal.trans (Nat.mul_div_cancel' divTotal).symm)
    have obstruction := secondCase exponent root prime depth tail exponentPos rootBig rootOdd
    change coefficient * aliquot < part → _ → prime = (3 * value - (part - coefficient * aliquot)).minFac → prime.Prime →
      3 * weight ≤ prime → 0 < depth → prime.Coprime tail → prime ^ depth * tail = 3 * value - (part - coefficient * aliquot) →
      1 < (3 * value - (part - coefficient * aliquot)) / prime → (3 * value - (part - coefficient * aliquot)) / prime + 1 ≤ part - coefficient * aliquot →
      band ∣ 3 * value → sigma 1 tail ≠ 3 * value / band at obstruction
    rw [actualDef, actualOuter] at obstruction
    exact obstruction (by omega) rough rfl primeOk lower depthPos cop split.symm nonunit budget divTotal equalTail

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1.H2 := by
  intro firstCase secondCase value large parity nonpower hit
  obtain ⟨exponent, root, exponentPos, rootBig, rootOdd, shape⟩ := normalForm large parity nonpower hit
  exact rejectSquare firstCase secondCase exponent root exponentPos rootBig rootOdd (shape ▸ hit)

end OMA.R_oeis_a246907_R1_H2_R1
