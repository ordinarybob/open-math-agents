import OMAReductions.R_oeis_a231635_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace OMA.R_oeis_a231635_R1_H1_R1

def H1 : Prop := ∀ prime : ℕ, 50 < prime → prime.Prime →
  ∃ value radius : ℕ, value.Prime ∧ 2 * radius + 3 ≤ prime ∧
    (2 * radius + 1) ^ 2 + 2 * value = prime ^ 2 + 2

def H2 : Prop := ∀ coefficient total : ℕ,
  ((coefficient = 1 ∧ Odd total) ∨ coefficient = 2) → 100 < coefficient * total → ¬total.Prime →
  ∃ common left right : ℕ, 0 < left ∧ left ≤ right ∧ left.Coprime right ∧
    total = common * (left + right) ∧ (coefficient * common * left * right + 1).Prime

theorem from_parts {total common left right : ℕ} (large : 100 < total)
    (endpoints : ∀ divisor : ℕ, divisor ∣ total → divisor < total → ¬(total - divisor + 1).Prime)
    (leftPos : 0 < left) (ordered : left ≤ right) (primitive : left.Coprime right)
    (decomp : total = common * (left + right)) (good : (common * left * right + 1).Prime) :
    ∃ modulus : ℕ, modulus ∣ total ∧ ∃ index : ℕ, 2 ≤ index ∧ 2 * index ≤ modulus ∧
      index.Coprime modulus ∧ (total / modulus * index * (modulus - index) + 1).Prime := by
  have commonPos : 0 < common := by
    by_contra! zero
    have eq : common = 0 := by omega
    simp [eq] at decomp
    omega
  have inner : 2 ≤ left := by
    by_contra! small
    have eq : left = 1 := by omega
    subst left
    have sum : total = common + common * right := by rw [decomp]; ring
    have prodPos : 0 < common * right := Nat.mul_pos commonPos (by omega)
    apply endpoints common ⟨1 + right, decomp⟩ (by omega)
    simpa only [show total - common = common * right by omega, Nat.mul_one] using good
  have div : total / (left + right) = common := by
    rw [decomp, Nat.mul_comm common, Nat.mul_div_cancel_left common (by omega)]
  refine ⟨left + right, ⟨common, by rw [decomp, Nat.mul_comm]⟩, left, inner, by omega, by simpa using primitive, ?_⟩
  simpa [div] using good

theorem twice_prime_divisors {prime divisor : ℕ} (primality : prime.Prime) (divides : divisor ∣ 2 * prime) :
    divisor = 1 ∨ divisor = 2 ∨ divisor = prime ∨ divisor = 2 * prime := by
  obtain ⟨first, second, firstDvd, secondDvd, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul divides
  rcases Nat.prime_two.eq_one_or_self_of_dvd first firstDvd with rfl | rfl <;>
    rcases primality.eq_one_or_self_of_dvd second secondDvd with rfl | rfl <;> simp

theorem twice_prime_endpoints {prime : ℕ} (large : 50 < prime) (primality : prime.Prime) :
    (∀ divisor : ℕ, divisor ∣ 2 * prime → divisor < 2 * prime → ¬(2 * prime - divisor + 1).Prime) ↔
      ¬(2 * prime - 1).Prime := by
  constructor
  · intro endpoints
    have result := endpoints 2 (dvd_mul_right _ _) (by omega)
    rwa [show 2 * prime - 2 + 1 = 2 * prime - 1 by omega] at result
  · intro reject divisor divides proper
    rcases twice_prime_divisors primality divides with eq | eq | eq | eq
    · subst divisor
      intro claimed
      have pr : (2 * prime).Prime := by simpa only [show 2 * prime - 1 + 1 = 2 * prime by omega] using claimed
      rcases pr.eq_one_or_self_of_dvd 2 (dvd_mul_right _ _) with eq | eq <;> omega
    · subst divisor
      rwa [show 2 * prime - 2 + 1 = 2 * prime - 1 by omega]
    · subst divisor
      intro claimed
      have pr : (prime + 1).Prime := by simpa only [show 2 * prime - prime = prime by omega] using claimed
      have even := (primality.odd_of_ne_two (by omega)).add_one
      have := pr.even_iff.mp even
      omega
    · omega

theorem modulus_eq_prime {prime modulus index : ℕ} (primality : prime.Prime) (large : 50 < prime)
    (divides : modulus ∣ 2 * prime) (inner : 2 ≤ index) (half : 2 * index ≤ modulus)
    (primitive : index.Coprime modulus)
    (good : (2 * prime / modulus * index * (modulus - index) + 1).Prime) : modulus = prime := by
  rcases twice_prime_divisors primality divides with unit | two | eq | whole
  · omega
  · omega
  · exact eq
  · subst modulus
    have indexOdd : Odd index := Nat.coprime_two_right.mp (primitive.coprime_dvd_right (dvd_mul_right _ _))
    have otherOdd : Odd (2 * prime - index) := by
      obtain ⟨base, parity⟩ := indexOdd
      exact ⟨prime - base - 1, by omega⟩
    have even : Even (index * (2 * prime - index) + 1) := (indexOdd.mul otherOdd).add_one
    have pr : (index * (2 * prime - index) + 1).Prime := by
      simpa [show 0 < 2 * prime by omega] using good
    have := pr.even_iff.mp even
    have lower : 2 ≤ 2 * prime - index := by omega
    nlinarith [Nat.mul_le_mul inner lower]

theorem no_fixed_index (bound cutoff : ℕ) : ∃ prime : ℕ, cutoff < prime ∧ 50 < prime ∧ prime.Prime ∧
    (∀ divisor : ℕ, divisor ∣ 2 * prime → divisor < 2 * prime → ¬(2 * prime - divisor + 1).Prime) ∧
    ∀ modulus index : ℕ, modulus ∣ 2 * prime → 2 ≤ index → 2 * index ≤ modulus → index.Coprime modulus →
      (2 * prime / modulus * index * (modulus - index) + 1).Prime → bound < index := by
  let size := 2 * (bound + 1) * (bound + 2)
  let period := size.factorial
  have nonzero : period ≠ 0 := Nat.factorial_ne_zero _
  obtain ⟨prime, above, primality, congruence⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (cutoff + 2 * bound + 53) (a := -1) nonzero ⟨-1, 0, by ring⟩
  have multiple : period ∣ prime + 1 := by
    have integral := congruence.symm.dvd
    rw [sub_neg_eq_add] at integral
    exact_mod_cast integral
  have obstruct (index : ℕ) (pos : 0 < index) (limited : index ≤ bound + 1) :
      ¬(2 * index * (prime - index) + 1).Prime := by
    let factor := 2 * index * (index + 1) - 1
    have multLow : 4 ≤ 2 * index * (index + 1) := by nlinarith [Nat.mul_le_mul pos (Nat.succ_le_succ pos)]
    have eq : factor + 1 = 2 * index * (index + 1) := by unfold factor; omega
    have factorDvd : factor ∣ prime + 1 := by
      apply dvd_trans (Nat.dvd_factorial (by omega : 0 < factor) (n := size) ?_) multiple
      unfold size
      nlinarith [Nat.mul_le_mul limited (Nat.succ_le_succ limited)]
    have sub : prime - index + index = prime := by omega
    have identity : (2 * index * (prime - index) + 1) + factor = 2 * index * (prime + 1) := by
      nlinarith only [eq, congrArg (fun value => 2 * index * value) sub]
    have divides : factor ∣ 2 * index * (prime - index) + 1 := by
      apply (Nat.dvd_add_iff_left (dvd_refl factor)).mpr
      rw [identity]
      exact factorDvd.trans (dvd_mul_left _ _)
    have lower : index + 1 ≤ prime - index := by omega
    have strict : factor < 2 * index * (prime - index) + 1 := by
      nlinarith [Nat.mul_le_mul_left (2 * index) lower]
    intro claimed
    rcases claimed.eq_one_or_self_of_dvd factor divides with unit | self <;> omega
  refine ⟨prime, by omega, by omega, primality, ?_, ?_⟩
  · apply (twice_prime_endpoints (by omega) primality).mpr
    have reject := obstruct 1 (by decide) (by omega)
    simpa only [Nat.mul_one, show 2 * (prime - 1) + 1 = 2 * prime - 1 by omega] using reject
  · intro modulus index divides inner half primitive good
    have eq := modulus_eq_prime primality (by omega) divides inner half primitive good
    subst modulus
    by_contra! limited
    apply obstruct index (by omega) (by omega)
    simpa [primality.ne_zero] using good

theorem primitive_parts (target : OMA.R_oeis_a231635_R1.H1) {total : ℕ} (large : 100 < total) :
    ∃ common left right : ℕ, 0 < left ∧ left ≤ right ∧ left.Coprime right ∧
      total = common * (left + right) ∧ (common * left * right + 1).Prime := by
  by_cases endpoints : ∀ divisor : ℕ, divisor ∣ total → divisor < total → ¬(total - divisor + 1).Prime
  · obtain ⟨modulus, divides, index, inner, half, cop, good⟩ := target total large endpoints
    have sum : index + (modulus - index) = modulus := by omega
    have joint : index.Coprime (index + (modulus - index)) := by rwa [sum]
    exact ⟨total / modulus, index, modulus - index, by omega, by omega, by simpa using joint,
      by rw [sum, Nat.div_mul_cancel divides], good⟩
  · push Not at endpoints
    obtain ⟨divisor, divides, proper, good⟩ := endpoints
    obtain ⟨modulus, decomp⟩ := divides
    have inner : 2 ≤ modulus := by
      by_contra! small
      interval_cases modulus <;> simp_all
    have parts : 1 + (modulus - 1) = modulus := by omega
    have sum : total = divisor + divisor * (modulus - 1) := by
      calc total = divisor * (1 + (modulus - 1)) := by rwa [parts]
           _ = divisor + divisor * (modulus - 1) := by ring
    exact ⟨divisor, 1, modulus - 1, by decide, by omega, by simp, by rwa [parts],
      by simpa only [Nat.mul_one, show total - divisor = divisor * (modulus - 1) by omega] using good⟩

theorem even_parts (target : OMA.R_oeis_a231635_R1.H1) {half : ℕ} (large : 50 < half) :
    ∃ common left right : ℕ, 0 < left ∧ left ≤ right ∧ left.Coprime right ∧
      half = common * (left + right) ∧ (2 * common * left * right + 1).Prime := by
  obtain ⟨weight, left, right, pos, order, cop, sum, good⟩ :=
    primitive_parts target (show 100 < 2 * half by omega)
  have weightEven : 2 ∣ weight := by
    by_contra odd
    have weightOdd : Odd weight := Nat.odd_iff.mpr (by omega)
    have twoDvd : 2 ∣ weight * (left + right) := by rw [← sum]; exact dvd_mul_right _ _
    have pairEven := (Nat.prime_two.dvd_mul.mp twoDvd).resolve_left odd
    have joint : left.Coprime (left + right) := by simpa using cop
    have leftOdd := Nat.coprime_two_right.mp (joint.coprime_dvd_right pairEven)
    have rightOdd : Odd right := by
      obtain ⟨base, baseEq⟩ := leftOdd
      obtain ⟨middle, middleEq⟩ := pairEven
      exact ⟨middle - base - 1, by omega⟩
    have small := good.even_iff.mp (((weightOdd.mul leftOdd).mul rightOdd).add_one)
    have pairBound : left + right ≤ 2 * left * right := by
      nlinarith [Nat.mul_le_mul_left left (show 1 ≤ right by omega), Nat.mul_le_mul_right right pos]
    have allBound : 2 * half ≤ 2 * (weight * left * right) := by
      calc 2 * half = weight * (left + right) := sum
           _ ≤ weight * (2 * left * right) := Nat.mul_le_mul_left weight pairBound
           _ = 2 * (weight * left * right) := by ring
    omega
  obtain ⟨common, rfl⟩ := weightEven
  have exactSum : half = common * (left + right) := by rw [Nat.mul_assoc] at sum; omega
  exact ⟨common, left, right, pos, order, cop, exactSum, good⟩

theorem necessary (target : OMA.R_oeis_a231635_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro prime large primality
    obtain ⟨common, left, right, pos, order, _, sum, good⟩ := even_parts target large
    have divides : left + right ∣ prime := ⟨common, by rwa [Nat.mul_comm]⟩
    have eq : left + right = prime := (primality.eq_one_or_self_of_dvd _ divides).resolve_left (by omega)
    have commonEq : common = 1 := by
      rw [eq] at sum
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < prime) (by simpa using sum.symm : common * prime = 1 * prime)
    subst common
    let radius := (right - left) / 2
    have parity := primality.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have diff : right = left + (2 * radius + 1) := by unfold radius; omega
    refine ⟨2 * left * right + 1, radius, by simpa using good, by omega, ?_⟩
    rw [← eq, diff]
    ring
  · intro coefficient total parity large _
    rcases parity with ⟨rfl, _⟩ | rfl
    · simpa using primitive_parts target (show 100 < total by simpa using large)
    · exact even_parts target (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a231635_R1.H1 := by
  intro primeCase compositeCase total large endpoints
  by_cases even : 2 ∣ total
  · obtain ⟨half, rfl⟩ := even
    by_cases prime : half.Prime
    · obtain ⟨value, radius, good, within, square⟩ := primeCase half (by omega) prime
      let left := (half - (2 * radius + 1)) / 2
      let right := left + (2 * radius + 1)
      have parity := prime.mod_two_eq_one_iff_ne_two.mpr (by omega)
      have split : half = left + right := by unfold right left; omega
      have leftPos : 0 < left := by unfold left; omega
      have order : left ≤ right := by unfold right; omega
      have cop : left.Coprime half := (prime.coprime_iff_not_dvd.mpr fun dvd =>
        (by have := Nat.le_of_dvd leftPos dvd; omega)).symm
      have primitive : left.Coprime right := by simpa [split] using cop
      have recover : value = 2 * left * right + 1 := by
        rw [split] at square
        unfold right at square ⊢
        nlinarith only [square]
      exact from_parts large endpoints leftPos order primitive (congrArg (2 * ·) split) (recover ▸ good)
    · obtain ⟨common, left, right, pos, order, cop, sum, good⟩ := compositeCase 2 half (Or.inr rfl) large prime
      exact from_parts large endpoints pos order cop (by rw [sum, Nat.mul_assoc]) good
  · have odd : Odd total := Nat.odd_iff.mpr (by omega)
    have composite : ¬total.Prime := by
      have reject := endpoints 1 (one_dvd _) (by omega)
      rwa [show total - 1 + 1 = total by omega] at reject
    obtain ⟨common, left, right, pos, order, cop, sum, good⟩ :=
      compositeCase 1 total (Or.inl ⟨rfl, odd⟩) (by simpa) composite
    exact from_parts large endpoints pos order cop sum (by simpa using good)

end OMA.R_oeis_a231635_R1_H1_R1
