import OMAReductions.R_mo_113959_R1

namespace OMA.R_mo_113959_R1_H2_R2

open OMA.S_mo_113959

def H1 : Prop := ∀ start : ℕ, 2 < start → Odd start → ¬ start.Prime →
    ∃ bound : ℕ, ∀ time : ℕ, (f^[time] start).minFac ≤ bound

def H2 : Prop := ∀ start bound : ℕ, 2 < start → Odd start →
    (∀ time : ℕ, (f^[time] start).minFac ≤ bound) → ∃ offset width repeats blocker : ℕ,
      let value := fun time : ℕ ↦ f^[offset + time] start
      0 < width ∧ blocker.Prime ∧ (∃ index < width, (value index).minFac = blocker) ∧
      (∀ index < width, (value index).minFac ≤ blocker) ∧
      (∀ copy ≤ repeats, ∀ index < width, (value (copy * width + index)).minFac = (value index).minFac) ∧
      value width - value 0 < blocker ^ repeats

theorem stepData (number : ℕ) (positive : 0 < number) (odd : Odd number) :
    number ≤ f number ∧ Odd (f number) ∧ Odd number.minFac ∧
    number.minFac * (f number + 1) = (number.minFac + 1) * number := by
  have division := Nat.div_pos (Nat.minFac_le positive) (Nat.minFac_pos number)
  have recover := Nat.mul_div_cancel' (Nat.minFac_dvd number)
  have factors : Odd number.minFac ∧ Odd (number / number.minFac) := Nat.odd_mul.mp (by rw [recover]; exact odd)
  have shift : f number + 1 = number + number / number.minFac := by dsimp [f]; omega
  refine ⟨by omega, ?_, factors.1, ?_⟩
  · have rem := Nat.odd_iff.mp factors.2; have old := Nat.odd_iff.mp odd
    apply Nat.odd_iff.mpr; omega
  · rw [shift, Nat.mul_add, recover]; ring

theorem affineDifference {factor lower upper lowNext highNext : ℕ} (ordered : lower ≤ upper)
    (orderedNext : lowNext ≤ highNext) (low : factor * (lowNext + 1) = (factor + 1) * lower)
    (high : factor * (highNext + 1) = (factor + 1) * upper) :
    factor * (highNext - lowNext) = (factor + 1) * (upper - lower) := by
  have nextDiff := congrArg (fun value : ℕ ↦ factor * value) (Nat.sub_add_cancel orderedNext)
  have oldDiff := congrArg (fun value : ℕ ↦ (factor + 1) * value) (Nat.sub_add_cancel ordered)
  nlinarith only [nextDiff, oldDiff, low, high]

theorem blockDifference (tag gap : ℕ → ℕ) (width : ℕ)
    (advance : ∀ index < width, tag index * gap (index + 1) = (tag index + 1) * gap index) :
    (∏ index ∈ Finset.range width, tag index) * gap width = (∏ index ∈ Finset.range width, (tag index + 1)) * gap 0 := by
  induction width with
  | zero => simp
  | succ width prior =>
    have partialProduct := prior (fun index before ↦ advance index (by omega))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.mul_assoc, advance width (by omega)]
    calc
      _ = (tag width + 1) * ((∏ index ∈ Finset.range width, tag index) * gap width) := by ring
      _ = _ := by rw [partialProduct]; ring

theorem maximumUnit {blocker tag : ℕ} (prime : blocker.Prime) (odd : Odd blocker) (oddTag : Odd tag) (bound : tag ≤ blocker) :
    blocker.Coprime (tag + 1) := by
  apply prime.coprime_iff_not_dvd.mpr
  rintro ⟨multiple, eq⟩
  have two := prime.two_le
  have positive : 0 < multiple := by by_contra! empty; simp [Nat.eq_zero_of_le_zero empty] at eq
  have small : multiple < 2 := by
    by_contra! large
    have productLower := Nat.mul_le_mul_left blocker large
    omega
  have one : multiple = 1 := by omega
  rw [one, mul_one] at eq
  have := Nat.odd_iff.mp odd; have := Nat.odd_iff.mp oddTag; omega

theorem repetitionDvd (value : ℕ → ℕ) (ordered : Monotone value) (width repeats blocker : ℕ)
    (prime : blocker.Prime) (odd : ∀ index < width, Odd (value index).minFac)
    (affine : ∀ time : ℕ, (value time).minFac * (value (time + 1) + 1) = ((value time).minFac + 1) * value time)
    (occurs : ∃ index < width, (value index).minFac = blocker) (greatest : ∀ index < width, (value index).minFac ≤ blocker)
    (pattern : ∀ copy ≤ repeats, ∀ index < width, (value (copy * width + index)).minFac = (value index).minFac) :
    blocker ^ repeats ∣ value width - value 0 := by
  let tag := fun index ↦ (value index).minFac
  let denominator := ∏ index ∈ Finset.range width, tag index
  let numerator := ∏ index ∈ Finset.range width, (tag index + 1)
  let delta := fun copy : ℕ ↦ value ((copy + 1) * width) - value (copy * width)
  obtain ⟨position, inside, tagEq⟩ := occurs
  have divisor : blocker ∣ denominator := tagEq ▸ Finset.dvd_prod_of_mem tag (Finset.mem_range.mpr inside)
  have blockerOdd : Odd blocker := tagEq ▸ odd position inside
  have unit : blocker.Coprime numerator := Nat.Coprime.prod_right (fun index inRange ↦
    maximumUnit prime blockerOdd (odd index (Finset.mem_range.mp inRange)) (greatest index (Finset.mem_range.mp inRange)))
  have adjacent (copy : ℕ) (before : copy < repeats) : denominator * delta (copy + 1) = numerator * delta copy := by
    let gap := fun index : ℕ ↦ value ((copy + 1) * width + index) - value (copy * width + index)
    have advance (index : ℕ) (within : index < width) : tag index * gap (index + 1) = (tag index + 1) * gap index := by
      have early := affine (copy * width + index)
      have late := affine ((copy + 1) * width + index)
      rw [pattern copy before.le index within] at early
      rw [pattern (copy + 1) (by omega) index within] at late
      have ordering : copy * width ≤ (copy + 1) * width := Nat.mul_le_mul_right width (Nat.le_succ copy)
      dsimp [tag, gap]; simp only [← Nat.add_assoc]
      exact affineDifference (ordered (by omega)) (ordered (by omega)) early late
    have eq := blockDifference tag gap width advance
    dsimp only [gap] at eq
    simp only [Nat.add_zero] at eq
    simpa only [delta, denominator, numerator, Nat.add_mul, one_mul] using eq
  have powers (count : ℕ) : ∀ beginAt, beginAt + count ≤ repeats → blocker ^ count ∣ delta beginAt := by
    induction count with
    | zero => simp
    | succ count prior =>
      intro beginAt room
      have later := prior (beginAt + 1) (by omega)
      have together := Nat.mul_dvd_mul divisor later
      rw [adjacent beginAt (by omega), ← pow_succ'] at together
      exact (unit.pow_left _).dvd_of_dvd_mul_left together
  simpa only [delta, Nat.zero_add, one_mul, zero_mul] using powers repeats 0 (by omega)

theorem main : H1 → H2 → OMA.R_mo_113959_R1.H2 := by
  intro bounded repeated start large odd composite
  obtain ⟨bound, within⟩ := bounded start large odd composite
  obtain ⟨offset, width, repeats, blocker, wide, primality, occurrence, biggest, pattern, limit⟩ := repeated start bound large odd within
  let orbit := fun time : ℕ ↦ f^[time] start
  have stable (time : ℕ) : start ≤ orbit time ∧ Odd (orbit time) := by
    induction time with
    | zero => simpa [orbit] using And.intro (le_rfl (a := start)) odd
    | succ time prior =>
      have step := stepData _ (by omega) prior.2
      change start ≤ f^[time + 1] start ∧ Odd (f^[time + 1] start)
      rw [Function.iterate_succ_apply']; exact ⟨prior.1.trans step.1, step.2.1⟩
  have monotone : Monotone orbit := by
    apply monotone_nat_of_le_succ
    intro time
    obtain ⟨low, oldOdd⟩ := stable time
    have step := stepData _ (by omega) oldOdd
    change orbit time ≤ f^[time + 1] start
    rw [Function.iterate_succ_apply']; exact step.1
  let value := fun time : ℕ ↦ orbit (offset + time)
  have order : Monotone value := fun _ _ le ↦ monotone (Nat.add_le_add_left le offset)
  have successor (time : ℕ) : value (time + 1) = f (value time) := by dsimp [value, orbit]; rw [← Nat.add_assoc, Function.iterate_succ_apply']
  have data (time : ℕ) := stepData (value time) (lt_of_lt_of_le (by omega : 0 < start) (stable (offset + time)).1) (stable (offset + time)).2
  have gapDiv := repetitionDvd value order width repeats blocker primality (fun time _ ↦ (data time).2.2.1)
    (fun time ↦ by rw [successor]; exact (data time).2.2.2) occurrence biggest pattern
  change value width - value 0 < blocker ^ repeats at limit
  have gapZero : value width - value 0 = 0 := by
    by_contra! nonzero
    exact (Nat.not_le_of_lt limit) (Nat.le_of_dvd (Nat.pos_of_ne_zero nonzero) gapDiv)
  have firstLe := order (show 0 ≤ 1 by decide)
  have laterLe := order (show 1 ≤ width by omega)
  have flat : value 1 = value 0 := by omega
  have fixed : f (value 0) = value 0 := (successor 0).symm.trans flat
  have inputPos : 2 < value 0 := large.trans_le (stable (offset + 0)).1
  have quotient : value 0 / (value 0).minFac = 1 := by dsimp [f] at fixed; omega
  have leastEq := Nat.mul_div_cancel' (Nat.minFac_dvd (value 0))
  rw [quotient, mul_one] at leastEq
  have isPrime : (value 0).Prime := leastEq ▸ Nat.minFac_prime (by omega : value 0 ≠ 1)
  exact ⟨offset, by simpa only [value, orbit, Nat.add_zero] using isPrime⟩

end OMA.R_mo_113959_R1_H2_R2
