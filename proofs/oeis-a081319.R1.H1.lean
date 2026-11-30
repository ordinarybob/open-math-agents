import OMAReductions.R_oeis_a081319_R1

namespace A081319Forms
open OMA.S_oeis_a081319

def absDisc (radicand : ℕ) : ℕ := (fundDisc radicand).natAbs

def width (radicand : ℕ) : ℕ := Nat.sqrt (absDisc radicand / 3)

def third (radicand : ℕ) (first middle : ℤ) : ℤ :=
  (middle ^ 2 + (absDisc radicand : ℤ)) / (4 * first)

noncomputable def forms (radicand : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  let limit : ℤ := absDisc radicand
  ((Finset.Icc 1 limit) ×ˢ ((Finset.Icc (-limit) limit) ×ˢ Finset.Icc 1 limit)).filter
    fun ⟨first, middle, last⟩ => middle ^ 2 - 4 * first * last = fundDisc radicand ∧
      -first < middle ∧ middle ≤ first ∧ first ≤ last ∧ (first = last → 0 ≤ middle)

noncomputable def compact (radicand : ℕ) : Finset (ℤ × ℤ) :=
  let side : ℤ := width radicand
  ((Finset.Icc 1 side) ×ˢ Finset.Icc (-side) side).filter fun ⟨first, middle⟩ =>
    let last := third radicand first middle
    1 ≤ last ∧ last ≤ (absDisc radicand : ℤ) ∧ middle ^ 2 - 4 * first * last = fundDisc radicand ∧
      -first < middle ∧ middle ≤ first ∧ first ≤ last ∧ (first = last → 0 ≤ middle)

theorem disc_neg (radicand : ℕ) : fundDisc radicand = -(absDisc radicand : ℤ) := by
  unfold absDisc fundDisc
  split <;> simp [Int.natAbs_mul]

theorem width_le (radicand : ℕ) : (width radicand : ℤ) ≤ (absDisc radicand : ℤ) := by
  apply Int.ofNat_le.mpr
  exact le_trans (Nat.sqrt_le_self _) (Nat.div_le_self _ _)

theorem reduce_width {radicand : ℕ} {first middle last : ℤ}
    (positive : 1 ≤ first) (disc : middle ^ 2 - 4 * first * last = fundDisc radicand)
    (left : -first < middle) (right : middle ≤ first) (order : first ≤ last) :
    first ≤ (width radicand : ℤ) := by
  rw [disc_neg] at disc
  have cap : first * first * 3 ≤ (absDisc radicand : ℤ) := by
    nlinarith [mul_nonneg (show 0 ≤ first - middle by omega) (show 0 ≤ first + middle by omega),
      mul_nonneg (show 0 ≤ first by omega) (show 0 ≤ last - first by omega)]
  have coe : (first.toNat : ℤ) = first := Int.toNat_of_nonneg (by omega)
  have natural : first.toNat * first.toNat * 3 ≤ absDisc radicand := by
    exact_mod_cast (show (first.toNat : ℤ) * first.toNat * 3 ≤ (absDisc radicand : ℤ) by simpa [coe] using cap)
  have small : first.toNat ≤ width radicand := Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by decide)).mpr natural)
  omega

theorem reconstruct {radicand : ℕ} {first middle last : ℤ}
    (positive : 1 ≤ first) (disc : middle ^ 2 - 4 * first * last = fundDisc radicand) :
    third radicand first middle = last := by
  rw [disc_neg] at disc
  have eq : middle ^ 2 + (absDisc radicand : ℤ) = last * (4 * first) := by linarith
  rw [third, eq, Int.mul_ediv_cancel _ (by omega)]

theorem to_compact {radicand : ℕ} {first middle last : ℤ}
    (member : (first, middle, last) ∈ forms radicand) : (first, middle) ∈ compact radicand := by
  simp only [forms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
  obtain ⟨⟨⟨positive, _⟩, _, lastRange⟩, disc, left, right, order, sign⟩ := member
  have small := reduce_width positive disc left right order
  simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, reconstruct positive disc]
  exact ⟨⟨⟨positive, small⟩, by omega, by omega⟩, lastRange.1, lastRange.2, disc, left, right, order, sign⟩

theorem from_compact {radicand : ℕ} {first middle : ℤ}
    (member : (first, middle) ∈ compact radicand) :
    (first, middle, third radicand first middle) ∈ forms radicand := by
  simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
  obtain ⟨⟨⟨positive, small⟩, leftBound, rightBound⟩, lastLo, lastHi, disc, left, right, order, sign⟩ := member
  have limit := width_le radicand
  simp only [forms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨positive, by omega⟩, ⟨by omega, by omega⟩, lastLo, lastHi⟩, disc, left, right, order, sign⟩

theorem class_eq_compact (radicand : ℕ) : classNumber radicand = (compact radicand).card := by
  change (forms radicand).card = _
  apply Finset.card_bij' (fun form _ => (form.1, form.2.1))
    (fun pair _ => (pair.1, pair.2, third radicand pair.1 pair.2))
  · rintro ⟨first, middle, last⟩ member; exact to_compact member
  · rintro ⟨first, middle⟩ member; exact from_compact member
  · rintro ⟨first, middle, last⟩ member
    simp only [forms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
    exact congrArg (fun value => (first, middle, value)) (reconstruct member.1.1.1 member.2.1)
  · intro pair _; rfl

def accepts (radicand : ℕ) (first middle : ℤ) : Bool :=
  let last := third radicand first middle
  decide (1 ≤ last ∧ last ≤ (absDisc radicand : ℤ) ∧ middle ^ 2 - 4 * first * last = fundDisc radicand ∧
      -first < middle ∧ middle ≤ first ∧ first ≤ last ∧ (first = last → 0 ≤ middle))

def fastPairs (radicand : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (width radicand)) ×ˢ Finset.range (2 * width radicand + 1)).filter fun pair =>
    accepts radicand ((pair.1 : ℤ) + 1) ((pair.2 : ℤ) - width radicand)

theorem compact_fast (radicand : ℕ) : (compact radicand).card = (fastPairs radicand).card := by
  let side : ℤ := width radicand
  apply Finset.card_bij' (s := compact radicand) (t := fastPairs radicand)
    (fun pair _ => ((pair.1 - 1).toNat, (pair.2 + side).toNat))
    (fun pair _ => ((pair.1 : ℤ) + 1, (pair.2 : ℤ) - side))
  · rintro ⟨first, middle⟩ member
    simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
    obtain ⟨⟨⟨lo, hi⟩, left, right⟩, good⟩ := member
    dsimp only [side]
    simp only [fastPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, accepts, decide_eq_true_eq]
    have firstEq : ((first - 1).toNat : ℤ) + 1 = first := by omega
    have middleEq : ((middle + width radicand).toNat : ℤ) - width radicand = middle := by omega
    rw [firstEq, middleEq]
    exact ⟨⟨by omega, by omega⟩, good⟩
  · rintro ⟨row, column⟩ member
    simp only [fastPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, accepts, decide_eq_true_eq] at member
    obtain ⟨⟨boundRow, boundColumn⟩, good⟩ := member
    dsimp only [side]
    simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, good⟩
  · rintro ⟨first, middle⟩ member
    simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
    obtain ⟨⟨⟨lo, hi⟩, left, right⟩, _⟩ := member
    dsimp only [side]
    apply Prod.ext <;> dsimp <;> omega
  · rintro ⟨row, column⟩ member
    dsimp only [side]
    apply Prod.ext <;> dsimp <;> omega

theorem class_eq_fast (radicand : ℕ) : classNumber radicand = (fastPairs radicand).card :=
  (class_eq_compact radicand).trans (compact_fast radicand)

end A081319Forms

namespace A081319Rows
open OMA.S_oeis_a081319 A081319Forms

def passes (radicand : ℕ) (first middle : ℤ) : Bool :=
  (middle ^ 2 + (absDisc radicand : ℤ)) % (4 * first) == 0 && accepts radicand first middle

theorem passes_iff (radicand : ℕ) (first middle : ℤ) :
    passes radicand first middle = true ↔ accepts radicand first middle = true := by
  simp only [passes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨And.right, fun good => ⟨?_, good⟩⟩
  simp only [accepts, decide_eq_true_eq] at good
  have disc := good.2.2.1
  rw [disc_neg] at disc
  have eq : middle ^ 2 + (absDisc radicand : ℤ) = third radicand first middle * (4 * first) := by linarith
  simp [eq]

def entry (radicand offset column : ℕ) : Bool :=
  passes radicand ((offset : ℤ) + 1) ((column : ℤ) - offset)

def packed (radicand : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (width radicand)).sigma fun offset =>
    (Finset.range (2 * (offset + 1))).filter fun column => entry radicand offset column

theorem compact_packed (radicand : ℕ) : (compact radicand).card = (packed radicand).card := by
  apply Finset.card_bij' (s := compact radicand) (t := packed radicand)
    (fun pair _ => ⟨(pair.1 - 1).toNat, (pair.2 + pair.1 - 1).toNat⟩)
    (fun pair _ => ((pair.1 : ℤ) + 1, (pair.2 : ℤ) - pair.1))
  · rintro ⟨first, middle⟩ member
    simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
    obtain ⟨⟨⟨lo, hi⟩, _, _⟩, good⟩ := member
    have left := good.2.2.2.1
    have right := good.2.2.2.2.1
    simp only [packed, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, entry, passes_iff, accepts, decide_eq_true_eq]
    have eqFirst : ((first - 1).toNat : ℤ) + 1 = first := by omega
    have eqMid : ((middle + first - 1).toNat : ℤ) - (first - 1).toNat = middle := by omega
    rw [eqFirst, eqMid]
    exact ⟨by omega, by omega, good⟩
  · rintro ⟨offset, col⟩ member
    simp only [packed, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, entry, passes_iff, accepts, decide_eq_true_eq] at member
    obtain ⟨oBound, cBound, good⟩ := member
    simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, good⟩
  · rintro ⟨first, middle⟩ member
    simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
    have lo := member.1.1.1
    have left := member.2.2.2.2.1
    apply Prod.ext <;> dsimp <;> omega
  · rintro ⟨offset, col⟩ member
    simp; omega

theorem filter_count (size : ℕ) (predicate : ℕ → Bool) :
    ((Finset.range size).filter (fun number => predicate number)).card = (List.range size).countP predicate := by
  induction size with
  | zero => simp
  | succ size ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append]
    by_cases truth : predicate size = true
    · simp [truth, Finset.card_insert_of_notMem, ih]
    · simp [truth, ih]

def count (radicand : ℕ) : ℕ :=
  ∑ offset ∈ Finset.range (width radicand),
    (List.range (2 * (offset + 1))).countP (entry radicand offset)

theorem class_eq_count (radicand : ℕ) : classNumber radicand = count radicand := by
  rw [class_eq_compact, compact_packed, packed, Finset.card_sigma, count]
  apply Finset.sum_congr rfl
  intro offset _; exact filter_count _ _

end A081319Rows

namespace A081319Symmetry
open OMA.S_oeis_a081319 A081319Forms A081319Rows

theorem third_neg (radicand : ℕ) (first middle : ℤ) :
    third radicand first (-middle) = third radicand first middle := by simp [third]

theorem negative_iff {radicand : ℕ} {first middle : ℤ} (_positive : 0 < first) (mpos : 0 < middle) :
    accepts radicand first (-middle) = true ↔ accepts radicand first middle = true ∧
      middle < first ∧ third radicand first middle ≠ first := by
  simp only [accepts, decide_eq_true_eq, third_neg, neg_sq]
  constructor
  · rintro ⟨lo, hi, disc, left, right, order, sign⟩
    exact ⟨⟨lo, hi, disc, by omega, by omega, order, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨lo, hi, disc, left, right, order, sign⟩, inside, strict⟩
    exact ⟨lo, hi, disc, by omega, by omega, order, by omega⟩

def weight (radicand offset magnitude : ℕ) : ℕ :=
  let first : ℤ := offset + 1
  if passes radicand first magnitude then
    if magnitude = 0 ∨ magnitude = offset + 1 ∨ third radicand first magnitude = first then 1 else 2
  else 0

theorem weight_spec (radicand offset magnitude sign : ℕ) : sign < weight radicand offset magnitude ↔
    accepts radicand ((offset : ℤ) + 1) magnitude = true ∧ (sign = 0 ∨ sign = 1 ∧ magnitude ≠ 0 ∧
      magnitude ≠ offset + 1 ∧ third radicand ((offset : ℤ) + 1) magnitude ≠ (offset : ℤ) + 1) := by
  by_cases good : passes radicand ((offset : ℤ) + 1) magnitude = true
  · have acceptsGood := (passes_iff _ _ _).mp good
    simp only [weight, good, if_true, acceptsGood, true_and]
    split <;> omega
  · have bad : ¬accepts radicand ((offset : ℤ) + 1) magnitude = true := fun h => good ((passes_iff _ _ _).mpr h)
    simp [weight, good, bad]

def clusters (radicand : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (Finset.range (width radicand)).sigma fun offset =>
    (Finset.range (offset + 2)).sigma fun magnitude => Finset.range (weight radicand offset magnitude)

def encode (pair : ℤ × ℤ) : Σ _ : ℕ, Σ _ : ℕ, ℕ :=
  ⟨(pair.1 - 1).toNat, pair.2.natAbs, if pair.2 < 0 then 1 else 0⟩

def decode (point : Σ _ : ℕ, Σ _ : ℕ, ℕ) : ℤ × ℤ :=
  ((point.1 : ℤ) + 1, if point.2.2 = 0 then (point.2.1 : ℤ) else -(point.2.1 : ℤ))

theorem encode_mem {radicand : ℕ} {first middle : ℤ} (member : (first, middle) ∈ compact radicand) :
    encode (first, middle) ∈ clusters radicand := by
  simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
  obtain ⟨⟨⟨lo, hi⟩, _, _⟩, good⟩ := member
  have left := good.2.2.2.1
  have right := good.2.2.2.2.1
  have accepted : accepts radicand first middle = true := by simpa only [accepts, decide_eq_true_eq] using good
  have firstEq : ((first - 1).toNat : ℤ) + 1 = first := by omega
  simp only [clusters, Finset.mem_sigma, Finset.mem_range, encode, weight_spec, firstEq]
  by_cases negative : middle < 0
  · have magEq : (middle.natAbs : ℤ) = -middle := by simpa using (Int.natAbs_of_nonneg (a := -middle) (by omega))
    have valid : accepts radicand first (-(middle.natAbs : ℤ)) = true := by simpa [magEq] using accepted
    obtain ⟨p, strict, unequal⟩ := (negative_iff (by omega) (by omega)).mp valid
    exact ⟨by omega, by omega, p, Or.inr ⟨by simp [negative], by omega, by omega, unequal⟩⟩
  · have magEq := Int.natAbs_of_nonneg (show 0 ≤ middle by omega)
    exact ⟨by omega, by omega, by simpa [magEq] using accepted, Or.inl (by simp [negative])⟩

theorem decode_mem {radicand offset magnitude sign : ℕ}
    (member : (⟨offset, magnitude, sign⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ) ∈ clusters radicand) :
    decode ⟨offset, magnitude, sign⟩ ∈ compact radicand := by
  simp only [clusters, Finset.mem_sigma, Finset.mem_range, weight_spec] at member
  obtain ⟨rowBound, magBound, good, cases⟩ := member
  rcases cases with rfl | ⟨rfl, nonzero, notEdge, unequal⟩
  · simp only [decode, if_true, compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    simpa only [accepts, decide_eq_true_eq] using good
  · have negative := (negative_iff (by omega : 0 < (offset : ℤ) + 1) (by omega : 0 < (magnitude : ℤ))).mpr
      ⟨good, by omega, unequal⟩
    simp only [decode, Nat.one_ne_zero, if_false, compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ?_⟩
    simpa only [accepts, decide_eq_true_eq] using negative

theorem compact_clusters (radicand : ℕ) : (compact radicand).card = (clusters radicand).card := by
  apply Finset.card_bij' (s := compact radicand) (t := clusters radicand) (fun pair _ => encode pair) (fun point _ => decode point)
  · rintro ⟨first, middle⟩ member; exact encode_mem member
  · rintro ⟨offset, magnitude, sign⟩ member; exact decode_mem member
  · rintro ⟨first, middle⟩ member
    simp only [compact, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at member
    have lo := member.1.1.1
    have firstEq : ((first - 1).toNat : ℤ) + 1 = first := by omega
    by_cases negative : middle < 0
    · have eq := Int.natAbs_of_nonneg (a := -middle) (by omega)
      simp only [Int.natAbs_neg] at eq
      simp [encode, decode, negative, eq]; omega
    · simp [encode, decode, negative, Int.natAbs_of_nonneg (show 0 ≤ middle by omega)]; omega
  · rintro ⟨offset, magnitude, sign⟩ member
    simp only [clusters, Finset.mem_sigma, Finset.mem_range, weight_spec] at member
    rcases member.2.2.2 with rfl | ⟨rfl, nonzero, _, _⟩
    · simp [encode, decode]
    · simp [encode, decode, show 0 < magnitude by omega]

def count (radicand : ℕ) : ℕ :=
  ∑ offset ∈ Finset.range (width radicand), ∑ magnitude ∈ Finset.range (offset + 2),
    weight radicand offset magnitude

theorem class_eq_count (radicand : ℕ) : classNumber radicand = count radicand := by
  rw [class_eq_compact, compact_clusters]
  simp [clusters, count, Finset.card_sigma]

end A081319Symmetry

namespace A081319Weights
open OMA.S_oeis_a081319 A081319Forms A081319Rows

def base (offset : ℕ) : ℕ := 4 * (offset + 1)

def area (radicand magnitude : ℕ) : ℕ := absDisc radicand + magnitude * magnitude

theorem cast_base (offset : ℕ) : (base offset : ℤ) = 4 * ((offset : ℤ) + 1) := by simp [base]

theorem cast_area (radicand magnitude : ℕ) : (area radicand magnitude : ℤ) =
    (magnitude : ℤ) ^ 2 + (absDisc radicand : ℤ) := by simp [area, pow_two, add_comm]

theorem cast_quotient (radicand offset magnitude : ℕ) : third radicand ((offset : ℤ) + 1) magnitude =
    ((area radicand magnitude / base offset : ℕ) : ℤ) := by
  rw [third, Int.natCast_ediv, cast_area, cast_base]

theorem disk_equation (radicand offset magnitude last : ℕ) :
    (magnitude : ℤ) ^ 2 - 4 * ((offset : ℤ) + 1) * last = fundDisc radicand ↔ base offset * last = area radicand magnitude := by
  rw [disc_neg]
  have castLeft : ((base offset * last : ℕ) : ℤ) = 4 * ((offset : ℤ) + 1) * last := by rw [Nat.cast_mul, cast_base]
  constructor
  · intro equality
    exact_mod_cast (show ((base offset * last : ℕ) : ℤ) = (area radicand magnitude : ℤ) by
      rw [castLeft, cast_area]; linarith)
  · intro equality
    have castEq := congrArg (fun value : ℕ => (value : ℤ)) equality
    change ((base offset * last : ℕ) : ℤ) = (area radicand magnitude : ℤ) at castEq
    rw [castLeft, cast_area] at castEq; linarith

theorem division_exact (numerator denominator : ℕ) :
    denominator * (numerator / denominator) = numerator ↔ numerator % denominator = 0 := by
  constructor
  · intro eq; exact Nat.mod_eq_zero_of_dvd ⟨_, eq.symm⟩
  · intro modZero; exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero modZero)

theorem positive_test {radicand offset magnitude : ℕ} (bounded : magnitude ≤ offset + 1) :
    passes radicand ((offset : ℤ) + 1) magnitude = true ↔
      area radicand magnitude % base offset = 0 ∧ offset + 1 ≤ area radicand magnitude / base offset ∧
      area radicand magnitude / base offset ≤ absDisc radicand := by
  rw [passes_iff]
  simp only [accepts, decide_eq_true_eq, cast_quotient, disk_equation, division_exact]
  constructor
  · rintro ⟨_, hi, modZero, _, _, order, _⟩
    exact ⟨modZero, by omega, by omega⟩
  · rintro ⟨modZero, order, hi⟩
    exact ⟨by omega, by omega, modZero, by omega, by omega, by omega, by omega⟩

def weight (radicand offset magnitude : ℕ) : ℕ :=
  let numerator := area radicand magnitude
  let denominator := base offset
  if numerator % denominator = 0 then
    let last := numerator / denominator
    if offset + 1 ≤ last ∧ last ≤ absDisc radicand then
      if magnitude = 0 ∨ magnitude = offset + 1 ∨ last = offset + 1 then 1 else 2
    else 0
  else 0

theorem weight_correct {radicand offset magnitude : ℕ} (bounded : magnitude ≤ offset + 1) :
    weight radicand offset magnitude = A081319Symmetry.weight radicand offset magnitude := by
  simp only [weight, A081319Symmetry.weight, positive_test bounded, cast_quotient]
  have castEq : ((area radicand magnitude / base offset : ℕ) : ℤ) = (offset : ℤ) + 1 ↔
      area radicand magnitude / base offset = offset + 1 := by omega
  simp only [castEq]
  split_ifs <;> omega

def count (radicand : ℕ) : ℕ :=
  ∑ offset ∈ Finset.range (width radicand),
    ∑ magnitude ∈ Finset.range (offset + 2), weight radicand offset magnitude

theorem class_eq_count (radicand : ℕ) : classNumber radicand = count radicand := by
  rw [A081319Symmetry.class_eq_count, A081319Symmetry.count, count]
  apply Finset.sum_congr rfl
  intro offset _
  apply Finset.sum_congr rfl
  intro magnitude member
  have bound := Finset.mem_range.mp member
  exact (weight_correct (by omega)).symm

end A081319Weights

namespace A081319Minimum
open OMA.S_oeis_a081319

def minima : List ℕ := [5, 14, 26, 41, 74, 89, 101, 146, 293, 194, 269, 329, 314, 341,
  461, 446, 614, 626, 1199, 689, 794, 854, 941, 1106, 1109, 1481, 1574, 1154, 1286,
  1361, 2471, 1634, 2309, 1781, 1949, 1889, 3194, 2294, 2141, 2714, 2789, 2609, 2966,
  3134, 3701, 3401, 3461, 4094, 3974, 3449]

def expected (number : ℕ) : ℕ :=
  if 2 ≤ number ∧ number % 2 = 0 then minima.getD (number / 2 - 1) 0 else 0

def window (start length : ℕ) (test : ℕ → Bool) : Bool :=
  (List.range length).all (fun offset => test (start + offset))

theorem window_iff (start length : ℕ) (test : ℕ → Bool) :
    window start length test = true ↔ ∀ position, start ≤ position → position < start + length → test position = true := by
  rw [window, List.all_eq_true]
  constructor
  · intro check position low high
    have checked := check (position - start) (List.mem_range.mpr (by omega))
    rwa [show start + (position - start) = position by omega] at checked
  · intro check offset bounded
    have := List.mem_range.mp bounded
    exact check (start + offset) (by omega) (by omega)

theorem join_windows {start left right : ℕ} {test : ℕ → Bool}
    (first : window start left test = true) (second : window (start + left) right test = true) :
    window start (left + right) test = true := by
  apply (window_iff _ _ _).mpr
  intro position low high
  by_cases early : position < start + left
  · exact (window_iff _ _ _).mp first position low early
  · exact (window_iff _ _ _).mp second position (by omega) (by omega)

def lowerTest (counter : ℕ → ℕ) (radicand : ℕ) : Bool :=
  if 0 < radicand ∧ Squarefree radicand then decide (expected (counter radicand) ≤ radicand) else true

def upperTest (counter : ℕ → ℕ) (limit slot : ℕ) : Bool :=
  let number := 2 * (slot + 1)
  let witness := expected number
  decide (0 < witness ∧ Squarefree witness ∧ counter witness = number ∧ witness ≤ limit ∧ witness % 3 = 2)

theorem exact_minima {counter : ℕ → ℕ} (reflects : ∀ radicand, classNumber radicand = counter radicand)
    {limit slots : ℕ} (lower : window 0 (limit + 1) (lowerTest counter) = true)
    (upper : window 0 slots (upperTest counter limit) = true) {number : ℕ}
    (positive : 0 < number) (even : Even number) (bounded : number ≤ 2 * slots) :
    a number = expected number ∧ a number % 3 = 2 := by
  obtain ⟨half, halfEq⟩ := even
  have slotEq : 2 * (half - 1 + 1) = number := by omega
  have hi := (window_iff _ _ _).mp upper (half - 1) (by omega) (by omega)
  change decide (_ ∧ _ ∧ _ ∧ _ ∧ _) = true at hi
  simp only [decide_eq_true_eq, slotEq] at hi
  obtain ⟨strict, free, correct, cap, congruent⟩ := hi
  let values : Set ℕ := {radicand | 0 < radicand ∧ Squarefree radicand ∧ classNumber radicand = number}
  have candidate : expected number ∈ values := ⟨strict, free, (reflects _).trans correct⟩
  have ceiling : a number ≤ expected number := Nat.sInf_le candidate
  have least : a number ∈ values := Nat.sInf_mem ⟨_, candidate⟩
  obtain ⟨leastPos, leastFree, leastCorrect⟩ := least
  have check := (window_iff _ _ _).mp lower (a number) (by omega) (by omega)
  rw [lowerTest, if_pos ⟨leastPos, leastFree⟩, decide_eq_true_eq, ← reflects, leastCorrect] at check
  have equality := Nat.le_antisymm ceiling check
  exact ⟨equality, equality ▸ congruent⟩

end A081319Minimum

namespace A081319Certificate
open OMA.S_oeis_a081319 A081319Minimum A081319Weights


set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block00 : window 0 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block01 : window 256 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block02 : window 512 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block03 : window 768 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block04 : window 1024 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block05 : window 1280 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block06 : window 1536 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block07 : window 1792 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block08 : window 2048 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block09 : window 2304 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block10 : window 2560 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block11 : window 2816 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block12 : window 3072 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block13 : window 3328 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block14 : window 3584 256 (lowerTest count) = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem block15 : window 3840 255 (lowerTest count) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem lower_certificate : window 0 4095 (lowerTest count) = true :=
  (join_windows (start := 0) (left := 2048) (right := 2047) (join_windows (start := 0) (left := 1024) (right := 1024) (join_windows (start := 0) (left := 512) (right := 512) (join_windows (start := 0) (left := 256) (right := 256) block00 block01) (join_windows (start := 512) (left := 256) (right := 256) block02 block03)) (join_windows (start := 1024) (left := 512) (right := 512) (join_windows (start := 1024) (left := 256) (right := 256) block04 block05) (join_windows (start := 1536) (left := 256) (right := 256) block06 block07))) (join_windows (start := 2048) (left := 1024) (right := 1023) (join_windows (start := 2048) (left := 512) (right := 512) (join_windows (start := 2048) (left := 256) (right := 256) block08 block09) (join_windows (start := 2560) (left := 256) (right := 256) block10 block11)) (join_windows (start := 3072) (left := 512) (right := 511) (join_windows (start := 3072) (left := 256) (right := 256) block12 block13) (join_windows (start := 3584) (left := 256) (right := 255) block14 block15))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem upper_certificate : window 0 50 (upperTest count 4094) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem certified_through_100 {number : ℕ} (positive : 0 < number) (even : Even number) (bounded : number ≤ 100) :
    a number = expected number ∧ a number % 3 = 2 :=
  exact_minima class_eq_count lower_certificate upper_certificate positive even bounded

end A081319Certificate

theorem OMA.solution : OMA.R_oeis_a081319_R1.H1 := by
  intro number positive even bounded
  exact (A081319Certificate.certified_through_100 (number := number) (by omega) even bounded).2
