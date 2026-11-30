import OMAReductions.R_Irrational_irrational_pi_to_e_R1

namespace OMA.R_Irrational_irrational_pi_to_e_R1_H2_R1

open IntermediateField

def H1 : Prop :=
  ∀ left right : ℂ, left ≠ 0 → right ≠ 0 →
    (∀ first second : ℤ, left ^ first * right ^ second = 1 → first = 0 ∧ second = 0) →
    ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ
      ({2 * (Real.pi : ℂ) * Complex.I, Complex.log left, Complex.log right, left, right} : Set ℂ))

def H2 : Prop :=
  ∀ values : Fin 3 → ℂ, (∀ index, values index ≠ 0) →
    (∀ powers : Fin 3 → ℤ, (∏ index, values index ^ powers index) = 1 → ∀ index, powers index = 0) →
    ∀ branch : Fin 3 → ℤ,
      let logs := fun index : Fin 3 => Complex.log (values index) +
        (branch index : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
      ¬ AlgebraicIndependent ℚ values → ¬ AlgebraicIndependent ℚ logs →
        ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range logs ∪ Set.range values))

theorem integer_sum_injective {size : ℕ} (inputs : Fin size → ℂ) (independent : LinearIndependent ℚ inputs) :
    Function.Injective (fun weights : Fin size → ℤ => ∑ index, (weights index : ℂ) * inputs index) := by
  intro first second equal
  change (∑ index, (first index : ℂ) * inputs index) = ∑ index, (second index : ℂ) * inputs index at equal
  have vanishes : ∑ index, ((first index - second index : ℤ) : ℚ) • inputs index = 0 := by
    simpa only [Rat.smul_def, Rat.cast_intCast, Int.cast_sub, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
      using sub_eq_zero.mpr equal
  have coordinates := Fintype.linearIndependent_iff.mp independent _ vanishes
  funext index
  apply sub_eq_zero.mp
  exact_mod_cast coordinates index

theorem winding_exists {size : ℕ} (inputs : Fin size → ℂ) (weights : Fin size → ℤ)
    (relation : (∏ index, Complex.exp (inputs index) ^ weights index) = 1) :
    ∃ wind : ℤ, (∑ index, (weights index : ℂ) * inputs index) =
      (wind : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
  apply Complex.exp_eq_one_iff.mp
  simpa only [Complex.exp_sum, Complex.exp_int_mul] using relation

theorem scaled_total {size : ℕ} (inputs : Fin size → ℂ) (weights : Fin size → ℤ) (factor : ℤ) :
    (∑ index, ((factor * weights index : ℤ) : ℂ) * inputs index) =
      (factor : ℂ) * (∑ index, (weights index : ℂ) * inputs index) := by
  simp [Finset.mul_sum, mul_assoc]

theorem proportional_relations {size : ℕ} (inputs : Fin size → ℂ) (independent : LinearIndependent ℚ inputs)
    (first second : Fin size → ℤ) (firstWind secondWind : ℤ)
    (firstSpec : (∑ index, (first index : ℂ) * inputs index) = (firstWind : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))
    (secondSpec : (∑ index, (second index : ℂ) * inputs index) = (secondWind : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) :
    (fun index => secondWind * first index) = (fun index => firstWind * second index) := by
  apply integer_sum_injective inputs independent
  change (∑ index, ((secondWind * first index : ℤ) : ℂ) * inputs index) =
    ∑ index, ((firstWind * second index : ℤ) : ℂ) * inputs index
  rw [scaled_total, scaled_total, firstSpec, secondSpec]
  ring

theorem nonzero_winding {size : ℕ} (inputs : Fin size → ℂ) (independent : LinearIndependent ℚ inputs)
    (weights : Fin size → ℤ) (pivot : Fin size) (nonzero : weights pivot ≠ 0) (wind : ℤ)
    (spec : (∑ index, (weights index : ℂ) * inputs index) = (wind : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) :
    wind ≠ 0 := by
  rintro rfl
  have allZero : weights = fun _ => 0 := integer_sum_injective inputs independent (by simpa using spec)
  exact nonzero (congrFun allZero pivot)

theorem independent_pair {size : ℕ} (inputs : Fin size → ℂ) (independent : LinearIndependent ℚ inputs)
    (weights : Fin size → ℤ) (pivot first second : Fin size) (nonzero : weights pivot ≠ 0)
    (offFirst : pivot ≠ first) (offSecond : pivot ≠ second) (distinct : first ≠ second)
    (wind : ℤ) (windNonzero : wind ≠ 0)
    (spec : (∑ index, (weights index : ℂ) * inputs index) = (wind : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) :
    ∀ left right : ℤ, Complex.exp (inputs first) ^ left * Complex.exp (inputs second) ^ right = 1 →
      left = 0 ∧ right = 0 := by
  intro left right pairRelation
  let sparse := fun index : Fin size => (if index = first then left else 0) + (if index = second then right else 0)
  have total : (∑ index, (sparse index : ℂ) * inputs index) =
      (left : ℂ) * inputs first + (right : ℂ) * inputs second := by
    have expand (index : Fin size) : (sparse index : ℂ) * inputs index =
        (if index = first then (left : ℂ) * inputs first else 0) +
          (if index = second then (right : ℂ) * inputs second else 0) := by
      by_cases isFirst : index = first
      · subst index
        simp [sparse, distinct]
      by_cases isSecond : index = second
      · subst index
        simp [sparse, distinct.symm]
      · simp [sparse, isFirst, isSecond]
    simp_rw [expand, Finset.sum_add_distrib]
    simp
  have root : Complex.exp ((left : ℂ) * inputs first + (right : ℂ) * inputs second) = 1 := by
    simpa only [Complex.exp_add, Complex.exp_int_mul] using pairRelation
  obtain ⟨otherWind, otherSpec⟩ := Complex.exp_eq_one_iff.mp root
  have proportional := proportional_relations inputs independent sparse weights otherWind wind
    (total.trans otherSpec) spec
  have atPivot : (0 : ℤ) = otherWind * weights pivot := by
    simpa [sparse, offFirst, offSecond] using congrFun proportional pivot
  have noWind : otherWind = 0 := (mul_eq_zero.mp atPivot.symm).resolve_right nonzero
  have atFirst : wind * left = 0 := by simpa [sparse, distinct, noWind] using congrFun proportional first
  have atSecond : wind * right = 0 := by simpa [sparse, distinct.symm, noWind] using congrFun proportional second
  exact ⟨(mul_eq_zero.mp atFirst).resolve_left windNonzero, (mul_eq_zero.mp atSecond).resolve_left windNonzero⟩

theorem period_in_field {size : ℕ} (field : IntermediateField ℚ ℂ) (inputs : Fin size → ℂ)
    (contained : ∀ index, inputs index ∈ field) (weights : Fin size → ℤ) (wind : ℤ) (windNonzero : wind ≠ 0)
    (spec : (∑ index, (weights index : ℂ) * inputs index) = (wind : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) :
    2 * (Real.pi : ℂ) * Complex.I ∈ field := by
  have sumMem : (∑ index, (weights index : ℂ) * inputs index) ∈ field :=
    field.sum_mem fun index _ => field.mul_mem (field.intCast_mem _) (contained index)
  have windCast : (wind : ℂ) ≠ 0 := by exact_mod_cast windNonzero
  have recover : 2 * (Real.pi : ℂ) * Complex.I = (∑ index, (weights index : ℂ) * inputs index) / wind := by
    rw [spec]
    field_simp
  rw [recover]
  exact field.div_mem sumMem (field.intCast_mem _)

theorem principal_in_field (field : IntermediateField ℚ ℂ) {input : ℂ} (contained : input ∈ field)
    (period : 2 * (Real.pi : ℂ) * Complex.I ∈ field) : Complex.log (Complex.exp input) ∈ field := by
  obtain ⟨wind, equal⟩ := Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero input))
  rw [equal]
  exact field.add_mem contained (field.mul_mem (field.intCast_mem _) period)

theorem independent_bound (field : IntermediateField ℚ ℂ) (values : Fin 3 → ℂ)
    (contained : ∀ index, values index ∈ field) (independent : AlgebraicIndependent ℚ values) :
    ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ field := by
  let family := fun index : Fin 3 => (⟨values index, contained index⟩ : field)
  have lifted : AlgebraicIndependent ℚ family := AlgebraicIndependent.of_comp field.val independent
  simpa using lifted.cardinalMk_le_trdeg

theorem main : H1 → H2 → OMA.R_Irrational_irrational_pi_to_e_R1.H2 := by
  intro periodic free inputs independent
  let values := Complex.exp ∘ inputs
  let field := adjoin ℚ (Set.range inputs ∪ Set.range values)
  change ((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ field
  have inputMem (index : Fin 3) : inputs index ∈ field := subset_adjoin ℚ _ (Or.inl ⟨index, rfl⟩)
  have outputMem (index : Fin 3) : values index ∈ field := subset_adjoin ℚ _ (Or.inr ⟨index, rfl⟩)
  by_cases inputsIndependent : AlgebraicIndependent ℚ inputs
  · exact independent_bound field inputs inputMem inputsIndependent
  by_cases outputsIndependent : AlgebraicIndependent ℚ values
  · exact independent_bound field values outputMem outputsIndependent
  by_cases relations : ∀ powers : Fin 3 → ℤ, (∏ index, values index ^ powers index) = 1 → ∀ index, powers index = 0
  · have representative (index : Fin 3) : ∃ wind : ℤ,
        inputs index = Complex.log (values index) + (wind : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) :=
      Complex.exp_eq_exp_iff_exists_int.mp (Complex.exp_log (Complex.exp_ne_zero (inputs index))).symm
    choose branch branchSpec using representative
    have logsEq : (fun index => Complex.log (values index) + (branch index : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I)) = inputs := funext fun index => (branchSpec index).symm
    have result := free values (fun index => Complex.exp_ne_zero (inputs index)) relations branch
    have logDep : ¬ AlgebraicIndependent ℚ (fun index => Complex.log (values index) +
        (branch index : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by rwa [logsEq]
    have sameDegree := congrArg (fun logs : Fin 3 → ℂ =>
      Algebra.trdeg ℚ (adjoin ℚ (Set.range logs ∪ Set.range values))) logsEq
    exact (result outputsIndependent logDep).trans sameDegree.le
  push Not at relations
  obtain ⟨weights, relation, pivot, nonzero⟩ := relations
  obtain ⟨wind, spec⟩ := winding_exists inputs weights relation
  have windNonzero := nonzero_winding inputs independent weights pivot nonzero wind spec
  have period := period_in_field field inputs inputMem weights wind windNonzero spec
  let first := pivot.succAbove (0 : Fin 2)
  let second := pivot.succAbove (1 : Fin 2)
  have distinct : first ≠ second := pivot.succAboveEmb.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  have pair := independent_pair inputs independent weights pivot first second nonzero
    (pivot.ne_succAbove _) (pivot.ne_succAbove _) distinct wind windNonzero spec
  have lower := periodic (values first) (values second) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) pair
  let generators : Set ℂ := {2 * (Real.pi : ℂ) * Complex.I, Complex.log (values first),
      Complex.log (values second), values first, values second}
  have included : adjoin ℚ generators ≤ field := by
    apply adjoin_le_iff.mpr
    intro element belongs
    rcases belongs with rfl | rfl | rfl | rfl | rfl
    · exact period
    · exact principal_in_field field (inputMem first) period
    · exact principal_in_field field (inputMem second) period
    · exact outputMem first
    · exact outputMem second
  exact lower.trans (trdeg_le_of_injective (IntermediateField.inclusion included) (IntermediateField.inclusion_injective included))

theorem period_exp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I) = 1 :=
  Complex.exp_eq_one_iff.mpr ⟨1, by simp⟩

theorem independent_logarithms {size : ℕ} (values logs : Fin size → ℂ)
    (expEq : ∀ index, Complex.exp (logs index) = values index)
    (free : ∀ powers : Fin size → ℤ, (∏ index, values index ^ powers index) = 1 → ∀ index, powers index = 0) :
    LinearIndependent ℚ logs := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro powers total
  apply free powers
  have zero : (∑ index, (powers index : ℂ) * logs index) = 0 := by simpa only [zsmul_eq_mul] using total
  simpa only [Complex.exp_sum, Complex.exp_int_mul, expEq, Complex.exp_zero] using congrArg Complex.exp zero

theorem independent_period_pair {left right : ℂ} (leftNe : left ≠ 0) (rightNe : right ≠ 0)
    (free : ∀ first second : ℤ, left ^ first * right ^ second = 1 → first = 0 ∧ second = 0) :
    LinearIndependent ℚ ![2 * (Real.pi : ℂ) * Complex.I, Complex.log left, Complex.log right] := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro weights vanishes
  rw [Fin.sum_univ_three] at vanishes
  change weights 0 • (2 * (Real.pi : ℂ) * Complex.I) + weights 1 • Complex.log left +
    weights 2 • Complex.log right = 0 at vanishes
  simp only [zsmul_eq_mul] at vanishes
  have pair := free (weights 1) (weights 2) (by
    simpa only [Complex.exp_add, Complex.exp_int_mul, period_exp, one_zpow, one_mul,
      Complex.exp_log leftNe, Complex.exp_log rightNe, Complex.exp_zero] using congrArg Complex.exp vanishes)
  have periodNe : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have first : (weights 0 : ℂ) = 0 := (mul_eq_zero.mp (by simpa [pair.1, pair.2] using vanishes)).resolve_right periodNe
  have allFirst : weights 0 = 0 := by exact_mod_cast first
  intro index
  fin_cases index
  · exact allFirst
  · exact pair.1
  · exact pair.2

theorem normalized_iff : OMA.R_Irrational_irrational_pi_to_e_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro target
    constructor
    · intro left right leftNe rightNe free
      let inputs : Fin 3 → ℂ := ![2 * (Real.pi : ℂ) * Complex.I, Complex.log left, Complex.log right]
      let generators : Set ℂ := {2 * (Real.pi : ℂ) * Complex.I, Complex.log left, Complex.log right, left, right}
      let field := adjoin ℚ generators
      have bound := target inputs (independent_period_pair leftNe rightNe free)
      have inputMem (index : Fin 3) : inputs index ∈ field := by
        apply subset_adjoin ℚ generators
        fin_cases index <;> simp [inputs, generators]
      have outputMem (index : Fin 3) : Complex.exp (inputs index) ∈ field := by
        fin_cases index
        · change Complex.exp (2 * (Real.pi : ℂ) * Complex.I) ∈ field
          rw [period_exp]
          exact field.one_mem
        · change Complex.exp (Complex.log left) ∈ field
          rw [Complex.exp_log leftNe]
          exact subset_adjoin ℚ generators (by simp [generators])
        · change Complex.exp (Complex.log right) ∈ field
          rw [Complex.exp_log rightNe]
          exact subset_adjoin ℚ generators (by simp [generators])
      have included : adjoin ℚ (Set.range inputs ∪ Set.range (Complex.exp ∘ inputs)) ≤ field := by
        apply adjoin_le_iff.mpr
        rintro _ (⟨index, rfl⟩ | ⟨index, rfl⟩)
        · exact inputMem index
        · exact outputMem index
      exact bound.trans (trdeg_le_of_injective (IntermediateField.inclusion included) (IntermediateField.inclusion_injective included))
    · intro values nonzero free branch logs _ _
      have expEq (index : Fin 3) : Complex.exp (logs index) = values index := by
        change Complex.exp (Complex.log (values index) + (branch index : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = _
        rw [Complex.exp_add, Complex.exp_log (nonzero index), Complex.exp_int_mul, period_exp, one_zpow, mul_one]
      have bound := target logs (independent_logarithms values logs expEq free)
      have sameDegree := congrArg (fun outputs : Fin 3 → ℂ =>
        Algebra.trdeg ℚ (adjoin ℚ (Set.range logs ∪ Set.range outputs)))
        (show (Complex.exp ∘ logs) = values from funext expEq)
      exact bound.trans sameDegree.le
  · exact fun pair => main pair.1 pair.2

end OMA.R_Irrational_irrational_pi_to_e_R1_H2_R1
