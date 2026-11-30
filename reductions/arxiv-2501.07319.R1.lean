import OMAStatements.S_arxiv_2501_07319
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

namespace OMA.R_arxiv_2501_07319_R1

open OMA.S_arxiv_2501_07319 MvPolynomial
open scoped Pointwise Classical

variable {size : ℕ} {field : Type} [Field field]

def H1 : Prop :=
  ∀ (size : ℕ) (field : Type) [Field field] (graph : SimpleGraph (Fin size)) (level power : ℕ),
    (∃ left right, graph.Adj left right) → level < size → max 1 level ≤ power →
    (∃ degree, HasKoszulHomology (edgeIdeal field graph ^ (power + 1)) degree level) →
    ∃ degree, HasKoszulHomology (edgeIdeal field graph ^ power) degree level

def H2 : Prop :=
  ∀ (size : ℕ) (field : Type) [Field field] (graph : SimpleGraph (Fin size)) (level power : ℕ),
    (∃ left right, graph.Adj left right) → level < size → max 1 level ≤ power →
    ∀ vertices : Support size, vertices.Nonempty →
      let covered (stage : ℕ) (base : Exponent size) := ∃ degree,
        HasKoszulHomology (edgeIdeal field graph ^ stage) degree level ∧
        ∀ vertex ∈ vertices, degree vertex ≤ base vertex
      let hasCorner (stage : ℕ) := ∃ base : Exponent size, ¬ covered stage base ∧
        ∀ vertex ∈ vertices, covered stage (base + Finsupp.single vertex 1)
      hasCorner power → hasCorner (power + 1)

theorem monic_mem {generators : Set (Exponent size)} {degree : Exponent size} :
    (monomial degree (1 : field)) ∈ (Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' generators)) ↔ (∃ generator ∈ generators, generator ≤ degree) := by
  classical
  simp [mem_ideal_span_monomial_image, support_monomial]

theorem shift_generated (graph : SimpleGraph (Fin size)) (power level : ℕ) :
    shiftIdeal (edgeIdeal field graph ^ power) level = (Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' ({degree | HasKoszulHomology (edgeIdeal field graph ^ power) degree level} : Set (Exponent _)))) := by
  unfold shiftIdeal
  congr 1
  ext polynomial
  constructor <;> rintro ⟨degree, homology, equality⟩ <;> exact ⟨degree, homology, equality.symm⟩

theorem quotient_witness (ideal prime : Ideal (MvPolynomial (Fin size) field)) :
    prime ∈ associatedToQuotient ideal ↔ prime.IsPrime ∧ ∃ polynomial, (∀ multiplier, multiplier ∈ prime ↔ multiplier * polynomial ∈ ideal) := by
  rw [associatedToQuotient, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  constructor
  · rintro ⟨isPrime, quotient, equality⟩
    obtain ⟨polynomial, rfl⟩ := Ideal.Quotient.mk_surjective quotient
    refine ⟨isPrime, polynomial, fun multiplier ↦ ?_⟩
    rw [equality, Submodule.mem_colon_singleton, Submodule.mem_bot]
    change Ideal.Quotient.mk ideal (multiplier * polynomial) = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  · rintro ⟨isPrime, polynomial, works⟩
    refine ⟨isPrime, Ideal.Quotient.mk ideal polynomial, ?_⟩
    ext multiplier
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    change _ ↔ Ideal.Quotient.mk ideal (multiplier * polynomial) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact works multiplier

theorem translate_support (degree : Exponent size) (polynomial : MvPolynomial (Fin size) field) :
    ((monomial degree (1 : field)) * polynomial).support = polynomial.support.map (addLeftEmbedding degree) :=
  AddMonoidAlgebra.support_coeff_single_mul polynomial 1 (by simp) degree

theorem translated_mem (generators : Set (Exponent size)) (degree : Exponent size)
    (polynomial : MvPolynomial (Fin size) field) :
    (monomial degree (1 : field)) * polynomial ∈ (Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' generators)) ↔
      ∀ term ∈ polynomial.support, (∃ generator ∈ generators, generator ≤ (degree + term)) := by
  rw [mem_ideal_span_monomial_image, translate_support]
  simp

theorem erase_term (polynomial : MvPolynomial (Fin size) field) (degree : Exponent size) :
    (polynomial - monomial degree (polynomial.coeff degree)).support = polynomial.support.erase degree := by
  classical
  ext term
  by_cases same : term = degree
  · subst term
    simp [mem_support_iff, coeff_monomial]
  · simp [mem_support_iff, coeff_monomial, same, Ne.symm same]

theorem term_ideal {ideal : Ideal (MvPolynomial (Fin size) field)} {degree : Exponent size}
    (member : (monomial degree (1 : field)) ∈ ideal) (scalar : field) : monomial degree scalar ∈ ideal := by
  simpa [C_mul_monomial] using ideal.mul_mem_left (C scalar) member

theorem monomial_witness {generators : Set (Exponent size)} {prime : Ideal (MvPolynomial (Fin size) field)}
    (associated : prime ∈ associatedToQuotient ((Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' generators)))) :
    ∃ base : Exponent size, (∀ multiplier, multiplier ∈ prime ↔ multiplier * ((monomial base (1 : field))) ∈ ((Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' generators)))) := by
  classical
  let ideal := (Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' generators))
  obtain ⟨isPrime, initial, works⟩ := (quotient_witness ideal prime).mp associated
  let admits := fun count : ℕ ↦ ∃ polynomial : MvPolynomial (Fin size) field,
    polynomial.support.card = count ∧ (∀ multiplier, multiplier ∈ prime ↔ multiplier * polynomial ∈ ideal)
  have existsCount : ∃ count, admits count := ⟨_, initial, rfl, works⟩
  obtain ⟨minimal, size_eq, represents⟩ := Nat.find_spec existsCount
  have least {candidate : MvPolynomial (Fin size) field} (same : (∀ multiplier, multiplier ∈ prime ↔ multiplier * candidate ∈ ideal)) :
      minimal.support.card ≤ candidate.support.card :=
    size_eq ▸ Nat.find_min' existsCount ⟨candidate, rfl, same⟩
  have nonzero : minimal ≠ 0 := by
    rintro rfl
    exact isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((represents 1).mpr (by simp)) isUnit_one)
  have uniform (offset term : Exponent size) (survives : (monomial offset (1 : field)) ∉ prime)
      (member : term ∈ minimal.support) : ¬ (∃ generator ∈ generators, generator ≤ (offset + term)) := by
    intro covered
    let translated := (monomial offset (1 : field)) * minimal
    have still : (∀ multiplier, multiplier ∈ prime ↔ multiplier * translated ∈ ideal) := by
      intro multiplier
      change multiplier ∈ prime ↔ multiplier * ((monomial offset (1 : field)) * minimal) ∈ ideal
      rw [← mul_assoc, ← represents]
      exact ⟨prime.mul_mem_right _ , fun hit ↦ (isPrime.mem_or_mem hit).resolve_right survives⟩
    let location := offset + term
    have removed : monomial location (translated.coeff location) ∈ ideal :=
      term_ideal (monic_mem.mpr covered) _
    let trimmed := translated - monomial location (translated.coeff location)
    have trimmedWorks : (∀ multiplier, multiplier ∈ prime ↔ multiplier * trimmed ∈ ideal) := by
      intro multiplier
      constructor
      · intro inside
        simpa [trimmed, mul_sub] using ideal.sub_mem ((still multiplier).mp inside) (ideal.mul_mem_left multiplier removed)
      · intro inside
        apply (still multiplier).mpr
        simpa [trimmed, mul_sub] using ideal.add_mem inside (ideal.mul_mem_left multiplier removed)
    have present : location ∈ translated.support := by
      rw [translate_support]
      exact Finset.mem_map.mpr ⟨term, member, rfl⟩
    have card : translated.support.card = minimal.support.card := by simp [translated, translate_support]
    have smaller := Finset.card_erase_lt_of_mem present
    have impossible := least trimmedWorks
    change minimal.support.card ≤ (translated - monomial location (translated.coeff location)).support.card at impossible
    rw [erase_term] at impossible
    omega
  have oneInside {polynomial : MvPolynomial (Fin size) field} (inside : polynomial ∈ prime) (notZero : polynomial ≠ 0) :
      ∃ term ∈ polynomial.support, (monomial term (1 : field)) ∈ prime := by
    obtain ⟨degree, occurs⟩ := support_nonempty.mpr (mul_ne_zero notZero nonzero)
    obtain ⟨left, inLeft, right, inRight, rfl⟩ := Finset.mem_add.mp (support_mul polynomial minimal occurs)
    refine ⟨left, inLeft, ?_⟩
    by_contra outside
    exact uniform left right outside inRight (mem_ideal_span_monomial_image.mp ((represents polynomial).mp inside) _ occurs)
  have allInside : ∀ count (polynomial : MvPolynomial (Fin size) field), polynomial.support.card = count →
      polynomial ∈ prime → ∀ term ∈ polynomial.support, (monomial term (1 : field)) ∈ prime := by
    intro count
    induction count using Nat.strong_induction_on with
    | h count smaller =>
      intro polynomial cardinal inside term termMem
      obtain ⟨degree, occurs, selected⟩ := oneInside inside (support_nonempty.mp ⟨term, termMem⟩)
      by_cases equal : term = degree
      · simpa [equal] using selected
      let trimmed := polynomial - monomial degree (polynomial.coeff degree)
      have terms : trimmed.support = polynomial.support.erase degree := erase_term polynomial degree
      have strict : trimmed.support.card < count := by rw [terms, ← cardinal]; exact Finset.card_erase_lt_of_mem occurs
      exact smaller _ strict trimmed rfl (prime.sub_mem inside (term_ideal selected _)) term
        (terms ▸ Finset.mem_erase.mpr ⟨equal, termMem⟩)
  obtain ⟨base, inMinimal⟩ := support_nonempty.mpr nonzero
  refine ⟨base, fun polynomial ↦ ?_⟩
  rw [mul_comm polynomial, translated_mem]
  constructor
  · intro inside term member
    have selected := allInside _ polynomial rfl inside term member
    have product := (represents ((monomial term (1 : field)))).mp selected
    simpa [add_comm base term] using (translated_mem generators term minimal).mp product base inMinimal
  · intro covered
    rw [polynomial.as_sum]
    apply Ideal.sum_mem
    intro term member
    apply term_ideal
    by_contra outside
    exact uniform term base outside inMinimal (by simpa [add_comm] using covered term member)

theorem prime_monic {prime : Ideal (MvPolynomial (Fin size) field)} (isPrime : prime.IsPrime) (degree : Exponent size) :
    (monomial degree (1 : field)) ∈ prime ↔ (∃ vertex ∈ (Finset.univ.filter (fun vertex ↦ X vertex ∈ prime)), 0 < degree vertex) := by
  classical
  let := isPrime
  rw [← prod_X_pow_eq_monomial, Ideal.IsPrime.prod_mem_iff]
  constructor
  · rintro ⟨vertex, member, inside⟩
    exact ⟨vertex, by simpa  only [Finset.mem_filter, Finset.mem_univ, true_and] using isPrime.mem_of_pow_mem _ inside,
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp member)⟩
  · rintro ⟨vertex, member, positive⟩
    exact ⟨vertex, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt positive),
      (isPrime.pow_mem_iff_mem _ positive).mpr (by simpa  only [Finset.mem_filter, Finset.mem_univ, true_and] using member)⟩

theorem witness_profile {generators : Set (Exponent size)} {prime : Ideal (MvPolynomial (Fin size) field)}
    (isPrime : prime.IsPrime) {base : Exponent size} (works : (∀ multiplier, multiplier ∈ prime ↔ multiplier * ((monomial base (1 : field))) ∈ ((Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' generators)))))
    (offset : Exponent size) : (∃ generator ∈ generators, generator ≤ (base + offset)) ↔ (∃ vertex ∈ (Finset.univ.filter (fun vertex ↦ X vertex ∈ prime)), 0 < offset vertex) := by
  have membership := works ((monomial offset (1 : field)))
  rw [show (monomial offset (1 : field)) * (monomial base (1 : field)) = (monomial (base + offset) (1 : field)) by
    simp [monomial_mul, add_comm], monic_mem] at membership
  exact membership.symm.trans (prime_monic isPrime offset)

theorem profile_corner {generators : Set (Exponent size)} {vertices : Support size} {base : Exponent size}
    (profile : ∀ offset, (∃ generator ∈ generators, generator ≤ (base + offset)) ↔ (∃ vertex ∈ vertices, 0 < offset vertex)) :
    (let covered := fun (bound : Exponent size) ↦ ∃ degree ∈ generators,
       ∀ vertex ∈ vertices, degree vertex ≤ bound vertex
     ¬ covered base ∧ ∀ vertex ∈ vertices, covered (base + Finsupp.single vertex 1)) := by
  constructor
  · rintro ⟨degree, generator, bound⟩
    have enough : degree ≤ base + (degree - base) := by
      intro vertex
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    obtain ⟨vertex, member, positive⟩ := (profile (degree - base)).mp ⟨degree, generator, enough⟩
    simp [Finsupp.tsub_apply, Nat.sub_eq_zero_of_le (bound vertex member)] at positive
  · intro vertex member
    obtain ⟨degree, generator, bound⟩ := (profile (Finsupp.single vertex 1)).mpr ⟨vertex, member, by simp⟩
    exact ⟨degree, generator, fun coordinate _ ↦ bound coordinate⟩

theorem corner_profile {generators : Set (Exponent size)} {vertices : Support size} {base : Exponent size}
    (maximal : (let covered := fun (bound : Exponent size) ↦ ∃ degree ∈ generators,
       ∀ vertex ∈ vertices, degree vertex ≤ bound vertex
     ¬ covered base ∧ ∀ vertex ∈ vertices, covered (base + Finsupp.single vertex 1))) :
    ∃ lift : Exponent size, ∀ offset, (∃ generator ∈ generators, generator ≤ (lift + offset)) ↔ (∃ vertex ∈ vertices, 0 < offset vertex) := by
  classical
  obtain ⟨avoids, neighbors⟩ := maximal
  let selected (vertex : Fin size) : Exponent size :=
    if member : vertex ∈ vertices then (neighbors vertex member).choose else 0
  have meets (vertex : Fin size) (member : vertex ∈ vertices) : selected vertex ∈ generators ∧
      ∀ coordinate ∈ vertices, selected vertex coordinate ≤ (base + Finsupp.single vertex 1 : Exponent size) coordinate := by
    simpa [selected, member] using (neighbors vertex member).choose_spec
  let lift : Exponent size := Finsupp.equivFunOnFinite.symm fun coordinate ↦
    if coordinate ∈ vertices then base coordinate else ∑ vertex ∈ vertices, selected vertex coordinate
  have value (coordinate : Fin size) : lift coordinate =
      if coordinate ∈ vertices then base coordinate else ∑ vertex ∈ vertices, selected vertex coordinate := rfl
  refine ⟨lift, fun offset ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨degree, generator, bound⟩
    by_contra disjoint
    apply avoids
    refine ⟨degree, generator, fun coordinate member ↦ ?_⟩
    have zero : offset coordinate = 0 := Nat.eq_zero_of_not_pos fun positive ↦ disjoint ⟨coordinate, member, positive⟩
    simpa [Finsupp.add_apply, value, member, zero] using bound coordinate
  · rintro ⟨vertex, member, positive⟩
    refine ⟨selected vertex, (meets vertex member).1, fun coordinate ↦ ?_⟩
    by_cases inside : coordinate ∈ vertices
    · have smaller : Finsupp.single vertex 1 ≤ offset := Finsupp.single_le_iff.mpr positive
      have bound := (meets vertex member).2 coordinate inside
      have extendsBound : base + Finsupp.single vertex 1 ≤ base + offset := add_le_add le_rfl smaller
      simpa [Finsupp.add_apply, value, inside] using bound.trans (extendsBound coordinate)
    · have bound := Finset.single_le_sum (f := fun other ↦ selected other coordinate) (fun _ _ ↦ Nat.zero_le _) member
      simpa [Finsupp.add_apply, value, inside] using Nat.le_trans bound (Nat.le_add_right _ (offset coordinate))

theorem empty_corner (generators : Set (Exponent size)) (base : Exponent size) :
    (let covered := fun (bound : Exponent size) ↦ ∃ degree ∈ generators,
       ∀ vertex ∈ (∅ : Support size), degree vertex ≤ bound vertex
     ¬ covered base ∧ ∀ vertex ∈ (∅ : Support size), covered (base + Finsupp.single vertex 1)) ↔
      ¬ generators.Nonempty := by simp [Set.nonempty_def]

theorem corner_coordinate {generators : Set (Exponent size)} {vertices : Support size} {base : Exponent size}
    (maximal : (let covered := fun (bound : Exponent size) ↦ ∃ degree ∈ generators,
       ∀ vertex ∈ vertices, degree vertex ≤ bound vertex
     ¬ covered base ∧ ∀ vertex ∈ vertices, covered (base + Finsupp.single vertex 1))) {vertex : Fin size} (member : vertex ∈ vertices) :
    ∃ degree ∈ generators, degree vertex = base vertex + 1 ∧
      ∀ other ∈ vertices, other ≠ vertex → degree other ≤ base other := by
  obtain ⟨degree, generator, bound⟩ := maximal.2 vertex member
  have off (other : Fin size) (inside : other ∈ vertices) (different : other ≠ vertex) : degree other ≤ base other := by
    simpa [Finsupp.add_apply, Finsupp.single_apply, Ne.symm different] using bound other inside
  have upper : degree vertex ≤ base vertex + 1 := by simpa using bound vertex member
  have strict : base vertex < degree vertex := by
    by_contra! notStrict
    apply maximal.1
    refine ⟨degree, generator, fun other inside ↦ ?_⟩
    by_cases same : other = vertex
    · simpa [same] using notStrict
    · exact off other inside same
  exact ⟨degree, generator, by omega, off⟩

theorem coordinate_mem (vertices : Support size) (polynomial : MvPolynomial (Fin size) field) :
    polynomial ∈ (RingHom.ker (killCompl (R := field) (Subtype.val_injective (p := fun vertex : Fin size ↦ vertex ∉ (vertices : Support size))))) ↔ ∀ degree ∈ polynomial.support, (∃ vertex ∈ vertices, 0 < degree vertex) := by
  classical
  let embed : {vertex : Fin size // vertex ∉ vertices} → Fin size := Subtype.val
  have injective : Function.Injective embed := Subtype.val_injective
  have rangeVertex (vertex : Fin size) : vertex ∈ Set.range embed ↔ vertex ∉ vertices :=
    ⟨fun ⟨other, equality⟩ ↦ equality ▸ other.property, fun outside ↦ ⟨⟨vertex, outside⟩, rfl⟩⟩
  have rangeDegree (degree : Exponent size) : degree ∈ Set.range (Finsupp.mapDomain embed) ↔ ¬ (∃ vertex ∈ vertices, 0 < degree vertex) := by
    rw [Finsupp.mem_range_mapDomain_iff embed injective degree]
    constructor
    · rintro vanishes ⟨vertex, inside, positive⟩
      exact (Nat.ne_of_gt positive) (vanishes vertex fun hit ↦ (rangeVertex vertex).mp hit inside)
    · intro disjoint vertex missing
      have inside : vertex ∈ vertices := by simpa [rangeVertex] using missing
      exact Nat.eq_zero_of_not_pos fun positive ↦ disjoint ⟨vertex, inside, positive⟩
  change killCompl injective polynomial = 0 ↔ _
  constructor
  · intro vanishes degree occurs
    by_contra disjoint
    obtain ⟨origin, rfl⟩ := (rangeDegree degree).mpr disjoint
    have zero := congrArg (coeff origin) vanishes
    rw [coeff_killCompl, coeff_zero] at zero
    exact (mem_support_iff.mp occurs) zero
  · intro meets
    ext origin
    rw [coeff_killCompl, coeff_zero]
    by_contra nonzero
    exact (rangeDegree _).mp ⟨origin, rfl⟩ (meets _ (mem_support_iff.mpr nonzero))

theorem coordinate_associated (generators : Set (Exponent size)) (vertices : Support size) :
    (RingHom.ker (killCompl (R := field) (Subtype.val_injective (p := fun vertex : Fin size ↦ vertex ∉ (vertices : Support size))))) ∈ associatedToQuotient ((Ideal.span ((fun degree ↦ monomial degree (1 : field)) '' generators))) ↔
      ∃ base, (let covered := fun (bound : Exponent size) ↦ ∃ degree ∈ generators,
       ∀ vertex ∈ vertices, degree vertex ≤ bound vertex
     ¬ covered base ∧ ∀ vertex ∈ vertices, covered (base + Finsupp.single vertex 1)) := by
  classical
  constructor
  · intro associated
    obtain ⟨base, works⟩ := monomial_witness associated
    refine ⟨base, profile_corner fun offset ↦ ?_⟩
    have membership := works ((monomial offset (1 : field)))
    rw [coordinate_mem, show (monomial offset (1 : field)) * (monomial base (1 : field)) = (monomial (base + offset) (1 : field)) by
      simp [monomial_mul, add_comm], monic_mem] at membership
    simpa [support_monomial] using membership.symm
  · rintro ⟨base, maximal⟩
    obtain ⟨lift, profile⟩ := corner_profile maximal
    refine (quotient_witness _ _).mpr ⟨RingHom.ker_isPrime _, (monomial lift (1 : field)), fun polynomial ↦ ?_⟩
    rw [coordinate_mem, mul_comm polynomial, translated_mem]
    exact forall₂_congr fun term _ ↦ (profile term).symm

theorem necessary (persistence : type_of% @OMA.S_arxiv_2501_07319.main) : H1 ∧ H2 := by
  have transport (count : ℕ) (scalars : Type) [Field scalars] (graph : SimpleGraph (Fin count))
      (level power : ℕ) (lower : max 1 level ≤ power) (vertices : Support count) :
      let covered (stage : ℕ) (bound : Exponent count) := ∃ degree,
        HasKoszulHomology (edgeIdeal scalars graph ^ stage) degree level ∧
        ∀ vertex ∈ vertices, degree vertex ≤ bound vertex
      let hasCorner (stage : ℕ) := ∃ base : Exponent count, ¬ covered stage base ∧
        ∀ vertex ∈ vertices, covered stage (base + Finsupp.single vertex 1)
      hasCorner power → hasCorner (power + 1) := by
    dsimp only
    intro old
    have inclusion := persistence count scalars graph level power lower
    rw [shift_generated, shift_generated] at inclusion
    exact (coordinate_associated (field := scalars) _ vertices).mp (inclusion ((coordinate_associated _ vertices).mpr old))
  constructor
  · intro count scalars instanceField graph level power _ _ lower new
    by_contra empty
    obtain ⟨base, maximal⟩ := transport count scalars graph level power lower ∅ ⟨0, (empty_corner _ _).mpr empty⟩
    exact (empty_corner _ base).mp maximal new
  · intro count scalars instanceField graph level power _ _ lower vertices _
    exact transport count scalars graph level power lower vertices

theorem high_shift (ideal : Ideal (MvPolynomial (Fin size) field)) (point : Fin size) {level : ℕ} (high : size ≤ level) :
    shiftIdeal ideal level = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  apply Ideal.span_le.mpr
  rintro polynomial ⟨degree, ⟨cycle, chain, closed, nonboundary⟩, _⟩
  exfalso
  apply nonboundary
  refine ⟨0, fun face nonzero ↦ (nonzero rfl).elim, fun face ↦ ?_⟩
  have vanishes : cycle face = 0 := by
    by_contra nonzero
    have bound : face.card ≤ size := by simpa using face.card_le_univ
    have same := (chain face nonzero).1
    have full : face = Finset.univ := face.eq_univ_of_card (by simpa using (show face.card = size by omega))
    let missing : Support size := Finset.univ.erase point
    have only : Finset.univ.filter (fun vertex ↦ vertex ∉ missing) = {point} := by ext vertex; simp [missing]
    have restores : insert point missing = Finset.univ := Finset.insert_erase (Finset.mem_univ point)
    have killed := closed missing
    rw [boundary, only, Finset.sum_singleton, restores] at killed
    have emptyTop := (mul_eq_zero.mp killed).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact nonzero (full ▸ emptyTop)
  simp [boundary, vanishes]

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_07319.main := by
  classical
  intro births corners size field fieldInstance graph level power lower
  by_cases edged : ∃ left right, graph.Adj left right
  · by_cases low : level < size
    · rw [shift_generated, shift_generated]
      intro prime associated
      have isPrime := ((quotient_witness _ prime).mp associated).1
      obtain ⟨base, works⟩ := monomial_witness associated
      have profile := witness_profile isPrime works
      have original := profile_corner profile
      let vertices := Finset.univ.filter fun vertex ↦ X vertex ∈ prime
      let covered (bound : Exponent size) := ∃ degree,
        HasKoszulHomology (edgeIdeal field graph ^ (power + 1)) degree level ∧
        ∀ vertex ∈ vertices, degree vertex ≤ bound vertex
      have next : ∃ base, ¬ covered base ∧
          ∀ vertex ∈ vertices, covered (base + Finsupp.single vertex 1) := by
        by_cases nonempty : vertices.Nonempty
        · exact corners size field graph level power edged low lower _ nonempty ⟨base, original⟩
        · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
          change ∃ base, (let fits := fun (bound : Exponent size) ↦
            ∃ degree ∈ ({degree | HasKoszulHomology (edgeIdeal field graph ^ (power + 1)) degree level} : Set (Exponent size)),
              ∀ vertex ∈ vertices, degree vertex ≤ bound vertex
            ¬ fits base ∧ ∀ vertex ∈ vertices, fits (base + Finsupp.single vertex 1))
          dsimp only [vertices] at empty ⊢
          rw [empty] at original ⊢
          exact ⟨0, (empty_corner _ _).mpr fun new ↦ (empty_corner _ _).mp original (births size field graph level power edged low lower new)⟩
      obtain ⟨nextBase, nextCorner⟩ := next
      obtain ⟨lift, nextProfile⟩ := corner_profile nextCorner
      refine (quotient_witness _ _).mpr ⟨isPrime, (monomial lift (1 : field)), fun polynomial ↦ ?_⟩
      rw [works polynomial, mul_comm polynomial ((monomial base (1 : field))), mul_comm polynomial ((monomial lift (1 : field))), translated_mem, translated_mem]
      exact forall₂_congr fun term _ ↦ (profile term).trans (nextProfile term).symm
    · obtain ⟨point, _, _⟩ := edged
      rw [high_shift _ point (Nat.le_of_not_gt low), high_shift _ point (Nat.le_of_not_gt low)]
  · have zero : edgeIdeal field graph = 0 := by
      apply le_antisymm _ bot_le
      apply Ideal.span_le.mpr
      rintro polynomial ⟨left, right, adjacent, _⟩
      exact (edged ⟨left, right, adjacent⟩).elim
    have positive : power ≠ 0 := by omega
    simp [zero, positive]

end OMA.R_arxiv_2501_07319_R1
