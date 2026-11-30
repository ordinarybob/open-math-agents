import OMAStatements.S_arxiv_2309_16252
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence

namespace OMA.R_arxiv_2309_16252_R3

open CategoryTheory Opposite

def H1 : Prop :=
  ∀ (bound : ℕ), 2 ≤ bound → ∀ (left right : Type) [Group left] [Group right] [Finite left] [Finite right],
    commutator left = ⊤ → commutator right = ⊤ →
    (∃ generators : Finset left, generators.card ≤ bound ∧ Subgroup.closure (generators : Set left) = ⊤) →
    (∃ generators : Finset right, generators.card ≤ bound ∧ Subgroup.closure (generators : Set right) = ⊤) →
    ∃ (common : Type) (_ : Group common) (_ : Finite common), commutator common = ⊤ ∧
      (∃ generators : Finset common, generators.card ≤ bound ∧ Subgroup.closure (generators : Set common) = ⊤) ∧
      (∃ projection : common →* left, Function.Surjective projection) ∧
      (∃ projection : common →* right, Function.Surjective projection)

def H2 : Prop :=
  ∀ (bound : ℕ), 2 ≤ bound → ∀ (stage : ℕ → Type) [∀ level, Group (stage level)] [∀ level, Finite (stage level)]
    (transition : ∀ level, stage (level + 1) →* stage level), (∀ level, Function.Surjective (transition level)) →
    (∀ level, commutator (stage level) = ⊤ ∧ ∃ generators : Finset (stage level),
      generators.card ≤ bound ∧ Subgroup.closure (generators : Set (stage level)) = ⊤) →
    ∃ dense : Subgroup (∀ level, stage level), Group.FG dense ∧ commutator dense = ⊤ ∧
      (∀ member : dense, ∀ level, transition level (member.val (level + 1)) = member.val level) ∧
      ∀ level, Function.Surjective (fun member : dense ↦ member.val level)

theorem quotient_perfect {source target : Type} [Group source] [Group target]
    (projection : source →* target) (onto : Function.Surjective projection)
    (perfect : commutator source = ⊤) : commutator target = ⊤ := by
  have equality := map_commutator_eq source projection
  rw [perfect, Subgroup.map_top_of_surjective projection onto, MonoidHom.range_eq_top.mpr onto, ← commutator_def] at equality
  exact equality.symm

theorem quotient_generators {source target : Type} [Group source] [Group target] {bound : ℕ}
    (projection : source →* target) (onto : Function.Surjective projection)
    (generation : ∃ generators : Finset source, generators.card ≤ bound ∧ Subgroup.closure (generators : Set source) = ⊤) :
    ∃ generators : Finset target, generators.card ≤ bound ∧ Subgroup.closure (generators : Set target) = ⊤ := by
  classical
  obtain ⟨generators, small, everything⟩ := generation
  refine ⟨generators.image projection, Finset.card_image_le.trans small, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, everything, Subgroup.map_top_of_surjective _ onto]

theorem finite_hom_space (source target : Type) [Group source] [Group target] [Finite target] (finiteGen : Group.FG source) :
    Finite (source →* target) := by
  obtain ⟨generators, everything⟩ := Group.fg_def.mp finiteGen
  let restrict (map : source →* target) (point : generators) := map point
  apply Finite.of_injective restrict
  intro first second equal
  exact MonoidHom.eq_of_eqOn_dense everything fun point member ↦ congrFun equal ⟨point, member⟩

theorem compatible_quotients (source : Type) [Group source] (finiteGen : Group.FG source)
    (stage : ℕ → Type) [∀ level, Group (stage level)] [∀ level, Finite (stage level)]
    (transition : ∀ level, stage (level + 1) →* stage level) (onto : ∀ level, Function.Surjective (transition level))
    (quotients : ∀ level, ∃ projection : source →* stage level, Function.Surjective projection) :
    ∃ projection : ∀ level, source →* stage level, (∀ level, Function.Surjective (projection level)) ∧
      ∀ level, (transition level).comp (projection (level + 1)) = projection level := by
  let maps (level : ℕ) := {map : source →* stage level // Function.Surjective map}
  let restrict (level : ℕ) : maps (level + 1) ⟶ maps level :=
    ↾fun map ↦ ⟨(transition level).comp map.val, (onto level).comp map.property⟩
  let diagram := Functor.ofOpSequence restrict
  have finite (level : ℕᵒᵖ) : Finite (diagram.obj level) := by
    let := finite_hom_space source (stage level.unop) finiteGen
    change Finite {map : source →* stage level.unop // Function.Surjective map}
    infer_instance
  have inhabited (level : ℕᵒᵖ) : Nonempty (diagram.obj level) := by
    obtain ⟨map, surjection⟩ := quotients level.unop
    exact ⟨⟨map, surjection⟩⟩
  obtain ⟨sectionMap, compatible⟩ := nonempty_sections_of_finite_inverse_system diagram
  refine ⟨fun level ↦ (sectionMap (op level)).val, fun level ↦ (sectionMap (op level)).property, fun level ↦ ?_⟩
  have equals := compatible ((homOfLE (Nat.le_add_right level 1)).op)
  change (Functor.ofOpSequence restrict).map _ _ = _ at equals
  rw [Functor.ofOpSequence_map_homOfLE_succ] at equals
  exact congrArg Subtype.val equals

theorem realize_from_source (source : Type) [Group source] (finiteGen : Group.FG source) (perfect : commutator source = ⊤)
    (stage : ℕ → Type) [∀ level, Group (stage level)] [∀ level, Finite (stage level)]
    (transition : ∀ level, stage (level + 1) →* stage level) (onto : ∀ level, Function.Surjective (transition level))
    (quotients : ∀ level, ∃ projection : source →* stage level, Function.Surjective projection) :
    ∃ dense : Subgroup (∀ level, stage level), Group.FG dense ∧ commutator dense = ⊤ ∧
      (∀ member : dense, ∀ level, transition level (member.val (level + 1)) = member.val level) ∧
      ∀ level, Function.Surjective (fun member : dense ↦ member.val level) := by
  let := finiteGen
  obtain ⟨projection, surjective, compatible⟩ := compatible_quotients source finiteGen stage transition onto quotients
  let assemble : source →* ∀ level, stage level := MonoidHom.pi projection
  refine ⟨assemble.range, inferInstance, quotient_perfect assemble.rangeRestrict assemble.rangeRestrict_surjective perfect, ?_, ?_⟩
  · rintro ⟨_, point, rfl⟩ level
    exact DFunLike.congr_fun (compatible level) point
  · intro level value
    obtain ⟨point, represents⟩ := surjective level value
    exact ⟨assemble.rangeRestrict point, represents⟩

theorem tower_necessary (universal : type_of% @OMA.S_arxiv_2309_16252.main) : H2 := by
  intro bound lower stage groupStage finiteStage transition onto eligible
  obtain ⟨source, groupSource, finiteGen, perfect, allTargets⟩ := universal bound lower
  exact realize_from_source source finiteGen perfect stage transition onto
    (fun level ↦ allTargets (stage level) (eligible level).1 (eligible level).2)

theorem symmetric_model (target : Type) [Group target] [Finite target] :
    ∃ (size : ℕ) (model : Subgroup (Equiv.Perm (Fin size))), Nonempty (target ≃* model) := by
  classical
  let := Fintype.ofFinite target
  let relabel := (Fintype.equivFin target).permCongrHom
  let regular : target →* Equiv.Perm (Fin (Fintype.card target)) := relabel.toMonoidHom.comp (MulAction.toPermHom target target)
  have faithful : Function.Injective regular := relabel.injective.comp (MulAction.toPerm_injective (α := target) (β := target))
  exact ⟨_, regular.range, ⟨MonoidHom.ofInjective faithful⟩⟩

theorem finite_catalogue (bound : ℕ) :
    ∃ (listing : ℕ → Type) (_ : ∀ index, Group (listing index)) (_ : ∀ index, Finite (listing index)),
      (∀ index, commutator (listing index) = ⊤ ∧ ∃ generators : Finset (listing index),
        generators.card ≤ bound ∧ Subgroup.closure (generators : Set (listing index)) = ⊤) ∧
      ∀ (target : Type) [Group target] [Finite target], commutator target = ⊤ →
        (∃ generators : Finset target, generators.card ≤ bound ∧ Subgroup.closure (generators : Set target) = ⊤) →
        ∃ index, Nonempty (listing index ≃* target) := by
  classical
  let descriptions := Σ size : ℕ, Subgroup (Equiv.Perm (Fin size))
  let carrier (description : descriptions) : Type := description.2
  let valid (description : descriptions) := commutator (carrier description) = ⊤ ∧
    ∃ generators : Finset (carrier description), generators.card ≤ bound ∧
      Subgroup.closure (generators : Set (carrier description)) = ⊤
  let entries := {description : descriptions // valid description}
  have finiteSubgroups (size : ℕ) : Finite (Subgroup (Equiv.Perm (Fin size))) :=
    Finite.of_injective (fun subgroup : Subgroup (Equiv.Perm (Fin size)) ↦ (subgroup : Set (Equiv.Perm (Fin size)))) SetLike.coe_injective
  let empty : descriptions := ⟨1, ⊥⟩
  have trivial : Subsingleton (Subgroup (carrier empty)) := Subgroup.subsingleton_iff.mpr (inferInstanceAs (Subsingleton (⊥ : Subgroup (Equiv.Perm (Fin 1)))))
  have inhabited : Nonempty entries := ⟨⟨empty, trivial.elim _ _, ∅, by simp, trivial.elim _ _⟩⟩
  have countable : Countable entries := by dsimp [entries, descriptions]; infer_instance
  obtain ⟨list, covers⟩ := exists_surjective_nat entries
  refine ⟨fun index ↦ carrier (list index).val, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun index ↦ (list index).property, ?_⟩
  intro target groupTarget finiteTarget perfect generators
  obtain ⟨size, model, ⟨equivalence⟩⟩ := symmetric_model target
  let entry : entries := ⟨⟨size, model⟩, quotient_perfect equivalence.toMonoidHom equivalence.surjective perfect,
    quotient_generators equivalence.toMonoidHom equivalence.surjective generators⟩
  obtain ⟨index, correct⟩ := covers entry
  refine ⟨index, ?_⟩
  change Nonempty (carrier (list index).val ≃* target)
  rw [correct]
  exact ⟨equivalence.symm⟩

theorem cofinal_tower (joint : H1) (bound : ℕ) (lower : 2 ≤ bound) :
    ∃ (stage : ℕ → Type) (_ : ∀ level, Group (stage level)) (_ : ∀ level, Finite (stage level))
      (transition : ∀ level, stage (level + 1) →* stage level), (∀ level, Function.Surjective (transition level)) ∧
      (∀ level, commutator (stage level) = ⊤ ∧ ∃ generators : Finset (stage level),
        generators.card ≤ bound ∧ Subgroup.closure (generators : Set (stage level)) = ⊤) ∧
      ∀ (target : Type) [Group target] [Finite target], commutator target = ⊤ →
        (∃ generators : Finset target, generators.card ≤ bound ∧ Subgroup.closure (generators : Set target) = ⊤) →
        ∃ level, ∃ projection : stage level →* target, Function.Surjective projection := by
  classical
  obtain ⟨listing, groups, finite, eligible, catalogue⟩ := finite_catalogue bound
  have amalg (left right : ℕ) : ∃ common : ℕ,
      (∃ map : listing common →* listing left, Function.Surjective map) ∧
      (∃ map : listing common →* listing right, Function.Surjective map) := by
    obtain ⟨cover, groupCover, finiteCover, perfect, generation, ⟨first, firstOnto⟩, ⟨second, secondOnto⟩⟩ :=
      joint bound lower (listing left) (listing right) (eligible left).1 (eligible right).1 (eligible left).2 (eligible right).2
    obtain ⟨index, ⟨iso⟩⟩ := catalogue cover perfect generation
    exact ⟨index, ⟨first.comp iso.toMonoidHom, firstOnto.comp iso.surjective⟩,
      ⟨second.comp iso.toMonoidHom, secondOnto.comp iso.surjective⟩⟩
  let label : ℕ → ℕ := Nat.rec 0 fun level previous ↦ (amalg previous level).choose
  let stage (level : ℕ) := listing (label level)
  let transition (level : ℕ) : stage (level + 1) →* stage level := (amalg (label level) level).choose_spec.1.choose
  refine ⟨stage, fun level ↦ groups (label level), fun level ↦ finite (label level), transition,
    fun level ↦ (amalg (label level) level).choose_spec.1.choose_spec, fun level ↦ eligible (label level), ?_⟩
  intro target groupTarget finiteTarget perfect generators
  obtain ⟨level, ⟨iso⟩⟩ := catalogue target perfect generators
  obtain ⟨project, onto⟩ := (amalg (label level) level).choose_spec.2
  exact ⟨level + 1, iso.toMonoidHom.comp project, iso.surjective.comp onto⟩

theorem descend (stage : ℕ → Type) [∀ level, Group (stage level)] (transition : ∀ level, stage (level + 1) →* stage level)
    (onto : ∀ level, Function.Surjective (transition level)) {lower upper : ℕ} (order : lower ≤ upper) :
    ∃ projection : stage upper →* stage lower, Function.Surjective projection := by
  induction upper generalizing lower with
  | zero =>
    obtain rfl : lower = 0 := by omega
    exact ⟨MonoidHom.id _, fun value ↦ ⟨value, rfl⟩⟩
  | succ upper induction =>
    by_cases same : lower = upper + 1
    · subst lower
      exact ⟨MonoidHom.id _, fun value ↦ ⟨value, rfl⟩⟩
    · obtain ⟨previous, covers⟩ := induction (show lower ≤ upper by omega)
      exact ⟨previous.comp (transition upper), covers.comp (onto upper)⟩

theorem bounded_towers (stage : ℕ → Type) [∀ level, Group (stage level)] [∀ level, Finite (stage level)]
    (transition : ∀ level, stage (level + 1) →* stage level) (onto : ∀ level, Function.Surjective (transition level))
    (perfect : ∀ level, commutator (stage level) = ⊤) (cap : ℕ) (bounded : ∀ level, Nat.card (stage level) ≤ cap) :
    ∃ dense : Subgroup (∀ level, stage level), Group.FG dense ∧ commutator dense = ⊤ ∧
      (∀ member : dense, ∀ level, transition level (member.val (level + 1)) = member.val level) ∧
      ∀ level, Function.Surjective (fun member : dense ↦ member.val level) := by
  classical
  let sizes := Set.range fun level ↦ Nat.card (stage level)
  have finiteSizes : sizes.Finite := (Set.finite_Iic cap).subset (fun _ ⟨level, equality⟩ ↦ equality ▸ bounded level)
  obtain ⟨largest, correct⟩ := (Set.range_nonempty (fun level ↦ Nat.card (stage level))).csSup_mem finiteSizes
  apply realize_from_source (stage largest) inferInstance (perfect largest) stage transition onto
  intro level
  by_cases below : level ≤ largest
  · exact descend stage transition onto below
  · obtain ⟨back, covers⟩ := descend stage transition onto (show largest ≤ level by omega)
    have bound : Nat.card (stage level) ≤ Nat.card (stage largest) :=
      (le_csSup finiteSizes.bddAbove (show Nat.card (stage level) ∈ sizes from ⟨level, rfl⟩)).trans_eq correct.symm
    let inverse := (MulEquiv.ofBijective back (covers.bijective_of_nat_card_le bound)).symm
    exact ⟨inverse.toMonoidHom, inverse.surjective⟩

theorem agree_below {stage : ℕ → Type} (transition : ∀ level, stage (level + 1) → stage level)
    {first second : ∀ level, stage level} (left : ∀ level, transition level (first (level + 1)) = first level)
    (right : ∀ level, transition level (second (level + 1)) = second level) {lower upper : ℕ}
    (order : lower ≤ upper) (equal : first upper = second upper) : first lower = second lower := by
  induction upper generalizing lower with
  | zero =>
    obtain rfl : lower = 0 := by omega
    exact equal
  | succ upper induction =>
    by_cases same : lower = upper + 1
    · exact same ▸ equal
    · apply induction (show lower ≤ upper by omega)
      rw [← left upper, ← right upper, equal]

theorem interpolate {stage : ℕ → Type} [∀ level, Group (stage level)]
    (transition : ∀ level, stage (level + 1) →* stage level) (dense : Subgroup (∀ level, stage level))
    (coherent : ∀ member : dense, ∀ level, transition level (member.val (level + 1)) = member.val level)
    (projects : ∀ level, Function.Surjective (fun member : dense ↦ member.val level))
    (tuple : ∀ level, stage level) (consistent : ∀ level, transition level (tuple (level + 1)) = tuple level)
    (levels : Finset ℕ) : ∃ member : dense, ∀ level ∈ levels, member.val level = tuple level := by
  obtain ⟨member, agreement⟩ := projects (levels.sup id) (tuple (levels.sup id))
  exact ⟨member, fun level listed ↦ agree_below (fun index ↦ transition index) (coherent member) consistent
    (Finset.le_sup (f := id) listed) agreement⟩

theorem dense_projects {source target : Type} [Group source] [TopologicalSpace source]
    [Group target] [TopologicalSpace target] [DiscreteTopology target] (projection : source →* target)
    (onto : Function.Surjective projection) (continuous : Continuous projection) (subgroup : Subgroup source)
    (dense : Dense (subgroup : Set source)) : subgroup.map projection = ⊤ := by
  apply top_unique
  intro value _
  obtain ⟨point, equal⟩ := onto value
  have openFiber := continuous.isOpen_preimage {value} (isOpen_discrete _)
  obtain ⟨preimage, inside, same⟩ := dense.exists_mem_open openFiber ⟨point, equal⟩
  exact ⟨preimage, inside, same⟩

theorem joint_from_topological_source {source left right : Type} [Group source] [TopologicalSpace source]
    [Group left] [Finite left] [TopologicalSpace left] [DiscreteTopology left]
    [Group right] [Finite right] [TopologicalSpace right] [DiscreteTopology right]
    {bound : ℕ} (generators : Finset source) (small : generators.card ≤ bound)
    (generation : Dense (Subgroup.closure (generators : Set source) : Set source))
    (perfect : Dense (commutator source : Set source))
    (first : source →* left) (firstOnto : Function.Surjective first) (firstContinuous : Continuous first)
    (second : source →* right) (secondOnto : Function.Surjective second) (secondContinuous : Continuous second) :
    ∃ (common : Type) (_ : Group common) (_ : Finite common), commutator common = ⊤ ∧
      (∃ generators : Finset common, generators.card ≤ bound ∧ Subgroup.closure (generators : Set common) = ⊤) ∧
      (∃ projection : common →* left, Function.Surjective projection) ∧
      (∃ projection : common →* right, Function.Surjective projection) := by
  classical
  let pair := first.prod second
  let map := pair.rangeRestrict
  have onto : Function.Surjective map := pair.rangeRestrict_surjective
  have continuous : Continuous map := (firstContinuous.prodMk secondContinuous).subtype_mk _
  have image := dense_projects map onto continuous (commutator source) perfect
  rw [map_commutator_eq, MonoidHom.range_eq_top.mpr onto, ← commutator_def] at image
  refine ⟨pair.range, inferInstance, inferInstance, image, ⟨generators.image map, Finset.card_image_le.trans small, ?_⟩,
    ⟨(MonoidHom.fst left right).comp pair.range.subtype, ?_⟩, ⟨(MonoidHom.snd left right).comp pair.range.subtype, ?_⟩⟩
  · rw [Finset.coe_image, ← MonoidHom.map_closure]
    exact dense_projects map onto continuous _ generation
  · intro value
    obtain ⟨point, equality⟩ := firstOnto value
    exact ⟨map point, equality⟩
  · intro value
    obtain ⟨point, equality⟩ := secondOnto value
    exact ⟨map point, equality⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  intro joint realization bound lower
  obtain ⟨stage, groups, finite, transition, onto, eligible, cofinal⟩ := cofinal_tower joint bound lower
  obtain ⟨dense, finiteGen, perfect, _, projects⟩ := realization bound lower stage transition onto eligible
  refine ⟨dense, inferInstance, finiteGen, perfect, ?_⟩
  intro target groupTarget finiteTarget targetPerfect generators
  obtain ⟨level, map, surjective⟩ := cofinal target targetPerfect generators
  exact ⟨map.comp ((Pi.evalMonoidHom stage level).comp dense.subtype), surjective.comp (projects level)⟩

end OMA.R_arxiv_2309_16252_R3
