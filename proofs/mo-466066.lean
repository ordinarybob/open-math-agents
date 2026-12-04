import OMAStatements.S_mo_466066

/-! The level-set description is valid for any finite maximum of functions,
including a constant term active throughout a region. Credit: @ordinarybob. -/
namespace SolverB.Tropical

theorem levelSet {X ι A : Type} [Fintype ι] [Nonempty ι] [LinearOrder A]
    (f : X → ι → A) (b : A) :
    {x | (Finset.univ.image (f x)).max' (Finset.univ_nonempty.image _) = b} =
      ⋃ i : ι, {x | (∀ j,f x j ≤ b) ∧ f x i=b} := by
  classical
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_iUnion]
  let T := Finset.univ.image (f x)
  have hT : T.Nonempty := Finset.univ_nonempty.image _
  have mem (i : ι) : f x i∈T := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  change T.max' hT=b ↔ _
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp (T.max'_mem hT)
    exact ⟨i,fun j => (T.le_max' _ (mem j)).trans_eq h,eq.trans h⟩
  · rintro ⟨i,le,eq⟩
    apply le_antisymm
    · apply T.max'_le
      intro v hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact le j
    · exact eq ▸ T.le_max' _ (mem i)
end SolverB.Tropical

theorem OMA.solution : type_of% @OMA.S_mo_466066.main := by
  intro d ι _ _ c e
  exact SolverB.Tropical.levelSet (OMA.S_mo_466066.term c e) 0

