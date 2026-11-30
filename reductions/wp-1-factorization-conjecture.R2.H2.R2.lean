import OMAReductions.R_wp_1_factorization_conjecture_R2

namespace OMA.R_wp_1_factorization_conjecture_R2_H2_R2

open SimpleGraph

def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → ∀ (Vertex : Type) [Fintype Vertex] [DecidableEq Vertex],
    Fintype.card Vertex = n + 1 → ∀ (graph : SimpleGraph Vertex) [DecidableRel graph.Adj],
    (∀ vertex, graph.degree vertex ≤ n - 1) → (∃ vertex, graph.degree vertex = n - 1) →
    (∀ side : Finset Vertex, Odd side.card →
      (∑ vertex ∈ side, (graph.neighborFinset vertex ∩ side).card) ≤ (n - 1) * (side.card - 1)) →
    Nonempty (graph.lineGraph.Coloring (Fin (n - 1)))

def H2 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → ∀ (graph : SimpleGraph (Fin (2 * n))) [DecidableRel graph.Adj],
    graph.IsRegularOfDegree (n - 1) → graph.Connected → ¬ graph.IsBipartite →
    (∀ block : Finset (Fin (2 * n)), block.card = n - 1 → ¬ graph.IsClique (block : Set _)) →
    Nonempty (graph.lineGraph.Coloring (Fin (n - 1)))

theorem odd_palette {n : ℕ} (even : Even n) (lower : 4 ≤ n) [NeZero (n - 1)] :
    IsUnit (2 : ZMod (n - 1)) := by
  obtain ⟨half, split⟩ := even
  have odd : Odd (n - 1) := ⟨half - 1, by omega⟩
  simpa using (ZMod.isUnit_iff_coprime 2 (n - 1)).2 odd.coprime_two_left

theorem round_palette {n : ℕ} (even : Even n) (lower : 4 ≤ n) [NeZero (n - 1)] :
    ∃ round : Option (ZMod (n - 1)) → Option (ZMod (n - 1)) → Fin (n - 1),
      (∀ x y, round x y = round y x) ∧
      ∀ x y z, x ≠ y → x ≠ z → round x y = round x z → y = z := by
  let name : ZMod (n - 1) ≃ Fin (n - 1) := Fintype.equivOfCardEq (by simp [ZMod.card])
  let raw : Option (ZMod (n - 1)) → Option (ZMod (n - 1)) → ZMod (n - 1)
    | none, none => 0
    | none, some label | some label, none => 2 * label
    | some first, some second => first + second
  refine ⟨fun x y => name (raw x y), ?_, ?_⟩
  · intro x y; cases x <;> cases y <;> simp [raw, add_comm]
  · intro center first second differentFirst differentSecond same
    have equality := name.injective same
    cases center <;> cases first <;> cases second <;> simp_all [raw, two_mul]
    all_goals exact (odd_palette even lower).mul_right_injective (by simpa [two_mul] using ‹_ + _ = _ + _›)

theorem closed_block {n : ℕ} (lower : 4 ≤ n) (graph : SimpleGraph (Fin (2 * n)))
    [DecidableRel graph.Adj] (regular : graph.IsRegularOfDegree (n - 1))
    (part : Finset (Fin (2 * n))) (closed : ∀ v ∈ part, ∀ w, graph.Adj v w → w ∈ part)
    {v : Fin (2 * n)} (member : v ∈ part) :
    n ≤ part.card ∧ (part.card = n → part = insert v (graph.neighborFinset v)) := by
  classical
  have subset : insert v (graph.neighborFinset v) ⊆ part := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | adjacent
    · exact member
    · exact closed v member w ((graph.mem_neighborFinset v w).mp adjacent)
  have absent : v ∉ graph.neighborFinset v := by simp
  have count : (insert v (graph.neighborFinset v)).card = n := by
    rw [Finset.card_insert_of_notMem absent, card_neighborFinset_eq_degree, regular]; omega
  exact ⟨count.symm.le.trans (Finset.card_le_card subset), fun size =>
    (Finset.eq_of_subset_of_card_le subset (by omega)).symm⟩

theorem disconnected_shape {n : ℕ} (lower : 4 ≤ n) (graph : SimpleGraph (Fin (2 * n)))
    [DecidableRel graph.Adj] (regular : graph.IsRegularOfDegree (n - 1)) (apart : ¬ graph.Connected) :
    ∃ part : Finset (Fin (2 * n)), part.card = n ∧ partᶜ.card = n ∧
      ∀ v w, graph.Adj v w ↔ v ≠ w ∧ (v ∈ part ↔ w ∈ part) := by
  classical
  let origin : Fin (2 * n) := ⟨0, by omega⟩
  obtain ⟨other, remote⟩ : ∃ other, ¬ graph.Reachable origin other := by
    by_contra! all; exact apart ((connected_iff_exists_forall_reachable graph).mpr ⟨origin, all⟩)
  let part := Finset.univ.filter (graph.Reachable origin)
  have mem (v) : v ∈ part ↔ graph.Reachable origin v := by simp [part]
  have same {v w} (edge : graph.Adj v w) : v ∈ part ↔ w ∈ part := by
    rw [mem, mem]; exact ⟨fun h => h.trans edge.reachable, fun h => h.trans edge.symm.reachable⟩
  have inside {v : Fin (2 * n)} (member : v ∈ part) :=
    closed_block lower graph regular part (fun _ hv _ edge => (same edge).mp hv) member
  have outside {v : Fin (2 * n)} (member : v ∈ partᶜ) := closed_block lower graph regular partᶜ (fun _ hv _ edge =>
    Finset.mem_compl.mpr (fun hw => (Finset.mem_compl.mp hv) ((same edge).mpr hw))) member
  have small := (inside ((mem origin).mpr .rfl)).1
  have otherBig := (outside (Finset.mem_compl.mpr (fun h => remote ((mem other).mp h)))).1
  have total : partᶜ.card = 2 * n - part.card := by simp [Finset.card_compl]
  have upper : part.card ≤ 2 * n := by simpa using (Finset.card_le_univ part)
  have sz : part.card = n := by omega
  have cz : partᶜ.card = n := by omega
  refine ⟨part, sz, cz, fun v w => ⟨fun h => ⟨h.ne, same h⟩, ?_⟩⟩
  rintro ⟨ne, hw⟩
  have within (block : Finset (Fin (2 * n))) (eq : block = insert v (graph.neighborFinset v))
      (member : w ∈ block) : graph.Adj v w := by
    rw [eq, Finset.mem_insert] at member
    exact (graph.mem_neighborFinset v w).mp (member.resolve_left ne.symm)
  by_cases hv : v ∈ part
  · exact within part ((inside hv).2 sz) (hw.mp hv)
  · exact within partᶜ ((outside (Finset.mem_compl.mpr hv)).2 cz) (Finset.mem_compl.mpr (hv ∘ hw.mpr))

theorem part_labels {Vertex Label : Type} [Fintype Vertex] [DecidableEq Vertex]
    (part : Finset Vertex) (left : part ≃ Label) (right : ↥partᶜ ≃ Label) :
    ∃ label : Vertex → Label, (∀ x : part, label x = left x) ∧
      (∀ y : ↥partᶜ, label y = right y) ∧
      ∀ x y, (x ∈ part ↔ y ∈ part) → label x = label y → x = y := by
  classical
  let label := fun x => if hx : x ∈ part then left ⟨x, hx⟩ else right ⟨x, Finset.mem_compl.mpr hx⟩
  refine ⟨label, fun x => by simp [label, x.prop], fun y => by simp [label, Finset.mem_compl.mp y.prop],
    fun x y same eq => ?_⟩
  by_cases hx : x ∈ part
  · have hy := same.mp hx
    simp only [label, dif_pos hx, dif_pos hy] at eq
    exact congrArg Subtype.val (left.injective eq)
  · have hy : y ∉ part := hx ∘ same.mpr
    simp only [label, dif_neg hx, dif_neg hy] at eq
    exact congrArg Subtype.val (right.injective eq)

theorem disconnected_color {n : ℕ} (even : Even n) (lower : 4 ≤ n) (graph : SimpleGraph (Fin (2 * n)))
    [DecidableRel graph.Adj] (regular : graph.IsRegularOfDegree (n - 1)) (apart : ¬ graph.Connected) :
    Nonempty (graph.lineGraph.Coloring (Fin (n - 1))) := by
  classical
  let : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨part, size, outside, shape⟩ := disconnected_shape lower graph regular apart
  have labelCount : Fintype.card (Option (ZMod (n - 1))) = n := by
    rw [Fintype.card_option, ZMod.card]; omega
  obtain ⟨label, _, _, inj⟩ := part_labels part
    (Fintype.equivOfCardEq ((Fintype.card_coe part).trans (size.trans labelCount.symm)))
    (Fintype.equivOfCardEq ((Fintype.card_coe partᶜ).trans (outside.trans labelCount.symm)))
  obtain ⟨round, symm, proper⟩ := round_palette even lower
  apply OMA.R_wp_1_factorization_conjecture_R2.coloring_of_pair graph (fun x y => round (label x) (label y))
    (fun x y => symm (label x) (label y))
  intro v w z hw hz same
  obtain ⟨neW, sideW⟩ := (shape v w).mp hw
  obtain ⟨neZ, sideZ⟩ := (shape v z).mp hz
  exact inj w z (sideW.symm.trans sideZ) (proper _ _ _ (neW ∘ inj v w sideW) (neZ ∘ inj v z sideZ) same)

theorem edge_palette {Vertex Color : Type*} (graph : SimpleGraph Vertex) (fallback : Color)
    (paint : ∀ v w, graph.Adj v w → Color) (symmetry : ∀ v w (e : graph.Adj v w), paint v w e = paint w v e.symm)
    (proper : ∀ v w z (hw : graph.Adj v w) (hz : graph.Adj v z), paint v w hw = paint v z hz → w = z) :
    Nonempty (graph.lineGraph.Coloring Color) := by
  classical
  let pair := fun v w => if e : graph.Adj v w then paint v w e else fallback
  apply OMA.R_wp_1_factorization_conjecture_R2.coloring_of_pair graph pair
  · intro v w; by_cases e : graph.Adj v w
    · simpa only [pair, dif_pos e, dif_pos e.symm] using symmetry v w e
    · have opposite : ¬ graph.Adj w v := fun h => e h.symm
      simp only [pair, dif_neg e, dif_neg opposite]
  · intro v w z hw hz eq
    apply proper v w z hw hz; simpa only [pair, dif_pos hw, dif_pos hz] using eq

theorem balanced_parts {n : ℕ} (lower : 4 ≤ n) (graph : SimpleGraph (Fin (2 * n)))
    [DecidableRel graph.Adj] (regular : graph.IsRegularOfDegree (n - 1)) (bipartite : graph.IsBipartite) :
    ∃ part : Finset (Fin (2 * n)), part.card = n ∧ partᶜ.card = n ∧
      graph.IsBipartiteWith (part : Set _) (partᶜ : Finset _) := by
  classical
  obtain ⟨coloring⟩ := bipartite
  let part := Finset.univ.filter (fun v => coloring v = 0)
  have inside (v) : v ∈ part ↔ coloring v = 0 := by simp [part]
  have cut : graph.IsBipartiteWith (part : Set _) (partᶜ : Finset _) := by
    refine ⟨Finset.disjoint_coe.mpr disjoint_compl_right, ?_⟩
    intro v w edge
    have different := coloring.valid edge
    by_cases hv : coloring v = 0
    · exact Or.inl ⟨(inside v).mpr hv, Finset.mem_compl.mpr (fun hw => different (hv.trans ((inside w).mp hw).symm))⟩
    · have value : (coloring v).val ≠ 0 := fun eq => hv (Fin.ext eq)
      have neVal : (coloring v).val ≠ (coloring w).val := fun eq => different (Fin.ext eq)
      have zero : coloring w = 0 := by
        apply Fin.ext; change (coloring w).val = 0
        have := (coloring v).isLt; have := (coloring w).isLt; omega
      exact Or.inr ⟨Finset.mem_compl.mpr (hv ∘ (inside v).mp), (inside w).mpr zero⟩
  have sums := isBipartiteWith_sum_degrees_eq (s := part) (t := partᶜ) cut
  have degree (v) : graph.degree v = n - 1 := regular v
  simp only [degree, Finset.sum_const, nsmul_eq_mul] at sums
  have equal : part.card = partᶜ.card := Nat.mul_right_cancel (by omega : 0 < n - 1) sums
  have total : partᶜ.card + part.card = 2 * n := by simp
  exact ⟨part, by omega, by omega, cut⟩

theorem unique_nonedge {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex] (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (v : Vertex) (side : Finset Vertex) (subset : graph.neighborFinset v ⊆ side)
    (size : side.card = graph.degree v + 1) : ∃! other : side, ¬ graph.Adj v other := by
  classical
  have count : (side \ graph.neighborFinset v).card = 1 := by
    rw [Finset.card_sdiff_of_subset subset, card_neighborFinset_eq_degree, size]; omega
  obtain ⟨w, hw, only⟩ := Finset.card_eq_one_iff_existsUnique.mp count
  obtain ⟨member, gap⟩ := Finset.mem_sdiff.mp hw
  refine ⟨⟨w, member⟩, fun edge => gap ((graph.mem_neighborFinset v w).mpr edge), ?_⟩
  intro y missing
  exact Subtype.ext (only y (Finset.mem_sdiff.mpr ⟨y.prop, fun e => missing ((graph.mem_neighborFinset v y).mp e)⟩))

theorem missing_matching {n : ℕ} (lower : 4 ≤ n) (graph : SimpleGraph (Fin (2 * n)))
    [DecidableRel graph.Adj] (regular : graph.IsRegularOfDegree (n - 1)) (part : Finset (Fin (2 * n)))
    (size : part.card = n) (opposite : partᶜ.card = n)
    (cut : graph.IsBipartiteWith (part : Set _) (partᶜ : Finset _)) :
    ∃ mate : part ≃ ↥partᶜ, ∀ left right, ¬ graph.Adj left.val right.val ↔ mate left = right := by
  classical
  have fromLeft (left : part) : ∃! right : ↥partᶜ, ¬ graph.Adj left.val right.val :=
    unique_nonedge graph left partᶜ (isBipartiteWith_neighborFinset_subset cut left.prop) (by rw [opposite, regular]; omega)
  have fromRight (right : ↥partᶜ) : ∃! left : part, ¬ graph.Adj right.val left.val :=
    unique_nonedge graph right part (isBipartiteWith_neighborFinset_subset' cut right.prop) (by rw [size, regular]; omega)
  let miss := fun left => (fromLeft left).choose
  have gap (left : part) : ¬ graph.Adj left.val (miss left).val := (fromLeft left).choose_spec.1
  have bijective : Function.Bijective miss := by
    constructor
    · intro first second same
      apply (fromRight (miss first)).unique
      · exact fun e => gap first e.symm
      · rw [same]; exact fun e => gap second e.symm
    · intro right
      obtain ⟨left, h, _⟩ := fromRight right
      exact ⟨left, ((fromLeft left).choose_spec.2 right (fun e => h e.symm)).symm⟩
  refine ⟨Equiv.ofBijective miss bijective, fun left right => ⟨fun h => ((fromLeft left).choose_spec.2 right h).symm, ?_⟩⟩
  rintro rfl; exact gap left

theorem bipartite_color {n : ℕ} (lower : 4 ≤ n) (graph : SimpleGraph (Fin (2 * n)))
    [DecidableRel graph.Adj] (regular : graph.IsRegularOfDegree (n - 1)) (bipartite : graph.IsBipartite) :
    Nonempty (graph.lineGraph.Coloring (Fin (n - 1))) := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨part, size, opposite, cut⟩ := balanced_parts lower graph regular bipartite
  obtain ⟨mate, missing⟩ := missing_matching lower graph regular part size opposite cut
  let names : part ≃ ZMod n := Fintype.equivOfCardEq (by rw [Fintype.card_coe, size, ZMod.card])
  obtain ⟨label, leftLabel, rightLabel, inj⟩ := part_labels part names (mate.symm.trans names)
  have separated (left : part) (right : ↥partᶜ) (edge : graph.Adj left.val right.val) : label left.val ≠ label right.val := by
    intro equal
    rw [leftLabel, rightLabel] at equal
    have align : left = mate.symm right := names.injective equal
    exact (missing left right).mpr (by simp [align]) edge
  let delta := fun v w => if v ∈ part then label w - label v else label v - label w
  have flip {v w} (edge : graph.Adj v w) : (v ∈ part ↔ w ∉ part) := by
    rcases cut.mem_of_adj edge with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact iff_of_true hv (Finset.mem_compl.mp hw)
    · exact iff_of_false (Finset.mem_compl.mp hv) (fun nh => nh hw)
  have symmetry {v w} (edge : graph.Adj v w) : delta v w = delta w v := by
    by_cases hv : v ∈ part
    · simp [delta, hv, (flip edge).mp hv]
    · have hw : w ∈ part := by simpa using mt (flip edge).mpr hv
      simp [delta, hv, hw]
  have nz {v w} (edge : graph.Adj v w) : delta v w ≠ 0 := by
    rcases cut.mem_of_adj edge with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simpa [delta, show v ∈ part from hv, sub_ne_zero] using (separated ⟨v,hv⟩ ⟨w,hw⟩ edge).symm
    · simpa [delta, Finset.mem_compl.mp hv, sub_ne_zero] using (separated ⟨w,hw⟩ ⟨v,hv⟩ edge.symm).symm
  let palette : {color : ZMod n // color ≠ 0} ≃ Fin (n - 1) := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun color : ZMod n => color = 0), Fintype.card_subtype_eq, ZMod.card, Fintype.card_fin])
  apply edge_palette graph ⟨0, by omega⟩ (fun v w e => palette ⟨delta v w, nz e⟩)
  · intro v w e; exact congrArg palette (Subtype.ext (symmetry e))
  · intro v w z hw hz eq
    have equal : delta v w = delta v z := congrArg Subtype.val (palette.injective eq)
    have side : w ∈ part ↔ z ∈ part := by
      rw [flip hw.symm, flip hz.symm]
    apply inj w z side
    by_cases hv : v ∈ part <;> simpa [delta, hv] using equal

theorem clique_ports {n : ℕ} (lower : 4 ≤ n) (graph : SimpleGraph (Fin (2 * n))) [DecidableRel graph.Adj]
    (regular : graph.IsRegularOfDegree (n - 1)) (block : Finset (Fin (2 * n))) (size : block.card = n - 1)
    (clique : graph.IsClique (block : Set _)) :
    ∃ port : block → ↥blockᶜ, ∀ left right, graph.Adj left.val right.val ↔ port left = right := by
  classical
  have unique (left : block) : ∃! right : ↥blockᶜ, graph.Adj left.val right.val := by
    have inner : graph.neighborFinset left.val ∩ block = block.erase left.val := by
      ext vertex
      simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨edge, hv⟩ => ⟨edge.ne.symm, hv⟩, fun ⟨ne, hv⟩ => ⟨clique left.prop hv ne.symm, hv⟩⟩
    have count := Finset.card_sdiff_add_card_inter (graph.neighborFinset left.val) block
    rw [inner, Finset.card_erase_of_mem left.prop, size, card_neighborFinset_eq_degree, regular] at count
    obtain ⟨right, member, only⟩ := Finset.card_eq_one_iff_existsUnique.mp
      (show (graph.neighborFinset left.val \ block).card = 1 by omega)
    obtain ⟨edge, out⟩ := Finset.mem_sdiff.mp member
    refine ⟨⟨right, Finset.mem_compl.mpr out⟩, (graph.mem_neighborFinset _ _).mp edge, ?_⟩
    intro other adjacent
    exact Subtype.ext (only other (Finset.mem_sdiff.mpr ⟨(graph.mem_neighborFinset _ _).mpr adjacent, Finset.mem_compl.mp other.prop⟩))
  refine ⟨fun left => (unique left).choose, fun left right => ⟨fun h => ((unique left).choose_spec.2 right h).symm, ?_⟩⟩
  rintro rfl; exact (unique left).choose_spec.1

theorem boundary_degrees {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex] (graph : SimpleGraph Vertex)
    [DecidableRel graph.Adj] (block : Finset Vertex) {degree : ℕ} (stamp : block ≃ Fin degree)
    (port : block → ↥blockᶜ) (cross : ∀ left right, graph.Adj left.val right.val ↔ port left = right)
    (vertex : ↥blockᶜ) : (graph.induce ((blockᶜ : Finset Vertex) : Set Vertex)).degree vertex +
      (Finset.univ.filter (fun color => port (stamp.symm color) = vertex)).card = graph.degree vertex.val := by
  classical
  have inside : (graph.induce ((blockᶜ : Finset Vertex) : Set Vertex)).degree vertex =
      (graph.neighborFinset vertex.val \ block).card := by
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun other _ => other.val)
    · intro other member
      exact Finset.mem_sdiff.mpr ⟨(graph.mem_neighborFinset _ _).mpr ((mem_neighborFinset (graph.induce (↑blockᶜ : Set Vertex)) vertex other).mp member), Finset.mem_compl.mp other.prop⟩
    · intro first _ second _ eq; exact Subtype.ext eq
    · intro other member
      obtain ⟨edge, out⟩ := Finset.mem_sdiff.mp member
      exact ⟨⟨other, Finset.mem_compl.mpr out⟩, (mem_neighborFinset (graph.induce (↑blockᶜ : Set Vertex)) vertex _).mpr ((graph.mem_neighborFinset _ _).mp edge), rfl⟩
  have links : (Finset.univ.filter (fun color => port (stamp.symm color) = vertex)).card =
      (graph.neighborFinset vertex.val ∩ block).card := by
    apply Finset.card_bij (fun color _ => (stamp.symm color).val)
    · intro color h
      exact Finset.mem_inter.mpr ⟨(graph.mem_neighborFinset _ _).mpr ((cross _ _).mpr (Finset.mem_filter.mp h).2).symm, (stamp.symm color).prop⟩
    · intro first _ second _ eq
      exact stamp.symm.injective (Subtype.ext eq)
    · intro other h
      obtain ⟨neighbor, inBlock⟩ := Finset.mem_inter.mp h
      let left : block := ⟨other, inBlock⟩
      have eq := (cross left vertex).mp ((graph.mem_neighborFinset _ _).mp neighbor).symm
      exact ⟨stamp left, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using eq⟩, by simp [left]⟩
  rw [inside, links, Finset.card_sdiff_add_card_inter, card_neighborFinset_eq_degree]

theorem read_edge_palette {Vertex Color : Type*} (graph : SimpleGraph Vertex) (fallback : Color)
    (coloring : graph.lineGraph.Coloring Color) : ∃ pair : Vertex → Vertex → Color,
    (∀ v w, pair v w = pair w v) ∧
    (∀ v w z, graph.Adj v w → graph.Adj v z → pair v w = pair v z → w = z) ∧
    ∀ v w (edge : graph.Adj v w), pair v w = coloring ⟨s(v, w), edge⟩ := by
  classical
  let pair := fun v w => if edge : graph.Adj v w then coloring ⟨s(v,w), edge⟩ else fallback
  have eval (v w) (edge : graph.Adj v w) : pair v w = coloring ⟨s(v,w), edge⟩ := dif_pos edge
  refine ⟨pair, ?_, ?_, eval⟩
  · intro v w; by_cases edge : graph.Adj v w
    · rw [eval _ _ edge, eval _ _ edge.symm]; apply congrArg coloring; exact Subtype.ext (Sym2.eq_swap)
    · have reverse : ¬ graph.Adj w v := fun h => edge h.symm
      simp only [pair, dif_neg edge, dif_neg reverse]
  · intro v w z hw hz eq
    rw [eval _ _ hw, eval _ _ hz] at eq
    by_contra ne
    apply coloring.valid (show graph.lineGraph.Adj ⟨s(v,w), hw⟩ ⟨s(v,z), hz⟩ from ?_) eq
    rw [lineGraph_adj_iff_exists]
    exact ⟨fun equal => ne ((Sym2.mkEmbedding v).injective (congrArg Subtype.val equal)), v,
      Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

theorem coloring_cover {Vertex Model Color : Type*} (graph : SimpleGraph Vertex) (vertex : Model → Vertex)
    (covers : Function.Surjective vertex) (pair : Model → Model → Color) (symmetry : ∀ x y, pair x y = pair y x)
    (proper : ∀ x y z, graph.Adj (vertex x) (vertex y) → graph.Adj (vertex x) (vertex z) →
      pair x y = pair x z → y = z) : Nonempty (graph.lineGraph.Coloring Color) := by
  let rep := fun v => (covers v).choose
  have back (v) : vertex (rep v) = v := (covers v).choose_spec
  apply OMA.R_wp_1_factorization_conjecture_R2.coloring_of_pair graph (fun x y => pair (rep x) (rep y))
    (fun x y => symmetry (rep x) (rep y))
  intro v w z hw hz eq
  have same := proper (rep v) (rep w) (rep z) (by simpa only [back] using hw) (by simpa only [back] using hz) eq
  simpa only [back] using congrArg vertex same

theorem align_missing_colors {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex] {degree : ℕ}
    (positive : 0 < degree) (odd : Odd (Fintype.card Vertex)) (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (boundary : Fin degree → Vertex) (balance : ∀ v, graph.degree v + (Finset.univ.filter (fun color => boundary color = v)).card = degree)
    (coloring : graph.lineGraph.Coloring (Fin degree)) : ∃ aligned : graph.lineGraph.Coloring (Fin degree),
      ∀ color v (edge : graph.Adj (boundary color) v), aligned ⟨s(boundary color,v), edge⟩ ≠ color := by
  classical
  obtain ⟨pair, symmetric, proper, eval⟩ := read_edge_palette graph ⟨0, positive⟩ coloring
  let used := fun v => (graph.neighborFinset v).image (pair v)
  let requests := fun v => Finset.univ.filter (fun color => boundary color = v)
  have usedCount (v) : (used v).card = graph.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_image_of_injOn (fun w hw z hz eq => proper v w z ((graph.mem_neighborFinset _ _).mp hw)
      ((graph.mem_neighborFinset _ _).mp hz) eq)
  have counts (v) : (requests v).card = (used v)ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, usedCount]
    have eq : graph.degree v + (requests v).card = degree := balance v
    omega
  let rename (v) : ↥(requests v) ≃ ↥(used v)ᶜ := Finset.equivOfCardEq (counts v)
  have held (color) : color ∈ requests (boundary color) := by simp [requests]
  let allocate := fun color => (rename (boundary color) ⟨color, held color⟩).val
  have placed (color : Fin degree) (v : Vertex) (atVertex : boundary color = v) :
      allocate color = (rename v ⟨color, Finset.mem_filter.mpr ⟨Finset.mem_univ _, atVertex⟩⟩).val := by
    subst v; rfl
  have hole (color : Fin degree) : ∃ v, color ∈ (used v)ᶜ := by
    by_contra! none
    let matching : graph.Subgraph :=
      { verts := Set.univ, Adj := fun v w => graph.Adj v w ∧ pair v w = color,
        adj_sub := fun h => h.1, edge_vert := fun _ => Set.mem_univ _,
        symm := ⟨fun v w h => ⟨h.1.symm, (symmetric w v).trans h.2⟩⟩ }
    have perfect : matching.IsPerfectMatching := by
      apply Subgraph.isPerfectMatching_iff.mpr
      intro v
      have member : color ∈ used v := by simpa using none v
      obtain ⟨w, hw, equal⟩ := Finset.mem_image.mp member
      have edge := (graph.mem_neighborFinset v w).mp hw
      exact ⟨w, ⟨edge, equal⟩, fun z hz => proper v z w hz.1 edge (hz.2.trans equal.symm)⟩
    obtain ⟨half, split⟩ := odd
    obtain ⟨other, parity⟩ := perfect.even_card
    omega
  have onto : Function.Surjective allocate := by
    intro color; obtain ⟨v, missing⟩ := hole color
    let slot := (rename v).symm ⟨color, missing⟩
    have atVertex : boundary slot.val = v := (Finset.mem_filter.mp slot.prop).2
    exact ⟨slot.val, (placed slot.val v atVertex).trans (congrArg Subtype.val ((rename v).apply_symm_apply ⟨color, missing⟩))⟩
  let change := Equiv.ofBijective allocate (Finite.surjective_iff_bijective.mp onto)
  refine ⟨graph.lineGraph.recolorOfEquiv change.symm coloring, fun color v edge equal => ?_⟩
  change change.symm (coloring ⟨s(boundary color,v), edge⟩) = color at equal
  have same : coloring ⟨s(boundary color,v), edge⟩ = allocate color := by
    exact (change.apply_symm_apply _).symm.trans (congrArg change equal)
  have missing : allocate color ∈ (used (boundary color))ᶜ := (rename (boundary color) ⟨color, held color⟩).prop
  apply (Finset.mem_compl.mp missing)
  rw [← same, ← eval _ _ edge]
  exact Finset.mem_image_of_mem _ ((graph.mem_neighborFinset _ _).mpr edge)

theorem deficit_degree_sum {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex] {n : ℕ}
    (count : Fintype.card Vertex = n + 1) (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (boundary : Fin (n - 1) → Vertex) (balance : ∀ v, graph.degree v + (Finset.univ.filter (fun color => boundary color = v)).card = n - 1) :
    (∑ v, graph.degree v) = n * (n - 1) := by
  classical
  have fibers : (∑ v, (Finset.univ.filter (fun color => boundary color = v)).card) = n - 1 := by
    simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ boundary
  have totals := Finset.sum_congr (s₁ := (Finset.univ : Finset Vertex)) rfl (fun v _ => balance v)
  rw [Finset.sum_add_distrib, fibers, Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul] at totals
  change (∑ v, graph.degree v) + (n - 1) = (n + 1) * (n - 1) at totals
  rw [Nat.add_mul, Nat.one_mul] at totals
  exact Nat.add_right_cancel totals

theorem dense_cut_bounds {Vertex : Type} [Fintype Vertex] [DecidableEq Vertex] {n : ℕ}
    (even : Even n) (lower : 4 ≤ n) (count : Fintype.card Vertex = n + 1)
    (graph : SimpleGraph Vertex) [DecidableRel graph.Adj] (bound : ∀ v, graph.degree v ≤ n - 1)
    (total : (∑ v, graph.degree v) = n * (n - 1)) : (∃ v, graph.degree v = n - 1) ∧
    ∀ side : Finset Vertex, Odd side.card →
      (∑ v ∈ side, (graph.neighborFinset v ∩ side).card) ≤ (n - 1) * (side.card - 1) := by
  classical
  constructor
  · by_contra! missing
    have small (v) : graph.degree v ≤ n - 2 := by have := bound v; have := missing v; omega
    have limit := Finset.sum_le_sum (s := (Finset.univ : Finset Vertex)) (fun v _ => small v)
    have high : (∑ _ : Vertex, (n - 2)) = (n + 1) * (n - 2) := by simp [count]
    rw [total, high] at limit
    have pred : n - 1 = (n - 2) + 1 := by omega
    rw [pred, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at limit
    omega
  · intro side odd
    by_cases whole : side = Finset.univ
    · subst side; simp [total, count, Nat.mul_comm]
    · have lt := (Finset.card_lt_iff_ne_univ side).mpr whole
      rw [count] at lt
      obtain ⟨half, split⟩ := even
      obtain ⟨partHalf, splitPart⟩ := odd
      have sideBound : side.card ≤ n - 1 := by omega
      have one (v) (hv : v ∈ side) : (graph.neighborFinset v ∩ side).card ≤ side.card - 1 := by
        rw [← Finset.card_erase_of_mem hv]
        apply Finset.card_le_card
        intro w hw
        obtain ⟨adj, within⟩ := Finset.mem_inter.mp hw
        exact Finset.mem_erase.mpr ⟨((graph.mem_neighborFinset _ _).mp adj).ne.symm, within⟩
      calc
        _ ≤ ∑ _ ∈ side, (side.card - 1) := Finset.sum_le_sum one
        _ = side.card * (side.card - 1) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ sideBound

theorem odd_clique_color (extension : H1) {n : ℕ} (even : Even n) (lower : 4 ≤ n)
    (graph : SimpleGraph (Fin (2 * n))) [DecidableRel graph.Adj] (regular : graph.IsRegularOfDegree (n - 1))
    (block : Finset (Fin (2 * n))) (size : block.card = n - 1) (clique : graph.IsClique (block : Set _)) :
    Nonempty (graph.lineGraph.Coloring (Fin (n - 1))) := by
  classical
  let : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨port, cross⟩ := clique_ports lower graph regular block size clique
  let labels : block ≃ ZMod (n - 1) := Fintype.equivOfCardEq (by rw [Fintype.card_coe, size, ZMod.card])
  let name : ZMod (n - 1) ≃ Fin (n - 1) := Fintype.equivOfCardEq (by simp [ZMod.card])
  have unit := odd_palette even lower
  let twice : ZMod (n - 1) ≃ ZMod (n - 1) := Equiv.ofBijective (fun x => 2*x)
    ⟨unit.mul_right_injective, Finite.injective_iff_surjective.mp unit.mul_right_injective⟩
  let stamp := labels.trans (twice.trans name)
  let boundary := fun color => port (stamp.symm color)
  let outer := graph.induce ((blockᶜ : Finset (Fin (2 * n))) : Set _)
  have count : Fintype.card (↥blockᶜ) = n + 1 := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, size]; omega
  have balance (v : ↥blockᶜ) : outer.degree v + (Finset.univ.filter (fun color => boundary color = v)).card = n - 1 :=
    (boundary_degrees graph block stamp port cross v).trans (regular v)
  have atMost (v) : outer.degree v ≤ n - 1 := (Nat.le_add_right _ _).trans (balance v).le
  obtain ⟨attains, oddCuts⟩ := dense_cut_bounds even lower count outer atMost (deficit_degree_sum count outer boundary balance)
  obtain ⟨raw⟩ := extension n even lower (↥blockᶜ) count outer atMost attains oddCuts
  have odd : Odd (Fintype.card ↥blockᶜ) := by obtain ⟨half, eq⟩ := even; exact ⟨half, by omega⟩
  obtain ⟨coloring, avoid⟩ := align_missing_colors (by omega) odd outer boundary balance raw
  obtain ⟨outside, symmetry, proper, eval⟩ := read_edge_palette outer ⟨0, by omega⟩ coloring
  let internal := fun x y : block => name (labels x + labels y)
  have innerDistinct (x y : block) (edge : graph.Adj x.val y.val) : internal x y ≠ stamp x := by
    intro same
    have equal : labels x + labels y = 2 * labels x := name.injective same
    exact edge.ne (congrArg Subtype.val (labels.injective (add_left_cancel (equal.trans (two_mul (labels x)))).symm))
  have reserved (left : block) (v w : ↥blockᶜ) (bridge : graph.Adj left.val v.val) (edge : outer.Adj v w) :
      outside v w ≠ stamp left := by
    have fixed : boundary (stamp left) = v := by simpa [boundary] using (cross left v).mp bridge
    have forbidden := avoid (stamp left) w
    rw [fixed] at forbidden
    rw [eval _ _ edge]; exact forbidden edge
  let vertex : block ⊕ ↥blockᶜ → Fin (2 * n) := Sum.elim Subtype.val Subtype.val
  let paint : block ⊕ ↥blockᶜ → block ⊕ ↥blockᶜ → Fin (n - 1)
    | .inl x, .inl y => internal x y
    | .inl x, .inr _ | .inr _, .inl x => stamp x
    | .inr x, .inr y => outside x y
  apply coloring_cover graph vertex _ paint
  · intro x y; cases x <;> cases y <;> simp [paint, internal, add_comm, symmetry]
  · intro center first second firstEdge secondEdge eq
    cases center with
    | inl x =>
      cases first with
      | inl y =>
        cases second with
        | inl z => exact congrArg Sum.inl (labels.injective (add_left_cancel (name.injective eq)))
        | inr z => exact False.elim (innerDistinct x y firstEdge eq)
      | inr y =>
        cases second with
        | inl z => exact False.elim (innerDistinct x z secondEdge eq.symm)
        | inr z => exact congrArg Sum.inr (((cross x y).mp firstEdge).symm.trans ((cross x z).mp secondEdge))
    | inr x =>
      cases first with
      | inl y =>
        cases second with
        | inl z => exact congrArg Sum.inl (stamp.injective eq)
        | inr z => exact False.elim (reserved y x z firstEdge.symm secondEdge eq.symm)
      | inr y =>
        cases second with
        | inl z => exact False.elim (reserved z x y secondEdge.symm firstEdge eq)
        | inr z => exact congrArg Sum.inr (proper x y z firstEdge secondEdge eq)
  · intro v; by_cases inside : v ∈ block
    · exact ⟨.inl ⟨v, inside⟩, rfl⟩
    · exact ⟨.inr ⟨v, Finset.mem_compl.mpr inside⟩, rfl⟩

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2.H2 := by
  intro extension residual n even lower graph _ regular
  by_cases connected : graph.Connected
  · by_cases bipartite : graph.IsBipartite
    · exact bipartite_color lower graph regular bipartite
    · by_cases hasBlock : ∃ block : Finset (Fin (2 * n)), block.card = n - 1 ∧ graph.IsClique (block : Set _)
      · obtain ⟨block, size, clique⟩ := hasBlock
        exact odd_clique_color extension even lower graph regular block size clique
      · exact residual n even lower graph regular connected bipartite (fun block size clique => hasBlock ⟨block, size, clique⟩)
  · exact disconnected_color even lower graph regular connected

end OMA.R_wp_1_factorization_conjecture_R2_H2_R2
