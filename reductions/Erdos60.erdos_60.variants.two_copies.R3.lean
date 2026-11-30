import FormalConjectures.ErdosProblems.«60»

/-!
Delete a vertex of the unique square of a counterexample. In the remaining square-free graph,
link two vertices when they have a common neighbor. Removing one endpoint of the sole link among
the deleted vertex's neighbors gives a set with no internal link, attaining the extremal edge
budget. A vertex outside that set has exactly one linked partner in it. Conversely, any such
private partner constructs a graph with exactly one excess edge and exactly one square.
The two remaining structural cases distinguish a chord of that square from an induced square.
-/

-- uses note #589734
-- uses note #589746
-- uses note #589771

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R3

open SimpleGraph Filter
open scoped Classical

theorem edge_count {Vertex : Type*} (graph : SimpleGraph Vertex) [Fintype graph.edgeSet] :
    graph.edgeSet.ncard = graph.edgeFinset.card := Set.ncard_eq_toFinset_card' _

theorem square_count {Vertex : Type*} [Fintype Vertex] (graph : SimpleGraph Vertex) :
    {sub : graph.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard = graph.copyCount (cycleGraph 4) := by
  rw [Set.ncard_eq_toFinset_card', SimpleGraph.copyCount]
  apply congrArg Finset.card
  ext sub
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter_univ]
  exact ⟨fun ⟨iso⟩ => ⟨iso.symm⟩, fun ⟨iso⟩ => ⟨iso.symm⟩⟩

theorem boundary {size : ℕ} (graph : SimpleGraph (Fin size))
    (excess : extremalNumber size (cycleGraph 4) < graph.edgeSet.ncard)
    (few : {sub : graph.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard ≤ 1) :
    graph.edgeSet.ncard = extremalNumber size (cycleGraph 4) + 1 := by
  have nonempty_cycle : cycleGraph 4 ≠ ⊥ := by
    intro eq
    have edge : (cycleGraph 4).Adj 0 1 := by decide
    rw [eq] at edge; exact edge
  have free : (cycleGraph 4).Free (graph.killCopies (cycleGraph 4)) := free_killCopies nonempty_cycle
  have upper := card_edgeFinset_le_extremalNumber free
  have cover : graph.edgeFinset.card ≤ (graph.killCopies (cycleGraph 4)).edgeFinset.card + graph.copyCount (cycleGraph 4) :=
    le_card_edgeFinset_killCopies_add_copyCount
  rw [← edge_count, Fintype.card_fin] at upper
  rw [square_count] at few
  rw [← edge_count, ← edge_count] at cover
  omega

theorem iso_edges {Left Right : Type*} [Fintype Left] [Fintype Right] {first : SimpleGraph Left}
    {second : SimpleGraph Right} (iso : first ≃g second) : first.edgeSet.ncard = second.edgeSet.ncard := by
  rw [edge_count, edge_count]; exact iso.card_edgeFinset_eq

theorem iso_squares {Left Right : Type*} {first : SimpleGraph Left} {second : SimpleGraph Right}
    (iso : first ≃g second) : {sub : first.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard =
      {sub : second.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard := by
  let transport : {sub : first.Subgraph // Nonempty (sub.coe ≃g cycleGraph 4)} ≃
      {sub : second.Subgraph // Nonempty (sub.coe ≃g cycleGraph 4)} :=
    { toFun := fun sub => ⟨sub.val.map iso.toHom, sub.property.map fun witness =>
        witness.comp (iso.toCopy.isoSubgraphMap sub.val).symm⟩
      invFun := fun sub => ⟨sub.val.map iso.symm.toHom, sub.property.map fun witness =>
        witness.comp (iso.symm.toCopy.isoSubgraphMap sub.val).symm⟩
      left_inv := fun sub => Subtype.ext (by simp [← Subgraph.map_comp])
      right_inv := fun sub => Subtype.ext (by simp [← Subgraph.map_comp]) }
  exact Nat.card_congr transport

theorem option_edges {Vertex : Type*} [Fintype Vertex] (graph : SimpleGraph (Option Vertex)) [DecidableRel graph.Adj] :
    graph.edgeSet.ncard = (graph.comap some).edgeSet.ncard + (Finset.univ.filter (fun vertex => graph.Adj none (some vertex))).card := by
  let smaller := graph.comap some
  let neighbors := Finset.univ.filter (fun vertex => graph.Adj none (some vertex))
  have count : (∑ vertex : Vertex, if graph.Adj none (some vertex) then 1 else 0) = neighbors.card := by
    simp [neighbors, Finset.sum_boole]
  have degree_sum (vertex : Option Vertex) : graph.degree vertex = ∑ other, if graph.Adj vertex other then 1 else 0 := by
    simpa only [Nat.cast_id] using graph.degree_eq_sum_if_adj (R := ℕ) vertex
  have root_degree : graph.degree none = neighbors.card := by
    rw [degree_sum, Fintype.sum_option]; simpa using count
  have old_degree (vertex : Vertex) : graph.degree (some vertex) = smaller.degree vertex +
      (if graph.Adj none (some vertex) then 1 else 0) := by
    have old_sum : smaller.degree vertex = ∑ other, if smaller.Adj vertex other then 1 else 0 := by
      simpa only [Nat.cast_id] using smaller.degree_eq_sum_if_adj (R := ℕ) vertex
    rw [degree_sum, Fintype.sum_option, old_sum]
    simp only [smaller, SimpleGraph.comap_adj, graph.adj_comm (some vertex) none, add_comm]
  have all := graph.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option, root_degree] at all
  simp_rw [old_degree] at all
  rw [Finset.sum_add_distrib, smaller.sum_degrees_eq_twice_card_edges, count] at all
  change graph.edgeSet.ncard = smaller.edgeSet.ncard + neighbors.card
  rw [edge_count, edge_count]; omega

theorem delete_from_square {size : ℕ} (graph : SimpleGraph (Fin (size + 1)))
    (only : {sub : graph.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard ≤ 1) (copy : (cycleGraph 4).Copy graph) :
    (cycleGraph 4).Free (graph.comap (copy 0).succAbove) := by
  let root := copy 0
  let embed : (graph.comap root.succAbove).Copy graph :=
    ⟨⟨root.succAbove, fun edge => edge⟩, Fin.succAbove_right_injective⟩
  rintro ⟨old⟩
  let lifted := embed.comp old
  have same : copy.toSubgraph = lifted.toSubgraph := (Set.ncard_le_one_iff (Set.toFinite _)).mp only
    ⟨copy.isoToSubgraph.symm⟩ ⟨lifted.isoToSubgraph.symm⟩
  have inside : root ∈ copy.toSubgraph.verts := ⟨0, Set.mem_univ _, rfl⟩
  rw [same] at inside
  obtain ⟨index, _, eq⟩ := inside
  exact (Fin.succAbove_ne root (old index)) eq

theorem square_with_labels {Vertex : Type*} {graph : SimpleGraph Vertex} {root left middle right : Vertex}
    (first : graph.Adj root left) (second : graph.Adj left middle) (third : graph.Adj middle right)
    (fourth : graph.Adj right root) (opposite : root ≠ middle) (different : left ≠ right) :
    ∃ copy : (cycleGraph 4).Copy graph, copy 0 = root ∧ copy 1 = left ∧ copy 2 = middle ∧ copy 3 = right := by
  let copy : (cycleGraph 4).Copy graph :=
    { toHom := { toFun := ![root, left, middle, right]
                 map_rel' := by
                   intro start finish edge
                   fin_cases start <;> fin_cases finish <;>
                     first | exact absurd edge (by decide) | exact first | exact first.symm | exact second |
                       exact second.symm | exact third | exact third.symm | exact fourth | exact fourth.symm }
      injective' := by
        intro start finish same
        have := first.ne; have := second.ne; have := third.ne; have := fourth.ne
        change ![root,left,middle,right] start = ![root,left,middle,right] finish at same
        fin_cases start <;> fin_cases finish <;> first | rfl | contradiction | (symm at same; contradiction) }
  exact ⟨copy, rfl, rfl, rfl, rfl⟩

theorem star_labels {Vertex : Type*} (graph : SimpleGraph (Option Vertex)) {left right : Vertex}
    (distinct : left ≠ right) (hl : graph.Adj none (some left)) (hr : graph.Adj none (some right))
    (common : ∃ middle, graph.Adj (some left) (some middle) ∧ graph.Adj (some right) (some middle)) :
    ∃ copy : (cycleGraph 4).Copy graph, ∀ vertex, copy.toSubgraph.Adj none (some vertex) ↔ vertex = left ∨ vertex = right := by
  obtain ⟨middle, lc, rc⟩ := common
  obtain ⟨copy, zero, first, _, third⟩ := square_with_labels hl lc rc.symm hr.symm (by simp) (by simpa using distinct)
  refine ⟨copy, fun vertex => ?_⟩
  have form : copy.toSubgraph.Adj none (some vertex) ↔
      ∃ start finish, (cycleGraph 4).Adj start finish ∧ copy start = none ∧ copy finish = some vertex := by
    simp [SimpleGraph.Copy.toSubgraph, Subgraph.map_adj, Relation.Map]
  rw [form]
  constructor
  · rintro ⟨start, finish, adj, orig, hit⟩
    have same : start = 0 := copy.injective (orig.trans zero.symm); subst start
    fin_cases finish
    · exact absurd adj (by decide)
    · exact Or.inl (Option.some.inj (hit.symm.trans first))
    · exact absurd adj (by decide)
    · exact Or.inr (Option.some.inj (hit.symm.trans third))
  · rintro (rfl | rfl)
    · exact ⟨0,1,by decide,zero,first⟩
    · exact ⟨0,3,by decide,zero,third⟩

theorem ordered_conflict {Vertex : Type*} [LinearOrder Vertex] (graph : SimpleGraph (Option Vertex))
    (copy : (cycleGraph 4).Copy graph) (root : copy 0 = none) :
    ∃ left right : Vertex, left < right ∧ graph.Adj none (some left) ∧ graph.Adj none (some right) ∧
      ∃ middle, graph.Adj (some left) (some middle) ∧ graph.Adj (some right) (some middle) := by
  have old {index : Fin 4} (nonzero : index ≠ 0) : ∃ vertex, copy index = some vertex := by
    cases value : copy index with
    | none => exact (nonzero (copy.injective (value.trans root.symm))).elim
    | some vertex => exact ⟨vertex, rfl⟩
  obtain ⟨left, hl⟩ := old (index := 1) (by decide)
  obtain ⟨middle, hm⟩ := old (index := 2) (by decide)
  obtain ⟨right, hr⟩ := old (index := 3) (by decide)
  have first := copy.toHom.map_rel (a := 0) (b := 1) (by decide)
  have second := copy.toHom.map_rel (a := 1) (b := 2) (by decide)
  have third := copy.toHom.map_rel (a := 3) (b := 2) (by decide)
  have fourth := copy.toHom.map_rel (a := 0) (b := 3) (by decide)
  rw [copy.toHom_apply, copy.toHom_apply, root, hl] at first
  rw [copy.toHom_apply, copy.toHom_apply, hl, hm] at second
  rw [copy.toHom_apply, copy.toHom_apply, hr, hm] at third
  rw [copy.toHom_apply, copy.toHom_apply, root, hr] at fourth
  have distinct : left ≠ right := fun eq => (by decide : (1 : Fin 4) ≠ 3)
    (copy.injective (hl.trans ((congrArg some eq).trans hr.symm)))
  rcases lt_or_gt_of_ne distinct with forward | backward
  · exact ⟨left,right,forward,first,fourth,middle,second,third⟩
  · exact ⟨right,left,backward,fourth,first,middle,third,second⟩

theorem unique_conflict {Vertex : Type*} [Fintype Vertex] [LinearOrder Vertex] (graph : SimpleGraph (Option Vertex))
    (few : {sub : graph.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard ≤ 1)
    (copy : (cycleGraph 4).Copy graph) (root : copy 0 = none) :
    ∃ fresh partner : Vertex, fresh < partner ∧ graph.Adj none (some fresh) ∧ graph.Adj none (some partner) ∧
      (∃ middle, graph.Adj (some fresh) (some middle) ∧ graph.Adj (some partner) (some middle)) ∧
      ∀ left right : Vertex, left < right → graph.Adj none (some left) → graph.Adj none (some right) →
        (∃ middle, graph.Adj (some left) (some middle) ∧ graph.Adj (some right) (some middle)) →
        left = fresh ∧ right = partner := by
  obtain ⟨fresh, partner, order, hf, hp, linked⟩ := ordered_conflict graph copy root
  refine ⟨fresh, partner, order, hf, hp, linked, ?_⟩
  obtain ⟨original, labels⟩ := star_labels graph order.ne hf hp linked
  intro left right forward hl hr common
  obtain ⟨second, values⟩ := star_labels graph forward.ne hl hr common
  have same : second.toSubgraph = original.toSubgraph := (Set.ncard_le_one_iff (Set.toFinite _)).mp few
    ⟨second.isoToSubgraph.symm⟩ ⟨original.isoToSubgraph.symm⟩
  have profile (vertex : Vertex) : (vertex = left ∨ vertex = right) ↔ (vertex = fresh ∨ vertex = partner) := by
    rw [← values, ← labels, same]
  have left_hit := (profile left).mp (Or.inl rfl)
  have right_hit := (profile right).mp (Or.inr rfl)
  grind

theorem private_witness {size : ℕ} (original : SimpleGraph (Fin (size + 1)))
    (excess : extremalNumber (size + 1) (cycleGraph 4) < original.edgeSet.ncard)
    (few : {sub : original.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard ≤ 1) :
    ∃ (smaller : SimpleGraph (Fin size)) (stable : Finset (Fin size)) (fresh partner middle : Fin size),
      (cycleGraph 4).Free smaller ∧
      (∀ left ∈ stable, ∀ right ∈ stable, left < right → ¬ ∃ center, smaller.Adj left center ∧ smaller.Adj right center) ∧
      smaller.edgeSet.ncard + stable.card = extremalNumber (size + 1) (cycleGraph 4) ∧
      fresh ∉ stable ∧ partner ∈ stable ∧ smaller.Adj fresh middle ∧ smaller.Adj partner middle ∧
      ∀ other ∈ stable, (∃ center, smaller.Adj fresh center ∧ smaller.Adj other center) → other = partner := by
  have contained : cycleGraph 4 ⊑ original := IsContained.of_extremalNumber_lt_card_edgeFinset
    (by simpa only [Fintype.card_fin, ← edge_count] using excess)
  obtain ⟨copy⟩ := contained
  let root := copy 0
  let relabel := finSuccEquiv' root
  let graph := original.comap relabel.symm
  let iso : graph ≃g original := ⟨relabel.symm, Iff.rfl⟩
  let smaller := graph.comap some
  let neighbors := Finset.univ.filter (fun vertex => graph.Adj none (some vertex))
  let rooted := iso.symm.toCopy.comp copy
  have root_eq : rooted 0 = none := finSuccEquiv'_at root
  have free : (cycleGraph 4).Free smaller := delete_from_square original few copy
  obtain ⟨fresh, partner, forward, hf, hp, ⟨middle, lc, rc⟩, unique⟩ :=
    unique_conflict graph ((iso_squares iso).le.trans few) rooted root_eq
  have fresh_mem : fresh ∈ neighbors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
  have partner_mem : partner ∈ neighbors := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  let stable := neighbors.erase fresh
  have cards : stable.card + 1 = neighbors.card := Finset.card_erase_add_one fresh_mem
  have count : graph.edgeSet.ncard = smaller.edgeSet.ncard + neighbors.card := option_edges graph
  have top : graph.edgeSet.ncard = extremalNumber (size + 1) (cycleGraph 4) + 1 :=
    (iso_edges iso).trans (boundary original excess few)
  refine ⟨smaller, stable, fresh, partner, middle, free, ?_, by omega, Finset.notMem_erase _ _,
    Finset.mem_erase.mpr ⟨forward.ne.symm, partner_mem⟩, lc, rc, ?_⟩
  · intro left hl right hr ordered shared
    have left_edge := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).2
    have right_edge := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).2
    exact (Finset.mem_erase.mp hl).1 (unique left right ordered left_edge right_edge shared).1
  · intro other member shared
    have other_edge := (Finset.mem_filter.mp (Finset.mem_of_mem_erase member)).2
    have different := (Finset.mem_erase.mp member).1
    rcases lt_or_gt_of_ne different with before | after
    · obtain ⟨center, left, right⟩ := shared
      exact (different (unique other fresh before other_edge hf ⟨center, right, left⟩).1).elim
    · exact (unique fresh other after hf other_edge shared).2

theorem insert_private {Vertex : Type*} [Fintype Vertex] [LinearOrder Vertex]
    (linked : Vertex → Vertex → Prop) (symmetry : ∀ {left right}, linked left right → linked right left) (stable : Finset Vertex) (fresh : Vertex)
    (independent : ∀ left ∈ stable, ∀ right ∈ stable, left < right → ¬linked left right)
    (private_neighbor : ∃! partner, partner ∈ stable ∧ linked fresh partner) :
    {pair : Vertex × Vertex | pair.1 < pair.2 ∧ pair.1 ∈ insert fresh stable ∧
      pair.2 ∈ insert fresh stable ∧ linked pair.1 pair.2}.ncard ≤ 1 := by
  obtain ⟨partner, belongs, unique⟩ := private_neighbor
  have target (pair : Vertex × Vertex) (ordered : pair.1 < pair.2)
      (left : pair.1 ∈ insert fresh stable) (right : pair.2 ∈ insert fresh stable) (edge : linked pair.1 pair.2) :
      pair = (min fresh partner, max fresh partner) := by
    rcases pair with ⟨first, second⟩
    change first < second at ordered
    change linked first second at edge
    rcases Finset.mem_insert.mp left with hfirst | hfirst <;> rcases Finset.mem_insert.mp right with hsecond | hsecond
    · exact (ordered.ne (hfirst.trans hsecond.symm)).elim
    · change first = fresh at hfirst; subst first
      have same := unique second ⟨hsecond, edge⟩
      subst second
      rw [min_eq_left ordered.le, max_eq_right ordered.le]
    · change second = fresh at hsecond; subst second
      have same := unique first ⟨hfirst, symmetry edge⟩
      subst first
      rw [min_eq_right ordered.le, max_eq_left ordered.le]
    · exact (independent first hfirst second hsecond ordered edge).elim
  apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
  rintro first second ⟨ord1, hl1, hr1, edge1⟩ ⟨ord2, hl2, hr2, edge2⟩
  exact (target first ord1 hl1 hr1 edge1).trans (target second ord2 hl2 hr2 edge2).symm

theorem normalize_copy {Vertex : Type*} [LinearOrder Vertex] (graph : SimpleGraph (Option Vertex))
    (free : (cycleGraph 4).Free (graph.comap some)) (copy : (cycleGraph 4).Copy graph) :
    ∃ (norm : (cycleGraph 4).Copy graph) (left right middle : Vertex), norm.toSubgraph = copy.toSubgraph ∧
      left < right ∧ norm 0 = none ∧ norm 1 = some left ∧ norm 3 = some right ∧ norm 2 = some middle := by
  have through : ∃ index, copy index = none := by
    by_contra! misses
    have old (index : Fin 4) : ∃ vertex, copy index = some vertex := by
      cases value : copy index with
      | none => exact (misses index value).elim
      | some vertex => exact ⟨vertex, rfl⟩
    choose values agree using old
    apply free
    refine ⟨⟨⟨values, ?_⟩, ?_⟩⟩
    · intro first second edge
      exact (agree first ▸ agree second ▸ copy.toHom.map_rel edge : graph.Adj (some (values first)) (some (values second)))
    · intro first second same
      exact copy.injective ((agree first).trans ((congrArg some same).trans (agree second).symm))
  obtain ⟨offset, hit⟩ := through
  let rotate : cycleGraph 4 ≃g cycleGraph 4 := ⟨Equiv.addRight offset, by
    intro left right
    change (left+offset)-(right+offset) = 1 ∨ (right+offset)-(left+offset) = 1 ↔ left-right = 1 ∨ right-left = 1
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]⟩
  let reverse : cycleGraph 4 ≃g cycleGraph 4 := ⟨Equiv.neg (Fin 4), by
    intro left right
    change -left - -right = 1 ∨ -right - -left = 1 ↔ left-right = 1 ∨ right-left = 1
    rw [neg_sub_neg, neg_sub_neg, or_comm]⟩
  have image (original : (cycleGraph 4).Copy graph) (perm : cycleGraph 4 ≃g cycleGraph 4) :
      (original.comp perm.toCopy).toSubgraph = original.toSubgraph := by
    simp [SimpleGraph.Copy.toSubgraph, SimpleGraph.Copy.comp, Subgraph.map_comp]
  let rotated := copy.comp rotate.toCopy
  have root : rotated 0 = none := by change copy (0 + offset) = none; simpa using hit
  have old {index : Fin 4} (nonzero : index ≠ 0) : ∃ vertex, rotated index = some vertex := by
    cases result : rotated index with
    | none => exact (nonzero (rotated.injective (result.trans root.symm))).elim
    | some vertex => exact ⟨vertex, rfl⟩
  obtain ⟨left, hl⟩ := old (index := 1) (by decide)
  obtain ⟨right, hr⟩ := old (index := 3) (by decide)
  obtain ⟨middle, hm⟩ := old (index := 2) (by decide)
  have different : left ≠ right := fun eq => (by decide : (1 : Fin 4) ≠ 3)
    (rotated.injective (hl.trans ((congrArg some eq).trans hr.symm)))
  rcases lt_or_gt_of_ne different with forward | backwards
  · exact ⟨rotated,left,right,middle,image copy rotate,forward,root,hl,hr,hm⟩
  · exact ⟨rotated.comp reverse.toCopy,right,left,middle,(image rotated reverse).trans (image copy rotate),backwards,root,hr,hl,hm⟩

theorem few_squares_of_few_pairs {Vertex : Type*} [Fintype Vertex] [LinearOrder Vertex]
    (graph : SimpleGraph (Option Vertex)) (free : (cycleGraph 4).Free (graph.comap some))
    (pairs : {pair : Vertex × Vertex | pair.1 < pair.2 ∧ graph.Adj none (some pair.1) ∧ graph.Adj none (some pair.2) ∧
      ∃ center, graph.Adj (some pair.1) (some center) ∧ graph.Adj (some pair.2) (some center)}.ncard ≤ 1) :
    {sub : graph.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard ≤ 1 := by
  have label (sub : graph.Subgraph) (witness : Nonempty (sub.coe ≃g cycleGraph 4)) :
      ∃ (copy : (cycleGraph 4).Copy graph) (left right middle : Vertex), copy.toSubgraph = sub ∧
        left < right ∧ copy 0 = none ∧ copy 1 = some left ∧ copy 3 = some right ∧ copy 2 = some middle ∧
        graph.Adj none (some left) ∧ graph.Adj none (some right) ∧
        graph.Adj (some left) (some middle) ∧ graph.Adj (some right) (some middle) := by
    obtain ⟨iso⟩ := witness
    have inside : sub ∈ Set.range (SimpleGraph.Copy.toSubgraph (A := cycleGraph 4)) :=
      SimpleGraph.Copy.range_toSubgraph.symm ▸ (show Nonempty (cycleGraph 4 ≃g sub.coe) from ⟨iso.symm⟩)
    obtain ⟨initial, rfl⟩ := inside
    obtain ⟨copy, left, right, middle, image, ordered, root, hl, hr, hm⟩ := normalize_copy graph free initial
    refine ⟨copy,left,right,middle,image,ordered,root,hl,hr,hm,?_,?_,?_,?_⟩
    · simpa only [copy.toHom_apply, root, hl] using copy.toHom.map_rel (a := 0) (b := 1) (by decide)
    · simpa only [copy.toHom_apply, root, hr] using copy.toHom.map_rel (a := 0) (b := 3) (by decide)
    · simpa only [copy.toHom_apply, hl, hm] using copy.toHom.map_rel (a := 1) (b := 2) (by decide)
    · simpa only [copy.toHom_apply, hr, hm] using copy.toHom.map_rel (a := 3) (b := 2) (by decide)
  apply (Set.ncard_le_one_iff (Set.toFinite _)).mpr
  intro first second wf ws
  obtain ⟨copy1,left1,right1,mid1,img1,ord1,root1,hl1,hr1,hm1,rl1,rr1,lm1,rm1⟩ := label first wf
  obtain ⟨copy2,left2,right2,mid2,img2,ord2,root2,hl2,hr2,hm2,rl2,rr2,lm2,rm2⟩ := label second ws
  have eq_pair : (left1,right1) = (left2,right2) := (Set.ncard_le_one_iff (Set.toFinite _)).mp pairs
    ⟨ord1,rl1,rr1,mid1,lm1,rm1⟩ ⟨ord2,rl2,rr2,mid2,lm2,rm2⟩
  cases eq_pair
  have same_mid : mid1 = mid2 := by
    by_contra distinct
    obtain ⟨forbidden, _⟩ := square_with_labels (graph := graph.comap some) (root := left1)
      (left := mid1) (middle := right1) (right := mid2) lm1 rm1.symm rm2 lm2.symm ord1.ne distinct
    exact free ⟨forbidden⟩
  subst mid2
  have same : copy1 = copy2 := by
    apply SimpleGraph.Copy.ext
    intro index
    fin_cases index <;> first | exact root1.trans root2.symm | exact hl1.trans hl2.symm |
      exact hm1.trans hm2.symm | exact hr1.trans hr2.symm
  exact img1.symm.trans ((congrArg SimpleGraph.Copy.toSubgraph same).trans img2)

theorem bad_of_private {size : ℕ} (smaller : SimpleGraph (Fin size)) (stable : Finset (Fin size)) (fresh : Fin size)
    (free : (cycleGraph 4).Free smaller)
    (independent : ∀ left ∈ stable, ∀ right ∈ stable, left < right → ¬ ∃ center, smaller.Adj left center ∧ smaller.Adj right center)
    (tight : smaller.edgeSet.ncard + stable.card = extremalNumber (size + 1) (cycleGraph 4))
    (outside : fresh ∉ stable) (private_neighbor : ∃! partner, partner ∈ stable ∧ ∃ center, smaller.Adj fresh center ∧ smaller.Adj partner center) :
    ∃ graph : SimpleGraph (Fin (size + 1)), graph.edgeSet.ncard = extremalNumber (size + 1) (cycleGraph 4) + 1 ∧
      {sub : graph.Subgraph | Nonempty (sub.coe ≃g cycleGraph 4)}.ncard = 1 := by
  let neighbors := insert fresh stable
  let extension : SimpleGraph (Option (Fin size)) :=
    { Adj := fun first second => match first, second with
        | none, none => False
        | some left, some right => smaller.Adj left right
        | some vertex, none | none, some vertex => vertex ∈ neighbors
      symm := by constructor; intro first second edge; cases first <;> cases second <;> first | exact edge | exact SimpleGraph.Adj.symm edge
      loopless := by constructor; intro vertex; cases vertex <;> [exact id; exact smaller.irrefl] }
  have subgraph_eq : extension.comap some = smaller := by ext; rfl
  have edges : extension.edgeSet.ncard = smaller.edgeSet.ncard + neighbors.card := (option_edges extension).trans (by
    rw [subgraph_eq]
    apply congrArg (fun vertices : Finset (Fin size) => smaller.edgeSet.ncard + vertices.card)
    ext vertex; simp [extension])
  have card : neighbors.card = stable.card + 1 := Finset.card_insert_of_notMem outside
  let linked := fun left right : Fin size => ∃ center, smaller.Adj left center ∧ smaller.Adj right center
  have symmetry : ∀ {left right}, linked left right → linked right left := fun {_ _} ⟨center, lc, rc⟩ => ⟨center, rc, lc⟩
  have pair_bound := insert_private linked symmetry stable fresh independent private_neighbor
  have few := few_squares_of_few_pairs extension (subgraph_eq.symm ▸ free) pair_bound
  let relabel := finSuccEquiv' (0 : Fin (size + 1))
  let graph := extension.comap relabel
  let iso : graph ≃g extension := ⟨relabel, Iff.rfl⟩
  have at_size : graph.edgeSet.ncard = extremalNumber (size + 1) (cycleGraph 4) + 1 := by rw [iso_edges iso]; omega
  have at_least : 0 < graph.copyCount (cycleGraph 4) := SimpleGraph.copyCount_pos.mpr <|
    IsContained.of_extremalNumber_lt_card_edgeFinset (by rw [Fintype.card_fin, ← edge_count, at_size]; omega)
  rw [← square_count] at at_least
  have at_most := (iso_squares iso).le.trans few
  exact ⟨graph, at_size, by omega⟩

def H1 : Prop :=
  ∀ᶠ size : ℕ in atTop, ∀ (smaller : SimpleGraph (Fin size)) (stable : Finset (Fin size)) (fresh partner middle : Fin size),
    (cycleGraph 4).Free smaller →
    (∀ left ∈ stable, ∀ right ∈ stable, left < right → ¬ ∃ center, smaller.Adj left center ∧ smaller.Adj right center) →
    smaller.edgeSet.ncard + stable.card = extremalNumber (size + 1) (cycleGraph 4) →
    fresh ∉ stable → partner ∈ stable → smaller.Adj fresh middle → smaller.Adj partner middle →
    (middle ∈ stable ∨ smaller.Adj fresh partner) →
    ∃ other ∈ stable, other ≠ partner ∧ ∃ center, smaller.Adj fresh center ∧ smaller.Adj other center

def H2 : Prop :=
  ∀ᶠ size : ℕ in atTop, ∀ (smaller : SimpleGraph (Fin size)) (stable : Finset (Fin size)) (fresh partner middle : Fin size),
    (cycleGraph 4).Free smaller →
    (∀ left ∈ stable, ∀ right ∈ stable, left < right → ¬ ∃ center, smaller.Adj left center ∧ smaller.Adj right center) →
    smaller.edgeSet.ncard + stable.card = extremalNumber (size + 1) (cycleGraph 4) →
    fresh ∉ stable → partner ∈ stable → smaller.Adj fresh middle → smaller.Adj partner middle →
    middle ∉ stable → ¬ smaller.Adj fresh partner →
    ∃ other ∈ stable, other ≠ partner ∧ ∃ center, smaller.Adj fresh center ∧ smaller.Adj other center

theorem main : H1 → H2 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro chorded induced
  obtain ⟨threshold, after⟩ := eventually_atTop.mp (chorded.and induced)
  apply eventually_atTop.mpr
  refine ⟨threshold + 1, ?_⟩
  intro order large graph _ excess
  cases order with
  | zero => omega
  | succ size =>
    by_contra! few
    have excess_edges : extremalNumber (size + 1) (cycleGraph 4) < graph.edgeSet.ncard := by rwa [edge_count]
    obtain ⟨smaller, stable, fresh, partner, middle, free, independent, tight, outside, member, first, second, unique⟩ :=
      private_witness graph excess_edges (by omega)
    obtain ⟨has_chord, no_chord⟩ := after size (by omega)
    have extra : ∃ other ∈ stable, other ≠ partner ∧ ∃ center, smaller.Adj fresh center ∧ smaller.Adj other center := by
      by_cases chord : middle ∈ stable ∨ smaller.Adj fresh partner
      · exact has_chord smaller stable fresh partner middle free independent tight outside member first second chord
      · exact no_chord smaller stable fresh partner middle free independent tight outside member first second
          (fun h => chord (Or.inl h)) (fun h => chord (Or.inr h))
    obtain ⟨other, in_stable, different, shares⟩ := extra
    exact different (unique other in_stable shares)

end OMA.R_Erdos60_erdos_60_variants_two_copies_R3
