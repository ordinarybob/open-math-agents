import OMAReductions.R_arxiv_1807_06436_R1

namespace OMA.R_arxiv_1807_06436_R1_H2_R1

open OMA.S_arxiv_1807_06436 OMA.R_arxiv_1807_06436_R1 SimpleGraph Matrix Polynomial
open scoped Classical

theorem lap_congr {n : ℕ} (first second : SimpleGraph (Fin n))
    [left_dec : DecidableRel first.Adj] [right_dec : DecidableRel second.Adj]
    (same : first = second) : first.lapMatrix ℝ = second.lapMatrix ℝ := by
  subst second
  cases Subsingleton.elim left_dec right_dec
  rfl

theorem lap_twice {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] :
    graphᶜᶜ.lapMatrix ℝ = graph.lapMatrix ℝ := lap_congr _ _ (compl_compl graph)

theorem lap_admissible {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] : graph.lapMatrix ℝ ∈ S graph := by
  refine ⟨graph.isSymm_lapMatrix ℝ, ?_⟩
  intro first second distinct
  by_cases hadj : graph.Adj first second <;>
    simp [lapMatrix, degMatrix, Matrix.diagonal_apply_ne _ distinct, adjMatrix_apply, hadj]

theorem lap_complement {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] :
    graphᶜ.lapMatrix ℝ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      Matrix.of (fun _ _ => (1 : ℝ)) - graph.lapMatrix ℝ := by
  ext first second
  by_cases same : first = second
  · subst second
    have degree_lt : graph.degree first < n := by simpa using graph.degree_lt_card_verts first
    have degree_sum : graphᶜ.degree first + 1 + graph.degree first = n := by
      rw [degree_compl, Fintype.card_fin]; omega
    have real_sum : (graphᶜ.degree first : ℝ) + 1 + graph.degree first = n := by
      exact_mod_cast degree_sum
    simp [lapMatrix, degMatrix, adjMatrix_apply]; linarith
  · by_cases hadj : graph.Adj first second <;>
      simp [lapMatrix, degMatrix, adjMatrix_apply, compl_adj, same, hadj]

theorem root_vector {n : ℕ} (matrix : Matrix (Fin n) (Fin n) ℝ) (value : ℝ) :
    value ∈ matrix.charpoly.roots.toFinset ↔
      ∃ vector : Fin n → ℝ, vector ≠ 0 ∧ matrix *ᵥ vector = value • vector := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots matrix.charpoly_monic.ne_zero,
    ← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro hroot
    obtain ⟨vector, eigen⟩ := hroot.exists_hasEigenvector
    exact ⟨vector, eigen.2, eigen.apply_eq_smul⟩
  · rintro ⟨vector, nonzero, equation⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (x := vector) ⟨Module.End.mem_eigenspace_iff.mpr equation, nonzero⟩

theorem zero_sum {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] {value : ℝ} {vector : Fin n → ℝ}
    (nonzero : value ≠ 0) (eigen : graph.lapMatrix ℝ *ᵥ vector = value • vector) :
    ∑ vertex, vector vertex = 0 := by
  have pair := Matrix.dotProduct_transpose_mulVec (graph.lapMatrix ℝ) (fun _ => 1) vector
  rw [graph.isSymm_lapMatrix ℝ, graph.lapMatrix_mulVec_const_eq_zero (R := ℝ), eigen] at pair
  have product : value * ∑ vertex, vector vertex = 0 := by
    simpa [dotProduct, ← Finset.mul_sum] using pair
  exact (mul_eq_zero.mp product).resolve_left nonzero

theorem reflected_vector {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] {value : ℝ} {vector : Fin n → ℝ}
    (nonzero : value ≠ 0) (eigen : graph.lapMatrix ℝ *ᵥ vector = value • vector) :
    graphᶜ.lapMatrix ℝ *ᵥ vector = ((n : ℝ) - value) • vector := by
  have total := zero_sum graph nonzero eigen
  have ones : (Matrix.of (fun (_ _ : Fin n) => (1 : ℝ))) *ᵥ vector = 0 := by
    funext vertex
    simpa [Matrix.mulVec, dotProduct] using total
  rw [lap_complement, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, ones, sub_zero, eigen, sub_smul]

theorem interior_reflection {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] {value : ℝ}
    (inside : value ∈ (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ))) :
    (n : ℝ) - value ∈ (((graphᶜ.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ)) := by
  simp only [Finset.mem_erase] at inside ⊢
  obtain ⟨hne, hnz, hroot⟩ := inside
  obtain ⟨vector, nz, equation⟩ := (root_vector _ value).mp hroot
  refine ⟨by intro heq; apply hnz; linarith, sub_ne_zero.mpr (Ne.symm hne), ?_⟩
  exact (root_vector _ _).mpr ⟨vector, nz, reflected_vector graph hnz equation⟩

theorem interior_card {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] :
    (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ)).card =
    (((graphᶜ.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ)).card := by
  apply Finset.card_nbij' (fun value : ℝ => n - value) (fun value : ℝ => n - value)
  · intro value inside
    exact interior_reflection graph inside
  · intro value inside
    change (n : ℝ) - value ∈ (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ))
    simpa only [lap_twice] using interior_reflection graphᶜ inside
  · intro value _; change (n : ℝ) - (n - value) = value; ring
  · intro value _; change (n : ℝ) - (n - value) = value; ring

theorem no_top_root {n : ℕ} (hn : 0 < n) (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] (conn : graph.Preconnected) :
    (n : ℝ) ∉ (graphᶜ.lapMatrix ℝ).charpoly.roots.toFinset := by
  intro root
  obtain ⟨vector, nz, eigen⟩ := (root_vector _ _).mp root
  have npos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have total := zero_sum graphᶜ npos eigen
  have hker := reflected_vector graphᶜ npos eigen
  simp only [lap_twice, sub_self, zero_smul] at hker
  have reach := (graph.lapMatrix_mulVec_eq_zero_iff_forall_reachable).mp hker
  apply nz
  funext vertex
  have equal : (∑ other, vector other) = ∑ _ : Fin n, vector vertex :=
    Finset.sum_congr rfl fun other _ => reach other vertex (conn _ _)
  rw [equal] at total
  have product : (n : ℝ) * vector vertex = 0 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using total
  exact (mul_eq_zero.mp product).resolve_left npos

theorem q_two_endpoints {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] : q graph ≤
    (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ)).card + 2 := by
  have full := q_le graph _ (lap_admissible graph)
  have first := Finset.pred_card_le_card_erase (s := (graph.lapMatrix ℝ).charpoly.roots.toFinset) (a := 0)
  have second := Finset.pred_card_le_card_erase (s := (graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0) (a := (n : ℝ))
  omega

theorem q_one_endpoint {n : ℕ} (hn : 0 < n) (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] (conn : graphᶜ.Preconnected) :
    q graph ≤ (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ)).card + 1 := by
  have excluded : (n : ℝ) ∉ (graph.lapMatrix ℝ).charpoly.roots.toFinset := by
    simpa only [lap_twice] using no_top_root hn graphᶜ conn
  rw [Finset.erase_eq_of_notMem (fun h => excluded (Finset.mem_of_mem_erase h))]
  have full := q_le graph _ (lap_admissible graph)
  have first := Finset.pred_card_le_card_erase (s := (graph.lapMatrix ℝ).charpoly.roots.toFinset) (a := 0)
  omega

theorem pair_bound {n : ℕ} (hn : 0 < n) (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj] : q graph + q graphᶜ ≤
    2 * (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ)).card + 3 := by
  have : NeZero n := ⟨hn.ne'⟩
  have same := interior_card graph
  obtain conn | conn := graph.connected_or_connected_compl
  · have on_right := q_one_endpoint hn graphᶜ (by simpa only [compl_compl] using conn.preconnected)
    have on_left := q_two_endpoints graph
    omega
  · have on_left := q_one_endpoint hn graph conn.preconnected
    have on_right := q_two_endpoints graphᶜ
    omega

theorem connected_pair_bound {n : ℕ} (hn : 0 < n) (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj]
    (left_conn : graph.Preconnected) (right_conn : graphᶜ.Preconnected) : q graph + q graphᶜ ≤
    2 * (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (n : ℝ)).card + 2 := by
  have same := interior_card graph
  have left := q_one_endpoint hn graph right_conn
  have right := q_one_endpoint hn graphᶜ (by simpa only [compl_compl] using left_conn)
  omega

theorem roots_le_rank_succ {n : ℕ} (matrix : Matrix (Fin n) (Fin n) ℝ) (symmetry : matrix.IsSymm) :
    matrix.charpoly.roots.toFinset.card ≤ matrix.rank + 1 := by
  have hermitian := isHermitian_of_isSymm symmetry
  let support := Finset.univ.filter (fun index => hermitian.eigenvalues index ≠ 0)
  have covers : matrix.charpoly.roots.toFinset.erase 0 ⊆ support.image hermitian.eigenvalues := by
    intro value inside
    obtain ⟨nz, root⟩ := Finset.mem_erase.mp inside
    rw [Multiset.mem_toFinset, hermitian.roots_charpoly_eq_eigenvalues, Multiset.mem_map] at root
    obtain ⟨index, _, image⟩ := root
    have eq : hermitian.eigenvalues index = value := image
    exact Finset.mem_image.mpr ⟨index, Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ nz⟩, eq⟩
  have rank_eq : matrix.rank = support.card := by
    rw [hermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have small := (Finset.card_le_card covers).trans (Finset.card_image_le (s := support))
  have first := Finset.pred_card_le_card_erase (s := matrix.charpoly.roots.toFinset) (a := 0)
  omega

theorem rank_pair {n : ℕ} (graph : SimpleGraph (Fin n))
    {left right : Matrix (Fin n) (Fin n) ℝ} (hl : left ∈ S graph) (hr : right ∈ S graphᶜ)
    (ranks : left.rank + right.rank ≤ n) : q graph + q graphᶜ ≤ n + 2 := by
  have first := (q_le graph left hl).trans (roots_le_rank_succ left hl.1)
  have second := (q_le graphᶜ right hr).trans (roots_le_rank_succ right hr.1)
  omega

theorem complementary_vanishing {n : ℕ} (graph : SimpleGraph (Fin n))
    {left right : Matrix (Fin n) (Fin n) ℝ} (hl : left ∈ S graph) (hr : right ∈ S graphᶜ)
    (product : left * right = 0) : q graph + q graphᶜ ≤ n + 2 := by
  apply rank_pair graph hl hr
  simpa only [Fintype.card_fin] using Matrix.rank_add_rank_le_card_of_mul_eq_zero product

theorem power_samples {n slots : ℕ} (matrix : Matrix (Fin n) (Fin n) ℝ)
    (sample : Fin slots → Fin n × Fin n) (rep : Fin n → Fin n → Fin slots)
    (covers : ∀ power first second, (matrix ^ power) first second =
      (matrix ^ power) (sample (rep first second)).1 (sample (rep first second)).2) :
    matrix.charpoly.roots.toFinset.card ≤ slots := by
  let rebuild : (Fin slots → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun values => Matrix.of fun first second => values (rep first second)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let sampled := fun (power : Fin (minpoly ℝ matrix).natDegree) (index : Fin slots) =>
    (matrix ^ (power : ℕ)) (sample index).1 (sample index).2
  have reconstruction : rebuild ∘ sampled = fun power : Fin (minpoly ℝ matrix).natDegree => matrix ^ (power : ℕ) := by
    funext power
    ext first second
    exact (covers power.val first second).symm
  have independence : LinearIndependent ℝ sampled := by
    apply LinearIndependent.of_comp rebuild
    rw [reconstruction]
    exact linearIndependent_pow (K := ℝ) matrix
  have bound : (minpoly ℝ matrix).natDegree ≤ slots := by
    simpa using independence.fintype_card_le_finrank
  refine (Polynomial.card_le_degree_of_subset_roots (p := minpoly ℝ matrix) ?_).trans bound
  intro value root
  have char_root := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp root)
  have eigen := (Module.End.hasEigenvalue_iff_isRoot_charpoly matrix.toLin' value).mpr
    (by simpa only [Matrix.charpoly_toLin'] using char_root)
  apply (Polynomial.mem_roots (minpoly.ne_zero matrix.isIntegral)).mpr
  simpa only [Matrix.minpoly_toLin'] using Module.End.isRoot_of_hasEigenvalue eigen

theorem power_invariant {n : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj]
    (perm : graph ≃g graph) (power : ℕ) (first second : Fin n) :
    (graph.adjMatrix ℝ ^ power) first second = (graph.adjMatrix ℝ ^ power) (perm first) (perm second) := by
  let transport := Matrix.reindexAlgEquiv ℝ ℝ perm.toEquiv
  have fixed : transport (graph.adjMatrix ℝ) = graph.adjMatrix ℝ := perm.reindex_adjMatrix ℝ
  have fixed_power : transport (graph.adjMatrix ℝ ^ power) = graph.adjMatrix ℝ ^ power := by
    rw [map_pow, fixed]
  have entry := congrArg (fun matrix : Matrix (Fin n) (Fin n) ℝ => matrix (perm first) (perm second)) fixed_power
  change (graph.adjMatrix ℝ ^ power) (perm.toEquiv.symm (perm.toEquiv first))
    (perm.toEquiv.symm (perm.toEquiv second)) = _ at entry
  simpa only [Equiv.symm_apply_apply] using entry

theorem orbit_q {n slots : ℕ} (graph : SimpleGraph (Fin n)) [DecidableRel graph.Adj]
    (sample : Fin slots → Fin n × Fin n)
    (cover : ∀ first second, ∃ index, ∃ perm : graph ≃g graph,
      (perm first = (sample index).1 ∧ perm second = (sample index).2) ∨
      (perm first = (sample index).2 ∧ perm second = (sample index).1)) : q graph ≤ slots := by
  have admissible : graph.adjMatrix ℝ ∈ S graph := by
    refine ⟨graph.isSymm_adjMatrix (α := ℝ), ?_⟩
    intro first second _
    by_cases hadj : graph.Adj first second <;> simp [adjMatrix_apply, hadj]
  apply (q_le graph _ admissible).trans
  choose rep perm oriented using cover
  apply power_samples _ sample rep
  intro power first second
  have entry := power_invariant graph (perm first second) power first second
  rcases oriented first second with same | swapped
  · rwa [same.1, same.2] at entry
  · rw [swapped.1, swapped.2] at entry
    exact entry.trans (((graph.isSymm_adjMatrix (α := ℝ)).pow power).apply _ _)

theorem orbit_pair {n slots : ℕ} (graph : SimpleGraph (Fin n))
    (sample : Fin slots → Fin n × Fin n)
    (cover : ∀ first second, ∃ index, ∃ perm : graph ≃g graph,
      (perm first = (sample index).1 ∧ perm second = (sample index).2) ∨
      (perm first = (sample index).2 ∧ perm second = (sample index).1)) : q graph + q graphᶜ ≤ 2 * slots := by
  have left := orbit_q graph sample cover
  have right : q graphᶜ ≤ slots := by
    apply orbit_q graphᶜ sample
    intro first second
    obtain ⟨index, perm, oriented⟩ := cover first second
    let dual : graphᶜ ≃g graphᶜ := ⟨perm.toEquiv, by intro a b; simp [compl_adj, perm.map_adj_iff]⟩
    exact ⟨index, dual, oriented⟩
  omega

theorem rotation_bound {size : ℕ} (graph : SimpleGraph (Fin (size + 1)))
    (rotate : ∀ offset first second, graph.Adj (first + offset) (second + offset) ↔ graph.Adj first second) :
    q graph + q graphᶜ ≤ 2 * ((size + 1) / 2 + 1) := by
  let sample (index : Fin ((size + 1) / 2 + 1)) : Fin (size + 1) × Fin (size + 1) :=
    (0, ⟨index.val, by have := index.isLt; omega⟩)
  apply orbit_pair graph sample
  intro first second
  let translate (offset : Fin (size + 1)) : graph ≃g graph :=
    ⟨Equiv.addRight offset, fun {a b} => rotate offset a b⟩
  by_cases short : (second - first).val ≤ (size + 1) / 2
  · refine ⟨⟨(second - first).val, by omega⟩, translate (-first), Or.inl ⟨?_, ?_⟩⟩
    · change first + -first = 0; simp
    · change second + -first = (⟨(second - first).val, _⟩ : Fin (size + 1))
      rw [← sub_eq_add_neg]
  · have flip : first - second = -(second - first) := by abel
    have short_other : (first - second).val ≤ (size + 1) / 2 := by
      rw [flip, Fin.val_neg', Nat.mod_eq_of_lt (by have := (second - first).isLt; omega)]
      omega
    refine ⟨⟨(first - second).val, by omega⟩, translate (-second), Or.inr ⟨?_, ?_⟩⟩
    · change first + -second = (⟨(first - second).val, _⟩ : Fin (size + 1))
      rw [← sub_eq_add_neg]
    · change second + -second = 0; simp

theorem circulant_pair {size : ℕ} (jumps : Set (Fin (size + 1))) :
    q (circulantGraph jumps) + q (circulantGraph jumps)ᶜ ≤ size + 1 + 2 := by
  have bound := rotation_bound (circulantGraph jumps)
    (fun _ _ _ => circulantGraph_adj_translate)
  omega

theorem roots_le_annihilator {n : ℕ} (matrix : Matrix (Fin n) (Fin n) ℝ) (poly : ℝ[X])
    (nonzero : poly ≠ 0) (annihilates : aeval matrix poly = 0) :
    matrix.charpoly.roots.toFinset.card ≤ poly.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots (p := poly)
  intro value root
  have char_root := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp root)
  have eigen := (Module.End.hasEigenvalue_iff_isRoot_charpoly matrix.toLin' value).mpr
    (by simpa only [Matrix.charpoly_toLin'] using char_root)
  have minimal : (minpoly ℝ matrix).IsRoot value := by
    simpa only [Matrix.minpoly_toLin'] using Module.End.isRoot_of_hasEigenvalue eigen
  exact (Polynomial.mem_roots nonzero).mpr (minimal.dvd (minpoly.dvd ℝ matrix annihilates))

def H1 : Prop :=
  ∀ (size : ℕ) (graph : SimpleGraph (Fin (size + 1))) (kept deleted : Fin (size + 1)),
    8 ≤ size → kept ≠ deleted →
    (∀ other, other ≠ kept → other ≠ deleted → (graph.Adj kept other ↔ graph.Adj deleted other)) →
    let smaller := graph.comap deleted.succAbove
    q graph + q graphᶜ ≤ q smaller + q smallerᶜ + 1

def H2 : Prop :=
  ∀ (size : ℕ) (graph : SimpleGraph (Fin size)), 8 ≤ size →
    (size = 8 ∨ ¬ ∃ first second : Fin size, first ≠ second ∧
      ∀ other, other ≠ first → other ≠ second → (graph.Adj first other ↔ graph.Adj second other)) →
    let interior := (((graph.lapMatrix ℝ).charpoly.roots.toFinset.erase 0).erase (size : ℝ)).card
    size ≤ 2 * interior → (graph.Preconnected → graphᶜ.Preconnected → size < 2 * interior) →
    (∀ (left right : Matrix (Fin size) (Fin size) ℝ), left ∈ S graph → right ∈ S graphᶜ →
      size < left.rank + right.rank) →
    (∀ sample : Fin (size / 2 + 1) → Fin size × Fin size,
      ¬ ∀ first second, ∃ index, ∃ perm : graph ≃g graph,
        (perm first = (sample index).1 ∧ perm second = (sample index).2) ∨
        (perm first = (sample index).2 ∧ perm second = (sample index).1)) →
    ∃ left ∈ S graph, ∃ right ∈ S graphᶜ, ∃ first second : ℝ[X],
      first ≠ 0 ∧ second ≠ 0 ∧ aeval left first = 0 ∧ aeval right second = 0 ∧
      first.natDegree + second.natDegree ≤ size + 2

theorem core_bound (terminal : H2) {size : ℕ} (graph : SimpleGraph (Fin size)) (hn : 8 ≤ size)
    (irreducible : size = 8 ∨ ¬ ∃ first second : Fin size, first ≠ second ∧
      ∀ other, other ≠ first → other ≠ second → (graph.Adj first other ↔ graph.Adj second other)) :
    q graph + q graphᶜ ≤ size + 2 := by
  by_contra! counter
  have spectral := pair_bound (by omega) graph
  obtain ⟨left, hl, right, hr, first, second, first_ne, second_ne, kills_left, kills_right, degrees⟩ :=
    terminal size graph hn irreducible (by omega)
      (fun conn coconn => by have := connected_pair_bound (by omega) graph conn coconn; omega)
      (fun left right hl hr => by
        by_contra! ranks; exact (not_lt_of_ge (rank_pair graph hl hr ranks)) counter)
      (fun sample covers => by have := orbit_pair graph sample covers; omega)
  have left_bound := (q_le graph _ hl).trans (roots_le_annihilator left first first_ne kills_left)
  have right_bound := (q_le graphᶜ _ hr).trans (roots_le_annihilator right second second_ne kills_right)
  omega

theorem main : H1 → H2 → OMA.R_arxiv_1807_06436_R1.H2 := by
  intro twin_growth terminal size
  induction size with
  | zero => intro graph hn; omega
  | succ size previous =>
    intro graph hn
    by_cases base : size + 1 = 8
    · exact core_bound terminal graph hn (Or.inl base)
    by_cases twins : ∃ first second : Fin (size + 1), first ≠ second ∧
      ∀ other, other ≠ first → other ≠ second → (graph.Adj first other ↔ graph.Adj second other)
    · obtain ⟨first, second, distinct, same⟩ := twins
      have smaller := previous (graph.comap second.succAbove) (by omega)
      have growth := twin_growth size graph first second (by omega) distinct same
      dsimp only at growth
      omega
    · exact core_bound terminal graph hn (Or.inr twins)

end OMA.R_arxiv_1807_06436_R1_H2_R1
