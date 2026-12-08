import OMAReductions.R_oeis_a134466_R1
import Mathlib

/-!
# A134466: initial zero runs of the least maximizing word
Credit: @ordinarybob. Mathematical source for H1: Gabric, Holub and Shallit,
Maximal State Complexity and Generalized De Bruijn Words, Corollary 1,
https://arxiv.org/abs/1903.05442. Their theorem supplies cyclic generalized
de Bruijn words of every length. The following fixed-prefix argument proves
the OEIS assertion from that theorem.

Write n=t+j with 2^j<=t<=2^(j+1). An optimal word can start with j+1 zeros:
rotate a spanning closed trail of t distinct (j+1)-bit edges to its zero
loop if present. Otherwise rotate to the zero vertex, prepend the unused
zero loop, and remove the last original edge. All vertices are still visited.
The spelled word contains every j-factor and repeats no (j+1)-factor, hence
attains every length's individual bound. Any optimal word must also attain
each bound, so j+2 consecutive zeros are impossible. The lexicographically
first optimum has exactly j+1 leading zeros. Inside a single band, equal
numerical codes at successive lengths would create one excess leading zero.

At the band boundary n=2^j+j, prepending zero to the old least optimum
repeats only the j-factor consisting of zeros. Its two following bits
differ, so no (j+1)-factor repeats. Conversely removing the first zero
from the new least optimum leaves all j-factors exactly once. The two
least words have the same numerical code. This converse is recorded here
for the companion step.

The kernel verifies the scan, the factor-count and collision bounds, the
zero-loop construction, and the forward implication from H1 and H2.
-/
namespace OMA.R_oeis_a134466_R1_H1_R1
open OMA.S_oeis_a134466 Finset
lemma scan_invariant (n N : ℕ) :
    let v := (List.range N).foldl (scan n) (0,0)
    (N=0 ∨ v.2 < N) ∧
    (0 < N → v.1=nblocks (word n v.2)) ∧
    (∀ m < N, nblocks (word n m) ≤ v.1) ∧
    (∀ m < N, nblocks (word n m)=v.1 → v.2 ≤ m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let old := (List.range N).foldl (scan n) (0,0)
    change (N=0 ∨ old.2 < N) ∧ (0 < N → old.1=nblocks (word n old.2)) ∧
      (∀ m < N, nblocks (word n m) ≤ old.1) ∧
      (∀ m < N, nblocks (word n m)=old.1 → old.2 ≤ m) at ih
    obtain ⟨hb,att,ub,least⟩ := ih
    rw [List.range_succ,List.foldl_append]
    change (_ ∨ (scan n old N).2 < N+1) ∧
      (0 < N+1 → (scan n old N).1=nblocks (word n (scan n old N).2)) ∧
      (∀ m < N+1, nblocks (word n m) ≤ (scan n old N).1) ∧
      (∀ m < N+1, nblocks (word n m)=(scan n old N).1 → (scan n old N).2 ≤ m)
    by_cases win : old.1 < nblocks (word n N)
    · simp only [scan,if_pos win]
      refine ⟨Or.inr (by omega),fun _ => trivial,?_,?_⟩
      · intro m hm
        rcases Nat.lt_or_eq_of_le (show m ≤ N by omega) with h|rfl
        · exact (ub m h).trans win.le
        · rfl
      · intro m hm equ
        by_contra! lower
        have := ub m lower
        omega
    · simp only [scan,if_neg win]
      have cap : old.2 ≤ N := by
        rcases hb with rfl|h
        · rfl
        · omega
      refine ⟨Or.inr (by omega),?_,?_,?_⟩
      · intro _
        by_cases z : N=0
        · subst N
          change 0=nblocks (word n 0)
          change ¬ 0 < nblocks (word n 0) at win
          omega
        · exact att (by omega)
      · intro m hm
        rcases Nat.lt_or_eq_of_le (show m ≤ N by omega) with h|rfl
        · exact ub m h
        · omega
      · intro m hm equ
        rcases Nat.lt_or_eq_of_le (show m ≤ N by omega) with h|rfl
        · exact least m h equ
        · exact cap

lemma optimal (n : ℕ) :
    a n < 2^n ∧ nblocks (word n (a n))=maxBlocks n ∧
    ∀ m < 2^n, nblocks (word n m)=maxBlocks n → a n ≤ m := by
  obtain ⟨b,att,_,small⟩ := scan_invariant n (2^n)
  have h : 0 < 2^n := pow_pos (by decide) _
  exact ⟨b.resolve_left h.ne', (att h).symm,small⟩

lemma bands (n : ℕ) (hn : 1 ≤ n) :
    ∃ j : ℕ, 2^j+j ≤ n ∧ n < 2^(j+1)+(j+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · subst n; exact ⟨0,by decide,by decide⟩
    obtain ⟨j,lo,hi⟩ := ih (by omega)
    by_cases stay : n+1 < 2^(j+1)+(j+1)
    · exact ⟨j,by omega,stay⟩
    · refine ⟨j+1,by omega,?_⟩
      rw [pow_succ 2 (j+1)]
      have : 0 < 2^(j+1) := by positivity
      omega


lemma block_length {w b : List Bool} (hb : b ∈ blocks w) : b.length ≤ w.length := by
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hb
  simp only [List.length_take,List.length_drop]
  omega

lemma exact_factors (w : List Bool) (h : ℕ) :
    (blocks w).filter (fun b => b.length=h) =
      (range (w.length+1-h)).image (fun i => (w.drop i).take h) := by
  ext b
  constructor
  · intro hb
    obtain ⟨hblk,hl⟩ := mem_filter.mp hb
    obtain ⟨⟨i,j⟩,hs,eq⟩ := mem_image.mp hblk
    obtain ⟨hprod,hle⟩ := mem_filter.mp hs
    obtain ⟨hi,hj⟩ := mem_product.mp hprod
    change i ≤ j at hle
    have ii := mem_range.mp hi
    have jj := mem_range.mp hj
    change (w.drop i).take (j-i)=b at eq
    have len := congrArg List.length eq
    simp only [List.length_take,List.length_drop] at len
    have diff : j-i=h := by omega
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),by simpa [diff] using eq⟩
  · intro hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    have ii := mem_range.mp hi
    apply mem_filter.mpr
    constructor
    · apply mem_image.mpr
      refine ⟨(i,i+h),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,by dsimp; omega⟩,?_⟩
      change (w.drop i).take (i+h-i)=_
      rw [show i+h-i=h by omega]
    · simp only [List.length_take,List.length_drop]
      omega

lemma factors_cap (w : List Bool) (h : ℕ) :
    ((blocks w).filter (fun b => b.length=h)).card ≤ min (2^h) (w.length+1-h) := by
  classical
  apply le_min
  · let U := (univ : Finset (Fin h → Bool)).image List.ofFn
    have sub : (blocks w).filter (fun b => b.length=h) ⊆ U := by
      intro b hb
      have len := (mem_filter.mp hb).2
      subst h
      exact mem_image.mpr ⟨b.get,mem_univ _,List.ofFn_get b⟩
    have cc := (card_le_card sub).trans (card_image_le (s:=(univ:Finset (Fin h → Bool))) (f:=List.ofFn))
    simpa using cc
  · rw [exact_factors]
    exact (card_image_le).trans (by simp)

lemma total_by_length (w : List Bool) :
    nblocks w = ∑ h ∈ range (w.length+1), ((blocks w).filter (fun b => b.length=h)).card := by
  apply card_eq_sum_card_fiberwise
  intro b hb
  exact mem_range.mpr (Nat.lt_succ_of_le (block_length hb))

lemma zero_prefix_bit {n m H i : ℕ} (hi : i < H) (hH : H ≤ n) (small : m < 2^(n-H)) :
    (word n m)[i]'(by simp [word]; omega) = false := by
  simp only [word,List.getElem_map,List.getElem_range]
  have span : n-H ≤ n-1-i := by omega
  have less := small.trans_le (Nat.pow_le_pow_right (by decide : 0<2) span)
  rw [Nat.div_eq_of_lt less]
  decide

lemma duplicate_zero {n m k : ℕ} (enough : k+1 ≤ n) (small : m < 2^(n-(k+1))) :
    ((word n m).drop 0).take k = ((word n m).drop 1).take k := by
  have len : (word n m).length=n := by simp [word]
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,len]; omega
  · intro i h₁ h₂
    rw [List.getElem_take,List.getElem_take,List.getElem_drop,List.getElem_drop]
    have hi : i<k := by simp only [List.length_take,List.length_drop,len] at h₁; omega
    rw [zero_prefix_bit (H:=k+1) (by omega) enough small,
        zero_prefix_bit (H:=k+1) (by omega) enough small]

lemma loses_factor {n m k : ℕ} (enough : k+1 ≤ n) (sparse : n+1-k ≤ 2^k)
    (small : m < 2^(n-(k+1))) :
    nblocks (word n m) < ∑ h ∈ range (n+1), min (2^h) (n+1-h) := by
  classical
  let w := word n m
  have len : w.length=n := by simp [w,word]
  have loss : ((blocks w).filter (fun b => b.length=k)).card < n+1-k := by
    rw [exact_factors,len]
    let I := range (n+1-k)
    let f := fun i => (w.drop i).take k
    have cc : (I.image f).card ≤ I.card := card_image_le
    have ne : (I.image f).card ≠ I.card := by
      intro eq
      have inj := card_image_iff.mp eq
      have e : (0:ℕ)=1 := inj (x₁:=0) (x₂:=1) (mem_range.mpr (by omega))
        (mem_range.mpr (by omega)) (duplicate_zero enough small)
      omega
    have lt := lt_of_le_of_ne cc ne
    simpa [I,f] using lt
  rw [total_by_length,len]
  apply sum_lt_sum
  · intro h _
    simpa [len] using factors_cap w h
  · exact ⟨k,mem_range.mpr (by omega),by simpa [min_eq_right sparse] using loss⟩

/-- Rotate a closed edge trail. Vertices are j-bit codes, and edge e has
source e/2 and target e mod 2^j. -/
lemma rotate_edges {V t : ℕ} (tt : 0 < t) (e : ℕ → ℕ)
    (bd : ∀ i < t, e i < 2*V)
    (link : ∀ i < t, e i % V = e ((i+1)%t)/2)
    (covers : ∀ v < V, ∃ i < t, e i/2=v)
    (inj : Set.InjOn e (Set.Iio t)) (s : ℕ) (hs : s < t) :
    let r := fun i => e ((s+i)%t)
    r 0=e s ∧ (∀ i, r i < 2*V) ∧ (∀ i, r i%V=r (i+1)/2) ∧
    (∀ v < V, ∃ i < t, r i/2=v) ∧ Set.InjOn r (Set.Iio t) := by
  let r := fun i => e ((s+i)%t)
  refine ⟨by simp [r,Nat.mod_eq_of_lt hs],fun i => bd _ (Nat.mod_lt _ tt),?_,?_,?_⟩
  · intro i
    have q := link ((s+i)%t) (Nat.mod_lt _ tt)
    simpa only [r,Nat.mod_add_mod,Nat.add_assoc] using q
  · intro v hv
    obtain ⟨a,ha,hval⟩ := covers v hv
    refine ⟨(t+a-s)%t,Nat.mod_lt _ tt,?_⟩
    have ab : s+(t+a-s)=t+a := by omega
    simpa only [r,Nat.add_mod_mod,ab,Nat.add_mod_left,Nat.mod_eq_of_lt ha] using hval
  · intro i hi k hk h
    have same : (s+i)%t=(s+k)%t := inj (Nat.mod_lt _ tt) (Nat.mod_lt _ tt) h
    have eq := Nat.ModEq.add_left_cancel' s (show s+i ≡ s+k [MOD t] from same)
    change i%t=k%t at eq
    change i < t at hi
    change k < t at hk
    simpa [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hk] using eq

/-- Insert the missing zero loop, then cut the last edge of the closed
trail. Distinctness of edges and coverage of all vertices both survive. -/
theorem fix_zero_start {V t : ℕ} (vpos : 0 < V) (tt : 2 ≤ t) (e : ℕ → ℕ)
    (bd : ∀ i < t, e i < 2*V)
    (link : ∀ i < t, e i % V = e ((i+1)%t)/2)
    (covers : ∀ v < V, ∃ i < t, e i/2=v)
    (inj : Set.InjOn e (Set.Iio t)) :
    ∃ a : ℕ → ℕ, a 0=0 ∧ (∀ i < t, a i < 2*V) ∧
      (∀ i, i+1 < t → a i%V=a (i+1)/2) ∧ Set.InjOn a (Set.Iio t) ∧
      ∀ v < V, (∃ i < t, a i/2=v) ∨ a (t-1)%V=v := by
  have tp : 0 < t := by omega
  by_cases has : ∃ s < t, e s=0
  · obtain ⟨s,hs,zero⟩ := has
    let r := fun i => e ((s+i)%t)
    obtain ⟨z,b,l,c,inje⟩ := rotate_edges tp e bd link covers inj s hs
    change r 0=e s at z
    exact ⟨r,z.trans zero,fun i _ => b i,fun i _ => l i,inje,fun v hv => Or.inl (c v hv)⟩
  · obtain ⟨s,hs,vertex⟩ := covers 0 vpos
    let r := fun i => e ((s+i)%t)
    obtain ⟨z,b,l,c,inje⟩ := rotate_edges tp e bd link covers inj s hs
    change r 0=e s at z
    have no (i : ℕ) : r i≠0 := fun h => has ⟨(s+i)%t,Nat.mod_lt _ tp,h⟩
    let a := fun i : ℕ => if i=0 then 0 else r (i-1)
    have A0 : a 0=0 := by simp [a]
    have A (i : ℕ) : a (i+1)=r i := by simp [a]
    refine ⟨a,A0,?_,?_,?_,?_⟩
    · intro i _
      cases i with
      | zero => rw [A0]; omega
      | succ i => rw [A]; exact b i
    · intro i _
      cases i with
      | zero => rw [A0,A,z,vertex]; simp
      | succ i => rw [A,A]; exact l i
    · intro i hi k hk h
      change i < t at hi
      change k < t at hk
      cases i with
      | zero =>
        cases k with
        | zero => rfl
        | succ k => rw [A0,A] at h; exact (no k h.symm).elim
      | succ i =>
        cases k with
        | zero => rw [A,A0] at h; exact (no i h).elim
        | succ k =>
          rw [A,A] at h
          exact congrArg Nat.succ (inje (show i < t by omega) (show k < t by omega) h)
    · intro v hv
      obtain ⟨i,hi,vi⟩ := c v hv
      by_cases room : i+1 < t
      · exact Or.inl ⟨i+1,room,by rw [A]; exact vi⟩
      · right
        have last : i=t-1 := by omega
        have pred : t-2+1=t-1 := by omega
        change a (t-1)%V=v
        rw [←pred,A,l,pred,←last]
        exact vi

/-- A closed edge-simple spanning trail of any intermediate length in the binary
de Bruijn graph. Corollary 1 of Gabric, Holub and Shallit supplies this theorem. -/
def H1 : Prop := ∀ j t : ℕ, 2^j ≤ t → t ≤ 2^(j+1) →
  ∃ e : ℕ → ℕ, (∀ i < t, e i < 2*2^j) ∧
    (∀ i < t, e i%2^j = e ((i+1)%t)/2) ∧
    (∀ v < 2^j, ∃ i < t, e i/2=v) ∧ Set.InjOn e (Set.Iio t)

/-- Spell a zero-prefixed spanning, edge-simple open trail as a binary word.
Its j-factors cover all vertices, and its (j+1)-factors are distinct. -/
def H2 : Prop := ∀ j t : ℕ, 2^j ≤ t → t ≤ 2^(j+1) → ∀ e : ℕ → ℕ,
  e 0=0 → (∀ i < t, e i < 2*2^j) →
  (∀ i, i+1 < t → e i%2^j=e (i+1)/2) → Set.InjOn e (Set.Iio t) →
  (∀ v < 2^j, (∃ i < t, e i/2=v) ∨ e (t-1)%2^j=v) →
  ∃ m < 2^(t-1), nblocks (word (t+j) m)=∑ h ∈ range (t+j+1), min (2^h) (t+j+1-h)

lemma ceiling (n m : ℕ) : nblocks (word n m) ≤ ∑ h ∈ range (n+1), min (2^h) (n+1-h) := by
  have len : (word n m).length=n := by simp [word]
  rw [total_by_length,len]
  exact sum_le_sum fun h _ => by simpa [len] using factors_cap (word n m) h

lemma least_possible (circ : H1) (spell : H2) {n j : ℕ} (hn : 2 ≤ n)
    (lo : 2^j+j ≤ n) (hi : n < 2^(j+1)+(j+1)) :
    a n < 2^(n-(j+1)) ∧ maxBlocks n=∑ h ∈ range (n+1), min (2^h) (n+1-h) := by
  let t := n-j
  have low : 2^j ≤ t := by dsimp [t]; omega
  have high : t ≤ 2^(j+1) := by dsimp [t]; omega
  have nd : t+j=n := by dsimp [t]; omega
  have pos : 0 < 2^j := by positivity
  have tp : 2 ≤ t := by
    by_cases z : j=0
    · subst j; simpa [t] using hn
    · have lead : 2^1 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at lead
      omega
  obtain ⟨e,eb,el,ec,ei⟩ := circ j t low high
  obtain ⟨r,zero,rb,rl,ri,rc⟩ := fix_zero_start pos tp e eb el ec ei
  obtain ⟨m,size,saturated⟩ := spell j t low high r zero rb rl ri rc
  rw [nd] at saturated
  have cutoff : m < 2^(n-(j+1)) := by simpa [t,show n-j-1=n-(j+1) by omega] using size
  have mb : m < 2^n := cutoff.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have lower := (scan_invariant n (2^n)).2.2.1 m mb
  change nblocks (word n m) ≤ maxBlocks n at lower
  have cap := ceiling n (a n)
  rw [(optimal n).2.1] at cap
  have val : maxBlocks n=∑ h ∈ range (n+1), min (2^h) (n+1-h) :=
    le_antisymm cap (saturated ▸ lower)
  exact ⟨((optimal n).2.2 m mb (saturated.trans val.symm)).trans_lt cutoff,val⟩

theorem main : H1 → H2 → OMA.R_oeis_a134466_R1.H1 := by
  intro circ spell n hn same
  by_cases two : n=2
  · subst n
    have h : a 2 ≠ a (2-1) := by decide +kernel
    exact (h same).elim
  obtain ⟨j,lo,hi⟩ := bands n (by omega)
  by_cases atStart : n=2^j+j
  · refine ⟨j,?_,atStart⟩
    by_contra! small
    have ej : j=0 := by omega
    subst j
    simp at atStart
    omega
  have prev := (least_possible circ spell (n:=n-1) (j:=j) (by omega) (by omega) (by omega)).1
  have now := (least_possible circ spell hn lo hi).2
  have below : a n < 2^(n-(j+2)) := by
    rw [same,show n-(j+2)=n-1-(j+1) by omega]
    exact prev
  have jj : j+2 ≤ n := by
    by_cases z : j=0
    · omega
    · have lead : 2^1 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at lead
      omega
  have bad := loses_factor (k:=j+1) jj (by omega) below
  rw [(optimal n).2.1,now] at bad
  omega

end OMA.R_oeis_a134466_R1_H1_R1
