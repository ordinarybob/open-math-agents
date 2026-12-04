import OMAReductions.R_oeis_a088643_R1

/-!
A proper top prefix removes every value above its last element b, and has
touched nothing smaller. The suffix is exactly row b. Completion is equivalent
in both directions. Strict descent gives terminal rows, partitioned by parity.
The separate translation theorem lets a checked greedy prefix be used at any
other start with the same local pattern of prime sums.

The basic maximal-choice and prefix replay helpers reuse @theopavlove's merged
oeis-a088643.R1.H1.R1 and desk note #497098. The descent, translation theorem,
terminal characterization and row-63 certificate are independent work.
-/

open OMA.S_oeis_a088643
namespace SolverB.PrimeRows

-- The three prefix replay helpers adapt the merged twin-prime reduction by @theopavlove.
lemma filter_range_shrink (f : ℕ → Bool) {s m : ℕ} (hsm : s ≤ m)
    (hf : ∀ x, s ≤ x → x < m → f x = false) :
    ((List.range m).reverse.filter f) = ((List.range s).reverse.filter f) := by
  induction m, hsm using Nat.le_induction with
  | base => rfl
  | succ m hsm ih =>
    simp only [List.range_succ, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.filter_cons, hf m hsm (by omega), Bool.false_eq_true, if_false]
    exact ih (fun x hx hx' => hf x hx (by omega))

lemma next_replay {m b : ℕ} (hbm : b ≤ m) {pref r : List ℕ}
    (hbig : ∀ x, b < x → x < m → x ∈ pref)
    (hsmall : ∀ x ∈ pref, b < x) (hbr : b ∈ r) :
    next m (pref ++ r) = next b r := by
  have hlast : (pref ++ r).getLast! = r.getLast! := by
    simp only [List.getLast!_eq_getLast?_getD,
      List.getLast?_append_of_ne_nil pref (List.ne_nil_of_mem hbr)]
  unfold next
  rw [hlast, filter_range_shrink _ hbm]
  · apply congrArg List.head?
    apply List.filter_congr
    intro x hx
    have hxb : x < b := List.mem_range.mp (List.mem_reverse.mp hx)
    have hxnot : x ∉ pref := fun h => (not_lt_of_ge hxb.le) (hsmall x h)
    simp [hxnot]
  · intro x hbx hxm
    by_cases heq : x = b
    · subst x
      simp [hbr]
    · simp [hbig x (by omega) hxm]

lemma build_replay {m b : ℕ} (hbm : b ≤ m) {pref r : List ℕ}
    (hbig : ∀ x, b < x → x < m → x ∈ pref)
    (hsmall : ∀ x ∈ pref, b < x) (hbr : b ∈ r) (f : ℕ) :
    build m f (pref ++ r) = pref ++ build b f r := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih =>
    simp only [build, next_replay hbm hbig hsmall hbr]
    cases h : next b r with
    | none => rfl
    | some x =>
      change build m f ((pref ++ r) ++ [x]) = pref ++ build b f (r ++ [x])
      rw [List.append_assoc]
      exact ih (by simp [hbr])



lemma stuck (m f : ℕ) (r : List ℕ) (h : next m r = none) : build m f r = r := by
  cases f <;> simp [build,h]

lemma split_build (m k f : ℕ) (r : List ℕ) :
    build m (k+f) r = build m f (build m k r) := by
  induction k generalizing r with
  | zero => simp [build]
  | succ k ih =>
    rw [Nat.succ_add]
    cases h : next m r with
    | none => simp [build,h,stuck m f r h]
    | some y => simpa only [build,h] using ih (r++[y])

private def Splice (m b : ℕ) : Prop := 2 ≤ b ∧ b < m ∧ ∃ pref : List ℕ,
  build m (m-b) [m] = pref ++ [b] ∧ pref.toFinset = Finset.Ioc b m
private def Complete (m : ℕ) : Prop := (row m).toFinset = Finset.Icc 1 m

theorem splice_row {m b : ℕ} (cut : Splice m b) : ∃ pref : List ℕ,
    pref.toFinset = Finset.Ioc b m ∧ row m = pref ++ row b := by
  obtain ⟨_,hlt,pref,hstep,hset⟩:=cut
  refine ⟨pref,hset,?_⟩
  change build m m [m] = pref ++ build b b [b]
  calc build m m [m] = build m ((m-b)+b) [m] := by rw [Nat.sub_add_cancel hlt.le]
       _ = build m b (pref++[b]) := by rw [split_build,hstep]
       _ = _ := by
         apply build_replay hlt.le
         · intro x h1 h2
           apply List.mem_toFinset.mp;rw [hset];exact Finset.mem_Ioc.mpr ⟨h1,h2.le⟩
         · intro x hx
           have hh:=List.mem_toFinset.mpr hx;rw [hset] at hh;exact (Finset.mem_Ioc.mp hh).1
         · simp

lemma next_bound {m a : ℕ} {r : List ℕ} (h : next m r = some a) : 1 ≤ a ∧ a < m := by
  unfold next at h
  have mem:=List.mem_of_mem_head? h
  obtain ⟨hr,ht⟩:=List.mem_filter.mp mem
  have lt:=List.mem_range.mp (List.mem_reverse.mp hr)
  exact ⟨(of_decide_eq_true ht).1,lt⟩

lemma row_bound {m : ℕ} (hm : 1 ≤ m) {a : ℕ} (ha : a ∈ row m) : 1 ≤ a ∧ a ≤ m := by
  have h (f : ℕ) (r : List ℕ) (hr : ∀ q ∈ r, 1 ≤ q ∧ q ≤ m) :
      ∀ q ∈ build m f r, 1 ≤ q ∧ q ≤ m := by
    induction f generalizing r with
    | zero => exact hr
    | succ f ih =>
      cases hx : next m r with
      | none => simpa [build,hx] using hr
      | some x =>
        rw [build,hx]
        apply ih
        intro q hq;rcases List.mem_append.mp hq with mem | mem
        · exact hr q mem
        · have eq : q = x := List.mem_singleton.mp mem
          subst q;exact ⟨(next_bound hx).1,(next_bound hx).2.le⟩
  exact h m [m] (fun q hq => by simpa only [List.mem_singleton.mp hq] using And.intro hm (le_refl m)) a ha

theorem splice_iff {m b : ℕ} (cut : Splice m b) : Complete m ↔ Complete b := by
  obtain ⟨pref,hp,hr⟩:=splice_row cut
  have hb:=cut.1
  have hbm:=cut.2.1
  change (row m).toFinset = _ ↔ (row b).toFinset = _
  rw [hr,List.toFinset_append,hp]
  constructor
  · intro h;ext x;rw [List.mem_toFinset,Finset.mem_Icc]
    constructor
    · exact row_bound (by omega)
    · intro hx
      have mem : x ∈ Finset.Ioc b m ∪ (row b).toFinset := by rw [h];exact Finset.mem_Icc.mpr ⟨hx.1,by omega⟩
      rcases Finset.mem_union.mp mem with hh | hh
      · have :=(Finset.mem_Ioc.mp hh).1;omega
      · exact List.mem_toFinset.mp hh
  · intro h;rw [h];ext x;simp only [Finset.mem_union,Finset.mem_Ioc,Finset.mem_Icc];omega

private def Desc := Relation.ReflTransGen Splice
private def Terminal (b : ℕ) := ¬∃ v, Splice b v
lemma descend {m b : ℕ} (h : Desc m b) : Complete m ↔ Complete b := by
  induction h with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (splice_iff edge)

theorem terminal_exists (m : ℕ) : ∃ b, Desc m b ∧ Terminal b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : ∃ v, Splice m v
    · obtain ⟨v,e⟩:=h
      obtain ⟨b,r,t⟩:=ih v e.2.1
      exact ⟨b,Relation.ReflTransGen.head e r,t⟩
    · exact ⟨m,Relation.ReflTransGen.refl,h⟩

lemma descend_pos {m b : ℕ} (hm : 1 ≤ m) (h : Desc m b) : 1 ≤ b := by
  induction h with
  | refl => exact hm
  | tail _ e _ => have := e.1;omega

theorem small : ∀ i : Fin 17, 1 ≤ (i:ℕ) → Complete i := by unfold Complete;decide +kernel
end SolverB.PrimeRows

open OMA.S_oeis_a088643
namespace SolverB.PrimeRows

lemma next_eq_of_best {m y : ℕ} {r : List ℕ}
    (hy : 1 ≤ y) (hym : y < m) (hyu : y ∉ r) (hyp : (y + r.getLast!).Prime)
    (hbest : ∀ z, y < z → z < m → z ∉ r → ¬ (z + r.getLast!).Prime) :
    next m r = some y := by
  unfold next
  rw [List.head?_filter]
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp [hy, hyu, hyp, -List.getLast!_eq_getLast?_getD], ?_⟩
  have hmem : y ∈ (List.range m).reverse := by simpa using hym
  obtain ⟨as, bs, h⟩ := List.append_of_mem hmem
  refine ⟨as, bs, h, ?_⟩
  have hpw : ((List.range m).reverse).Pairwise (· > ·) :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  rw [h] at hpw
  intro z hz
  have hzy : y < z := (List.pairwise_append.mp hpw).2.2 z hz y (by simp)
  have hzm : z < m := by
    apply List.mem_range.mp
    apply List.mem_reverse.mp
    rw [h]
    exact List.mem_append_left _ hz
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  rintro ⟨_, hzu, hzprime⟩
  exact hbest z hzy hzm hzu hzprime



theorem next_criterion {m y : ℕ} {r : List ℕ} : next m r = some y ↔
    1 ≤ y ∧ y < m ∧ y ∉ r ∧ (y+r.getLast!).Prime ∧
    ∀ z, y < z → z < m → z ∉ r → ¬(z+r.getLast!).Prime := by
  constructor
  · intro h
    have hi:=next_bound h
    unfold next at h
    obtain ⟨_,hy⟩:=List.mem_filter.mp (List.mem_of_mem_head? h)
    obtain ⟨_,hused,hp⟩:=of_decide_eq_true hy
    refine ⟨hi.1,hi.2,hused,hp,?_⟩
    classical
    let S:=(Finset.range m).filter fun x => 1 ≤ x ∧ x ∉ r ∧ (x+r.getLast!).Prime
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.2,hi.1,hused,hp⟩
    let e : S.Nonempty := ⟨y,hyS⟩
    let p:=S.max' e
    have hmem : p ∈ S := S.max'_mem e
    obtain ⟨hpm,hpos,hpu,hpr⟩:=Finset.mem_filter.mp hmem
    have val : next m r = some p := by
      apply next_eq_of_best hpos (Finset.mem_range.mp hpm) hpu hpr
      intro z hz hzm hzu hpr
      have zm : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzm,by omega,hzu,hpr⟩
      exact (S.le_max' z zm).not_gt hz
    change next m r = some y at h
    have yp : y=p := Option.some.inj (h.symm.trans val)
    intro z hz hzm hzu hpr
    have zm : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzm,by omega,hzu,hpr⟩
    have le : z ≤ p := S.le_max' z zm
    omega
  · rintro ⟨hy,hm,hu,hp,hmax⟩;exact next_eq_of_best hy hm hu hp hmax

private def sameSums (b m d : ℕ) := ∀ t : ℕ, 2*b ≤ t → t ≤ 2*m →
    (t.Prime ↔ (t+2*d).Prime)

lemma last_shift (r : List ℕ) (d : ℕ) (hne : r ≠ []) :
    (r.map (·+d)).getLast! = r.getLast!+d := by
  rw [List.getLast!_eq_getLast?_getD,List.getLast!_eq_getLast?_getD,List.getLast?_map,List.getLast?_eq_some_getLast hne];rfl

theorem shift_step {m b y d : ℕ} {r : List ℕ} (pat : sameSums b m d)
    (ne : r ≠ []) (lastLo : b ≤ r.getLast!) (lastHi : r.getLast! ≤ m)
    (ylo : b ≤ y) (hy : next m r = some y) :
    next (m+d) (r.map (·+d)) = some (y+d) := by
  obtain ⟨positive,ym,unused,pr,best⟩:=next_criterion.mp hy
  have ls:=last_shift r d ne
  apply next_criterion.mpr
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · intro h;obtain ⟨a,ha,eq⟩:=List.mem_map.mp h
    have : a=y := Nat.add_right_cancel eq;exact unused (this ▸ ha)
  · rw [ls,show (y+d)+(r.getLast!+d)=y+r.getLast!+2*d by omega]
    exact (pat _ (by omega) (by omega)).mp pr
  · intro z hz hzm hzu hp
    let a:=z-d
    have ad : a+d=z := by dsimp [a];omega
    have hya : y < a := by omega
    have hm : a < m := by omega
    have au : a ∉ r := fun ha => hzu (List.mem_map.mpr ⟨a,ha,ad⟩)
    apply best a hya hm au
    apply (pat (a+r.getLast!) (by omega) (by omega)).mpr
    rwa [ls,show z+(r.getLast!+d)=a+r.getLast!+2*d by omega] at hp

private def trace (m b : ℕ) (r : List ℕ) : List ℕ → Prop
  | [] => True
  | x::xs => b ≤ x ∧ next m r = some x ∧ trace m b (r++[x]) xs

theorem shift_trace {m b d : ℕ} (pat : sameSums b m d) (xs : List ℕ) {r : List ℕ}
    (ne : r ≠ []) (lo : b ≤ r.getLast!) (hi : r.getLast! ≤ m) (h : trace m b r xs) :
    trace (m+d) (b+d) (r.map (·+d)) (xs.map (·+d)) := by
  induction xs generalizing r with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨xl,nx,rest⟩:=h
    refine ⟨Nat.add_le_add_right xl d,shift_step pat ne lo hi xl nx,?_⟩
    have nxh:=next_bound nx
    have hrest := ih (r:=r++[x]) (by simp) (by simpa using xl) (by simpa using nxh.2.le) rest
    simpa [List.map_append] using hrest

theorem trace_build {m b : ℕ} (xs : List ℕ) (r : List ℕ) (h : trace m b r xs) :
    build m xs.length r = r++xs := by
  induction xs generalizing r with
  | nil => simp [build]
  | cons x xs ih =>
    obtain ⟨_,nx,rest⟩:=h
    simpa [build,nx,List.append_assoc] using ih (r++[x]) rest

/-- A verified prefix can be used at any translate having the same primality
pattern on the small interval of relevant pair sums. -/
theorem translated_prefix {m b d : ℕ} (lo : b ≤ m) (pat : sameSums b m d)
    (xs : List ℕ) (h : trace m b [m] xs) :
    build (m+d) xs.length [m+d] = [m+d] ++ xs.map (·+d) := by
  have hh := shift_trace pat xs (r:=[m]) (by simp) (by simpa using lo) (by simp) h
  simpa using trace_build (xs.map (·+d)) ([m].map (·+d)) hh
end SolverB.PrimeRows

namespace SolverB.PrimeRows
set_option maxRecDepth 100000 in
theorem seed63 : Complete 63 := by unfold Complete;decide +kernel
end SolverB.PrimeRows

namespace SolverB.PrimeRows
open OMA.S_oeis_a088643

lemma top_splice {m : ℕ} (hm : 3 ≤ m) (hp : (2*m-1).Prime) : Splice m (m-1) := by
  have h : next m [m] = some (m-1) := by
    apply next_criterion.mpr
    refine ⟨by omega,by omega,by simp;omega,?_,?_⟩
    · change (m-1+m).Prime
      rwa [show m-1+m=2*m-1 by omega]
    · intro z hz hzm;omega
  refine ⟨by omega,by omega,[m],?_,?_⟩
  · rw [show m-(m-1)=1 by omega]
    simp [build,h]
  · ext x;simp;omega

private def Origin (b : ℕ) := ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ ¬(2*m-1).Prime ∧ Desc m b

private def EvenSeeds := ∀ b : ℕ, 16 < b → Even b → ¬(2*b-1).Prime → Terminal b → Complete b
private def OddSeeds := ∀ b : ℕ, 16 < b → b ≠ 63 → Odd b → ¬(2*b-1).Prime →
    Terminal b → Origin b → Complete b

theorem from_seeds (he : EvenSeeds) (ho : OddSeeds) {m : ℕ} (hm : 2 ≤ m)
    (em : Even m) (pm : ¬(2*m-1).Prime) : Complete m := by
  obtain ⟨b,path,ending⟩:=terminal_exists m
  apply (descend path).mpr
  have pos := descend_pos (by omega : 1 ≤ m) path
  by_cases hs : b ≤ 16
  · exact small ⟨b,by omega⟩ pos
  by_cases eq : b=63
  · simpa only [eq] using seed63
  have bad : ¬(2*b-1).Prime := fun h => ending ⟨b-1,top_splice (by omega) h⟩
  rcases Nat.even_or_odd b with ev | od
  · exact he b (by omega) ev bad ending
  · exact ho b (by omega) eq od bad ending ⟨m,hm,em,pm,path⟩

end SolverB.PrimeRows

namespace OMA.R_oeis_a088643_R1_H1_R2
open SolverB.PrimeRows

/-- An even initial row whose greedy path never reaches a smaller row through
a proper consecutive top prefix. Completed small starting values are removed. -/
def H1 : Prop := ∀ b : ℕ, 16 < b → Even b → ¬(2*b-1).Prime →
  Terminal b → Complete b

/-- An odd row with no such prefix only matters if a requested even row reaches
it through a chain of prefix replays. Row 63 is discharged directly. -/
def H2 : Prop := ∀ b : ℕ, 16 < b → b ≠ 63 → Odd b → ¬(2*b-1).Prime →
  Terminal b → Origin b → Complete b

/-- Neither residual problem asserts completion of any unrelated odd row. -/
theorem necessary (h : OMA.R_oeis_a088643_R1.H1) : H1 ∧ H2 := by
  have allEven (m : ℕ) (hm : 2 ≤ m) (ev : Even m) (np : ¬(2*m-1).Prime) : Complete m := by
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    apply h n (by omega) _ ev
    simpa only [show 2*(n+1)-1=2*n+1 by omega] using np
  constructor
  · intro b hb ev np _;exact allEven b (by omega) ev np
  · intro b _ _ _ _ _ origin
    obtain ⟨m,hm,ev,np,path⟩:=origin
    exact (descend path).mp (allEven m hm ev np)

theorem main : H1 → H2 → OMA.R_oeis_a088643_R1.H1 := by
  intro he ho n hn hp ev
  apply from_seeds he ho (by omega : 2 ≤ n+1) ev
  simpa only [show 2*(n+1)-1=2*n+1 by omega] using hp
end OMA.R_oeis_a088643_R1_H1_R2

