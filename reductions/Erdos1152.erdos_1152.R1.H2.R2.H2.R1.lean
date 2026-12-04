import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R2
import Mathlib

/-!
# Finite witnesses for interpolation failure

Credit: @ordinarybob

A positive-measure test set contains a positive compact subset avoiding every
row of nodes. H1 asks only for arbitrarily late rows on which no interpolant
is uniformly close on such a subset. The endpoints and sign changes in the
assigned statement are recovered here.

H2 is proved in this file. For degree k, Helly's theorem in k+1 real
dimensions reduces uniform infeasibility to k+2 test points. To handle an
infinite test set, use values at k+1 anchors as coordinates. The anchor
constraints give a compact box. Finite Helly and the finite intersection
property then apply to the closed slabs for all test points.

At k+2 distinct points t_i put d_i = product_{j != i}(t_i-t_j) and
c_i = 1/(w_i*d_i). The minimum possible maximum weighted error is
|sum g_i/d_i| / sum |c_i|. The leading Lagrange coefficient gives the lower
bound. Subtract the signed extremal error from the data and interpolate;
its leading coefficient vanishes, proving attainment in degree k. At adjacent
ordered points d_i*d_{i+1}<0. Hence the extremal errors have opposing signs.

Qiyuan Gu, Theorem 1, https://hexagonmath.org/2612.00277v1 (December 2026)
claims almost-everywhere unbounded limsup for every admissible sequence.
Its conclusion implies H1 by obstruction_of_unbounded. On [-1,1] the error
and the interpolant differ by the bounded continuous target. One can extend
that target to the real line by constant continuation at the endpoints.
The analytical assertion in this experimental preprint is not proved here.
The finite obstruction and oscillation theorems below are unconditional.
-/

namespace OMA.R_Erdos1152_erdos_1152_R1_H2_R2_H2_R1
open Polynomial Filter MeasureTheory Finset
open scoped Topology Classical

def H1 : Prop :=
  ∀ s : ℕ → Finset ℝ, (∀ n,(s n).card=n) →
    (∀ n,∀ x ∈ s n,x ∈ Set.Icc (-1:ℝ) 1) →
    ∀ k : ℕ → ℕ, Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 0) →
      ∃ f : ℝ → ℝ, Continuous f ∧ ∀ T : Set ℝ, IsCompact T →
        T ⊆ Set.Icc (-1:ℝ) 1 → volume T ≠ 0 → (∀ n,∀ x∈T,x∉s n) →
        ∃ e : ℝ,0<e ∧ ∀ N : ℕ,∃ n≥N,∀ r : ℝ[X], r.natDegree≤n+k n →
          (∀ x∈s n,r.eval x=f x) → ∃ x∈T,e < |f x-r.eval x|

def H2 : Prop :=
  ∀ T : Set ℝ, T.Infinite → ∀ w g : ℝ → ℝ,(∀ x∈T,0<w x) →
    ∀ (k : ℕ) (e : ℝ), 0≤e →
      (∀ q : ℝ[X],q.natDegree≤k → ∃ x : T,e < |w x*(g x-q.eval (x:ℝ))|) →
      ∃ q : ℝ[X],q.natDegree≤k ∧ ∃ t : Fin (k+2) → ℝ,
        StrictMono t ∧ (∀ i,t i∈T) ∧ (∀ i,e < |w (t i)*(g (t i)-q.eval (t i))|) ∧
        ∀ i : Fin (k+1),
          (w (t i.castSucc)*(g (t i.castSucc)-q.eval (t i.castSucc)))*
          (w (t i.succ)*(g (t i.succ)-q.eval (t i.succ)))<0

lemma compact_tests (s : ℕ → Finset ℝ) (K : Set ℝ) (meas : MeasurableSet K) (pos : volume K ≠ 0) :
    ∃ T : Set ℝ, T ⊆ K ∧ IsCompact T ∧ volume T ≠ 0 ∧ T.Infinite ∧
      ∀ n, ∀ x ∈ T, x ∉ s n := by
  classical
  let D := ⋃ n, (s n:Set ℝ)
  have cnt : D.Countable := Set.countable_iUnion (fun n => (s n).finite_toSet.countable)
  have zero : volume D=0 := cnt.measure_zero volume
  have good := meas.diff cnt.measurableSet
  have nonzero : volume (K \ D)≠0 := by rwa [measure_sdiff_null zero]
  obtain ⟨T,sub,comp,p⟩ := (Measure.InnerRegular.innerRegular (μ:=volume)) good 0 (pos_iff_ne_zero.mpr nonzero)
  refine ⟨T,sub.trans Set.sdiff_subset,comp,p.ne',?_,?_⟩
  · intro finite; exact p.ne' (finite.countable.measure_zero volume)
  · intro n x hx mem; exact (sub hx).2 (Set.mem_iUnion.mpr ⟨n,mem⟩)

lemma base_interpolant (s : Finset ℝ) (f : ℝ → ℝ) :
    ∃ r : ℝ[X], r.natDegree ≤ s.card ∧ ∀ x ∈ s, r.eval x=f x := by
  classical
  refine ⟨Lagrange.interpolate s id f,?_,?_⟩
  · exact natDegree_le_of_degree_le (Lagrange.degree_interpolate_lt f (Set.injOn_id (s:Set ℝ))).le
  · intro x hx; exact Lagrange.eval_interpolate_at_node f (Set.injOn_id (s:Set ℝ)) hx

lemma obstruction_on_test (s : ℕ → Finset ℝ) (k : ℕ → ℕ) (f : ℝ → ℝ)
    (card : ∀ n, (s n).card=n)
    (unbounded : ∀ p : ℕ → ℝ[X], (∀ n, (p n).natDegree ≤ n+k n) →
      (∀ n, ∀ x ∈ s n, (p n).eval x=f x) →
      ∀ᵐ x ∂volume.restrict (Set.Icc (-1:ℝ) 1), ∀ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, M < |f x-(p n).eval x|)
    (T : Set ℝ) (meas : MeasurableSet T) (subset : T ⊆ Set.Icc (-1:ℝ) 1) (pos : volume T ≠ 0)
    (M : ℝ) (N : ℕ) :
    ∃ n ≥ N, ∀ r : ℝ[X], r.natDegree ≤ n+k n → (∀ x ∈ s n, r.eval x=f x) →
        ∃ x ∈ T, M < |f x-r.eval x| := by
  classical
  by_contra! h
  have chooseRow (n : ℕ) : ∃ r : ℝ[X], r.natDegree ≤ n+k n ∧
      (∀ x ∈ s n, r.eval x=f x) ∧ (N ≤ n → ∀ x ∈ T, |f x-r.eval x| ≤ M) := by
    by_cases late : N ≤ n
    · obtain ⟨r,deg,inter,small⟩ := h n late
      exact ⟨r,deg,inter,fun _ => small⟩
    · obtain ⟨r,deg,inter⟩ := base_interpolant (s n) f
      rw [card n] at deg; exact ⟨r,by omega,inter,fun hn => False.elim (late hn)⟩
  choose p deg inter small using chooseRow
  have pos' : (volume.restrict (Set.Icc (-1:ℝ) 1)) T ≠ 0 := by
    rw [Measure.restrict_apply meas,Set.inter_eq_left.mpr subset]; exact pos
  obtain ⟨x,hx,blow⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos' (ae_restrict_of_ae (unbounded p deg inter))
  obtain ⟨n,hn,big⟩ := blow M N
  exact big.not_ge (small n hn x hx)

lemma weighted_error (f l q W : ℝ) (nz : W ≠ 0) :
    let h := |W| * ((f-l)/W-q)
    |h|=|f-(l+W*q)| ∧ (f-(l+W*q))*W=h*|W| := by
  dsimp only
  have e : f-(l+W*q) = W*((f-l)/W-q) := by field_simp; ring
  rw [e,abs_mul,abs_mul,abs_abs]
  constructor
  · rfl
  · have h := sq_abs W; nlinarith only [congrArg (fun z => z*((f-l)/W-q)) h]

lemma nodal_degree (s : Finset ℝ) : (∏ y ∈ s,(X-C y : ℝ[X])).natDegree ≤ s.card := by
  simpa using (Polynomial.natDegree_prod_le s (fun y : ℝ => (X-C y : ℝ[X])))

lemma barycentric_annihilation {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    (hx : Set.InjOn x (S:Set ι)) (k : ℕ) (size : S.card=k+2) (q : ℝ[X]) (degree : q.natDegree ≤ k) :
    (∑ i ∈ S, q.eval (x i) / ∏ j ∈ S.erase i,(x i-x j))=0 := by
  have d : q.degree < (S.card:WithBot ℕ) := q.degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : q.natDegree<S.card))
  rw [←Lagrange.coeff_eq_sum hx d, coeff_eq_zero_of_natDegree_lt (by omega)]

lemma weighted_barycentric_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (x w g : ι → ℝ)
    (hx : Set.InjOn x (S:Set ι)) (hw : ∀ i ∈ S, w i≠0)
    (k : ℕ) (size : S.card=k+2) (q : ℝ[X]) (degree : q.natDegree ≤ k) (e : ℝ)
    (close : ∀ i ∈ S, |w i*(g i-q.eval (x i))| ≤ e) :
    |∑ i ∈ S, g i / ∏ j ∈ S.erase i,(x i-x j)| ≤
      e*∑ i ∈ S, |(w i*(∏ j ∈ S.erase i,(x i-x j)))⁻¹| := by
  let d := fun i => ∏ j ∈ S.erase i,(x i-x j)
  have zero : (∑ i ∈ S,q.eval (x i)/d i)=0 := barycentric_annihilation S x hx k size q degree
  have iden : (∑ i ∈ S,g i/d i) =
      ∑ i ∈ S,(w i*(g i-q.eval (x i)))*(w i*d i)⁻¹ := by
    rw [←sub_zero (∑ i ∈ S,g i/d i),←zero,←Finset.sum_sub_distrib]
    apply sum_congr rfl; intro i hi
    have nz := hw i hi
    rw [mul_inv_rev,div_eq_mul_inv,div_eq_mul_inv]
    calc
      _ = (g i-q.eval (x i))*(d i)⁻¹ := by ring
      _ = (w i*(g i-q.eval (x i)))*((d i)⁻¹*(w i)⁻¹) := by field_simp
  change |∑ i ∈ S,g i/d i| ≤ e*∑ i ∈ S,|(w i*d i)⁻¹|
  rw [iden,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi; rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (close i hi) (abs_nonneg _)

lemma zero_moment_interpolation {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (x y : ι → ℝ) (hx : Set.InjOn x (S:Set ι)) (k : ℕ) (size : S.card=k+2)
    (moment : ∑ i ∈ S,y i / ∏ j ∈ S.erase i,(x i-x j)=0) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧ ∀ i∈S,q.eval (x i)=y i := by
  classical
  let q := Lagrange.interpolate S x y
  have val (i : ι) (hi : i∈S) : q.eval (x i)=y i := Lagrange.eval_interpolate_at_node y hx hi
  have deg : q.degree < (S.card:WithBot ℕ) := Lagrange.degree_interpolate_lt y hx
  have z : q.coeff (S.card-1)=0 := by
    rw [Lagrange.coeff_eq_sum hx deg,←moment]
    exact sum_congr rfl (fun i hi => by rw [val i hi])
  refine ⟨q,?_,val⟩
  by_contra! big
  have nz : q ≠ 0 := by intro eq; rw [eq,natDegree_zero] at big; omega
  rw [degree_eq_natDegree nz] at deg
  have dt : q.natDegree < S.card := by exact_mod_cast deg
  have eq : S.card-1=q.natDegree := by omega
  rw [eq,coeff_natDegree] at z
  exact nz (leadingCoeff_eq_zero.mp z)

lemma exact_finite_minimax {ι : Type*} [DecidableEq ι] (S : Finset ι) (x w g : ι → ℝ)
    (hx : Set.InjOn x (S:Set ι)) (hw : ∀ i∈S,w i≠0) (k : ℕ) (size : S.card=k+2) :
    let d := fun i => ∏ j ∈ S.erase i,(x i-x j)
    let c := fun i => (w i*d i)⁻¹
    let rho := (∑ i ∈ S,g i/d i)/(∑ i ∈ S,|c i|)
    ∃ q : ℝ[X], q.natDegree ≤ k ∧ ∀ i∈S,
      w i*(g i-q.eval (x i))=rho*(if c i<0 then -1 else 1) := by
  classical
  dsimp only
  let d := fun i => ∏ j ∈ S.erase i,(x i-x j)
  let c := fun i => (w i*d i)⁻¹
  let sg := fun i => if c i<0 then (-1:ℝ) else 1
  let A := ∑ i ∈ S,g i/d i
  let B := ∑ i ∈ S,|c i|
  have dn (i : ι) (hi : i∈S) : d i ≠ 0 := by
    apply prod_ne_zero_iff.mpr; intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact sub_ne_zero.mpr (fun eq => ne (hx mem hi eq.symm))
  have bp : 0<B := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<S.card)
    have cp : 0 < |c i| := abs_pos.mpr (inv_ne_zero (mul_ne_zero (hw i hi) (dn i hi)))
    exact cp.trans_le (Finset.single_le_sum (f:=fun j => |c j|) (fun j _ => abs_nonneg _) hi)
  let rho := A/B
  let y := fun i => g i-rho*sg i/w i
  have sc (i : ι) : sg i*c i=|c i| := by
    dsimp only [sg]; split_ifs with h
    · simp [abs_of_neg h]
    · simp [abs_of_nonneg (le_of_not_gt h)]
  have moment : ∑ i ∈ S,y i/d i=0 := by
    have line (i : ι) : y i/d i=g i/d i-rho*|c i| := by
      rw [←sc i]; simp only [y,c,div_eq_mul_inv,mul_inv_rev]; ring
    simp_rw [line]; rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    change A-(A/B)*B=0; rw [div_mul_cancel₀ A bp.ne',sub_self]
  obtain ⟨q,dq,ev⟩ := zero_moment_interpolation S x y hx k size moment
  refine ⟨q,dq,?_⟩
  intro i hi
  change w i*(g i-q.eval (x i))=rho*sg i
  rw [ev i hi]; dsimp only [y]
  field_simp [hw i hi]; ring

lemma finite_error_obstruction (T : Set ℝ) (infinite : T.Infinite) (w g : ℝ → ℝ)
    (pos : ∀ x∈T,0<w x) (k : ℕ) (e : ℝ)
    (hard : ∀ q : ℝ[X], q.natDegree ≤ k → ∃ x : T, e < |w x*(g x-q.eval (x:ℝ))|) :
    ∃ S : Finset T,S.card=k+2 ∧ ∀ q : ℝ[X], q.natDegree ≤ k →
      ∃ x ∈ S,e < |w x*(g x-q.eval (x:ℝ))| := by
  classical
  let : Infinite T := infinite.to_subtype
  let A : Fin (k+1) → T := fun i => Infinite.natEmbedding T i.val
  let v : Fin (k+1) → ℝ := fun i => (A i : ℝ)
  have inj : Function.Injective v := Subtype.val_injective.comp ((Infinite.natEmbedding T).injective.comp Fin.val_injective)
  let L := Lagrange.interpolate Finset.univ v
  let E (x : T) : (Fin (k+1) → ℝ) →ₗ[ℝ] ℝ := (Polynomial.leval (x:ℝ)).comp L
  let lo := fun x : T => g x-e/w x
  let hi := fun x : T => g x+e/w x
  let F := fun x : T => (E x) ⁻¹' Set.Icc (lo x) (hi x)
  have cv (x : T) : Convex ℝ (F x) := (convex_Icc _ _).linear_preimage (E x)
  have cl (x : T) : IsClosed (F x) := isClosed_Icc.preimage (E x).continuous_of_finiteDimensional
  have iff (x : T) (z : ℝ) : z∈Set.Icc (lo x) (hi x) ↔ |w x*(g x-z)|≤e := by
    have h := pos x x.property
    have id : e/w x*w x=e := div_mul_cancel₀ _ h.ne'
    change g x-e/w x ≤ z ∧ z ≤ g x+e/w x ↔ _
    rw [abs_le]; constructor
    · rintro ⟨a,b⟩; constructor
      · nlinarith only [id,mul_le_mul_of_nonneg_right b h.le]
      · nlinarith only [id,mul_le_mul_of_nonneg_right a h.le]
    · rintro ⟨a,b⟩; constructor
      · apply le_of_mul_le_mul_right _ h; nlinarith only [b,id]
      · apply le_of_mul_le_mul_right _ h; nlinarith only [a,id]
  by_contra! fail
  have finiteOK (I : Finset T) : (⋂ x ∈ I,F x).Nonempty := by
    apply Convex.helly_theorem' (𝕜 := ℝ) (fun x _ => cv x)
    intro J _ bound
    rw [Module.finrank_fin_fun] at bound
    obtain ⟨S,sub,size⟩ := Infinite.exists_superset_card_eq J (k+2) bound
    obtain ⟨q,dq,fits⟩ := fail S size
    let u := fun i => q.eval (v i)
    have deg : q.degree < (((Finset.univ : Finset (Fin (k+1))).card):WithBot ℕ) := by
      apply q.degree_le_natDegree.trans_lt
      exact_mod_cast (by simpa using (Nat.lt_succ_of_le dq) : q.natDegree < (Finset.univ : Finset (Fin (k+1))).card)
    have eq : q=L u := Lagrange.eq_interpolate inj.injOn deg
    refine ⟨u,Set.mem_iInter₂.mpr ?_⟩
    intro x hx
    change (L u).eval (x:ℝ)∈Set.Icc (lo x) (hi x)
    rw [←eq,iff]; exact fits x (sub hx)
  let B : Set (Fin (k+1) → ℝ) := Set.Icc (fun i => lo (A i)) (fun i => hi (A i))
  have bc : IsCompact B := isCompact_Icc
  have fp (I : Finset T) : (B ∩ ⋂ x ∈ I,F x).Nonempty := by
    obtain ⟨u,hu⟩ := finiteOK (I ∪ Finset.univ.image A)
    have all := Set.mem_iInter₂.mp hu
    refine ⟨u,⟨?_,Set.mem_iInter₂.mpr (fun x hx => all x (Finset.mem_union_left _ hx))⟩⟩
    have anchors (i : Fin (k+1)) : u i∈Set.Icc (lo (A i)) (hi (A i)) := by
      have ha := all (A i) (Finset.mem_union_right _ (Finset.mem_image_of_mem A (Finset.mem_univ i)))
      change (L u).eval (v i)∈Set.Icc _ _ at ha
      simpa only [L,Lagrange.eval_interpolate_at_node u inj.injOn (Finset.mem_univ i)] using ha
    exact ⟨fun i => (anchors i).1,fun i => (anchors i).2⟩
  obtain ⟨u,_,all⟩ := bc.inter_iInter_nonempty F cl fp
  have deg := Lagrange.degree_interpolate_lt u (s:=Finset.univ) inj.injOn
  have dl : (L u).natDegree≤k := by
    by_cases z : L u=0
    · simp [z]
    · change (L u).degree < ↑((Finset.univ : Finset (Fin (k+1))).card) at deg
      rw [degree_eq_natDegree z] at deg
      exact Nat.le_of_lt_succ (by exact_mod_cast (by simpa using deg : ((L u).natDegree:WithBot ℕ)<↑(k+1)))
  obtain ⟨x,bad⟩ := hard (L u) dl
  exact bad.not_ge ((iff x _).mp (Set.mem_iInter.mp all x))

lemma adjacent_nodal_product {k : ℕ} (x : Fin (k+2) → ℝ) (mono : StrictMono x) (i : Fin (k+1)) :
    let d := fun h : Fin (k+2) => ∏ j ∈ Finset.univ.erase h,(x h-x j)
    d i.castSucc * d i.succ < 0 := by
  classical
  dsimp only
  let a := i.castSucc
  let b := i.succ
  let U : Finset (Fin (k+2)) := Finset.univ
  let R := (U.erase a).erase b
  have ab : a < b := Fin.castSucc_lt_succ
  have xa := mono ab
  have hb : b∈U.erase a := mem_erase.mpr ⟨ab.ne',mem_univ _⟩
  have ha : a∈U.erase b := mem_erase.mpr ⟨ab.ne,mem_univ _⟩
  have e1 := (mul_prod_erase (U.erase a) (fun j => x a-x j) hb).symm
  have e2 := (mul_prod_erase (U.erase b) (fun j => x b-x j) ha).symm
  have exch : (U.erase b).erase a=(U.erase a).erase b := by ext j; simp only [mem_erase]; tauto
  rw [exch] at e2
  have pp : 0 < ∏ j ∈ R,((x a-x j)*(x b-x j)) := by
    apply prod_pos; intro j hj
    obtain ⟨nb,rest⟩ := mem_erase.mp hj
    have na := (mem_erase.mp rest).1
    by_cases h : j<a
    · exact mul_pos (sub_pos.mpr (mono h)) (sub_pos.mpr (mono (h.trans ab)))
    · have h' : b<j := by
        have l : a<j := lt_of_le_of_ne (le_of_not_gt h) na.symm
        have ge : b≤j := by change i.val+1 ≤ j.val; exact l
        exact lt_of_le_of_ne ge nb.symm
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (mono (ab.trans h'))) (sub_neg.mpr (mono h'))
  change (∏ j ∈ U.erase a,(x a-x j))*(∏ j ∈ U.erase b,(x b-x j))<0
  rw [e1,e2]
  change ((x a-x b)*∏ j ∈ R,(x a-x j))*((x b-x a)*∏ j ∈ R,(x b-x j))<0
  calc
    _ = ((x a-x b)*(x b-x a))*(∏ j ∈ R,((x a-x j)*(x b-x j))) := by rw [Finset.prod_mul_distrib]; ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr xa) (sub_pos.mpr xa)) pp

lemma finite_alternating_witness (T : Set ℝ) (w g : ℝ → ℝ) (pos : ∀ x∈T,0<w x)
    (k : ℕ) (e : ℝ) (ep : 0≤e) (S : Finset T) (size : S.card=k+2)
    (hard : ∀ q : ℝ[X], q.natDegree ≤ k → ∃ x ∈ S,e < |w x*(g x-q.eval (x:ℝ))|) :
    ∃ q : ℝ[X],q.natDegree ≤ k ∧ ∃ t : Fin (k+2) → ℝ,
      StrictMono t ∧ (∀ i,t i∈T) ∧ (∀ i,e < |w (t i)*(g (t i)-q.eval (t i))|) ∧
      ∀ i : Fin (k+1),
        (w (t i.castSucc)*(g (t i.castSucc)-q.eval (t i.castSucc)))*
        (w (t i.succ)*(g (t i.succ)-q.eval (t i.succ)))<0 := by
  classical
  let h := S.orderIsoOfFin size
  let t := fun i : Fin (k+2) => (((h i).val : T) : ℝ)
  have mono : StrictMono t := fun _ _ lt => h.strictMono lt
  have mt (i : Fin (k+2)) : t i∈T := (h i).val.property
  let d := fun i : Fin (k+2) => ∏ j ∈ Finset.univ.erase i,(t i-t j)
  let c := fun i => (w (t i)*d i)⁻¹
  let rho := (∑ i,g (t i)/d i)/(∑ i,|c i|)
  let sg := fun i => if c i<0 then (-1:ℝ) else 1
  obtain ⟨q,dq,err⟩ := exact_finite_minimax Finset.univ t (w ∘ t) (g ∘ t) mono.injective.injOn
    (fun i _ => (pos _ (mt i)).ne') k (by simp)
  have eq (i : Fin (k+2)) : w (t i)*(g (t i)-q.eval (t i))=rho*sg i := err i (mem_univ _)
  have av (i : Fin (k+2)) : |w (t i)*(g (t i)-q.eval (t i))|=|rho| := by
    rw [eq,abs_mul]; dsimp only [sg]; split_ifs <;> simp
  obtain ⟨p,hp,bad⟩ := hard q dq
  let z := h.symm ⟨p,hp⟩
  have zp : t z=p := by simp [t,z]
  rw [←zp,av] at bad
  refine ⟨q,dq,t,mono,mt,(fun i => by rw [av]; exact bad),?_⟩
  intro i
  let a := i.castSucc
  let b := i.succ
  have dn : d a*d b<0 := adjacent_nodal_product t mono i
  have cp : c a*c b<0 := by
    change (w (t a)*d a)⁻¹*(w (t b)*d b)⁻¹ < 0
    rw [←mul_inv]; apply inv_lt_zero.mpr
    have neg := mul_neg_of_pos_of_neg (mul_pos (pos _ (mt a)) (pos _ (mt b))) dn
    convert neg using 1 <;> ring
  have rs : 0<rho^2 := sq_pos_of_ne_zero (abs_pos.mp (ep.trans_lt bad))
  change (w (t a)*(g (t a)-q.eval (t a)))*(w (t b)*(g (t b)-q.eval (t b)))<0
  rw [eq,eq]; dsimp only [sg]; split_ifs with ca cb cb
  · exact False.elim ((mul_pos_of_neg_of_neg ca cb).le.not_gt cp)
  · nlinarith only [rs]
  · nlinarith only [rs]
  · exact False.elim ((mul_nonneg (le_of_not_gt ca) (le_of_not_gt cb)).not_gt cp)

theorem proved_alternation : H2 := by
  intro T infinite w g pos k e ep hard
  obtain ⟨S,size,bad⟩ := finite_error_obstruction T infinite w g pos k e hard
  exact finite_alternating_witness T w g pos k e ep S size bad

theorem obstruction_of_unbounded (divergence :
  ∀ s : ℕ → Finset ℝ, (∀ n,(s n).card=n) →
    (∀ n,∀ x ∈ s n,x ∈ Set.Icc (-1:ℝ) 1) →
    ∀ k : ℕ → ℕ, Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 0) →
      ∃ f : ℝ → ℝ, Continuous f ∧ ∀ p : ℕ → ℝ[X], (∀ n,(p n).natDegree ≤ n+k n) →
        (∀ n,∀ x ∈ s n,(p n).eval x=f x) →
        ∀ᵐ x ∂volume.restrict (Set.Icc (-1:ℝ) 1), ∀ M : ℝ, ∀ N : ℕ,
          ∃ n ≥ N, M < |f x-(p n).eval x|) : H1 := by
  intro s card nodes k rate
  obtain ⟨f,cf,blow⟩ := divergence s card nodes k rate
  refine ⟨f,cf,?_⟩
  intro T comp subset nonzero _
  refine ⟨1,by norm_num,?_⟩
  exact obstruction_on_test s k f card blow T comp.measurableSet subset nonzero 1

theorem main : H1 → H2 → OMA.R_Erdos1152_erdos_1152_R1_H2_R2.H2 := by
  classical
  intro divergence alternation s card nodes k rate
  obtain ⟨f,cont,tests⟩ := divergence s card nodes k rate
  refine ⟨f,cont,?_⟩
  intro K mK inK posK
  obtain ⟨T,sub,compact,positive,infinite,off⟩ := compact_tests s K mK posK
  obtain ⟨eps,ep,rows⟩ := tests T compact (sub.trans inK) positive off
  refine ⟨eps,ep,?_⟩
  intro N
  obtain ⟨n,late,hard⟩ := rows N
  obtain ⟨l,dl,interp⟩ := base_interpolant (s n) f
  let W : ℝ[X] := ∏ y ∈ s n, (X-C y : ℝ[X])
  have val (x : ℝ) : W.eval x = ∏ y ∈ s n,(x-y) := by simp [W,Polynomial.eval_prod]
  have nz (x : ℝ) (hx : x∈T) : W.eval x ≠ 0 := by
    rw [val]; apply Finset.prod_ne_zero_iff.mpr
    intro y hy; apply sub_ne_zero.mpr; intro e; exact off n x hx (e ▸ hy)
  let g := fun x => (f x-l.eval x)/(W.eval x)
  let w := fun x => |W.eval x|
  have row (q : ℝ[X]) (dq : q.natDegree≤k n) :
      (l+W*q).natDegree≤n+k n ∧ (∀ x∈s n,(l+W*q).eval x=f x) := by
    have dr : (l+W*q).natDegree ≤ n+k n := by
      have dW : W.natDegree ≤ n := (nodal_degree (s n)).trans (card n).le
      have a : (W*q).natDegree ≤ W.natDegree+q.natDegree := natDegree_mul_le
      rw [card n] at dl
      exact (natDegree_add_le l (W*q)).trans (max_le (by omega) (a.trans (Nat.add_le_add dW dq)))
    have ir (x : ℝ) (hx : x∈s n) : (l+W*q).eval x=f x := by
      have nw : W.eval x=0 := by rw [val]; exact Finset.prod_eq_zero hx (sub_self x)
      simp [nw,interp x hx]
    exact ⟨dr,ir⟩
  have compare (q : ℝ[X]) (x : ℝ) (hx : x∈T) :
      |w x*(g x-q.eval x)|=|f x-(l+W*q).eval x| ∧
      (f x-(l+W*q).eval x)*W.eval x=(w x*(g x-q.eval x))*|W.eval x| := by
    simpa [w,g,eval_add,eval_mul] using weighted_error (f x) (l.eval x) (q.eval x) (W.eval x) (nz x hx)
  have whard (q : ℝ[X]) (dq : q.natDegree≤k n) : ∃ x : T,eps < |w x*(g x-q.eval (x:ℝ))| := by
    obtain ⟨dr,ir⟩ := row q dq
    obtain ⟨x,hx,hbad⟩ := hard (l+W*q) dr ir
    exact ⟨⟨x,hx⟩,(compare q x hx).1.symm ▸ hbad⟩
  obtain ⟨q,dq,t,mono,mem,large,flip⟩ := alternation T infinite w g
    (fun x hx => abs_pos.mpr (nz x hx)) (k n) eps ep.le whard
  let r := l+W*q
  obtain ⟨dr,ir⟩ := row q dq
  refine ⟨n,late,r,dr,ir,(fun i => t i.castSucc),(fun i => t i.succ),?_,?_,?_⟩
  · intro i; apply mono; exact Fin.castSucc_lt_succ
  · intro i j hij; exact mono.monotone (by change i.val+1 ≤ j.val; exact hij)
  · dsimp only
    intro i
    let a := t i.castSucc
    let b := t i.succ
    have ma := mem i.castSucc
    have mb := mem i.succ
    have ea : eps < |f a-r.eval a| := by rw [←(compare q a ma).1]; exact large i.castSucc
    have eb : eps < |f b-r.eval b| := by rw [←(compare q b mb).1]; exact large i.succ
    refine ⟨sub ma,sub mb,ea,eb,?_⟩
    change ((f a-r.eval a)*(∏ y ∈ s n,(a-y)))*((f b-r.eval b)*(∏ y ∈ s n,(b-y)))<0
    rw [←val a,←val b,(compare q a ma).2,(compare q b mb).2]
    have neg := flip i
    have apos := abs_pos.mpr (nz a ma)
    have bpos := abs_pos.mpr (nz b mb)
    change (w a*(g a-q.eval a))*(w b*(g b-q.eval b)) < 0 at neg
    calc
      _ = ((w a*(g a-q.eval a))*(w b*(g b-q.eval b)))*(|W.eval a| * |W.eval b|) := by ring
      _ < 0 := mul_neg_of_neg_of_pos neg (mul_pos apos bpos)

theorem from_uniform_obstruction (h : H1) : OMA.R_Erdos1152_erdos_1152_R1_H2_R2.H2 :=
  main h proved_alternation

end OMA.R_Erdos1152_erdos_1152_R1_H2_R2_H2_R1
