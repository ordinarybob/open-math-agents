import OMAReductions.R_OeisA115257_conjecture_R2
import Mathlib

-- Credit: @ordinarybob
/-!
Let B(k) be the central binomial coefficient. Log-convexity gives strict positivity on the real line for all even sections. The rational root theorem and two-step Horner bounds exclude rational roots in every degree at least two. Lucas' theorem gives exact finite-field product identities across complete base-p digit blocks. In degrees formed by iterating m ↦ 17m + 8 from 3 there is no linear factor modulo 17. In degrees formed by iterating m ↦ 5m + 2 from zero the polynomial modulo 5 is a pure power of the irreducible quadratic X² + 4X + 1. Every divisor there has even degree.

For a polynomial without real roots, complex conjugation fixes no root of its squarefree part. Chebotarev realizes its cycle type at an unramified prime away from the leading coefficient and discriminant. All nonconstant irreducible factors there have degree two, including when the original polynomial has repeated factors. H1 isolates this general specialization theorem. H2 and H3 record precisely the remaining parity cases.
-/

namespace OMA.R_OeisA115257_conjecture_R2_H1_R1
open Polynomial Finset

section
variable {fam : ℕ → ℤ[X]} (hdef : ∀ n : ℕ, fam n = (fun n : ℕ => ∑ i∈Finset.range (n+1),C ((Nat.centralBinom (n-i):ℤ)^2)*(X:ℤ[X])^i) n)

include hdef in
lemma fam_zero : fam 0=1 := by rw [hdef]; simp [Nat.centralBinom]
include hdef in
lemma fam_succ (n : ℕ) : fam (n+1)=X*fam n + C ((Nat.centralBinom (n+1):ℤ)^2) := by
  rw [hdef (n+1),hdef n]
  dsimp only
  rw [sum_range_succ']
  simp only [pow_zero,mul_one,Nat.sub_zero,mul_sum,Nat.add_sub_add_right]
  congr 1; apply sum_congr rfl; intro i hi; rw [pow_succ]; ring

lemma nat_ratio (n : ℕ) :
    (n+1)*Nat.centralBinom (n+1)=(4*n+2)*Nat.centralBinom n := by
  rw [Nat.succ_mul_centralBinom_succ]; ring

lemma real_ratio (n : ℕ) :
    ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ)=(4*(n:ℝ)+2)*(Nat.centralBinom n:ℝ) := by
  exact_mod_cast nat_ratio n

lemma central_log_convex (n : ℕ) :
    (Nat.centralBinom (n+1):ℝ)^2 ≤ (Nat.centralBinom n:ℝ)*(Nat.centralBinom (n+2):ℝ) := by
  let a : ℝ := Nat.centralBinom n
  let b : ℝ := Nat.centralBinom (n+1)
  let c : ℝ := Nat.centralBinom (n+2)
  have h1 : ((n:ℝ)+1)*b=(4*(n:ℝ)+2)*a := real_ratio n
  have h2 : ((n:ℝ)+2)*c=(4*(n:ℝ)+6)*b := by
    have z := real_ratio (n+1); push_cast at z; dsimp only [b,c]; linarith only [z]
  have ident : ((n:ℝ)+1)*(n+2)*(a*c-b^2)=2*a*b := by
    linear_combination (a*((n:ℝ)+1))*h2-(b*((n:ℝ)+2))*h1
  have pa : 0≤a := by dsimp [a]; positivity
  have pb : 0≤b := by dsimp [b]; positivity
  have pp : 0<((n:ℝ)+1)*(n+2) := by positivity
  have nn : 0≤((n:ℝ)+1)*(n+2)*(a*c-b^2) := by rw [ident]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right nn pp)

lemma central_growth_upper (n : ℕ) :
    (Nat.centralBinom (n+1))^2 < 16*(Nat.centralBinom n)^2 := by
  have e := nat_ratio n
  have pos := Nat.centralBinom_pos n
  have lt : Nat.centralBinom (n+1)<4*Nat.centralBinom n := by
    apply lt_of_mul_lt_mul_left (a:=n+1)
    · rw [e]; nlinarith only [pos]
    · omega
  nlinarith only [Nat.mul_self_lt_mul_self_iff.mpr lt]

lemma central_growth_lower (n : ℕ) (hn : 15≤n) :
    15*(Nat.centralBinom n)^2 < (Nat.centralBinom (n+1))^2 := by
  have h := nat_ratio n
  have k : 15*(n+1)^2<(4*n+2)^2 := by nlinarith only [Nat.mul_le_mul hn hn,Nat.mul_le_mul_right n hn,hn]
  have pos := Nat.centralBinom_pos n
  have e := congrArg (fun z : ℕ => z^2) h
  simp only [mul_pow] at e
  have z := Nat.mul_lt_mul_of_pos_right k (pow_pos pos 2)
  rw [←e] at z
  apply lt_of_mul_lt_mul_left (a:=(n+1)^2)
  · nlinarith only [z]
  · positivity

include hdef in
lemma positive_even (m : ℕ) (x : ℝ) : 0 < (fam (2*m)).eval₂ (Int.castRingHom ℝ) x := by
  have bound (j : ℕ) : (Nat.centralBinom (2*j):ℝ)^2+x^(2*j) ≤
      2*(fam (2*j)).eval₂ (Int.castRingHom ℝ) x := by
    induction j with
    | zero => norm_num [(fam_zero hdef),Nat.centralBinom]
    | succ j ih =>
      let n := 2*j
      let a : ℝ := Nat.centralBinom n
      let b : ℝ := Nat.centralBinom (n+1)
      let c : ℝ := Nat.centralBinom (n+2)
      have gap : b^2≤a*c := central_log_convex n
      have quad : 0≤a^2*x^2+2*b^2*x+c^2 := by
        rcases le_or_gt 0 x with hx|hx
        · positivity
        · nlinarith only [sq_nonneg (a*x+c),mul_nonneg (sub_nonneg.mpr gap) (neg_nonneg.mpr hx.le)]
      have hh := mul_le_mul_of_nonneg_right ih (sq_nonneg x)
      have ex : 2*(j+1)=n+2 := by dsimp [n]; omega
      rw [ex,show n+2=(n+1)+1 by rfl,(fam_succ hdef),(fam_succ hdef) n]
      simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_natCast,eval₂_pow,map_pow,map_natCast]
      change c^2+x^(n+2) ≤ 2*(x*(x*(fam n).eval₂ (Int.castRingHom ℝ) x+b^2)+c^2)
      change (a^2+x^n)*x^2 ≤ _ at hh
      rw [pow_add]; nlinarith only [hh,quad]
  have pos : 0<(Nat.centralBinom (2*m):ℝ) := by exact_mod_cast Nat.centralBinom_pos (2*m)
  have sq : 0≤x^(2*m) := by rw [mul_comm 2 m,pow_mul]; exact sq_nonneg _
  linarith [bound m,sq_pos_of_pos pos]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem integer_checks :
    (∀ m : Fin 16,∀ j : Fin 48,((fun (x : ℤ) (n : ℕ) => Nat.rec (motive:=fun _ => ℕ×ℤ) (1,1) (fun j state => let b := ((4*j+2)*state.1)/(j+1); (b,x*state.2+(b:ℤ)^2)) n) (-(m.val:ℤ)) (2*j.val+3)).2 ≠ 0) ∧
    (∀ m : Fin 16,0<((fun (x : ℤ) (n : ℕ) => Nat.rec (motive:=fun _ => ℕ×ℤ) (1,1) (fun j state => let b := ((4*j+2)*state.1)/(j+1); (b,x*state.2+(b:ℤ)^2)) n) (-(m.val:ℤ)) 97).2) := by decide

include hdef in
lemma fam_monic (n : ℕ) : (fam n).Monic := by
  have hc (i : ℕ) : (fam n).coeff i = if i≤n then (Nat.centralBinom (n-i):ℤ)^2 else 0 := by
    classical
    rw [hdef]; simp only [finsetSum_coeff,coeff_C_mul_X_pow]
    rw [sum_ite_eq]; simp
  have hd : (fam n).natDegree=n := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi; rw [hc,if_neg (by omega)]
    · apply le_natDegree_of_ne_zero; simp [hc,Nat.centralBinom]
  unfold Monic; rw [leadingCoeff,hd,hc]; simp [Nat.centralBinom]

include hdef in
lemma integer_eval_next (x : ℤ) (n : ℕ) :
  (fam (n+1)).eval x=x*(fam n).eval x+(Nat.centralBinom (n+1):ℤ)^2 := by
  rw [(fam_succ hdef)]; simp

include hdef in
lemma table_spec (x : ℤ) (n : ℕ) :
    ((fun (x : ℤ) (n : ℕ) => Nat.rec (motive:=fun _ => ℕ×ℤ) (1,1) (fun j state => let b := ((4*j+2)*state.1)/(j+1); (b,x*state.2+(b:ℤ)^2)) n) x n).1=Nat.centralBinom n ∧ ((fun (x : ℤ) (n : ℕ) => Nat.rec (motive:=fun _ => ℕ×ℤ) (1,1) (fun j state => let b := ((4*j+2)*state.1)/(j+1); (b,x*state.2+(b:ℤ)^2)) n) x n).2=(fam n).eval x := by
  induction n with
  | zero => simp [(fam_zero hdef),Nat.centralBinom]
  | succ n ih =>
    have h : (4*n+2)*Nat.centralBinom n/(n+1)=Nat.centralBinom (n+1) := by
      rw [←nat_ratio,Nat.mul_div_cancel_left _ (by omega)]
    change (4*n+2)*((fun (x : ℤ) (n : ℕ) => Nat.rec (motive:=fun _ => ℕ×ℤ) (1,1) (fun j state => let b := ((4*j+2)*state.1)/(j+1); (b,x*state.2+(b:ℤ)^2)) n) x n).1/(n+1)=_ ∧
      x*((fun (x : ℤ) (n : ℕ) => Nat.rec (motive:=fun _ => ℕ×ℤ) (1,1) (fun j state => let b := ((4*j+2)*state.1)/(j+1); (b,x*state.2+(b:ℤ)^2)) n) x n).2+(((4*n+2)*((fun (x : ℤ) (n : ℕ) => Nat.rec (motive:=fun _ => ℕ×ℤ) (1,1) (fun j state => let b := ((4*j+2)*state.1)/(j+1); (b,x*state.2+(b:ℤ)^2)) n) x n).1/(n+1):ℕ):ℤ)^2=_
    rw [ih.1,ih.2,h,(integer_eval_next hdef)]; exact ⟨rfl,rfl⟩

include hdef in
lemma integer_two_step (m : ℤ) (n : ℕ) :
    (fam (n+2)).eval (-m)=m^2*(fam n).eval (-m)+
       ((Nat.centralBinom (n+2):ℤ)^2-m*(Nat.centralBinom (n+1):ℤ)^2) := by
  rw [show n+2=(n+1)+1 by rfl,(integer_eval_next hdef),(integer_eval_next hdef)]; ring

include hdef in
lemma positive_nonnegative_int (x : ℤ) (hx : 0≤x) (n : ℕ) : 0<(fam n).eval x := by
  induction n with
  | zero => simp [(fam_zero hdef)]
  | succ n ih =>
    rw [(integer_eval_next hdef)]; have p : 0<(Nat.centralBinom (n+1):ℤ) := by exact_mod_cast Nat.centralBinom_pos (n+1)
    positivity

include hdef in
lemma upper_odd (m : ℤ) (hm : 16 ≤ m) (j : ℕ) : (fam (2*j+1)).eval (-m)<0 := by
  induction j with
  | zero => norm_num [(integer_eval_next hdef),(fam_zero hdef),Nat.centralBinom]; omega
  | succ j ih =>
    let n := 2*j+1
    rw [show 2*(j+1)+1=n+2 by dsimp [n]; omega,(integer_two_step hdef)]
    have h : (Nat.centralBinom (n+2):ℤ)^2<16*(Nat.centralBinom (n+1):ℤ)^2 := by
      exact_mod_cast central_growth_upper (n+1)
    have step := mul_le_mul_of_nonneg_right hm (sq_nonneg (Nat.centralBinom (n+1):ℤ))
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) ih.le) (by linarith)

include hdef in
lemma lower_odd (m : Fin 16) (j : ℕ) : 0<(fam (97+2*j)).eval (-(m.val:ℤ)) := by
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,←((table_spec hdef) _ _).2] using integer_checks.2 m
  | succ j ih =>
    let n := 97+2*j
    rw [show 97+2*(j+1)=n+2 by dsimp [n]; omega,(integer_two_step hdef)]
    have h : 15*(Nat.centralBinom (n+1):ℤ)^2 < (Nat.centralBinom (n+2):ℤ)^2 := by
      exact_mod_cast central_growth_lower (n+1) (by dsimp [n]; omega)
    have hm : (m.val:ℤ)≤15 := by exact_mod_cast (show m.val≤15 by omega)
    have step := mul_le_mul_of_nonneg_right hm (sq_nonneg (Nat.centralBinom (n+1):ℤ))
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) ih.le) (by linarith)

include hdef in
theorem no_integer_root (n : ℕ) (hn : 2≤n) (x : ℤ) : (fam n).eval x ≠ 0 := by
  by_cases hx : 0≤x
  · exact ((positive_nonnegative_int hdef) x hx n).ne'
  let j := n/2
  by_cases he : n%2=0
  · have en : n=2*j := by dsimp [j]; omega
    have h := (positive_even hdef) j (x:ℝ)
    rw [←en] at h
    change 0<(fam n).eval₂ (Int.castRingHom ℝ) ((Int.castRingHom ℝ) x) at h
    rw [eval₂_at_apply] at h
    change 0 < (((fam n).eval x : ℤ) : ℝ) at h
    exact (show 0<(fam n).eval x by exact_mod_cast h).ne'
  have on : n=2*j+1 := by dsimp [j]; omega
  by_cases hl : 16≤ -x
  · have h := (upper_odd hdef) (-x) hl j; rw [neg_neg,←on] at h; exact h.ne
  let m : Fin 16 := ⟨(-x).toNat,by omega⟩
  have em : -(m.val:ℤ)=x := by dsimp [m]; omega
  by_cases lg : 97≤n
  · have h := (lower_odd hdef) m ((n-97)/2)
    rw [em,show 97+2*((n-97)/2)=n by omega] at h; exact h.ne'
  · let i : Fin 48 := ⟨j-1,by dsimp [j]; omega⟩
    have h := integer_checks.1 m i
    rw [((table_spec hdef) (-(m.val:ℤ)) (2*i.val+3)).2,em,show 2*i.val+3=n by dsimp [i]; omega] at h
    exact h

include hdef in
theorem no_rational_root (n : ℕ) (hn : 2≤n) (x : ℚ) : aeval x (fam n) ≠ 0 := by
  intro h
  obtain ⟨a,ha,_⟩ := exists_integer_of_is_root_of_monic ((fam_monic hdef) n) h
  rw [ha,aeval_def,eval₂_at_apply] at h
  change (((fam n).eval a : ℤ) : ℚ) = 0 at h
  exact (no_integer_root hdef) n hn a (by exact_mod_cast h)

lemma binom_low {p : ℕ} [Fact p.Prime] (a j : ℕ) (hj : 2*j<p) :
    (Nat.centralBinom (p*a+j):ZMod p)=(Nat.centralBinom a:ZMod p)*(Nat.centralBinom j:ZMod p) := by
  have hp := (Fact.out : p.Prime).pos
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*(p*a+j)) (k:=p*a+j)
  rw [show 2*(p*a+j)=p*(2*a)+2*j by ring,Nat.mul_add_mod_self_left,Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt (by omega : j<p),
    Nat.mul_add_div hp,Nat.mul_add_div hp,Nat.div_eq_of_lt hj,Nat.div_eq_of_lt (by omega : j<p)] at h
  simp only [Nat.add_zero] at h
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  change ((2*(p*a+j)).choose (p*a+j):ZMod p)=_
  rw [show 2*(p*a+j)=p*(2*a)+2*j by ring]
  simpa only [Nat.centralBinom,Nat.cast_mul,mul_comm] using e

lemma binom_high {p : ℕ} [Fact p.Prime] (a j : ℕ) (lo : p≤2*j) (hi : j<p) :
    (Nat.centralBinom (p*a+j):ZMod p)=0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*(p*a+j)) (k:=p*a+j)
  have r : (2*(p*a+j))%p=2*j-p := by
    rw [show 2*(p*a+j)=p*(2*a)+2*j by ring,Nat.mul_add_mod_self_left,Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt (by omega)]
  rw [r,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi,Nat.choose_eq_zero_of_lt (show 2*j-p<j by omega),Nat.zero_mul] at h
  simpa [Nat.centralBinom] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

include hdef in
lemma eval_mod_succ {K : Type*} [CommRing K] (x : K) (j : ℕ) :
    (fam (j+1)).eval₂ (Int.castRingHom K) x =
    x*(fam j).eval₂ (Int.castRingHom K) x+(Nat.centralBinom (j+1):K)^2 := by
  rw [(fam_succ hdef)]; simp only [eval₂_add,eval₂_mul,eval₂_X,eval₂_pow,eval₂_natCast,map_pow,map_natCast]

include hdef in
lemma mod_block {p : ℕ} [Fact p.Prime] (h : ℕ) (hp : p=2*h+1) {K : Type*} [CommRing K] [Algebra (ZMod p) K] (x : K) (m : ℕ) :
    (fam (p*m+h)).eval₂ (Int.castRingHom K) x =
    (fam m).eval₂ (Int.castRingHom K) (x^p) * (fam h).eval₂ (Int.castRingHom K) x := by
  let F := fun i : ℕ => (fam i).eval₂ (Int.castRingHom K) x
  have nextValue (i : ℕ) : F (i+1)=x*F i+(Nat.centralBinom (i+1):K)^2 := (eval_mod_succ hdef) x i
  have lowDigit (a j : ℕ) (hj : 2*j<p) : (Nat.centralBinom (p*a+j):K)=(Nat.centralBinom a:K)*(Nat.centralBinom j:K) := by
    simpa only [map_natCast,map_mul] using congrArg (algebraMap (ZMod p) K) (binom_low a j hj)
  have highDigit (a j : ℕ) (lo : p≤2*j) (hi : j<p) : (Nat.centralBinom (p*a+j):K)=0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod p) K) (binom_high a j lo hi)
  induction m with
  | zero => simp [(fam_zero hdef)]
  | succ m ih =>
    have high (t : ℕ) (ht : t≤h) : F (p*m+h+t)=x^t*F (p*m+h) := by
      induction t with
      | zero => simp
      | succ t it =>
        rw [show p*m+h+(t+1)=(p*m+h+t)+1 by omega,nextValue,
          show p*m+h+t+1=p*m+(h+t+1) by omega,highDigit m _ (by omega) (by omega),it (by omega),pow_succ]; ring
    have edge : p*m+h+h+1=p*(m+1) := by rw [Nat.mul_add]; omega
    have low (j : ℕ) (hj : j≤h) : F (p*(m+1)+j)=
        x^(j+1)*F (p*m+h+h)+(Nat.centralBinom (m+1):K)^2*F j := by
      induction j with
      | zero =>
        rw [Nat.add_zero,←edge,nextValue,edge,show F 0=1 by simp [F,(fam_zero hdef)]]
        have e := lowDigit (m+1) 0 (by omega)
        simp [Nat.centralBinom] at e
        simp only [Nat.centralBinom] at *
        rw [e]; ring
      | succ j it =>
        rw [show p*(m+1)+(j+1)=(p*(m+1)+j)+1 by omega,nextValue,
          show p*(m+1)+j+1=p*(m+1)+(j+1) by omega,lowDigit (m+1) _ (by omega),it (by omega),nextValue j,pow_succ x (j+1)]; ring
    change F (p*(m+1)+h)=_
    rw [low h le_rfl,high h le_rfl,(eval_mod_succ hdef) (x^p) m]
    change F (p*m+h)=_ at ih
    rw [ih,←mul_assoc,←pow_add,show h+1+h=p by omega]; ring

include hdef in
lemma seed_17 (x : ZMod 17) : (fam 3).eval₂ (Int.castRingHom (ZMod 17)) x≠0 ∧
    (fam 8).eval₂ (Int.castRingHom (ZMod 17)) x≠0 := by
  have seed : ∀ y : ZMod 17,
    y*(y*(y+4)+36)+400 ≠ 0 ∧
    y*(y*(y*(y*(y*(y*(y*(y+4)+36)+400)+4900)+63504)+853776)+11778624)+165636900 ≠ 0 := by decide
  have r (k : ℕ) := (eval_mod_succ hdef) x k
  have z : (fam 0).eval₂ (Int.castRingHom (ZMod 17)) x=1 := by simp [(fam_zero hdef)]
  have s := seed x
  change (fam (2+1)).eval₂ _ x≠0 ∧ (fam (7+1)).eval₂ _ x≠0
  rw [r 7,r 6,r 5,r 4,r 3,r 2,r 1,r 0,z,mul_one]
  exact s


include hdef in
theorem odd_tower_root_free (e : ℕ) (x : ZMod 17) :
    (fam ((fun m : ℕ => 17*m+8)^[e] 3)).eval₂ (Int.castRingHom (ZMod 17)) x ≠ 0 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  induction e with
  | zero => exact ((seed_17 hdef) x).1
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    rw [mod_block (p:=17) hdef 8 (by decide),ZMod.pow_card]
    exact mul_ne_zero ih ((seed_17 hdef) x).2

lemma excludes_linear_of_no_root {p : ℕ} (f : ℤ[X])
    (h : ∀ x:ZMod p,f.eval₂ (Int.castRingHom (ZMod p)) x ≠ 0)
    (g : (ZMod p)[X]) (hm : g.Monic) (hd : g.natDegree=1) :
    ¬ g ∣ f.map (Int.castRingHom (ZMod p)) := by
  intro divides
  let a := -(g.coeff 0)
  have hr : g.eval a=0 := by
    calc
      g.eval a = (X+C (g.coeff 0)).eval a := congrArg (eval a) (hm.eq_X_add_C hd)
      _ = 0 := by simp [a]
  exact h a (by simpa only [eval_map] using eval_eq_zero_of_dvd_of_eval_eq_zero divides hr)

theorem tower_degrees_unbounded (e : ℕ) :
    e+3 ≤ (fun m : ℕ => 17*m+8)^[e] 3 ∧ Odd ((fun m : ℕ => 17*m+8)^[e] 3) := by
  induction e with
  | zero => exact ⟨by decide,by decide⟩
  | succ e ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨b,hb⟩ := ih.2
    exact ⟨by omega,⟨17*b+12,by omega⟩⟩

include hdef in
lemma base_five_power (e : ℕ) :
  ∃ k : ℕ, ((fun m : ℕ => 5*m+2)^[e] 0)=2*k ∧
    (fam ((fun m : ℕ => 5*m+2)^[e] 0)).map (Int.castRingHom (ZMod 5)) =
      ((X:(ZMod 5)[X])^2+C 4*X+1)^k := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q := (X:(ZMod 5)[X])^2+C 4*X+1
  let f := Int.castRingHom ((ZMod 5)[X])
  have asMap (j : ℕ) : (fam j).eval₂ f X = (fam j).map (Int.castRingHom (ZMod 5)) := by
    change (fam j).eval₂ f X=(fam j).eval₂ (C.comp (Int.castRingHom (ZMod 5))) X
    rw [Subsingleton.elim f (C.comp (Int.castRingHom (ZMod 5)))]
  have fr (j : ℕ) : (fam j).eval₂ f (X^5) = ((fam j).eval₂ f X)^5 := by
    have z := hom_eval₂ (fam j) f (frobenius ((ZMod 5)[X]) 5) X
    simpa only [Subsingleton.elim ((frobenius ((ZMod 5)[X]) 5).comp f) f,frobenius_def] using z.symm
  have base : (fam 2).eval₂ f X = Q := by
    change (fam (1+1)).eval₂ (Int.castRingHom ((ZMod 5)[X])) (X:(ZMod 5)[X]) = Q
    rw [(eval_mod_succ hdef) X 1,(eval_mod_succ hdef) X 0,(fam_zero hdef),eval₂_one,mul_one]
    have h1 : (Nat.centralBinom 1:(ZMod 5)[X])^2 = C (4:ZMod 5) := by
      rw [←Polynomial.C_eq_natCast,←C_pow]; congr 1 <;> decide
    have h2 : (Nat.centralBinom 2:(ZMod 5)[X])^2 = 1 := by
      rw [←Polynomial.C_eq_natCast,←C_pow,←C_1]; congr 1 <;> decide
    dsimp only [Q]; rw [h1,h2]; ring
  induction e with
  | zero => exact ⟨0,rfl,by simp [(fam_zero hdef)]⟩
  | succ e ih =>
    obtain ⟨k,hn,hk⟩ := ih
    rw [Function.iterate_succ_apply']; refine ⟨5*k+1,by omega,?_⟩
    rw [←asMap,mod_block (p:=5) hdef 2 (by decide),show Int.castRingHom ((ZMod 5)[X])=f from rfl,fr,base,asMap,hk]
    change (Q^k)^5*Q=Q^(5*k+1)
    rw [←pow_mul,show 5*k=k*5 by omega,pow_succ Q (k*5)]

include hdef in
theorem even_divisors_five_tower (e : ℕ) (g : (ZMod 5)[X]) (hm : g.Monic)
    (hd : g ∣ (fam ((fun m : ℕ => 5*m+2)^[e] 0)).map (Int.castRingHom (ZMod 5))) : Even g.natDegree := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let Q := (X:(ZMod 5)[X])^2+C 4*X+1
  have deg : Q.natDegree=2 := by dsimp [Q]; compute_degree!
  have hq : Q≠0 := fun e => by rw [e,natDegree_zero] at deg; contradiction
  have ir : Irreducible Q := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),Multiset.eq_zero_iff_forall_notMem]
    intro x hx; have ev := (mem_roots hq).mp hx
    have all : ∀ y:ZMod 5, y^2+4*y+1≠0 := by decide
    exact all x (by simpa [Q,IsRoot] using ev)
  obtain ⟨k,_,eq⟩ := (base_five_power hdef) e
  rw [eq] at hd
  obtain ⟨j,_,asc⟩ := (dvd_prime_pow ir.prime k).mp hd
  have d := (natDegree_le_of_dvd asc.dvd (pow_ne_zero j hq)).antisymm (natDegree_le_of_dvd asc.symm.dvd hm.ne_zero)
  rw [d,natDegree_pow,deg]; simpa only [mul_comm] using even_two_mul j
end

/-- The complex-conjugation specialization of the Frobenius cycle theorem. -/
def H1 : Prop := ∀ f : ℤ[X], (∀ x:ℝ, f.eval₂ (Int.castRingHom ℝ) x ≠ 0) →
  ∃ p : ℕ, p.Prime ∧ ∀ g:(ZMod p)[X], g.Monic → g ∣ f.map (Int.castRingHom (ZMod p)) → Even g.natDegree

/-- The remaining candidate factor degrees for even sections. -/
def H2 : Prop := ∀ n d : ℕ, 1≤n → Even n → 0<d → d≤n/2 → Even d →
  ∃ p : ℕ, p.Prime ∧ ∀ g:(ZMod p)[X], g.Monic → g.natDegree=d →
    ¬g ∣ ((fun n : ℕ => ∑ i∈Finset.range (n+1),C ((Nat.centralBinom (n-i):ℤ)^2)*(X:ℤ[X])^i) n).map (Int.castRingHom (ZMod p))

/-- For odd sections the base-17 tower already excludes degree one. -/
def H3 : Prop := ∀ n d : ℕ, 1≤n → Odd n → 0<d → d≤n/2 →
  (d≠1 ∨ ∀ e:ℕ,n≠(fun m : ℕ => 17*m+8)^[e] 3) →
  ∃ p : ℕ, p.Prime ∧ ∀ g:(ZMod p)[X], g.Monic → g.natDegree=d →
    ¬g ∣ ((fun n : ℕ => ∑ i∈Finset.range (n+1),C ((Nat.centralBinom (n-i):ℤ)^2)*(X:ℤ[X])^i) n).map (Int.castRingHom (ZMod p))

theorem main : H1 → H2 → H3 → OMA.R_OeisA115257_conjecture_R2.H1 := by
  intro conj evenCase oddCase n hn d hd bound
  let F : ℕ → ℤ[X] := (fun n : ℕ => ∑ i∈Finset.range (n+1),C ((Nat.centralBinom (n-i):ℤ)^2)*(X:ℤ[X])^i)
  have hf : ∀ j : ℕ, F j = (fun n : ℕ => ∑ i∈Finset.range (n+1),C ((Nat.centralBinom (n-i):ℤ)^2)*(X:ℤ[X])^i) j := fun _ => rfl
  change ∃ p : ℕ, p.Prime ∧ ∀ g:(ZMod p)[X],g.Monic → g.natDegree=d →
    ¬g ∣ (F n).map (Int.castRingHom (ZMod p))
  rcases Nat.even_or_odd n with en|on
  · by_cases ed : Even d
    · exact evenCase n d hn en hd bound ed
    by_cases tower : ∃ e : ℕ,n=(fun j : ℕ => 5*j+2)^[e] 0
    · obtain ⟨e,rfl⟩ := tower
      refine ⟨5,by decide,?_⟩
      intro g mg dg dv
      exact ed (dg ▸ even_divisors_five_tower hf e g mg dv)
    obtain ⟨m,hm⟩ := en
    have eq : n=2*m := by omega
    obtain ⟨p,pp,all⟩ := conj (F n) (fun x => by rw [eq]; exact (positive_even hf m x).ne')
    exact ⟨p,pp,fun g mg dg dv => ed (dg ▸ all g mg dv)⟩
  · by_cases solved : d=1 ∧ ∃ e:ℕ,n=(fun m : ℕ => 17*m+8)^[e] 3
    · obtain ⟨rfl,e,rfl⟩ := solved
      exact ⟨17,by decide,excludes_linear_of_no_root _ (odd_tower_root_free hf e)⟩
    · apply oddCase n d hn on hd bound
      by_cases d1 : d=1
      · right; intro e he; exact solved ⟨d1,e,he⟩
      · exact Or.inl d1

end OMA.R_OeisA115257_conjecture_R2_H1_R1