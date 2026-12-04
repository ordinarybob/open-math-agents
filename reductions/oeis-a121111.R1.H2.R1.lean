import OMAReductions.R_oeis_a121111_R1
import Mathlib

/-!
# A decimal suffix sieve for multiplicative persistence

Credit goes to @ordinarybob.

The first digit product is in one of the families 3^b 7^c, 2^a 3^b 7^c
or 5^a 3^b 7^c with a positive in the last two families. A digit 0 ends
the calculation immediately, and digits 5 and an even digit together make
the next product divisible by 10. The three inputs below retain only the
surviving strings. Conversely, every product is realized by a permitted
starting number above 300 by padding with four digits 1. Thus splitting
the first step loses no cases. The known eleven-step example is also checked.

The suffix arguments concern the exponents of the first digit product.
If p*q=10 and p,q are coprime, a residue modulo p^k and the residues
of the k lowest digits modulo q determine a residue modulo 10^k.
Remove one common digit and cancel p and then the unit q to prove this.

* In the 5-family every surviving digit must be odd. There is at most one
  all-odd suffix of length k for multiples of 5^k. At length 12 it is
  773193359375. For fixed odd A, if A*5^b and A*5^(b+d) have all digits
  odd and b>=2(k+1), then 2^k divides d. Consecutive surviving positive
  exponents have gaps at least 2^(floor(b/2)-1) for b>=2, uniformly in A.
* In the 2-family the digits may contain neither 0 nor 5. Recording each
  digit modulo 5 gives at most 4^k possible suffixes for multiples of 2^k.
  At depth k+1 the exponents in any interval of length 4*5^k have at most
  4^(k+1) survivors after the initial range a<max(k+1,4k).
* In the pure 3,7 family, vary the exponent of 3 and keep the coefficient
  fixed and coprime to 10. The two possible digit alphabets have sizes 8
  and 5. At depth k+4 a block of 500*10^k exponents contains at most
  8^(k+4)+5^(k+4) survivors beyond the initial range a<3(k+3).

The period divisibilities are proved with lifting the exponent. These finite
bounds imply zero density of surviving exponents on all three types of
rays, uniformly in the coefficient. Up to X, the 2-family has
O(X^(log(4)/log(5))) survivors and the pure family O(X^(log(8)/log(10))).
Choose the smallest k for which the block covers X and add the initial
O(log X) exponents. In the 5-family the exponential gap gives O(log* X).
Sparse exceptional exponents still need to be controlled.

Earlier work includes Perez and Styer's extensive finite computations
(https://doi.org/10.2140/involve.2015.8.439), the odd-terminal result
of Brier, Clavier, Gutsche and Naccache (https://arxiv.org/abs/2110.04263),
and Fonga's separate bounded-valuation theorem for fixed digit
multiplicities (https://arxiv.org/abs/2608.27802).
-/

namespace OMA.R_oeis_a121111_R1_H2_R1
open OMA.S_oeis_a121111 Finset

def H1 : Prop := ∀ b c : ℕ,0∉Nat.digits 10 (3^b*7^c) →
  (5∉Nat.digits 10 (3^b*7^c) ∨ ∀ d∈Nat.digits 10 (3^b*7^c),Odd d) →
  dp^[10] (3^b*7^c)<10

def H2 : Prop := ∀ a b c : ℕ,0<a →
  (∀ d∈Nat.digits 10 (2^a*3^b*7^c),d≠0 ∧ d≠5) →
  dp^[10] (2^a*3^b*7^c)<10

def H3 : Prop := ∀ a b c : ℕ,0<a →
  (∀ d∈Nat.digits 10 (5^a*3^b*7^c),Odd d) →
  dp^[10] (5^a*3^b*7^c)<10

lemma product_factors (P Q R : ℕ) (l : List ℕ)
    (each : ∀ d∈l, ∃ a b c : ℕ,d=P^a*Q^b*R^c) :
    ∃ a b c : ℕ,l.prod=P^a*Q^b*R^c := by
  induction l with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons d L ih =>
    obtain ⟨a,b,c,ed⟩ := each d (by simp)
    obtain ⟨i,j,k,el⟩ := ih (fun x hx => each x (List.mem_cons_of_mem _ hx))
    exact ⟨a+i,b+j,c+k,by rw [List.prod_cons,ed,el,pow_add,pow_add,pow_add]; ring⟩

lemma factors_even_family (n : ℕ) (nz : 0∉Nat.digits 10 n) (nf : 5∉Nat.digits 10 n) :
    ∃ a b c : ℕ,dp n=2^a*3^b*7^c := by
  apply product_factors
  intro d hd
  have small := Nat.digits_lt_base (by decide : 1<10) hd
  have hzero : d≠0 := fun e => nz (e ▸ hd)
  have hfive : d≠5 := fun e => nf (e ▸ hd)
  interval_cases d
  · contradiction
  · exact ⟨0,0,0,rfl⟩
  · exact ⟨1,0,0,rfl⟩
  · exact ⟨0,1,0,rfl⟩
  · exact ⟨2,0,0,rfl⟩
  · contradiction
  · exact ⟨1,1,0,rfl⟩
  · exact ⟨0,0,1,rfl⟩
  · exact ⟨3,0,0,rfl⟩
  · exact ⟨0,2,0,rfl⟩

lemma factors_odd_family (n : ℕ) (odd : ∀ d∈Nat.digits 10 n,Odd d) :
    ∃ a b c : ℕ,dp n=5^a*3^b*7^c := by
  apply product_factors
  intro d hd
  have small := Nat.digits_lt_base (by decide : 1<10) hd
  have ho := Nat.odd_iff.mp (odd d hd)
  interval_cases d
  · omega
  · exact ⟨0,0,0,rfl⟩
  · omega
  · exact ⟨0,1,0,rfl⟩
  · omega
  · exact ⟨1,0,0,rfl⟩
  · omega
  · exact ⟨0,0,1,rfl⟩
  · omega
  · exact ⟨0,2,0,rfl⟩

lemma small_stays (m k : ℕ) (h : m<10) : dp^[k] m<10 := by
  have one (x : ℕ) (hx : x<10) : dp x<10 := by interval_cases x <;> decide
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact one _ ih

lemma zero_digit_stop (n j : ℕ) (zz : 0∈Nat.digits 10 n) : dp^[j+1] n<10 := by
  have e : dp n=0 := List.prod_eq_zero zz
  rw [Function.iterate_succ_apply,e]; exact small_stays _ _ (by decide)

lemma multiple_ten_stop (n j : ℕ) (d : 10∣n) : dp^[j+1] n<10 := by
  by_cases z : n=0
  · subst n; exact small_stays _ _ (by decide)
  · apply zero_digit_stop
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero z),Nat.mod_eq_zero_of_dvd d]
    exact List.mem_cons_self

lemma mixed_stop (n j : ℕ) (h5 : 5∈Nat.digits 10 n) (h2 : ∃ d∈Nat.digits 10 n,2∣d) :
    dp^[j+2] n<10 := by
  obtain ⟨d,hd,even⟩ := h2
  have ef : 2∣dp n := even.trans (List.dvd_prod hd)
  have fv : 5∣dp n := List.dvd_prod h5
  have ten : 10∣dp n := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd ef fv
  rw [Function.iterate_succ_apply]; exact multiple_ten_stop _ _ ten

lemma even_last (n : ℕ) (nz : 0<n) (d : 2∣n) : ∃ a∈Nat.digits 10 n,2∣a := by
  refine ⟨n%10,?_,?_⟩
  · rw [Nat.digits_def' (by decide) nz]; exact List.mem_cons_self
  · exact Nat.dvd_mod_iff (by decide : 2∣10) |>.mpr d

lemma five_last (n : ℕ) (nz : 0<n) (d : 5∣n) (o : Odd n) : 5∈Nat.digits 10 n := by
  rw [Nat.digits_def' (by decide) nz]
  have m : n%10=5 := by have h := Nat.odd_iff.mp o; omega
  rw [m]; exact List.mem_cons_self

lemma digit_tail (n i : ℕ) : (fun n i : ℕ => (n/10^i)%10) (n/10) i=(fun n i : ℕ => (n/10^i)%10) n (i+1) := by
  simp [Nat.div_div_eq_div_mul,pow_succ']

lemma lifting (p q : ℕ) (prod : p*q=10) (cp : p.Coprime q) (hp : p≠0)
    (k m n : ℕ) (cong : m ≡ n [MOD p^k])
    (data : ∀ i<k,(fun n i : ℕ => (n/10^i)%10) m i ≡ (fun n i : ℕ => (n/10^i)%10) n i [MOD q]) : m ≡ n [MOD 10^k] := by
  induction k generalizing m n with
  | zero => change m%1=n%1; omega
  | succ k ih =>
    have pd : p∣10 := ⟨q,prod.symm⟩
    have simple : m ≡ n [MOD p] := cong.of_dvd (dvd_pow_self p (Nat.succ_ne_zero k))
    have c1 : m%10 ≡ n%10 [MOD p] := by
      change (m%10)%p=(n%10)%p
      simpa only [Nat.ModEq,Nat.mod_mod_of_dvd _ pd] using simple
    have c2 : m%10 ≡ n%10 [MOD q] := by simpa using data 0 (Nat.succ_pos k)
    have last : m%10=n%10 := by
      have c := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp ⟨c1,c2⟩
      rw [prod] at c
      simpa [Nat.ModEq] using c
    have cs : 10*(m/10) ≡ 10*(n/10) [MOD p^(k+1)] := by
      apply Nat.ModEq.add_left_cancel (a:=m%10) (b:=n%10) (by rw [last])
      simpa only [Nat.mod_add_div] using cong
    have c3 : p*(q*(m/10)) ≡ p*(q*(n/10)) [MOD p*(p^k)] := by
      simpa only [←mul_assoc,prod,←pow_succ'] using cs
    have cq := Nat.ModEq.mul_left_cancel' hp c3
    have tail : m/10 ≡ n/10 [MOD p^k] := Nat.ModEq.cancel_left_of_coprime (cp.pow_left k).gcd_eq_one cq
    have dd (i : ℕ) (hi : i<k) : (fun n i : ℕ => (n/10^i)%10) (m/10) i ≡ (fun n i : ℕ => (n/10^i)%10) (n/10) i [MOD q] := by
      rw [digit_tail,digit_tail]; exact data _ (by omega)
    have lift := (ih _ _ tail dd).mul_left' 10
    have eqr : m%10 ≡ n%10 [MOD 10*10^k] := by rw [last]
    have mm := eqr.add lift
    simpa only [Nat.mod_add_div,←pow_succ'] using mm

lemma odd_suffix_unique (m n k : ℕ) (dm : 5^k∣m) (dn : 5^k∣n)
    (am : ∀ i<k,Odd ((fun n i : ℕ => (n/10^i)%10) m i)) (an : ∀ i<k,Odd ((fun n i : ℕ => (n/10^i)%10) n i)) :
    m ≡ n [MOD 10^k] := by
  apply lifting 5 2 (by decide) (by decide) (by decide)
  · change m%(5^k)=n%(5^k); rw [Nat.mod_eq_zero_of_dvd dm,Nat.mod_eq_zero_of_dvd dn]
  · intro i hi; exact (Nat.odd_iff.mp (am i hi)).trans (Nat.odd_iff.mp (an i hi)).symm

lemma even_suffix_count (k : ℕ) (S : Finset ℕ)
    (good : ∀ x∈S,x<10^k ∧ 2^k∣x ∧ ∀ i<k,(fun n i : ℕ => (n/10^i)%10) x i%5≠0) : S.card≤4^k := by
  classical
  let code (x : S) (i : Fin k) : Fin 4 := ⟨(fun n i : ℕ => (n/10^i)%10) x i%5-1,by
    have nz := (good x x.property).2.2 i i.isLt
    have sm := Nat.mod_lt ((fun n i : ℕ => (n/10^i)%10) x i) (by decide : 0<5)
    omega⟩
  have inj : Function.Injective code := by
    intro x y same
    let hx := good x x.property
    let hy := good y y.property
    have cg : (x:ℕ) ≡ (y:ℕ) [MOD 2^k] := by
      change x.val%(2^k)=y.val%(2^k); rw [Nat.mod_eq_zero_of_dvd hx.2.1,Nat.mod_eq_zero_of_dvd hy.2.1]
    have dg (i : ℕ) (hi : i<k) : (fun n i : ℕ => (n/10^i)%10) x i ≡ (fun n i : ℕ => (n/10^i)%10) y i [MOD 5] := by
      have e := congrArg Fin.val (congrFun same ⟨i,hi⟩)
      change (fun n i : ℕ => (n/10^i)%10) x i%5-1=(fun n i : ℕ => (n/10^i)%10) y i%5-1 at e
      have a := hx.2.2 i hi
      have b := hy.2.2 i hi
      change (fun n i : ℕ => (n/10^i)%10) x i%5=(fun n i : ℕ => (n/10^i)%10) y i%5
      omega
    have all := lifting 2 5 (by decide) (by decide) (by decide) k x y cg dg
    exact Subtype.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt hx.1,Nat.mod_eq_of_lt hy.1] using all)
  simpa using (Fintype.card_le_of_injective code inj)

lemma order_five (k d : ℕ) (e : 5^d ≡ 1 [MOD 2^(k+2)]) : 2^k∣d := by
  have dv : (2:ℤ)^(k+2) ∣ (5:ℤ)^d-1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (Nat.modEq_iff_dvd.mp e.symm)
  have mult := Int.two_pow_sub_pow' (x:=5) (y:=1) d (by norm_num) (by norm_num)
  have base : emultiplicity (2:ℤ) (5-1)= (2:ℕ∞) := emultiplicity_eq_coe.mpr (by norm_num)
  simp only [one_pow,base] at mult
  have le := le_emultiplicity_of_pow_dvd dv
  rw [mult,Nat.cast_add,Nat.cast_ofNat,add_comm (k:ℕ∞) 2] at le
  have h := (ENat.add_le_add_iff_left (show (2:ℕ∞)≠⊤ by decide)).mp le
  exact_mod_cast (pow_dvd_iff_le_emultiplicity.mpr h : (2:ℤ)^k∣(d:ℤ))

lemma order_two (k d : ℕ) (e : 2^d ≡ 1 [MOD 5^(k+1)]) : 4*5^k∣d := by
  have small := e.of_dvd (dvd_pow_self 5 (Nat.succ_ne_zero k))
  have v : (2:ZMod 5)^d=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ 5).mpr small
  have mod : (2:ZMod 5)^(d%4)=1 := by
    have h : d=d%4+4*(d/4) := (Nat.mod_add_div d 4).symm
    calc
      _ = (2:ZMod 5)^(d%4)*((2:ZMod 5)^4)^(d/4) := by rw [show (2:ZMod 5)^4=1 by decide,one_pow,mul_one]
      _ = _ := by rw [←pow_mul,←pow_add,←h,v]
  have r : d%4=0 := by
    have bd := Nat.mod_lt d (by decide : 0<4)
    generalize hh : d%4=z at bd mod ⊢
    interval_cases z <;> first | rfl | (exfalso; revert mod; decide)
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero r
  have dv : 5^(k+1)∣16^j-1 := by
    have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0<2))).mp e.symm
    rw [hj,pow_mul] at h; exact h
  have mult := Nat.emultiplicity_pow_sub_pow (p:=5) (x:=16) (y:=1) (by decide) (by decide) (by decide) (by decide) j
  have base : emultiplicity (5:ℕ) (16-1)=(1:ℕ∞) := emultiplicity_eq_coe.mpr (by norm_num)
  simp only [one_pow,base] at mult
  have le := le_emultiplicity_of_pow_dvd dv
  rw [mult,Nat.cast_add,Nat.cast_one,add_comm (k:ℕ∞) 1] at le
  have h := (ENat.add_le_add_iff_left (show (1:ℕ∞)≠⊤ by decide)).mp le
  rw [hj]; exact Nat.mul_dvd_mul_left 4 (pow_dvd_iff_le_emultiplicity.mpr h)

lemma order_three (k d : ℕ) (eq : 3^d ≡ 1 [MOD 10^(k+4)]) : 500*10^k∣d := by
  have five : 5^(k+4)∣10^(k+4) := by rw [show (10:ℕ)=2*5 by decide,mul_pow]; exact dvd_mul_left _ _
  have two : 2^(k+4)∣10^(k+4) := by rw [show (10:ℕ)=2*5 by decide,mul_pow]; exact dvd_mul_right _ _
  have sm := (eq.of_dvd five).of_dvd (dvd_pow_self 5 (by omega : k+4≠0))
  have v : (3:ZMod 5)^d=1 := by simpa using (ZMod.natCast_eq_natCast_iff _ _ 5).mpr sm
  have md : (3:ZMod 5)^(d%4)=1 := by
    have h : d=d%4+4*(d/4) := (Nat.mod_add_div d 4).symm
    calc
      _ = (3:ZMod 5)^(d%4)*((3:ZMod 5)^4)^(d/4) := by rw [show (3:ZMod 5)^4=1 by decide,one_pow,mul_one]
      _ = _ := by rw [←pow_mul,←pow_add,←h,v]
  have r : d%4=0 := by
    have bd := Nat.mod_lt d (by decide : 0<4)
    generalize hh : d%4=z at bd md ⊢
    interval_cases z <;> first | rfl | (exfalso; revert md; decide)
  obtain ⟨j,jd⟩ := Nat.dvd_of_mod_eq_zero r
  have dv : 5^(k+4)∣81^j-1 := by
    have h := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0<3))).mp (eq.of_dvd five).symm
    rw [jd,pow_mul] at h; exact h
  have mult := Nat.emultiplicity_pow_sub_pow (p:=5) (x:=81) (y:=1) (by decide) (by decide) (by decide) (by decide) j
  have base : emultiplicity (5:ℕ) (81-1)=(1:ℕ∞) := emultiplicity_eq_coe.mpr (by norm_num)
  simp only [one_pow,base] at mult
  have le := le_emultiplicity_of_pow_dvd dv
  rw [mult,show k+4=1+(k+3) by omega,Nat.cast_add,Nat.cast_one] at le
  have j5 : 5^(k+3)∣j := pow_dvd_iff_le_emultiplicity.mpr ((ENat.add_le_add_iff_left (show (1:ℕ∞)≠⊤ by decide)).mp le)
  have dt : (2:ℤ)^(k+4) ∣ (81:ℤ)^j-1 := by
    have h := Nat.modEq_iff_dvd.mp (eq.of_dvd two).symm
    rw [jd,pow_mul] at h; push_cast at h; exact h
  have mm := Int.two_pow_sub_pow' (x:=81) (y:=1) j (by norm_num) (by norm_num)
  have bb : emultiplicity (2:ℤ) (81-1)=(4:ℕ∞) := emultiplicity_eq_coe.mpr (by norm_num)
  simp only [one_pow,bb] at mm
  have ll := le_emultiplicity_of_pow_dvd dt
  rw [mm,Nat.cast_add,Nat.cast_ofNat,add_comm (k:ℕ∞) 4] at ll
  have h := (ENat.add_le_add_iff_left (show (4:ℕ∞)≠⊤ by decide)).mp ll
  have j2 : 2^k∣j := by exact_mod_cast (pow_dvd_iff_le_emultiplicity.mpr h : (2:ℤ)^k∣(j:ℤ))
  have cp : (2^k).Coprime (5^(k+3)) := ((by decide : Nat.Coprime 2 5).pow_left k).pow_right _
  have all := cp.mul_dvd_of_dvd_of_dvd j2 j5
  rw [jd]
  convert Nat.mul_dvd_mul_left 4 all using 1
  rw [pow_add,show (10:ℕ)=2*5 by decide,mul_pow]; ring

lemma digit_congr {k m n : ℕ} (eq : m ≡ n [MOD 10^k]) {i : ℕ} (hi : i<k) :
    (fun n i : ℕ => (n/10^i)%10) m i=(fun n i : ℕ => (n/10^i)%10) n i := by
  have dv : 10^i*10∣10^k := by rw [←pow_succ]; exact pow_dvd_pow _ hi
  have small := eq.of_dvd dv
  change m%(10^i*10)=n%(10^i*10) at small
  dsimp; rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,small]

lemma ray_cancel (A p b d M : ℕ) (cp : M.Coprime (A*p^b))
    (eq : A*p^b ≡ A*p^(b+d) [MOD M]) : p^d ≡ 1 [MOD M] := by
  apply Nat.ModEq.cancel_left_of_coprime cp.gcd_eq_one
  simpa only [mul_one,pow_add,mul_assoc] using eq.symm

lemma five_ray_gap (A b d k : ℕ) (odd : Odd A) (low : k+2≤b)
    (left : ∀ i<k+2,Odd ((fun n i : ℕ => (n/10^i)%10) (A*5^b) i)) (right : ∀ i<k+2,Odd ((fun n i : ℕ => (n/10^i)%10) (A*5^(b+d)) i)) :
    2^k∣d := by
  have dl : 5^(k+2)∣A*5^b := (pow_dvd_pow 5 low).trans (dvd_mul_left _ _)
  have dr : 5^(k+2)∣A*5^(b+d) := (pow_dvd_pow 5 (low.trans (Nat.le_add_right ..))).trans (dvd_mul_left _ _)
  have eq := odd_suffix_unique _ _ _ dl dr left right
  have md : 2^(k+2)∣10^(k+2) := by rw [show (10:ℕ)=2*5 by decide,mul_pow]; exact dvd_mul_right _ _
  have cp : Nat.Coprime 2 (A*5^b) := Nat.prime_two.coprime_iff_not_dvd.mpr ((odd.mul ((by decide : Odd (5:ℕ)).pow)).not_two_dvd_nat)
  exact order_five k d (ray_cancel A 5 b d _ (cp.pow_left _) (eq.of_dvd md))

lemma two_ray_distinct {A a b k : ℕ} (cp : Nat.Coprime 5 A) (lt : a<b) (span : b-a<4*5^k) :
    (A*2^a)%(10^(k+1)) ≠ (A*2^b)%(10^(k+1)) := by
  intro same
  have eq : A*2^a ≡ A*2^(a+(b-a)) [MOD 10^(k+1)] := by rwa [Nat.add_sub_of_le lt.le]
  have dm : 5^(k+1)∣10^(k+1) := by rw [show (10:ℕ)=2*5 by decide,mul_pow]; exact dvd_mul_left _ _
  have unit : Nat.Coprime 5 (A*2^a) := Nat.coprime_mul_iff_right.mpr ⟨cp,(by decide : Nat.Coprime 5 2).pow_right _⟩
  have mult := order_two k (b-a) (ray_cancel A 2 a (b-a) _ (unit.pow_left _) (eq.of_dvd dm))
  exact span.not_ge (Nat.le_of_dvd (by omega) mult)

lemma two_ray_count (A k : ℕ) (cp : Nat.Coprime 5 A) (S : Finset ℕ)
    (good : ∀ a∈S,k+1≤a ∧ ∀ i<k+1,(fun n i : ℕ => (n/10^i)%10) (A*2^a) i%5≠0)
    (span : ∀ a∈S,∀ b∈S,a<b → b-a<4*5^k) : S.card≤4^(k+1) := by
  classical
  let f := fun a => (A*2^a)%(10^(k+1))
  have inj : Set.InjOn f (S:Set ℕ) := by
    intro a ha b hb same
    rcases lt_trichotomy a b with h|h|h
    · exact (two_ray_distinct cp h (span a ha b hb h) same).elim
    · exact h
    · exact (two_ray_distinct cp h (span b hb a ha h) same.symm).elim
  rw [←Finset.card_image_of_injOn inj]
  apply even_suffix_count
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨ll,digits⟩ := good a ha
  have md : 2^(k+1)∣10^(k+1) := by rw [show (10:ℕ)=2*5 by decide,mul_pow]; exact dvd_mul_right _ _
  have dv : 2^(k+1)∣A*2^a := (pow_dvd_pow _ ll).trans (dvd_mul_left _ _)
  refine ⟨Nat.mod_lt _ (by positivity), (Nat.dvd_mod_iff md).mpr dv,?_⟩
  intro i hi
  rw [digit_congr (Nat.mod_modEq _ (10^(k+1))) hi]
  exact digits i hi

lemma digit_member (n i : ℕ) (large : 10^i≤n) : (fun n i : ℕ => (n/10^i)%10) n i ∈ Nat.digits 10 n := by
  induction i generalizing n with
  | zero =>
    have pos : 0<n := by simp only [pow_zero] at large; omega
    rw [Nat.digits_def' (by decide) pos]; simp
  | succ i ih =>
    have pos : 0<n := (pow_pos (by decide : 0<10) _).trans_le large
    have tail : 10^i≤n/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr (by simpa [pow_succ] using large)
    rw [Nat.digits_def' (by decide) pos,←digit_tail]; exact List.mem_cons_of_mem _ (ih _ tail)

lemma five_survivor_gap (A b d k : ℕ) (odd : Odd A) (big : 2*(k+1)≤b)
    (left : ∀ x∈Nat.digits 10 (A*5^b),Odd x) (right : ∀ x∈Nat.digits 10 (A*5^(b+d)),Odd x) :
    2^k∣d := by
  have size (e : ℕ) (he : 2*(k+1)≤e) (i : ℕ) (hi : i<k+2) : 10^i≤A*5^e := by
    have pos := odd.pos
    calc
      10^i ≤ 10^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (5^2)^(k+1) := Nat.pow_le_pow_left (by decide) _
      _ ≤ 5^e := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) he
      _ ≤ _ := Nat.le_mul_of_pos_left _ pos
  exact five_ray_gap A b d k odd (by omega)
    (fun i hi => left _ (digit_member _ _ (size b big i hi)))
    (fun i hi => right _ (digit_member _ _ (size (b+d) (by omega) i hi)))

lemma two_survivor_count (A k : ℕ) (pos : 0<A) (cp : Nat.Coprime 5 A) (S : Finset ℕ)
    (good : ∀ a∈S,k+1≤a ∧ 4*k≤a ∧ ∀ x∈Nat.digits 10 (A*2^a),x≠0 ∧ x≠5)
    (span : ∀ a∈S,∀ b∈S,a<b → b-a<4*5^k) : S.card≤4^(k+1) := by
  apply two_ray_count A k cp S _ span
  intro a ha
  obtain ⟨lo,large,live⟩ := good a ha
  refine ⟨lo,?_⟩; intro i hi
  have sz : 10^i≤A*2^a := by
    calc
      10^i ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (2^4)^k := Nat.pow_le_pow_left (by decide) _
      _ ≤ 2^a := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) large
      _ ≤ _ := Nat.le_mul_of_pos_left _ pos
  have ⟨z,f⟩ := live _ (digit_member _ _ sz)
  have lim : (fun n i : ℕ => (n/10^i)%10) (A*2^a) i<10 := Nat.mod_lt _ (by decide)
  omega

set_option maxRecDepth 10000 in
lemma sharp_example : dp^[10] 277777788888899=20 ∧ dp^[11] 277777788888899=0 := by decide

lemma alphabet_count (k : ℕ) (D S : Finset ℕ)
    (good : ∀ x∈S,x<10^k ∧ ∀ i<k,(fun n i : ℕ => (n/10^i)%10) x i∈D) : S.card≤D.card^k := by
  classical
  let code (x : S) (i : Fin k) : D := ⟨(fun n i : ℕ => (n/10^i)%10) x i,(good x x.property).2 i i.isLt⟩
  have inj : Function.Injective code := by
    intro x y h
    have congr := lifting 1 10 (by decide) (by decide) (by decide) k x y
      (by simp only [one_pow,Nat.ModEq]; omega) (fun i hi => by
        have de := congrArg Subtype.val (congrFun h ⟨i,hi⟩)
        change (fun n i : ℕ => (n/10^i)%10) x i=(fun n i : ℕ => (n/10^i)%10) y i at de; rw [de])
    have sx := (good x x.property).1
    have sy := (good y y.property).1
    exact Subtype.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt sx,Nat.mod_eq_of_lt sy] using congr)
  simpa using Fintype.card_le_of_injective code inj

lemma union_alphabets (k : ℕ) (D E S : Finset ℕ)
    (good : ∀ x∈S,x<10^k ∧ ((∀ i<k,(fun n i : ℕ => (n/10^i)%10) x i∈D) ∨ (∀ i<k,(fun n i : ℕ => (n/10^i)%10) x i∈E))) :
    S.card≤D.card^k+E.card^k := by
  classical
  let T := S.filter (fun x => ∀ i<k,(fun n i : ℕ => (n/10^i)%10) x i∈D)
  have sub : T⊆S := filter_subset _ _
  have a : T.card≤D.card^k := alphabet_count k D T (fun x hx => ⟨(good x (sub hx)).1,(mem_filter.mp hx).2⟩)
  have b : (S\T).card≤E.card^k := by
    apply alphabet_count; intro x hx
    obtain ⟨mem,nt⟩ := mem_sdiff.mp hx
    obtain ⟨sz,hh⟩ := good x mem
    exact ⟨sz,hh.resolve_left (fun small => nt (mem_filter.mpr ⟨mem,small⟩))⟩
  have card := Finset.card_sdiff_add_card_eq_card sub
  omega

lemma three_survivor_count (A k : ℕ) (pos : 0<A) (cp : Nat.Coprime 10 A) (S : Finset ℕ)
    (good : ∀ a∈S,3*(k+3)≤a ∧ 0∉Nat.digits 10 (A*3^a) ∧
      (5∉Nat.digits 10 (A*3^a) ∨ ∀ x∈Nat.digits 10 (A*3^a),Odd x))
    (span : ∀ a∈S,∀ b∈S,a<b → b-a<500*10^k) : S.card≤8^(k+4)+5^(k+4) := by
  classical
  let f := fun a => (A*3^a)%(10^(k+4))
  have sep {a b : ℕ} (lt : a<b) (bd : b-a<500*10^k) : f a≠f b := by
    intro h
    have eq : A*3^a ≡ A*3^(a+(b-a)) [MOD 10^(k+4)] := by rwa [Nat.add_sub_of_le lt.le]
    have can : Nat.Coprime 10 (A*3^a) := Nat.coprime_mul_iff_right.mpr ⟨cp,(by decide : Nat.Coprime 10 3).pow_right _⟩
    have dv := order_three k (b-a) (ray_cancel A 3 a (b-a) _ (can.pow_left _) eq)
    exact bd.not_ge (Nat.le_of_dvd (by omega) dv)
  have inj : Set.InjOn f (S:Set ℕ) := by
    intro a ha b hb same; rcases lt_trichotomy a b with lt|lt|lt
    · exact (sep lt (span a ha b hb lt) same).elim
    · exact lt
    · exact (sep lt (span b hb a ha lt) same.symm).elim
  let D : Finset ℕ := {1,2,3,4,6,7,8,9}
  let E : Finset ℕ := {1,3,5,7,9}
  have dcard : D.card=8 := by decide
  have ecard : E.card=5 := by decide
  rw [←Finset.card_image_of_injOn inj,←dcard,←ecard]
  apply union_alphabets
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,nz,allow⟩ := good a ha
  have di (i : ℕ) (hi : i<k+4) : (fun n i : ℕ => (n/10^i)%10) (f a) i=(fun n i : ℕ => (n/10^i)%10) (A*3^a) i :=
    digit_congr (Nat.mod_modEq _ (10^(k+4))) hi
  have mem (i : ℕ) (hi : i<k+4) : (fun n i : ℕ => (n/10^i)%10) (f a) i ∈ Nat.digits 10 (A*3^a) := by
    rw [di i hi]; apply digit_member
    calc
      10^i ≤ 10^(k+3) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ (3^3)^(k+3) := Nat.pow_le_pow_left (by decide) _
      _ ≤ 3^a := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) lo
      _ ≤ _ := Nat.le_mul_of_pos_left _ pos
  refine ⟨Nat.mod_lt _ (by positivity),?_⟩
  rcases allow with nf|od
  · left; intro i hi; have h := mem i hi
    have small := Nat.digits_lt_base (by decide : 1<10) h
    have z : (fun n i : ℕ => (n/10^i)%10) (f a) i≠0 := fun e => nz (e ▸ h)
    have ff : (fun n i : ℕ => (n/10^i)%10) (f a) i≠5 := fun e => nf (e ▸ h)
    simp only [D,Finset.mem_insert,Finset.mem_singleton]; dsimp only at small z ff ⊢; omega
  · right; intro i hi; have h := mem i hi
    have small := Nat.digits_lt_base (by decide : 1<10) h
    have oo := Nat.odd_iff.mp (od _ h)
    simp only [E,Finset.mem_insert,Finset.mem_singleton]; dsimp only at oo small ⊢; omega

set_option maxRecDepth 8192 in
lemma odd_suffix_twelve (n : ℕ) (dv : 5^12∣n) (odd : ∀ i<12,Odd ((fun n i : ℕ => (n/10^i)%10) n i)) :
    n%10^12=773193359375 := by
  have bytes : ∀ i : Fin 12,Odd ((fun n i : ℕ => (n/10^i)%10) 773193359375 i) := by decide
  have eq := odd_suffix_unique n 773193359375 12 dv (by decide) odd (fun i hi => bytes ⟨i,hi⟩)
  change n%10^12=773193359375%10^12 at eq
  exact Eq.trans eq (by decide)

lemma realize_digits (l : List ℕ) (small : ∀ x∈l,0<x ∧ x<10)
    (compat : 5∈l → ∀ x∈l,Odd x) :
    ∃ n>300,0∉Nat.digits 10 n ∧
      (5∈Nat.digits 10 n → ∀ d∈Nat.digits 10 n,¬2∣d) ∧ dp n=l.prod := by
  let T := l++[1,1,1,1]
  let n := Nat.ofDigits 10 T
  have val (x : ℕ) (hx : x∈T) : 0<x ∧ x<10 := by
    rcases List.mem_append.mp hx with h|h
    · exact small x h
    · simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; omega
  have dg : Nat.digits 10 n=T := Nat.digits_ofDigits _ (by decide) T (fun x h => (val x h).2)
    (fun h => (val _ (List.getLast_mem h)).1.ne')
  have big : 300<n := by
    change 300<Nat.ofDigits 10 (l++[1,1,1,1])
    rw [Nat.ofDigits_append, show Nat.ofDigits 10 [1,1,1,1]=1111 by decide]
    have hh : 0<10^l.length := pow_pos (by decide) _
    omega
  refine ⟨n,big,?_,?_,?_⟩
  · rw [dg]; exact fun h => (val 0 h).1.false
  · rw [dg]; intro hf d hd
    have five : 5∈l := by
      rcases List.mem_append.mp hf with h|h
      · exact h
      · norm_num at h
    rcases List.mem_append.mp hd with h|h
    · exact (compat five d h).not_two_dvd_nat
    · simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at h; omega
  · change (Nat.digits 10 n).prod=l.prod; rw [dg]; simp [T]

lemma realize_product (P a b c : ℕ) (pc : P=2 ∨ P=5) :
    ∃ n>300,0∉Nat.digits 10 n ∧
      (5∈Nat.digits 10 n → ∀ d∈Nat.digits 10 n,¬2∣d) ∧ dp n=P^a*3^b*7^c := by
  let l := List.replicate a P++List.replicate b 3++List.replicate c 7
  have options (x : ℕ) (h : x∈l) : x=P ∨ x=3 ∨ x=7 := by
    simp only [l,List.mem_append,List.mem_replicate] at h; tauto
  have small (x : ℕ) (h : x∈l) : 0<x ∧ x<10 := by have := options x h; omega
  have compat (h : 5∈l) (x : ℕ) (hx : x∈l) : Odd x := by
    have hp := options 5 h; have ox := options x hx
    apply Nat.odd_iff.mpr; omega
  obtain ⟨n,lt,nz,co,dpv⟩ := realize_digits l small compat
  exact ⟨n,lt,nz,co,by simpa [l,List.prod_append,List.prod_replicate,mul_assoc] using dpv⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121111_R1.H2 := by
  intro middle two five n _ nz avoid
  have pure (b c : ℕ) : dp^[10] (3^b*7^c)<10 := by
    let x := 3^b*7^c
    by_cases z : 0∈Nat.digits 10 x
    · exact zero_digit_stop x 9 z
    by_cases f : 5∈Nat.digits 10 x
    · by_cases o : ∀ d∈Nat.digits 10 x,Odd d
      · exact middle b c z (Or.inr o)
      · push Not at o
        obtain ⟨d,hd,notodd⟩ := o
        exact mixed_stop x 8 f ⟨d,hd,by have h := Nat.odd_iff.not.mp notodd; omega⟩
    · exact middle b c z (Or.inl f)
  rw [show dp^[11] n=dp^[10] (dp n) from Function.iterate_succ_apply dp 10 n]
  by_cases ff : 5∈Nat.digits 10 n
  · obtain ⟨a,b,c,e⟩ := factors_odd_family n
      (fun d hd => Nat.not_even_iff_odd.mp (fun h => avoid ff d hd (even_iff_two_dvd.mp h)))
    rw [e]
    cases a with
    | zero => simpa using pure b c
    | succ a =>
      let x := 5^(a+1)*3^b*7^c
      have unit : Odd x := ((by decide : Odd (5:ℕ)).pow).mul ((by decide : Odd (3:ℕ)).pow) |>.mul ((by decide : Odd (7:ℕ)).pow)
      have dv : 5∣x := (dvd_pow_self 5 (Nat.succ_ne_zero a)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      have digit5 := five_last x (by dsimp [x]; positivity) dv unit
      by_cases odd : ∀ d∈Nat.digits 10 x,Odd d
      · exact five _ b c (by omega) odd
      · push Not at odd
        obtain ⟨d,hd,notodd⟩ := odd
        exact mixed_stop x 8 digit5 ⟨d,hd,by have h := Nat.odd_iff.not.mp notodd; omega⟩
  · obtain ⟨a,b,c,e⟩ := factors_even_family n nz ff
    rw [e]
    cases a with
    | zero => simpa using pure b c
    | succ a =>
      let x := 2^(a+1)*3^b*7^c
      have dv : 2∣x := (dvd_pow_self 2 (Nat.succ_ne_zero a)).trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
      by_cases z : 0∈Nat.digits 10 x
      · exact zero_digit_stop x 9 z
      by_cases y : 5∈Nat.digits 10 x
      · exact mixed_stop x 8 y (even_last x (by dsimp [x]; positivity) dv)
      exact two _ b c (by omega) (fun d hd => ⟨fun eq => z (eq ▸ hd),fun eq => y (eq ▸ hd)⟩)

theorem from_tail (tail : OMA.R_oeis_a121111_R1.H2) : H1 ∧ H2 ∧ H3 := by
  have all (P a b c : ℕ) (pc : P=2 ∨ P=5) : dp^[10] (P^a*3^b*7^c)<10 := by
    obtain ⟨n,lt,nz,co,val⟩ := realize_product P a b c pc
    have h := tail n lt nz co
    rw [show dp^[11] n=dp^[10] (dp n) from Function.iterate_succ_apply dp 10 n,val] at h
    exact h
  refine ⟨?_,?_,?_⟩
  · intro b c _ _; simpa using all 2 0 b c (Or.inl rfl)
  · intro a b c _ _; exact all 2 a b c (Or.inl rfl)
  · intro a b c _ _; exact all 5 a b c (Or.inr rfl)

end OMA.R_oeis_a121111_R1_H2_R1
