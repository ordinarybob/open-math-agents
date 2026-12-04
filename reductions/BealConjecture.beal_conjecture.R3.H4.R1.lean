import OMAReductions.R_BealConjecture_beal_conjecture_R3
import Mathlib

/-!
# Power residues in the ramified branch of the Beal reduction

Credit goes to @ordinarybob.

A putative equality gives u^p+v^p=(s*t)^r. The linear factor gives
s=p*k and u+v=p^(r-1)*k^r. The prime-support hypothesis implies
t is 1 modulo 2p, so t is at least 2p+1.

For distinct prime exponents, both p and u+v are rth powers modulo the
entire product uv. Indeed (u+v)^p=u^p+v^p in Z/(uv). The sum is a unit,
and a Bezout identity for p,r extracts an rth root of u+v. Dividing s
by that unit root yields an rth root of p. This excludes any prime q
dividing uv with r | q-1 and p^((q-1)/r) not equal to 1 modulo q.
At q=2r+1, p must be 1 or -1 modulo q. The eight primes below 200
excluded by this criterion when (p,r)=(17,5) are checked explicitly.

There is a complementary constraint at B=u+v. The binomial expansion
of v^p=(-u+B)^p through degree two, along with p | choose(p,2) for
odd p and p | B, gives t^r=u^(p-1) modulo B, and likewise for v.
If gcd(p-1,r)=1, this also makes each summand an rth power modulo B.

H1 consists of the equal-exponent case (Fermat's last theorem), cubic or
quartic output (Darmon-Merel and Poonen, since a fourth power is a square), and
p=5,7,11,13 with p dividing u+v (Billerey-Chen-Dieulefait-Freitas, as collected in
Theorem 11.5 of Chen's survey). H2 isolates p=3. Jaswal's October 2026
preprint claims the full cubic input case. The modularity and preprint theorems in H1 and H2 remain external inputs. H3 is the
remaining large-prime case with the new arithmetic restrictions.

For fixed distinct odd primes p,r, Chebotarev gives relative prime density
1/r for the excluded primes q=1 mod r at which p is not an rth power.
Over Q(zeta_r), T^r-p is Eisenstein at a prime above p. The splitting
field has degree r(r-1) over Q. The r-1 nonidentity elements of the kernel
over Q(zeta_r) form a conjugacy-stable set. These are precisely the
excluded Frobenius elements away from pr. Their reciprocal sum diverges,
so the integers avoiding all of them have density zero by the finite
sieve product. This density argument is an application of the external
Chebotarev theorem. The finite sieve and residue restrictions are proved below.
 
References
https://doi.org/10.1515/crll.1997.490.81
https://arxiv.org/abs/2507.15149
https://doi.org/10.1515/crelle-2025-0014
https://manvirjaswal.github.io/papers/x3-y3-zn/
https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1
open Finset

def H1 : Prop :=
  ∀ u v c p r : ℕ, 0<u → 0<v → u.Coprime v → p.Prime → Odd p → p≠3 →
    (r=4 ∨ (r.Prime ∧ Odd r)) → p∣u+v → (p<17 ∨ r<5 ∨ p=r) →
    u^p+v^p ≠ c^r

def H2 : Prop :=
  ∀ u v c r : ℕ, 0<u → 0<v → u.Coprime v → 3∣u+v → 3≤r →
    u^3+v^3 ≠ c^r

def H3 : Prop :=
  ∀ u v p r k t : ℕ,0<u → 0<v → u.Coprime v → p.Prime → r.Prime →
    17≤p → 5≤r → p≠r → 0<k → 2*p+1≤t → t ≡ 1 [MOD 2*p] →
    u+v=p^(r-1)*k^r →
    (∃ a b : ℕ,a^r ≡ p [MOD u*v] ∧ b^r ≡ u+v [MOD u*v]) →
    u^(p-1) ≡ t^r [MOD u+v] → v^(p-1) ≡ t^r [MOD u+v] →
    u^p+v^p ≠ (p*k*t)^r

lemma power_descent {G : Type*} [CommGroup G] (x y : G) (p r : ℕ)
    (cop : p.Coprime r) (eq : x^p=y^r) : ∃ a : G,a^r=x := by
  let A := Nat.gcdA p r
  let B := Nat.gcdB p r
  have bez : (p:ℤ)*A+(r:ℤ)*B=1 := by
    have hh := (Nat.gcd_eq_gcd_ab p r).symm
    simpa [A,B,cop.gcd_eq_one] using hh
  refine ⟨y^A*x^B,?_⟩
  calc
    (y^A*x^B)^r = (y^(r:ℤ))^A * x^((r:ℤ)*B) := by
      rw [mul_pow,←zpow_natCast,←zpow_natCast,←zpow_mul,←zpow_mul,←zpow_mul]
      rw [mul_comm A (r:ℤ),mul_comm B (r:ℤ)]
    _ = (x^(p:ℤ))^A*x^((r:ℤ)*B) := by simp only [zpow_natCast,eq]
    _ = x := by rw [←zpow_mul,←zpow_add,bez,zpow_one]

lemma separated_power {R : Type*} [CommRing R] (a b : R) (ab : a*b=0) (n : ℕ) :
    (a+b)^(n+1)=a^(n+1)+b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a^(n+1)*b=0 := by rw [pow_succ,mul_assoc,ab,mul_zero]
    have f : b^(n+1)*a=0 := by rw [pow_succ,mul_assoc,mul_comm b a,ab,mul_zero]
    calc
      _ = (a^(n+1)+b^(n+1))*(a+b) := by rw [pow_succ _ (n+1),ih]
      _ = a^(n+1)*a+b^(n+1)*b := by rw [add_mul,mul_add,mul_add,e,f]; ring
      _ = _ := by rw [pow_succ _ (n+1),pow_succ b (n+1)]

lemma simple_signature (u v p r s t : ℕ) (po : Odd p) (lin : (u+v)*p=s^r)
    (cof : (u^p+v^p)/(u+v)=p*t^r) :
    u^p+v^p=(s*t)^r := by
  calc
    _ = ((u^p+v^p)/(u+v))*(u+v) := (Nat.div_mul_cancel (po.nat_add_dvd_pow_add_pow u v)).symm
    _ = ((u+v)*p)*t^r := by rw [cof]; ring
    _ = _ := by rw [lin,mul_pow]

lemma roots_mod_product (u v p r s t : ℕ) (hu : 0<u) (hv : 0<v) (cop : u.Coprime v)
    (pp : 0<p) (rr : 0<r) (pr : p.Coprime r) (lin : (u+v)*p=s^r)
    (eq : u^p+v^p=(s*t)^r) :
    ∃ a b : ℕ, a^r ≡ p [MOD u*v] ∧ b^r ≡ u+v [MOD u*v] := by
  let N := u*v
  have pos : 0<N := Nat.mul_pos hu hv
  let : NeZero N := ⟨pos.ne'⟩
  let x : ZMod N := (u+v:ℕ)
  let y : ZMod N := (s*t:ℕ)
  have zero : (u:ZMod N)*(v:ZMod N)=0 := by rw [←Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl N)
  have xy : x^p=y^r := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero pp.ne'
    have sep := separated_power (u:ZMod N) v zero k
    have orig := congrArg (fun w : ℕ => (w:ZMod N)) eq
    push_cast at orig
    dsimp only [x,y]; push_cast
    rw [hk,Nat.succ_eq_add_one,sep]; simpa [hk] using orig
  have xc : (u+v).Coprime N := Nat.coprime_mul_iff_right.mpr
    ⟨Nat.coprime_self_add_left.mpr cop.symm,Nat.coprime_add_self_left.mpr cop⟩
  have ix : IsUnit x := (ZMod.isUnit_iff_coprime _ _).mpr xc
  have iy : IsUnit y := (isUnit_pow_iff rr.ne').mp (xy ▸ ix.pow p)
  obtain ⟨X,hX⟩ := ix
  obtain ⟨Y,hY⟩ := iy
  have eqU : X^p=Y^r := Units.ext (by simpa only [Units.val_pow_eq_pow_val,hX,hY] using xy)
  obtain ⟨b,hb⟩ := power_descent X Y p r pr eqU
  have br : (b : ZMod N)^r=x := by rw [←Units.val_pow_eq_pow_val,hb,hX]
  let a : ZMod N := (s:ZMod N)*(↑(b⁻¹) : ZMod N)
  have ll : x*(p:ZMod N)=(s:ZMod N)^r := by
    simpa [x] using congrArg (fun w : ℕ => (w:ZMod N)) lin
  have ar : a^r=p := by
    dsimp only [a]; rw [mul_pow,←ll,←br,←Units.val_pow_eq_pow_val,←Units.val_pow_eq_pow_val,inv_pow]
    rw [mul_right_comm,←Units.val_mul]; simp
  refine ⟨a.val,(b:ZMod N).val,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff _ _ N).mp
    simpa only [Nat.cast_pow,ZMod.natCast_zmod_val] using ar
  · apply (ZMod.natCast_eq_natCast_iff _ _ N).mp
    simpa only [Nat.cast_pow,ZMod.natCast_zmod_val] using br

lemma taylor_two (a b : ℤ) (k : ℕ) :
    ∃ c : ℤ, (a+b)^(k+2)=a^(k+2)+(k+2:ℕ)*a^(k+1)*b+
      ((k+2).choose 2:ℤ)*a^k*b^2+b^3*c := by
  induction k with
  | zero => refine ⟨0,?_⟩; norm_num; ring
  | succ k ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c*(a+b)+((k+2).choose 2:ℤ)*a^k,?_⟩
    have cc : ((k+3).choose 2:ℤ)=(k+2:ℕ)+((k+2).choose 2:ℤ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
    change (a+b)^((k+2)+1)=a^((k+2)+1)+((k+3:ℕ):ℤ)*a^(k+2)*b+
      ((k+3).choose 2:ℤ)*a^(k+1)*b^2+b^3*(c*(a+b)+((k+2).choose 2:ℤ)*a^k)
    rw [pow_succ (a+b),hc,cc]; push_cast; simp only [pow_succ]; ring

lemma odd_choose_two (p : ℕ) (ho : Odd p) : p ∣ p.choose 2 := by
  obtain ⟨j,e⟩ := ho
  refine ⟨j,?_⟩
  rw [Nat.choose_two_right]
  have sub : p-1=j*2 := by omega
  rw [sub,←Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0<2)]

lemma cofactor_residue (u v p r t : ℕ) (pos : 0<u+v) (hp : 2≤p) (odd : Odd p)
    (dv : p∣u+v) (cof : (u^p+v^p)/(u+v)=p*t^r) :
    u^(p-1) ≡ t^r [MOD u+v] := by
  obtain ⟨k,pk⟩ : ∃ k : ℕ,p=k+2 := ⟨p-2,by omega⟩
  obtain ⟨j,cj⟩ := odd_choose_two p odd
  obtain ⟨L,hL⟩ := dv
  let B : ℤ := (u:ℤ)+v
  have bs : -(u:ℤ)+B=(v:ℤ) := by dsimp [B]; ring
  have bp : B=p*(L:ℤ) := by dsimp [B]; exact_mod_cast hL
  obtain ⟨c,E⟩ := taylor_two (-(u:ℤ)) B k
  have ev : Even (k+1) := by obtain ⟨l,e⟩ := odd; exact ⟨l,by omega⟩
  rw [bs,←pk,odd.neg_pow,ev.neg_pow] at E
  have gj : (p.choose 2:ℤ)=p*(j:ℤ) := by exact_mod_cast cj
  rw [gj] at E
  have zz : (u^p+v^p)=(p*t^r)*(u+v) := by
    rw [←cof]; exact (Nat.div_mul_cancel (odd.nat_add_dvd_pow_add_pow u v)).symm
  have zw : (u:ℤ)^p+(v:ℤ)^p=(p:ℤ)*(t:ℤ)^r*B := by dsimp [B]; exact_mod_cast zz
  have pn : (p:ℤ)*B≠0 := by
    have hb : (0:ℤ)<B := by dsimp [B]; exact_mod_cast pos
    have pp : (0:ℤ)<p := by exact_mod_cast (by omega : 0<p)
    exact (mul_pos pp hb).ne'
  have remainder : (t:ℤ)^r-(u:ℤ)^(k+1)=B*((j:ℤ)*(-(u:ℤ))^k+(L:ℤ)*c) := by
    apply mul_left_cancel₀ pn
    calc
      _ = (u:ℤ)^p+(v:ℤ)^p-(p:ℤ)*B*(u:ℤ)^(k+1) := by rw [zw]; ring
      _ = (p:ℤ)*B^2*((j:ℤ)*(-(u:ℤ))^k)+B^3*c := by rw [E]; ring
      _ = _ := by rw [bp]; ring
  rw [Nat.modEq_iff_dvd]
  refine ⟨(j:ℤ)*(-(u:ℤ))^k+(L:ℤ)*c,?_⟩
  push_cast
  have sub : p-1=k+1 := by omega
  simpa [sub,B] using remainder

lemma linear_normalization (u v p r s : ℕ) (pp : p.Prime) (rr : 0<r)
    (lin : (u+v)*p=s^r) : ∃ k : ℕ,s=p*k ∧ u+v=p^(r-1)*k^r := by
  have dp : p∣s^r := lin ▸ dvd_mul_left _ _
  obtain ⟨k,sk⟩ := pp.dvd_of_dvd_pow dp
  refine ⟨k,sk,?_⟩
  apply Nat.eq_of_mul_eq_mul_right pp.pos
  rw [lin,sk,mul_pow]
  have e : p^(r-1)*p=p^r := by rw [←pow_succ]; congr 1; omega
  rw [mul_right_comm, e]

lemma supported_residue (t p : ℕ) (ht : 0<t)
    (supp : ∀ q : ℕ, q.Prime → q∣t → 2*p∣q-1) :
    t ≡ 1 [MOD 2*p] := by
  have all (q : ℕ) (hq : q∈t.primeFactorsList) : q ≡ 1 [MOD 2*p] := by
    have h := Nat.mem_primeFactors.mp (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq)
    exact (Nat.modEq_iff_dvd' h.1.one_lt.le).mpr (supp q h.1 h.2.1) |>.symm
  rw [←Nat.prod_primeFactorsList ht.ne']
  generalize hz : t.primeFactorsList=L at all ⊢
  clear hz
  induction L with
  | nil => exact Nat.ModEq.refl 1
  | cons q L ih =>
    have hq := all q (by simp)
    have hl := ih (fun j hj => all j (by simp [hj]))
    simpa only [List.prod_cons,mul_one] using hq.mul hl

lemma prime_residue_test {q N p r a : ℕ} (hq : q.Prime) (d : q∣N) (nd : ¬q∣p)
    (rr : 0<r) (hr : r∣q-1) (hroot : a^r ≡ p [MOD N]) :
    (p:ZMod q)^((q-1)/r)=1 := by
  let : Fact q.Prime := ⟨hq⟩
  have e : (a:ZMod q)^r=(p:ZMod q) := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hroot.of_dvd d)
  have nz : (p:ZMod q)≠0 := fun h => nd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have nza : (a:ZMod q)≠0 := by intro z; rw [z,zero_pow rr.ne'] at e; exact nz e.symm
  rw [←e,←pow_mul,Nat.mul_div_cancel' hr]
  exact ZMod.pow_card_sub_one_eq_one nza

lemma safe_prime_test {q N p r a : ℕ} (hq : q.Prime) (d : q∣N) (nd : ¬q∣p)
    (rr : 0<r) (safe : q=2*r+1) (root : a^r ≡ p [MOD N]) :
    (p:ZMod q)=1 ∨ (p:ZMod q)= -1 := by
  let : Fact q.Prime := ⟨hq⟩
  have fac : q-1=2*r := by omega
  have di : r∣q-1 := ⟨2,by rw [fac,mul_comm]⟩
  have z := prime_residue_test hq d nd rr di root
  rw [fac,Nat.mul_div_cancel _ rr] at z
  exact sq_eq_one_iff.mp z

lemma mod_power_descent {N u t e r : ℕ} (hp : 0<N) (er : e.Coprime r)
    (cu : u.Coprime N) (rp : 0<r) (E : u^e ≡ t^r [MOD N]) : ∃ a : ℕ,a^r ≡ u [MOD N] := by
  let : NeZero N := ⟨hp.ne'⟩
  have eq : (u:ZMod N)^e=(t:ZMod N)^r := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ N).mpr E
  have iu : IsUnit (u:ZMod N) := (ZMod.isUnit_iff_coprime _ _).mpr cu
  have it : IsUnit (t:ZMod N) := (isUnit_pow_iff rp.ne').mp (eq ▸ iu.pow e)
  obtain ⟨U,hU⟩ := iu
  obtain ⟨T,hT⟩ := it
  have eqU : U^e=T^r := Units.ext (by simpa only [Units.val_pow_eq_pow_val,hU,hT] using eq)
  obtain ⟨A,hA⟩ := power_descent U T e r er eqU
  have ar : (A:ZMod N)^r=u := by rw [←Units.val_pow_eq_pow_val,hA,hU]
  refine ⟨(A:ZMod N).val,(ZMod.natCast_eq_natCast_iff _ _ N).mp ?_⟩
  simpa only [Nat.cast_pow,ZMod.natCast_zmod_val] using ar

lemma sum_modulus_root (u v p r t : ℕ) (pos : 0<u+v) (hp : 2≤p) (odd : Odd p)
    (rr : 0<r) (cop : u.Coprime v) (er : (p-1).Coprime r) (dv : p∣u+v)
    (cof : (u^p+v^p)/(u+v)=p*t^r) : ∃ a : ℕ, a^r ≡ u [MOD u+v] :=
  mod_power_descent pos er (Nat.coprime_self_add_right.mpr cop) rr
    (cofactor_residue u v p r t pos hp odd dv cof)

lemma exclude_prime {q N p r a : ℕ} (hq : q.Prime) (nd : ¬q∣p)
    (rr : 0<r) (hr : r∣q-1) (bad : (p:ZMod q)^((q-1)/r) ≠ 1)
    (root : a^r ≡ p [MOD N]) : ¬q∣N :=
  fun d => bad (prime_residue_test hq d nd rr hr root)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
lemma signature_17_5_exclusions {N a : ℕ} (root : a^5 ≡ 17 [MOD N]) :
    ∀ q∈({11,31,41,61,71,131,151,191}:Finset ℕ),¬q∣N := by
  intro q h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    apply exclude_prime (p:=17) (r:=5) (a:=a) (by decide) (by decide) (by decide) (by decide) _ root <;> decide

lemma forbidden_product (P : Finset ℕ) (p r N a : ℕ) (rr : 0<r)
    (tests : ∀ q∈P, q.Prime ∧ ¬q∣p ∧ r∣q-1 ∧ (p:ZMod q)^((q-1)/r)≠1)
    (root : a^r ≡ p [MOD N]) : (∏ q∈P,q).Coprime N := by
  apply Nat.coprime_prod_left_iff.mpr
  intro q hq
  obtain ⟨prime,nd,div,bad⟩ := tests q hq
  exact prime.coprime_iff_not_dvd.mpr (exclude_prime prime nd rr div bad root)

lemma finite_sieve_count (P : Finset ℕ) (p r : ℕ) (rr : 0<r)
    (tests : ∀ q∈P, q.Prime ∧ ¬q∣p ∧ r∣q-1 ∧ (p:ZMod q)^((q-1)/r)≠1) :
    let D := ∏ q∈P,q
    ∀ A : Finset ℕ,(∀ n∈A,n<D ∧ ∃ a,a^r ≡ p [MOD n]) → A.card≤D.totient := by
  classical
  dsimp only
  intro A good
  rw [Nat.totient_eq_card_coprime]
  apply Finset.card_le_card; intro n hn
  obtain ⟨lt,a,ar⟩ := good n hn
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,forbidden_product P p r n a rr tests ar⟩

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3.H4 := by
  intro low cube remaining u v p r s t hu hv cop pp op rr div lin _ ht supp cofactor
  have eq := simple_signature u v p r s t op lin cofactor
  have rg : 3≤r := by
    rcases rr with e|⟨prime,odd⟩
    · omega
    · have lb := prime.two_le; have nr := odd.not_two_dvd_nat; omega
  by_cases cubeCase : p=3
  · subst p; exact cube u v (s*t) r hu hv cop div rg eq
  by_cases earlier : p<17 ∨ r<5 ∨ p=r
  · exact low u v (s*t) p r hu hv cop pp op cubeCase rr div earlier eq
  push Not at earlier
  obtain ⟨gp,gr,ne⟩ := earlier
  have pr : r.Prime := by
    rcases rr with e|h
    · omega
    · exact h.1
  have pc : p.Coprime r := pp.coprime_iff_not_dvd.mpr (fun d => ne ((Nat.prime_dvd_prime_iff_eq pp pr).mp d))
  obtain ⟨k,sk,form⟩ := linear_normalization u v p r s pp (by omega) lin
  have kp : 0<k := by
    by_contra! z
    have zk : k=0 := by omega
    rw [zk,mul_zero] at sk
    rw [sk,zero_pow (by omega : r≠0)] at lin
    exact (Nat.mul_pos (by omega) pp.pos).ne' lin
  have ts := supported_residue t p (by omega) supp
  have tg : 2*p+1≤t := by
    have d := (Nat.modEq_iff_dvd' ht.le).mp ts.symm
    have l := Nat.le_of_dvd (by omega : 0<t-1) d
    omega
  have roots := roots_mod_product u v p r s t hu hv cop pp.pos (by omega) pc lin eq
  have uc := cofactor_residue u v p r t (by omega) pp.two_le op div cofactor
  have vc := cofactor_residue v u p r t (by omega) pp.two_le op (by simpa [add_comm] using div)
    (by simpa [add_comm] using cofactor)
  exact remaining u v p r k t hu hv cop pp pr gp gr ne kp tg ts form roots uc
    (by simpa only [add_comm v u] using vc) (by simpa only [sk] using eq)

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1
