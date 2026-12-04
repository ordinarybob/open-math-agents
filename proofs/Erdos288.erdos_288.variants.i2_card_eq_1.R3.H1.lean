import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3
import Mathlib

/-!
# Complementary divisors in an interval harmonic sum

Clear the denominators using L = lcm(1,...,b). If the interval sum plus 1/d is an integer,
v = L/d is a positive integer. A prime p with b/m < p ≤ b and p² > b contributes one
power of p to L. Let J be the multiples of p in the interval and multiply the cleared
equation by m!. Their contribution modulo p is (L/p) times the positive integer
R = Σ_{j∈J} m!/(j/p). There are at most m such terms, so 0 < R ≤ m m! if J is nonempty.
For p > m m! this forces p to divide d.

The interval is long enough to contain a multiple of a prime obtained from Bertrand's
postulate at b/16. This gives d ≥ 9. The harmonic sum above b/2 is at most 7/8
for b ≥ 96, hence the interval must start at or below b/2. Now every prime p ≤ b
has a multiple in the interval. In particular the forcing argument works at any fixed
depth m for sufficiently large b.

For the required comparison it suffices to take m = 16. The primes in (2n/3,n] are absent
from the central binomial coefficient at n. Their product times that coefficient divides
lcm(1,...,2n). Taking logarithms gives an exponential lower bound on the product of the
primes in (n,2n]. The elementary Chebyshev bounds for prime powers and primorials give a
smaller upper bound for v. This proof uses Bertrand's postulate, the central binomial
coefficient and elementary real asymptotics. The prime number theorem is unnecessary.

Credit: @ordinarybob. The prescribed endpoint residue comes from the parent reduction.
-/

namespace OMA.HarmonicInterval
open Finset Nat Real Chebyshev Filter Asymptotics

lemma pnat_interval (a b : ℕ+) :
    (∑ j ∈ Set.Icc a b, (j⁻¹ : ℚ)) =
    ∑ j ∈ Finset.Icc (a:ℕ) (b:ℕ), (j:ℚ)⁻¹ := by
  have he : (Set.Icc a b).toFinset=Finset.Icc a b := by ext x; simp
  rw [he,← PNat.map_subtype_embedding_Icc a b]
  exact (Finset.sum_map (Finset.Icc a b) (Function.Embedding.subtype (fun n : ℕ => 0<n))
    (fun j : ℕ => (j:ℚ)⁻¹)).symm

lemma divides_lcm {b j : ℕ} (hj : 0 < j) (hb : j ≤ b) : j ∣ Nat.lcmUpto b := by
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨hj,hb⟩)

lemma clear_sum (a b : ℕ) (ha : 0<a) :
    (Nat.lcmUpto b:ℚ)*(∑ j ∈ Finset.Icc a b, (j:ℚ)⁻¹) =
    ((∑ j ∈ Finset.Icc a b, Nat.lcmUpto b / j : ℕ):ℚ) := by
  rw [Finset.mul_sum,Nat.cast_sum]
  apply sum_congr rfl; intro j hj
  obtain ⟨haj,hjb⟩ := mem_Icc.mp hj
  rw [Nat.cast_div (divides_lcm (ha.trans_le haj) hjb) (by exact_mod_cast Nat.ne_of_gt (ha.trans_le haj)),div_eq_mul_inv]

lemma clear_interval (a b d n : ℕ) (ha : 0<a) (hd : 0<d)
    (eq : (∑ j ∈ Finset.Icc a b, (j:ℚ)⁻¹) + (d:ℚ)⁻¹ = n) :
    ∃ v : ℕ, 0<v ∧ Nat.lcmUpto b = v*d ∧
      (∑ j ∈ Finset.Icc a b, Nat.lcmUpto b / j) + v = Nat.lcmUpto b*n := by
  let L := Nat.lcmUpto b
  let A := ∑ j ∈ Finset.Icc a b, L / j
  have hh := congrArg (fun z : ℚ => (L:ℚ)*z) eq
  change (L:ℚ)*(_ + _) = _ at hh
  rw [mul_add,clear_sum a b ha] at hh
  change (A:ℚ)+(L:ℚ)*(d:ℚ)⁻¹=(L:ℚ)*(n:ℚ) at hh
  have ed : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (A:ℚ)*d+L=((L*n:ℕ):ℚ)*d := by
    push_cast; field_simp [ed] at hh; linarith
  have nat : A*d+L=L*n*d := by exact_mod_cast he
  have low : A ≤ L*n := Nat.le_of_mul_le_mul_right (by omega : A*d ≤ (L*n)*d) hd
  refine ⟨L*n-A,?_,?_,by dsimp [A,L] at *; omega⟩
  · have pos := Nat.lcmUpto_pos b
    by_contra! h; have e : A=L*n := by omega
    rw [e] at nat; change 0<L at pos; omega
  · change L=(L*n-A)*d
    rw [Nat.sub_mul]; omega

lemma coefficient_bounds (a b m p : ℕ) (ha : 0<a) (hp : 0<p) (depth : b/p ≤ m)
    (meet : ∃ j ∈ Finset.Icc a b, p ∣ j) :
    let J := (Finset.Icc a b).filter (fun j => p ∣ j)
    let R := ∑ j ∈ J, m.factorial / (j/p)
    0 < R ∧ R ≤ m*m.factorial := by
  dsimp only
  let J := (Finset.Icc a b).filter (fun j => p ∣ j)
  have indices (j : ℕ) (hj : j ∈ J) : j/p ∈ Finset.Icc 1 m := by
    obtain ⟨hj,dv⟩ := mem_filter.mp hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    have jp := Nat.le_of_dvd (ha.trans_le lo) dv
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr (by simpa using jp),
      (Nat.div_le_div_right hi).trans depth⟩
  have cnt : J.card ≤ m := by
    have bound : J.card ≤ (Finset.Icc 1 m).card := by
      apply Finset.card_le_card_of_injOn (fun j => j/p) indices
      intro x hx y hy eq
      have ex := Nat.div_mul_cancel (mem_filter.mp hx).2
      have ey := Nat.div_mul_cancel (mem_filter.mp hy).2
      change x/p=y/p at eq
      exact ex.symm.trans ((congrArg (fun k => k*p) eq).trans ey)
    simpa using bound
  have pos (j : ℕ) (hj : j∈J) : 0 < m.factorial/(j/p) := by
    have h := mem_Icc.mp (indices j hj)
    have dv := Nat.dvd_factorial h.1 h.2
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) dv) h.1
  constructor
  · obtain ⟨j,hj,dv⟩ := meet
    have mem : j∈J := mem_filter.mpr ⟨hj,dv⟩
    exact (pos j mem).trans_le (Finset.single_le_sum (f:=fun t => m.factorial/(t/p)) (fun _ _ => Nat.zero_le _) mem)
  · change (∑ j ∈ J, m.factorial/(j/p)) ≤ _
    calc
      _ ≤ ∑ _j ∈ J, m.factorial := Finset.sum_le_sum (fun j _ => Nat.div_le_self ..)
      _ = J.card*m.factorial := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ cnt

lemma single_prime_in_lcm {p b : ℕ} (hp : p.Prime) (pb : p≤b) (small : b<p^2) :
    ¬p ∣ Nat.lcmUpto b / p := by
  have pl : p ∣ Nat.lcmUpto b := Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hp.one_le,pb⟩)
  rintro ⟨t,ht⟩
  have bad : p^2 ∣ Nat.lcmUpto b := by
    refine ⟨t,?_⟩
    calc
      _ = (Nat.lcmUpto b/p)*p := (Nat.div_mul_cancel pl).symm
      _ = _ := by rw [ht]; ring
  have high := (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero b)).mp bad
  rw [Nat.factorization_lcmUpto b hp,Nat.log_eq_of_pow_le_of_lt_pow (by simpa using pb : p^1 ≤ b) small] at high
  omega

lemma scale_summand (L j p F : ℕ) (hp : p.Prime) (hj : 0<j)
    (jl : j∣L) (pl : p∣L) (factor : p∣j → j/p ∣ F) :
    (F : ZMod p)*((L/j : ℕ) : ZMod p) =
    if p∣j then ((F/(j/p) : ℕ) : ZMod p)*((L/p : ℕ) : ZMod p) else 0 := by
  by_cases div : p∣j
  · rw [if_pos div]
    have jr := Nat.div_mul_cancel div
    have x := Nat.div_mul_cancel jl
    have y := Nat.div_mul_cancel pl
    have u := Nat.div_mul_cancel (factor div)
    have z : (L/j)*(j/p) = L/p := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      rw [mul_assoc,jr,x,y]
    have eq : F*(L/j)=(F/(j/p))*(L/p) := by
      calc
        _ = ((F/(j/p))*(j/p))*(L/j) := by rw [u]
        _ = (F/(j/p))*((L/j)*(j/p)) := by ring
        _ = _ := by rw [z]
    exact_mod_cast congrArg (fun k : ℕ => (k:ZMod p)) eq
  · rw [if_neg div]
    have d : p∣L/j := (hp.dvd_mul.mp ((Nat.div_mul_cancel jl).symm ▸ pl)).resolve_right div
    rw [(ZMod.natCast_eq_zero_iff ..).mpr d,mul_zero]

lemma prime_forced (a b d n v m p : ℕ) (ha : 0<a) (hp : p.Prime) (pb : p ≤ b)
    (depth : b/p  ≤  m) (small : b<p^2) (large : m*m.factorial < p)
    (meet : ∃ j ∈ Finset.Icc a b, p∣j)
    (ld : Nat.lcmUpto b=v*d) (total : (∑ j ∈ Finset.Icc a b, Nat.lcmUpto b / j)+v = Nat.lcmUpto b*n) :
    p∣d := by
  classical
  let L := Nat.lcmUpto b
  let I := Finset.Icc a b
  let J := I.filter (fun j => p∣j)
  let F := m.factorial
  let R := ∑ j ∈ J, F/(j/p)
  haveI : Fact p.Prime := ⟨hp⟩
  have pl : p∣L := divides_lcm hp.pos pb
  have units := single_prime_in_lcm hp pb small
  have RR : 0<R ∧ R ≤ m*m.factorial := coefficient_bounds a b m p ha hp.pos depth meet
  have scaled : (F:ZMod p) * ((∑ j ∈ I, L/j : ℕ) : ZMod p) =
      (R:ZMod p) * ((L/p : ℕ):ZMod p) := by
    dsimp only [R,J]
    rw [Nat.cast_sum,Finset.mul_sum,Nat.cast_sum,Finset.sum_mul,Finset.sum_filter]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_Icc.mp hj
    apply scale_summand L j p F hp (ha.trans_le hj'.1) (divides_lcm (ha.trans_le hj'.1) hj'.2) pl
    intro dj
    exact Nat.dvd_factorial ((Nat.le_div_iff_mul_le hp.pos).mpr
      (by simpa using Nat.le_of_dvd (ha.trans_le hj'.1) dj)) ((Nat.div_le_div_right hj'.2).trans depth)
  by_contra notD
  have pd : p∣v*d := by rw [←ld]; exact pl
  have pv := (hp.dvd_mul.mp pd).resolve_right notD
  have e : ((∑ j ∈ I, L/j : ℕ) : ZMod p)+(v:ZMod p)=(L:ZMod p)*(n:ZMod p) := by
    exact_mod_cast congrArg (fun k : ℕ => (k:ZMod p)) total
  rw [(ZMod.natCast_eq_zero_iff ..).mpr pv,(ZMod.natCast_eq_zero_iff ..).mpr pl,add_zero,zero_mul] at e
  rw [e,mul_zero] at scaled
  have rnon : (R:ZMod p)≠0 := by
    intro h; have hle := Nat.le_of_dvd RR.1 ((ZMod.natCast_eq_zero_iff ..).mp h); omega
  have unon : ((L/p:ℕ):ZMod p)≠0 := fun h => units ((ZMod.natCast_eq_zero_iff ..).mp h)
  exact (mul_ne_zero rnon unon) scaled.symm

lemma tail_piece (u k : ℕ) (hu : 0<u) :
    (∑ j ∈ Finset.Ioc u (u+k), (j:ℚ)⁻¹)  ≤  (k:ℚ)/(u:ℚ) := by
  calc
    _  ≤  ∑ _j ∈ Finset.Ioc u (u+k), (u:ℚ)⁻¹ := by
      apply Finset.sum_le_sum; intro j hj
      exact inv_anti₀ (by exact_mod_cast hu) (by exact_mod_cast (mem_Ioc.mp hj).1.le)
    _ = _ := by simp [div_eq_mul_inv]

lemma half_tail (a b : ℕ) (large : 96 ≤ b) (half : b/2<a) :
    (∑ j ∈ Finset.Icc a b, (j:ℚ)⁻¹)  ≤  7/8 := by
  let t := b/4
  have ht : 24 ≤ t := by dsimp [t]; omega
  have bound : Finset.Icc a b ⊆ Finset.Ioc (2*t) (4*t+3) := by
    intro j hj; obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    apply mem_Ioc.mpr; dsimp [t] at *; omega
  have part := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ => (j:ℚ)⁻¹) bound (by intros; positivity)
  have spl := Finset.sum_Ioc_consecutive (fun j : ℕ => (j:ℚ)⁻¹) (by omega : 2*t ≤ 3*t) (by omega : 3*t ≤ 4*t+3)
  rw [←spl] at part
  have B1 := tail_piece (2*t) t (by omega)
  have B2 := tail_piece (3*t) (t+3) (by omega)
  rw [show 2*t+t=3*t by omega] at B1
  rw [show 3*t+(t+3)=4*t+3 by omega] at B2
  apply part.trans ((add_le_add B1 B2).trans ?_)
  push_cast
  have pos : (0:ℚ)<t := by exact_mod_cast (by omega : 0<t)
  have ht' : (24:ℚ) ≤ t := by exact_mod_cast ht
  rw [div_add_div _ _ (by positivity) (by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith only [ht',pos,mul_nonneg pos.le (sub_nonneg.mpr ht')]

lemma initial_width (a b d n : ℕ) (ha : 0<a) (hab : a ≤ b) (hd : 0<d) (hn : 0<n)
    (eq : (∑ j ∈ Finset.Icc a b,(j:ℚ)⁻¹)+(d:ℚ)⁻¹=n) :
    a  ≤  2*(b+1-a) := by
  let s := ∑ j ∈ Finset.Icc a b, (j:ℚ)⁻¹
  have pos : 0<s := by
    have h := Finset.single_le_sum (f:=fun j : ℕ => (j:ℚ)⁻¹)
      (fun j _ => inv_nonneg.mpr (Nat.cast_nonneg _)) (mem_Icc.mpr ⟨le_rfl,hab⟩)
    exact lt_of_lt_of_le (by positivity : (0:ℚ)<(a:ℚ)⁻¹) h
  have lower : (1/2:ℚ) ≤ s := by
    change s + (d:ℚ)⁻¹ = n at eq
    by_cases one : d=1
    · subst d; simp at eq
      have h : (1:ℚ)<n := by linarith
      have hn1 : 1 < n := by exact_mod_cast h
      have n2 : 2 ≤ n := hn1
      have hn' : (2:ℚ) ≤ n := by exact_mod_cast n2
      linarith
    · have dg : (2:ℚ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
      have du := inv_anti₀ (by norm_num : (0:ℚ)<2) dg
      have nn : (1:ℚ) ≤ n := by exact_mod_cast hn
      norm_num at du; linarith
  have upper : s  ≤  (b+1-a:ℕ)/(a:ℚ) := by
    calc
      _  ≤  ∑ _j ∈ Finset.Icc a b,(a:ℚ)⁻¹ := by
        apply sum_le_sum; intro j hj
        exact inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast (mem_Icc.mp hj).1)
      _ = _ := by simp [Nat.card_Icc,div_eq_mul_inv]
  have q := (le_div_iff₀ (by exact_mod_cast ha : (0:ℚ)<a)).mp (lower.trans upper)
  have out : (a:ℚ) ≤ 2*((b+1-a:ℕ):ℚ) := by linarith
  exact_mod_cast out

lemma split_primorial {a b : ℕ} (ha : a≤b) :
    primorial a*(∏ p ∈ (Finset.Ioc a b).filter Nat.Prime,p)=primorial b := by
  rw [primorial_eq_prod_primesLE,primorial_eq_prod_primesLE]
  have dis : Disjoint (Nat.primesLE a) ((Finset.Ioc a b).filter Nat.Prime) := by
    apply disjoint_left.mpr; intro p h1 h2
    have e := Nat.mem_primesLE.mp h1
    have f := mem_Ioc.mp (mem_filter.mp h2).1
    omega
  rw [←Finset.prod_union dis]; congr 1
  ext p; simp only [mem_union,Nat.mem_primesLE,mem_filter,mem_Ioc]; grind

lemma primes_product_dvd {S : Finset ℕ} {d : ℕ} (pr : ∀ p∈S, p.Prime) (fac : ∀ p∈S,p∣d) :
    (∏ p∈S,p)∣d := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    have pp := pr p (by simp)
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (fac p (by simp))
      (ih (fun q hq => pr q (Finset.mem_insert_of_mem hq)) (fun q hq => fac q (Finset.mem_insert_of_mem hq)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes pp (pr q (mem_insert_of_mem hq))).mpr (fun eq => hp (eq ▸ hq))

lemma binomial_missing_block (n : ℕ) (hn : 2<n) :
    n.centralBinom*(∏ p ∈ (Finset.Ioc (2*n/3) n).filter Nat.Prime,p) ∣ Nat.lcmUpto (2*n) := by
  let S := (Finset.Ioc (2*n/3) n).filter Nat.Prime
  have h1 : n.centralBinom ∣ Nat.lcmUpto (2*n) := Chebyshev.choose_dvd_lcmUpto (by omega : n≤2*n)
  have h2 : (∏ p ∈ S,p) ∣ Nat.lcmUpto (2*n) := by
    apply primes_product_dvd (fun p hp => (mem_filter.mp hp).2)
    intro p hp; obtain ⟨mem,pp⟩ := mem_filter.mp hp
    exact Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨pp.one_le,(mem_Ioc.mp mem).2.trans (by omega)⟩)
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ h1 h2
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨mem,pp⟩ := mem_filter.mp hp
  obtain ⟨lp,pn⟩ := mem_Ioc.mp mem
  have zero := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn pn (by omega : 2*n<3*p)
  apply Nat.Coprime.symm; apply pp.coprime_iff_not_dvd.mpr
  intro dv
  have ne := pp.factorization_pos_of_dvd n.centralBinom_pos.ne' dv
  omega

lemma slab_log (a b : ℕ) (hab : a  ≤  b) :
    Real.log ((∏ p ∈ (Finset.Ioc a b).filter Nat.Prime,p : ℕ) : ℝ) =
      Chebyshev.theta b - Chebyshev.theta a := by
  let P := ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime,p
  have pos : 0 < P := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have eq : (primorial a:ℝ)*(P:ℝ)=(primorial b:ℝ) := by exact_mod_cast split_primorial hab
  have l := congrArg Real.log eq
  rw [Real.log_mul (by exact_mod_cast (primorial_pos a).ne') (by exact_mod_cast pos.ne')] at l
  simp only [Chebyshev.theta_eq_log_primorial,Nat.floor_natCast]
  change Real.log (P:ℝ)=_; linarith

lemma central_lower (n : ℕ) (hn : 4 ≤ n) :
    (n:ℝ)/3*Real.log 4 - Real.log n -
      (Chebyshev.psi (2*n) - Chebyshev.theta (2*n))  ≤ 
      Chebyshev.theta (2*n) - Chebyshev.theta n := by
  let m := 2*n/3
  let M := ∏ p ∈ (Finset.Ioc m n).filter Nat.Prime,p
  have hm : m ≤ n := by dsimp [m]; omega
  have mp : 0 < M := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have cb := Nat.le_of_dvd (Nat.lcmUpto_pos (2*n)) (binomial_missing_block n (by omega))
  have castcb : (n.centralBinom:ℝ)*(M:ℝ)  ≤  ((Nat.lcmUpto (2*n)):ℝ) := by exact_mod_cast cb
  have logcb := Real.log_le_log (mul_pos (by exact_mod_cast n.centralBinom_pos) (by exact_mod_cast mp)) castcb
  rw [Real.log_mul (by exact_mod_cast n.centralBinom_pos.ne') (by exact_mod_cast mp.ne')] at logcb
  have mid : Real.log (M:ℝ)=Chebyshev.theta n-Chebyshev.theta m := slab_log _ _ hm
  rw [mid,←Chebyshev.psi_eq_log_lcmUpto] at logcb
  push_cast at logcb
  have bin := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have bin' : (4:ℝ)^n  <  (n:ℝ)*(n.centralBinom:ℝ) := by exact_mod_cast bin
  have logbin := Real.log_lt_log (by positivity) bin'
  rw [Real.log_pow,Real.log_mul (by exact_mod_cast (by omega : n ≠ 0)) (by exact_mod_cast n.centralBinom_pos.ne')] at logbin
  have mb : (m:ℝ)  ≤  2*(n:ℝ)/3 := by
    have mm : 3*m ≤ 2*n := by dsimp [m]; omega
    have mm' : 3*(m:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast mm
    linarith
  have th := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg m)).trans
     (mul_le_mul_of_nonneg_left mb (Real.log_nonneg (by norm_num)))
  linarith

lemma complementary_upper (b m v d : ℕ) (hv : 0 < v) (hd : 0 < d) (hm : 0 < m)
    (ld : Nat.lcmUpto b=v*d) (forced : ∀ p∈(Finset.Ioc (b/m) b).filter Nat.Prime,p∣d) :
    Real.log (v:ℝ)  ≤  (Chebyshev.psi b-Chebyshev.theta b) + Real.log 4*((b:ℝ)/m) := by
  let U := ∏ p ∈ (Finset.Ioc (b/m) b).filter Nat.Prime,p
  have up : 0 < U := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have ud : U ≤ d := Nat.le_of_dvd hd (primes_product_dvd (fun p hp => (mem_filter.mp hp).2) forced)
  have ue : Real.log (U:ℝ)  ≤  Real.log d := Real.log_le_log (by exact_mod_cast up) (by exact_mod_cast ud)
  rw [show Real.log (U:ℝ)=_ from slab_log _ _ (Nat.div_le_self ..)] at ue
  have e : (Nat.lcmUpto b:ℝ)=(v:ℝ)*(d:ℝ) := by exact_mod_cast ld
  have l := congrArg Real.log e
  rw [←Chebyshev.psi_eq_log_lcmUpto,Real.log_mul (by exact_mod_cast hv.ne') (by exact_mod_cast hd.ne')] at l
  have bb : ((b/m:ℕ):ℝ)  ≤  (b:ℝ)/m := Nat.cast_div_le
  have th := (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (b/m))).trans
     (mul_le_mul_of_nonneg_left bb (Real.log_nonneg (by norm_num)))
  linarith

lemma both_errors (ε : ℝ) (he : 0<ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
       Real.log n ≤ ε*n ∧ Chebyshev.psi n-Chebyshev.theta n ≤ ε*n := by
  have one := Real.isLittleO_log_id_atTop.bound he
  have two := (isLittleO_log_rpow_atTop (r:=1/2) (by norm_num)).bound
    (show 0<ε/2 by linarith)
  have combined : ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ ε*x ∧ Chebyshev.psi x-Chebyshev.theta x ≤ ε*x := by
    filter_upwards [one,two,eventually_ge_atTop (1:ℝ)] with x h1 h2 hx
    have x0 : 0≤x := by linarith
    have ln := Real.log_nonneg hx
    simp only [Real.norm_eq_abs,id_eq,abs_of_nonneg ln,abs_of_nonneg x0] at h1
    change ‖Real.log x‖ ≤ ε/2*‖x^(1/2:ℝ)‖ at h2
    rw [←Real.sqrt_eq_rpow] at h2
    simp only [Real.norm_eq_abs,abs_of_nonneg ln,abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    refine ⟨h1,(Chebyshev.psi_sub_theta_le hx).trans ?_⟩
    have step := mul_le_mul_of_nonneg_left h2 (show 0≤2*Real.sqrt x by positivity)
    calc
      _ ≤ 2*Real.sqrt x*(ε/2*Real.sqrt x) := step
      _ = ε*((Real.sqrt x)^2) := by ring
      _ = _ := by rw [Real.sq_sqrt x0]
  exact Filter.eventually_atTop.mp combined.natCast_atTop

lemma meet_if_room (a b p : ℕ) (hp : 0<p) (room : a+p  ≤  b+1) :
    ∃ j ∈ Finset.Icc a b, p∣j := by
  refine ⟨b/p*p,mem_Icc.mpr ⟨?_,Nat.div_mul_le_self b p⟩,dvd_mul_left ..⟩
  have decomp := Nat.mod_add_div b p
  have rem := Nat.mod_lt b hp
  rw [Nat.mul_comm p (b/p)] at decomp
  omega

lemma meet_half (a b p : ℕ) (hp : 0<p) (pb : p ≤ b) (low : a ≤ b/2) :
    ∃ j ∈ Finset.Icc a b,p∣j := by
  by_cases h : a ≤ p
  · exact ⟨p,mem_Icc.mpr ⟨h,pb⟩,dvd_rfl⟩
  · exact meet_if_room _ _ _ hp (by omega)

lemma forced_range (a b d n v : ℕ) (ha : 0<a) (hab : a ≤ b) (hd : 0<d) (hn : 0<n)
    (large : 16*(16*Nat.factorial 16+100)  ≤  b)
    (eq : (∑ j ∈ Finset.Icc a b,(j:ℚ)⁻¹)+(d:ℚ)⁻¹=n)
    (ld : Nat.lcmUpto b=v*d) (total : (∑ j ∈ Finset.Icc a b, Nat.lcmUpto b/j)+v=Nat.lcmUpto b*n) :
    a  ≤  b/2 ∧ ∀ p ∈ (Finset.Ioc (b/16) b).filter Nat.Prime,p∣d := by
  have big : 96  ≤  b := by omega
  have mechanism (p : ℕ) (pr : p.Prime) (l : b/16<p) (u : p ≤ b)
      (meet : ∃ j ∈ Finset.Icc a b,p∣j) : p∣d := by
    have right : b < 16*p := by omega
    have huge : 16*Nat.factorial 16<p := by omega
    have square : b < p^2 := by
      have pbig : 16  ≤  p := by omega
      exact right.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ pbig)
    apply prime_forced a b d n v 16 p ha pr u _ square huge meet ld total
    exact (Nat.div_lt_iff_lt_mul pr.pos).mpr (by omega) |>.le
  have half : a  ≤  b/2 := by
    by_contra! bad
    obtain ⟨p,pr,low,up⟩ := Nat.exists_prime_lt_and_le_two_mul (b/16) (by omega)
    have width := initial_width a b d n ha hab hd hn eq
    have pd := mechanism p pr low (by omega) (meet_if_room _ _ _ pr.pos (by omega))
    have d9 : 9  ≤  d := (by omega : 9 ≤ p).trans (Nat.le_of_dvd hd pd)
    have harmonic := half_tail a b big bad
    have dr := inv_anti₀ (by norm_num : (0:ℚ)<9) (by exact_mod_cast d9 : (9:ℚ) ≤ d)
    have nr : (1:ℚ) ≤ n := by exact_mod_cast hn
    norm_num at dr
    linarith
  refine ⟨half,?_⟩
  intro p hp
  obtain ⟨hm,pr⟩ := mem_filter.mp hp
  obtain ⟨lp,pb⟩ := mem_Ioc.mp hm
  exact mechanism p pr lp pb (meet_half a b p pr.pos pb half)

lemma endpoint_residue (a b n v : ℕ) (ha : 0<a) (hab : a ≤ b) (half : a ≤ b/2)
    (total : (∑ j ∈ Finset.Icc a b,Nat.lcmUpto b/j)+v=Nat.lcmUpto b*n) :
    let P := ∏ p ∈ (Finset.Ioc (b/2) b).filter Nat.Prime,p
    let A := ∑ j ∈ Finset.Icc 1 b,Nat.lcmUpto b/j
    Nat.ModEq P v ((P-1)*A) := by
  dsimp only
  let S := (Finset.Ioc (b/2) b).filter Nat.Prime
  let P := ∏ p ∈ S,p
  let L := Nat.lcmUpto b
  let A := ∑ j ∈ Finset.Icc 1 b,L/j
  let before := ∑ j ∈ Finset.Ico 1 a,L/j
  let inside := ∑ j ∈ Finset.Icc a b,L/j
  have ppos : 0<P := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have pl : P∣L := primes_product_dvd (fun p hp => (mem_filter.mp hp).2)
    (fun p hp => divides_lcm (mem_filter.mp hp).2.pos (mem_Ioc.mp (mem_filter.mp hp).1).2)
  have pre : P∣before := by
    apply Finset.dvd_sum; intro j hj
    obtain ⟨positive,ja⟩ := mem_Ico.mp hj
    apply primes_product_dvd (fun p hp => (mem_filter.mp hp).2)
    intro p hp; obtain ⟨bounds,pr⟩ := mem_filter.mp hp
    obtain ⟨pp,pb⟩ := mem_Ioc.mp bounds
    have jl : j∣L := divides_lcm positive (by omega)
    have lp : p∣L := divides_lcm pr.pos pb
    have mult : p∣(L/j)*j := by simpa only [Nat.div_mul_cancel jl] using lp
    apply (pr.dvd_mul.mp mult).resolve_right
    intro div; have := Nat.le_of_dvd positive div; omega
  have union : Finset.Ico 1 a ∪ Finset.Icc a b = Finset.Icc 1 b := by
    ext j; simp only [mem_union,mem_Ico,mem_Icc]; omega
  have dis : Disjoint (Finset.Ico 1 a) (Finset.Icc a b) := by
    apply disjoint_left.mpr; intro j hj hk; exact (mem_Ico.mp hj).2.not_ge (mem_Icc.mp hk).1
  have split : A=before+inside := by dsimp only [A,before,inside]; rw [←union,Finset.sum_union dis]
  have nat : v+A = before+L*n := by change inside+v=L*n at total; omega
  have pd : P∣v+A := by rw [nat]; exact dvd_add pre (pl.trans (dvd_mul_right ..))
  have zero : (v:ZMod P)+(A:ZMod P)=0 := by simpa using (ZMod.natCast_eq_zero_iff _ P).mpr pd
  change Nat.ModEq P v ((P-1)*A)
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_mul,Nat.cast_sub ppos,Nat.cast_one,ZMod.natCast_self]
  linear_combination zero

lemma arbitrary_prime_depth (a b d n v m : ℕ) (ha : 0<a) (half : a ≤ b/2) (hm : 0 < m)
    (large : m*(m*m.factorial+m+1) ≤ b)
    (ld : Nat.lcmUpto b=v*d) (total : (∑ j ∈ Finset.Icc a b, Nat.lcmUpto b/j)+v=Nat.lcmUpto b*n) :
    ∀ p ∈ (Finset.Ioc (b/m) b).filter Nat.Prime,p∣d := by
  intro p h
  obtain ⟨bounds,pr⟩ := mem_filter.mp h
  obtain ⟨lp,pb⟩ := mem_Ioc.mp bounds
  have bm := (Nat.div_lt_iff_lt_mul hm).mp lp
  have low : m*m.factorial+m+1 ≤ b/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using large)
  have mp : m ≤ p := by omega
  have bp : b < p^2 := bm.trans_le (by rw [sq]; exact Nat.mul_le_mul_left p mp)
  have cut : b/p ≤ m := ((Nat.div_lt_iff_lt_mul pr.pos).mpr (by simpa [Nat.mul_comm] using bm)).le
  exact prime_forced a b d n v m p ha pr pb cut bp (by omega) (meet_half a b p pr.pos pb half) ld total

lemma eventual_comparison :
    ∃ B : ℕ, ∀ b v d : ℕ, B  ≤  b → 0<v → 0<d → Nat.lcmUpto b=v*d →
      (∀ p∈(Finset.Ioc (b/16) b).filter Nat.Prime,p∣d) →
      v < ∏ p ∈ (Finset.Ioc (b/2) b).filter Nat.Prime,p := by
  have lpos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨N,errors⟩ := both_errors (Real.log 4/100) (by positivity)
  refine ⟨2*(N+4),?_⟩
  intro b v d hb hv hd ld forced
  let n := b/2
  have nn : N ≤ n := by dsimp [n]; omega
  have n4 : 4 ≤ n := by dsimp [n]; omega
  have lower := central_lower n n4
  have upper := complementary_upper b 16 v d hv hd (by decide) ld forced
  have en := (errors n nn).1
  have e2 := (errors (2*n) (by omega)).2
  have eb := (errors b (by omega)).2
  push_cast at e2 upper
  let P := ∏ p ∈ (Finset.Ioc n b).filter Nat.Prime,p
  have pp : 0<P := Finset.prod_pos (fun p hp => (mem_filter.mp hp).2.pos)
  have nb : 2*n  ≤  b := by dsimp [n]; omega
  have th := Chebyshev.theta_mono (by exact_mod_cast nb : 2*(n:ℝ)  ≤  b)
  have hrel : (b:ℝ)  ≤  3*(n:ℝ) := by exact_mod_cast (by dsimp [n] at *; omega : b ≤ 3*n)
  have rel := mul_le_mul_of_nonneg_right hrel lpos.le
  have great : 0 < (n:ℝ)*Real.log 4 := mul_pos (by exact_mod_cast (by omega : 0<n)) lpos
  have ls : Real.log (v:ℝ) < Real.log (P:ℝ) := by
    rw [show Real.log (P:ℝ)=_ from slab_log n b (by omega)]
    nlinarith only [lower,upper,en,e2,eb,th,rel,great]
  exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hv) (by exact_mod_cast pp)).mp ls

lemma complementary_log_sublinear (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℕ, ∀ a b d n v : ℕ, B  ≤  b → 0 < a → a  ≤  b → 0 < d → 0 < n → 0 < v →
    (∑ j ∈ Finset.Icc a b,(j:ℚ)⁻¹)+(d:ℚ)⁻¹=n →
    Nat.lcmUpto b=v*d → (∑ j ∈ Finset.Icc a b,Nat.lcmUpto b/j)+v=Nat.lcmUpto b*n →
    Real.log (v:ℝ)  ≤  ε*b := by
  obtain ⟨m,hm⟩ := exists_nat_gt (2*Real.log 4/ε)
  have logpos : 0  <  Real.log 4 := Real.log_pos (by norm_num)
  have mr : (0:ℝ) < m := (div_pos (by positivity) he).trans hm
  have mp : 0  <  m := by exact_mod_cast mr
  have scale := (div_lt_iff₀ he).mp hm
  obtain ⟨N,hN⟩ := both_errors (ε/2) (by linarith)
  refine ⟨max N (max (16*(16*Nat.factorial 16+100)) (m*(m*m.factorial+m+1))),?_⟩
  intro a b d n v big ha hab hd hn hv eq ld total
  have b1 : N  ≤  b := (le_max_left ..).trans big
  have b2 : 16*(16*Nat.factorial 16+100)  ≤  b := (le_max_left ..).trans ((le_max_right ..).trans big)
  have b3 : m*(m*m.factorial+m+1)  ≤  b := (le_max_right ..).trans ((le_max_right ..).trans big)
  have low := (forced_range a b d n v ha hab hd hn b2 eq ld total).1
  have up := complementary_upper b m v d hv hd mp ld (arbitrary_prime_depth a b d n v m ha low mp b3 ld total)
  have prod : Real.log 4*((b:ℝ)/m)  ≤  (ε/2)*b := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ mr).mpr
    have ch : Real.log 4  ≤  ε/2*(m:ℝ) := by linarith
    simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right ch (Nat.cast_nonneg b)
  have err := (hN b b1).2
  linarith

end OMA.HarmonicInterval

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3.H1 := by
  classical
  obtain ⟨B,comparison⟩ := OMA.HarmonicInterval.eventual_comparison
  let bound := max B (16*(16*Nat.factorial 16+100))
  have positive : 0<bound := by dsimp [bound]; omega
  refine ⟨⟨bound,positive⟩,?_⟩
  intro a b d n hab eq
  have eq' : (∑ j ∈ Finset.Icc (a:ℕ) (b:ℕ), (j:ℚ)⁻¹)+((d:ℕ):ℚ)⁻¹=(n:ℕ) := by
    rw [← OMA.HarmonicInterval.pnat_interval a b]; exact eq
  obtain ⟨v,hv,ld,total⟩ := OMA.HarmonicInterval.clear_interval (a:ℕ) (b:ℕ) (d:ℕ) (n:ℕ) a.property d.property eq'
  refine ⟨v,hv,ld,?_⟩
  intro hb
  change bound ≤ (b:ℕ) at hb
  have b1 : B ≤ (b:ℕ) := (le_max_left ..).trans hb
  have b2 : 16*(16*Nat.factorial 16+100) ≤ (b:ℕ) := (le_max_right ..).trans hb
  obtain ⟨half,force⟩ := OMA.HarmonicInterval.forced_range _ _ _ _ _ a.property hab d.property n.property b2 eq' ld total
  refine ⟨comparison _ _ _ b1 hv d.property ld force,?_,
    OMA.HarmonicInterval.endpoint_residue _ _ _ _ a.property hab half total⟩
  let U := ∏ p ∈ (Finset.Ioc ((b:ℕ)/3) (b:ℕ)).filter Nat.Prime,p
  have ud : U∣(d:ℕ) := by
    apply OMA.HarmonicInterval.primes_product_dvd (fun p hp => (Finset.mem_filter.mp hp).2)
    intro p hp
    obtain ⟨mem,pr⟩ := Finset.mem_filter.mp hp
    obtain ⟨lp,bp⟩ := Finset.mem_Ioc.mp mem
    exact force p (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨((by omega : (b:ℕ)/16 ≤ (b:ℕ)/3)).trans_lt lp,bp⟩,pr⟩)
  change U*v ≤ Nat.lcmUpto (b:ℕ)
  rw [ld,mul_comm U v]
  exact Nat.mul_le_mul_left v (Nat.le_of_dvd d.property ud)
