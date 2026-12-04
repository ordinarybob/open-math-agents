import OMAReductions.R_oeis_a214498_R1
import Mathlib

-- Reduction oeis-a214498.R1.H2.R1 of step oeis-a214498.R1.H2
-- Credit: @ordinarybob

/-!
# Twin primes at progressively higher powers of two

A center c supplies a witness exactly when 2^n divides c and c is at least 6^n.
One verified pair from PrimeGrid has center 2996863034895 times 2^1290000.
The exact inequalities 6^499056 ≤ c < 6^499057 are checked here. The reported primality
of those 388342-digit neighbors is kept as an explicit input to the finite-range lemma.
A separate pair centered at 87327 times 2^96 has full Lucas–Pratt certificates below
and checks the range up to 43 without external primality inputs.

For the infinite tail it suffices to combine infinitude of ordinary twin primes with a
bounded loss at each successive dyadic residue class, measured by the cumulative counts.
No Hardy–Littlewood asymptotic or exact equidistribution is assumed. The statement requiring
unboundedly many centers at every fixed depth is shown to be equivalent to the assigned tail.

An unconditional nearby result follows from Bienvenu, Shao and Teräväinen, Theorem 1.1.
For any finite prescribed positive depths r_i take the lower neighbors
2^r_i(2x+2iy+1)−1. Their slopes are pairwise independent and they have a simultaneous
admissible residue at every prime. A positive box with x and y between X and 2X gives
arbitrarily large simultaneous lower primes, each with an upper neighbor that is prime
or a product of two primes. Every prime factor of that neighbor is at least the tenth root
of the corresponding lower prime. The local conditions and exact dyadic divisibility
are proved below. The analytic theorem itself is external.

PrimeGrid discovery and verification: https://www.primegrid.com/download/twin-1290000.pdf
P.-Y. Bienvenu, X. Shao, J. Teräväinen: https://arxiv.org/abs/2106.09001.
-/

namespace OMA.R_oeis_a214498_R1_H2_R1

open Finset

def H1 : Prop := ∀ B : ℕ, ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ (p+2).Prime

def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C : ℕ, ∀ X : ℕ,
    ((Finset.range X).filter (fun c => 2^r ∣ c ∧ (c-1).Prime ∧ (c+1).Prime)).card ≤
    C * (((Finset.range X).filter (fun c => 2^(r+1) ∣ c ∧ (c-1).Prime ∧ (c+1).Prime)).card + 1)

lemma center_witness (n c : ℕ) (multiple : 2^n ∣ c) (big : 6^n ≤ c)
    (lo : (c-1).Prime) (hi : (c+1).Prime) :
    ∃ k : ℕ, ((3^n+k)*2^n-1).Prime ∧ ((3^n+k)*2^n+1).Prime := by
  obtain ⟨t,rfl⟩ := multiple
  have h : 3^n ≤ t := by
    have hh : 2^n*3^n ≤ 2^n*t := by simpa only [←Nat.mul_pow] using big
    exact Nat.le_of_mul_le_mul_left hh (by positivity)
  refine ⟨t-3^n,?_⟩
  rw [Nat.add_sub_of_le h,Nat.mul_comm t]; exact ⟨lo,hi⟩

lemma record_cutoff :
    (6:ℕ)^499056 ≤ 2996863034895*2^1290000 ∧
       2996863034895*2^1290000 < 6^499057 := by decide +kernel

lemma verified_record_transfer
    (lo : (2996863034895*2^1290000-1:ℕ).Prime)
    (hi : (2996863034895*2^1290000+1:ℕ).Prime) :
    ∀ n : ℕ, n ≤ 499056 →
    ∃ k : ℕ, ((3^n+k)*2^n-1).Prime ∧ ((3^n+k)*2^n+1).Prime := by
  intro n hn
  apply center_witness n (2996863034895*2^1290000)
  · exact (pow_dvd_pow 2 (by omega : n ≤ 1290000)).trans (dvd_mul_left ..)
  · exact (Nat.pow_le_pow_right (by decide) hn).trans record_cutoff.1
  · exact lo
  · exact hi

lemma tail_iff_cofinal :
    (∀ n : ℕ, 10 < n → 0 < n → ∃ k : ℕ,
      ((3^n+k)*2^n-1).Prime ∧ ((3^n+k)*2^n+1).Prime) ↔
    ∀ r B : ℕ, ∃ c : ℕ, B ≤ c ∧ 2^r ∣ c ∧ (c-1).Prime ∧ (c+1).Prime := by
  constructor
  · intro ht r B
    let n := max 11 (max r B)
    have hn : 10<n := Nat.lt_of_lt_of_le (by decide : 10<11) (le_max_left ..)
    have hr : r≤n := (le_max_left ..).trans (le_max_right ..)
    have hb : B≤n := (le_max_right ..).trans (le_max_right ..)
    obtain ⟨k,lo,hi⟩ := ht n hn (by omega)
    refine ⟨(3^n+k)*2^n,?_,(pow_dvd_pow 2 hr).trans (dvd_mul_left ..),lo,hi⟩
    have h : 0 < 3^n := by positivity
    have start : 1 ≤ 3^n+k := by omega
    apply (hb.trans (Nat.le_of_lt n.lt_two_pow_self)).trans
    simpa only [one_mul] using Nat.mul_le_mul_right (2^n) start
  · intro h n _ _
    obtain ⟨c,hb,hd,lo,hi⟩ := h n (6^n)
    exact center_witness n c hd hb lo hi

lemma exact_dyadic (r u : ℕ) : 2^r ∣ 2^r*(2*u+1) ∧ ¬ 2^(r+1) ∣ 2^r*(2*u+1) := by
  refine ⟨dvd_mul_right ..,?_⟩
  rintro ⟨y,ey⟩
  rw [pow_succ,mul_assoc] at ey
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^r) ey
  omega

lemma local_chen_family (R : ℕ → ℕ) (pos : ∀ i, 0 < R i) (q : ℕ) (hq : q.Prime) :
    ∃ x y : ℕ, ∀ i : ℕ,
      (2:ZMod q)^(R i)*(2*(x:ZMod q)+2*(i:ZMod q)*y+1)-1 ≠ 0 ∧
      (2:ZMod q)^(R i)*(2*(x:ZMod q)+2*(i:ZMod q)*y+1)+1 ≠ 0 := by
  haveI : Fact q.Prime := ⟨hq⟩
  rcases hq.eq_two_or_odd with rfl|odd
  · refine ⟨0,0,?_⟩; intro i
    have zero : (2:ZMod 2)=0 := ZMod.natCast_self 2
    rw [zero,zero_pow (Nat.ne_of_gt (pos i))]; simp
  · let x := q/2
    refine ⟨x,0,?_⟩; intro i
    have hx : q%2=1 := odd
    have eq : 2*(x:ZMod q)+1=0 := by
      have hx' : q = 2*x+1 := by dsimp [x]; omega
      have e := congrArg (fun k : ℕ => (k:ZMod q)) hx'
      simpa using e.symm
    simp [eq]

lemma count_unbounded {P : ℕ → Prop} [DecidablePred P]
    (inf : ∀ B : ℕ, ∃ c : ℕ, B ≤ c ∧ P c) : ∀ k : ℕ, ∃ X : ℕ,
    k ≤ ((range X).filter P).card := by
  intro k; induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨X,hX⟩ := ih
    obtain ⟨c,hc,hp⟩ := inf X
    refine ⟨c+1,?_⟩
    have small : (range X).filter P ⊆ (range c).filter P :=
      Finset.filter_subset_filter _ (Finset.range_mono hc)
    have miss : c ∉ (range c).filter P := by simp
    have eq : (range (c+1)).filter P = insert c ((range c).filter P) := by
      rw [Finset.range_add_one,Finset.filter_insert]; simp [hp]
    rw [eq,Finset.card_insert_of_notMem miss]
    exact Nat.succ_le_succ (hX.trans (card_le_card small))

lemma large_member {P : ℕ → Prop} [DecidablePred P] (B X : ℕ)
    (many : B < ((range X).filter P).card) : ∃ c : ℕ, B ≤ c ∧ P c := by
  by_contra! bad
  have sub : (range X).filter P ⊆ range B := by
    intro c hc; apply mem_range.mpr; by_contra! big
    exact bad c big (mem_filter.mp hc).2
  have ch := card_le_card sub; rw [card_range] at ch; omega

lemma comparative_counts (P : ℕ → ℕ → Prop) [∀ r, DecidablePred (P r)]
    (base : ∀ B : ℕ, ∃ c : ℕ, B ≤ c ∧ P 0 c)
    (bias : ∀ r : ℕ, ∃ C : ℕ, ∀ X : ℕ,
      ((range X).filter (P r)).card ≤ C*(((range X).filter (P (r+1))).card+1)) :
    ∀ r B : ℕ, ∃ c : ℕ, B ≤ c ∧ P r c := by
  intro r
  induction r with
  | zero => exact base
  | succ r ih =>
    intro B
    obtain ⟨C,hC⟩ := bias r
    obtain ⟨X,hX⟩ := count_unbounded ih (C*(B+1)+1)
    apply large_member B X
    by_contra! few
    have le := Nat.mul_le_mul_left C (Nat.add_le_add_right few 1)
    have stop := (hC X).trans le
    omega

lemma dyadic_comparison_iff (N : ℕ → ℕ → ℕ) (nest : ∀ r X, N (r+1) X ≤ N r X) :
    (∀ r, ∃ C : ℕ, ∀ X, N r X ≤ C*(N (r+1) X+1)) ↔
    (∀ r, ∃ K : ℕ, ∀ X, N 0 X+1 ≤ K*(N r X+1)) := by
  constructor
  · intro step r
    induction r with
    | zero => exact ⟨1,by intro X; simp⟩
    | succ r ih =>
      obtain ⟨K,hK⟩ := ih
      obtain ⟨C,hC⟩ := step r
      refine ⟨K*(C+1),?_⟩; intro X
      have h : N r X+1 ≤ (C+1)*(N (r+1) X+1) := by
        have stepX := hC X; nlinarith only [stepX,Nat.zero_le (N (r+1) X)]
      exact (hK X).trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left K h)
  · intro relative r
    obtain ⟨K,hK⟩ := relative (r+1)
    refine ⟨K,?_⟩; intro X
    have mono : ∀ j, N j X ≤ N 0 X := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => exact (nest j X).trans ih
    exact (mono r).trans ((Nat.le_succ _).trans (hK X))

lemma even_center (c : ℕ) (lo : (c-1).Prime) (hi : (c+1).Prime) : 2 ∣ c := by
  have large := lo.two_le
  rcases lo.eq_two_or_odd with l|l <;> rcases hi.eq_two_or_odd with h|h <;> omega

lemma three_dvd_center (c : ℕ) (hc : 4<c) (lo : (c-1).Prime) (hi : (c+1).Prime) : 3 ∣ c := by
  have h1 : ¬ 3 ∣ c-1 := by
    intro h; have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three lo).mp h; omega
  have h2 : ¬ 3 ∣ c+1 := by
    intro h; have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hi).mp h; omega
  omega

lemma necessary_shift (n k : ℕ) (hn : 0<n)
    (lo : ((3^n+k)*2^n-1).Prime) (hi : ((3^n+k)*2^n+1).Prime) : 3∣k := by
  have large : 4 < (3^n+k)*2^n := by
    have h3 : 3^1 ≤ 3^n := Nat.pow_le_pow_right (by decide) hn
    have h2 : 2^1 ≤ 2^n := Nat.pow_le_pow_right (by decide) hn
    simp only [pow_one] at h3 h2
    nlinarith only [h3,h2,Nat.zero_le k,Nat.mul_le_mul h3 h2,Nat.zero_le (k*2^n)]
  have h := three_dvd_center _ large lo hi
  have s : 3∣3^n := dvd_pow_self _ (Nat.ne_of_gt hn)
  rcases Nat.prime_three.dvd_mul.mp h with l|r
  · exact (Nat.dvd_add_iff_right s).mpr l
  · exact (by have impossible := Nat.prime_three.dvd_of_dvd_pow r; omega)

lemma first_transition (X : ℕ) :
    ((Finset.range X).filter (fun c => (c-1).Prime ∧ (c+1).Prime)) =
    ((Finset.range X).filter (fun c => 2 ∣ c ∧ (c-1).Prime ∧ (c+1).Prime)) := by
  ext c; simp only [Finset.mem_filter]
  constructor
  · rintro ⟨mem,lo,hi⟩; exact ⟨mem,even_center c lo hi,lo,hi⟩
  · rintro ⟨mem,_,lo,hi⟩; exact ⟨mem,lo,hi⟩

lemma binary_pow_eq {G : Type*} [Monoid G] (x : G) (n : ℕ) :
    x^n=npowBinRec n x := by
  induction n with
  | zero => rw [pow_zero,npowBinRec_zero]
  | succ n ih => rw [pow_succ,npowBinRec_succ,ih]

lemma list_prime_divisor {q : ℕ} (hq : q.Prime) (F : List (ℕ × ℕ))
    (pr : ∀ z ∈ F, Nat.Prime z.1)
    (div : q ∣ (F.map (fun z => z.1^z.2)).prod) : ∃ z ∈ F, q=z.1 := by
  induction F with
  | nil => simp at div; exact (hq.ne_one div).elim
  | cons v F ih =>
    simp only [List.map_cons,List.prod_cons] at div
    rcases hq.dvd_mul.mp div with ha|hb
    · exact ⟨v,List.mem_cons_self,(Nat.prime_dvd_prime_iff_eq hq (pr v (by simp))).mp (hq.dvd_of_dvd_pow ha)⟩
    · obtain ⟨z,hz,e⟩ := ih (fun z hz => pr z (List.mem_cons_of_mem _ hz)) hb
      exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

lemma pratt_certificate (n a : ℕ) (F : List (ℕ × ℕ))
    (factor : (F.map (fun z => z.1^z.2)).prod = n-1)
    (pr : ∀ z ∈ F, Nat.Prime z.1)
    (pow1 : npowBinRec (n-1) (a : ZMod n) = 1)
    (proper : ∀ z ∈ F, npowBinRec ((n-1)/z.1) (a : ZMod n) ≠ 1) : n.Prime := by
  apply lucas_primality n (a : ZMod n) ((binary_pow_eq ..).trans pow1)
  intro q hq hd
  obtain ⟨z,hz,rfl⟩ := list_prime_divisor hq F pr (factor.symm ▸ hd)
  rw [binary_pow_eq]; exact proper z hz

lemma pratt_2503 : Nat.Prime 2503 := by
  apply pratt_certificate 2503 3 [(2,1),(3,2),(139,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp⟩
  · decide +kernel
  · decide +kernel

lemma pratt_5023 : Nat.Prime 5023 := by
  apply pratt_certificate 5023 3 [(2,1),(3,4),(31,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp⟩
  · decide +kernel
  · decide +kernel

lemma pratt_193201 : Nat.Prime 193201 := by
  apply pratt_certificate 193201 11 [(2,4),(3,1),(5,2),(7,1),(23,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp⟩
  · decide +kernel
  · decide +kernel

lemma pratt_18013 : Nat.Prime 18013 := by
  apply pratt_certificate 18013 2 [(2,2),(3,1),(19,1),(79,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp⟩
  · decide +kernel
  · decide +kernel

lemma pratt_101921 : Nat.Prime 101921 := by
  apply pratt_certificate 101921 11 [(2,5),(5,1),(7,2),(13,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp⟩
  · decide +kernel
  · decide +kernel

lemma pratt_203843 : Nat.Prime 203843 := by
  apply pratt_certificate 203843 2 [(2,1),(101921,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, pratt_101921, by simp⟩
  · decide +kernel
  · decide +kernel

lemma pratt_7343647919 : Nat.Prime 7343647919 := by
  apply pratt_certificate 7343647919 11 [(2,1),(18013,1),(203843,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, pratt_18013, pratt_203843, by simp⟩
  · decide +kernel
  · decide +kernel

lemma pratt_96478408268712893 : Nat.Prime 96478408268712893 := by
  apply pratt_certificate 96478408268712893 2 [(2,2),(17,1),(193201,1),(7343647919,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, pratt_193201, pratt_7343647919, by simp⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
lemma pratt_6918757747883161809031412550991871 : Nat.Prime 6918757747883161809031412550991871 := by
  apply pratt_certificate 6918757747883161809031412550991871 7 [(2,1),(5,1),(7,1),(19,1),(107,1),(149,1),(269,1),(2503,1),(5023,1),(96478408268712893,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, pratt_2503, pratt_5023, pratt_96478408268712893, by simp⟩
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4096 in
lemma pratt_6918757747883161809031412550991873 : Nat.Prime 6918757747883161809031412550991873 := by
  apply pratt_certificate 6918757747883161809031412550991873 5 [(2,96),(3,2),(31,1),(313,1)]
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp⟩
  · decide +kernel
  · decide +kernel

lemma small_certified_range (n : ℕ) (hn : n ≤ 43) :
    ∃ k : ℕ, ((3^n+k)*2^n-1).Prime ∧ ((3^n+k)*2^n+1).Prime := by
  apply center_witness n (87327*2^96)
  · exact (pow_dvd_pow 2 (by omega : n ≤ 96)).trans (dvd_mul_left ..)
  · exact (Nat.pow_le_pow_right (by decide) hn).trans (by decide +kernel : 6^43 ≤ 87327*2^96)
  · exact pratt_6918757747883161809031412550991871
  · exact pratt_6918757747883161809031412550991873

lemma distinct_slopes (r s i j : ℕ) (h : i ≠ j) :
    (2:ℤ)^(r+1)*(2^(s+1)*(j:ℤ))-(2^(r+1)*(i:ℤ))*2^(s+1) ≠ 0 := by
  have eq : (2:ℤ)^(r+1)*(2^(s+1)*(j:ℤ))-(2^(r+1)*(i:ℤ))*2^(s+1) =
    2^(r+1)*2^(s+1)*((j:ℤ)-i) := by ring
  rw [eq]
  apply mul_ne_zero (by positivity)
  exact sub_ne_zero.mpr (by exact_mod_cast (Ne.symm h))

theorem main : H1 → H2 → OMA.R_oeis_a214498_R1.H2 := by
  intro supply bias
  apply tail_iff_cofinal.mpr
  let P := fun (r c : ℕ) => 2^r ∣ c ∧ (c-1).Prime ∧ (c+1).Prime
  have base : ∀ B : ℕ, ∃ c : ℕ, B≤c ∧ P 0 c := by
    intro B; obtain ⟨p,hp,lo,hi⟩ := supply B
    refine ⟨p+1,by omega,?_⟩
    change 2^0 ∣ p+1 ∧ (p+1-1).Prime ∧ (p+1+1).Prime
    simpa using And.intro lo hi
  apply comparative_counts P base
  intro r
  cases r with
  | zero =>
    refine ⟨1,?_⟩; intro X
    have eq : (Finset.range X).filter (P 0) = (Finset.range X).filter (P 1) := by
      simpa [P] using first_transition X
    rw [eq,one_mul]; exact Nat.le_succ _
  | succ r => exact bias (r+1) (Nat.zero_lt_succ _)

end OMA.R_oeis_a214498_R1_H2_R1
