import OMAReductions.R_OeisA234642_conjecture_R1

/-! An odd remainder is a supported multiple of the remainder of a squarefree seed.
Outside the quadratic witness bound the seed's largest prime is recovered from a divisor
of the drop in remainder. Ordinary binary Goldbach suffices for the first step; the
second step allows these divisor certificates rather than requiring a non-diagonal pair. -/

namespace OMA.R_OeisA234642_conjecture_R1_H1_R1

open OeisA234642 Finset

def H1 : Prop := ∀ m : ℕ, 4095 < m → Odd m →
  (∀ u : ℕ, u ≤ (m + 1) ^ 2 → Odd u → ¬ ModTotientEq m u) → ((m + 1) / 2).Prime

def H2 : Prop := ∀ p : ℕ, 2048 < p → p.Prime → let m := 2 * p - 1
  (∀ u : ℕ, u ≤ (m + 1) ^ 2 → Odd u → ¬ ModTotientEq m u) →
  ∃ scale rem base gap : ℕ, m = scale * rem ∧ Odd scale ∧ 0 < rem ∧ Odd base ∧
    Squarefree base ∧ rem < base ∧ 0 < gap ∧ gap ∣ base - rem ∧ base.totient ∣ base + gap ∧
    let q := (base - rem) / gap + 1
    q.Prime ∧ Odd q ∧ ¬ q ∣ base ∧ rem < base.totient * (q - 1) ∧
    scale.primeFactors ⊆ (base * q).primeFactors

theorem supported_totient {scale base : ℕ} (hs : 0 < scale) (hb : 0 < base)
    (support : scale.primeFactors ⊆ base.primeFactors) :
    (scale * base).totient = scale * base.totient := by
  have keys : (scale * base).primeFactors = base.primeFactors := by
    rw [Nat.primeFactors_mul hs.ne' hb.ne', Finset.union_eq_right.mpr support]
  have full := Nat.totient_mul_prod_primeFactors (scale * base)
  rw [keys] at full
  have pos : 0 < ∏ prime ∈ base.primeFactors, prime :=
    Finset.prod_pos fun _ mem => Nat.pos_of_mem_primeFactors mem
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [full, mul_assoc scale base.totient _, Nat.totient_mul_prod_primeFactors, mul_assoc]

theorem supported_remainder {scale base : ℕ} (hs : 0 < scale) (hb : 0 < base)
    (support : scale.primeFactors ⊆ base.primeFactors) :
    scale * base % (scale * base).totient = scale * (base % base.totient) := by
  rw [supported_totient hs hb support, Nat.mul_mod_mul_left]

theorem remainder_of_expansion {number modulus quot rem : ℕ}
    (repr : number = rem + quot * modulus) (bound : rem < modulus) :
    number % modulus = rem := by
  rw [repr, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bound]

theorem squarefree_core_of_witness {m u : ℕ} (odd : Odd u) (hit : ModTotientEq m u) :
    ∃ scale seed : ℕ, u = scale * seed ∧ Odd scale ∧ Odd seed ∧ Squarefree seed ∧
      scale.primeFactors ⊆ seed.primeFactors ∧ m = scale * (seed % seed.totient) := by
  let seed := ∏ prime ∈ u.primeFactors, prime
  have keys : seed.primeFactors = u.primeFactors := Nat.primeFactors_prod_primeFactors u
  have sq : Squarefree seed := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f := fun number : ℕ => number)
    · intro left hl right hr ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hr)).mpr ne)
    · intro prime hp
      exact (Nat.prime_of_mem_primeFactors hp).prime.squarefree
  obtain ⟨scale, hscale⟩ := Nat.prod_primeFactors_dvd u
  have form : u = scale * seed := by simpa only [seed, mul_comm] using hscale
  have terms : Odd scale ∧ Odd seed := Nat.odd_mul.mp (form ▸ odd)
  have support : scale.primeFactors ⊆ seed.primeFactors := by
    rw [keys]; exact Nat.primeFactors_mono ⟨seed, form⟩ (Nat.totient_pos.mp hit.1).ne'
  have ps : 0 < scale := by obtain ⟨_, h⟩ := terms.1; omega
  have pb : 0 < seed := by obtain ⟨_, h⟩ := terms.2; omega
  have normalized := supported_remainder ps pb support
  rw [← form, hit.2] at normalized
  exact ⟨scale, seed, form, terms.1, terms.2, sq, support, normalized⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem fermat_complement {prime : ℕ} (hp : prime.Prime) (ho : Odd prime)
    (fresh : ¬ prime ∣ 4294967295) (small : prime < 4294967296) :
    Odd (4294967295 * prime) ∧ ModTotientEq (4294967296 - prime) (4294967295 * prime) := by
  have tot : (4294967295 : ℕ).totient = 2147483648 := by
    change (3 * 5 * 17 * 257 * 65537 : ℕ).totient = _
    rw [Nat.totient_mul (by decide : (3*5*17*257).Coprime 65537),
      Nat.totient_mul (by decide : (3*5*17).Coprime 257),
      Nat.totient_mul (by decide : (3*5).Coprime 17), Nat.totient_mul (by decide : (3:ℕ).Coprime 5),
      Nat.totient_prime (by decide : Nat.Prime 3), Nat.totient_prime (by decide : Nat.Prime 5),
      Nat.totient_prime (by decide : Nat.Prime 17), Nat.totient_prime (by decide : Nat.Prime 257),
      Nat.totient_prime (by norm_num1 : Nat.Prime 65537)]
  have full : (4294967295 * prime).totient = 2147483648 * (prime - 1) := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr fresh).symm, tot, Nat.totient_prime hp]
  have three : 3 ≤ prime := by obtain ⟨_, h⟩ := ho; have := hp.two_le; omega
  have bound : 4294967296 - prime < (4294967295 * prime).totient := by rw [full]; omega
  have repr : 4294967295 * prime = (4294967296 - prime) + 2 * (4294967295 * prime).totient := by
    rw [full]; omega
  exact ⟨(by decide : Odd (4294967295 : ℕ)).mul ho, by omega, remainder_of_expansion repr bound⟩

theorem scaled_fermat_complement {prime : ℕ} (hp : prime.Prime) (ho : Odd prime)
    (fresh : ¬ prime ∣ 4294967295) (small : prime < 4294967296) (exponent : ℕ) :
    Odd (prime ^ exponent * (4294967295 * prime)) ∧
    ModTotientEq (prime ^ exponent * (4294967296 - prime)) (prime ^ exponent * (4294967295 * prime)) := by
  obtain ⟨odd, hit⟩ := fermat_complement hp ho fresh small
  have positive := Nat.totient_pos.mp hit.1
  have scalePos := pow_pos hp.pos exponent
  have support : (prime ^ exponent).primeFactors ⊆ (4294967295 * prime).primeFactors := by
    intro other mem
    have po := Nat.prime_of_mem_primeFactors mem
    have divides := po.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors mem)
    exact Nat.mem_primeFactors.mpr ⟨po, divides.trans (dvd_mul_left prime 4294967295), positive.ne'⟩
  exact ⟨ho.pow.mul odd, Nat.totient_pos.mpr (Nat.mul_pos scalePos positive),
    (supported_remainder scalePos positive support).trans (congrArg (prime ^ exponent * ·) hit.2)⟩

theorem odd_prime_power_within_bound {prime exponent : ℕ} (hp : prime.Prime) (odd : Odd prime)
    (positive : 1 ≤ exponent) : ∃ u : ℕ, u ≤ (prime ^ exponent + 1) ^ 2 ∧
    Odd u ∧ ModTotientEq (prime ^ exponent) u := by
  have lower : prime ≤ prime ^ exponent := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos positive
  have three : 3 ≤ prime := by obtain ⟨_, h⟩ := odd; have := hp.two_le; omega
  have one : prime % (prime - 1) = 1 := remainder_of_expansion (quot := 1) (by omega) (by omega)
  refine ⟨prime ^ (exponent + 1), ?_, odd.pow, Nat.totient_pos.mpr (pow_pos hp.pos _), ?_⟩
  · rw [pow_succ, pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  · rw [Nat.totient_prime_pow_succ hp, pow_succ, Nat.mul_mod_mul_left, one, mul_one]

theorem falling_core {base rem gap prime : ℕ} (hp : prime.Prime) (fresh : ¬ prime ∣ base)
    (drop : base = rem + gap * (prime - 1)) (multiple : base.totient ∣ base + gap)
    (bound : rem < base.totient * (prime - 1)) : ModTotientEq rem (base * prime) := by
  have tot : (base * prime).totient = base.totient * (prime - 1) := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr fresh).symm, Nat.totient_prime hp]
  obtain ⟨quot, hquot⟩ := multiple
  have eqn : base * prime = rem + quot * (base * prime).totient := by
    calc
      base * prime = base * (prime - 1) + base := by
        nth_rw 1 [show prime = prime - 1 + 1 by have := hp.two_le; omega]
        ring
      _ = rem + (base + gap) * (prime - 1) := by nlinarith only [drop]
      _ = rem + quot * (base * prime).totient := by rw [hquot, tot]; ring
  have hr : rem < (base * prime).totient := tot ▸ bound
  exact ⟨by omega, remainder_of_expansion eqn hr⟩

theorem large_seed_drops {base prime rem : ℕ} (ob : Odd base) (hb : 2 < base)
    (hp : prime.Prime) (fresh : ¬ prime ∣ base) (hit : ModTotientEq rem (base * prime))
    (large : rem ^ 2 < base * prime) : rem < base ∧ ∃ gap : ℕ, 0 < gap ∧
    gap ∣ base - rem ∧ base.totient ∣ base + gap ∧ (base - rem) / gap + 1 = prime := by
  let quot := (base * prime) / (base * prime).totient
  have pos : 0 < prime - 1 := by have := hp.two_le; omega
  have next : prime - 1 + 1 = prime := by omega
  have tot : (base * prime).totient = base.totient * (prime - 1) := by
    rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr fresh).symm, Nat.totient_prime hp]
  have linear : base + base * (prime - 1) = rem + (quot * base.totient) * (prime - 1) := calc
    _ = base * ((prime - 1) + 1) := by ring
    _ = base * prime := by rw [next]
    _ = rem + (base * prime).totient * quot := by
      simpa only [quot, hit.2] using (Nat.mod_add_div (base * prime) (base * prime).totient).symm
    _ = rem + (quot * base.totient) * (prime - 1) := by rw [tot]; ring
  have different : quot * base.totient ≠ base := by
    intro eqn
    apply Nat.not_even_iff_odd.mpr ob
    rw [← eqn]; exact (Nat.totient_even hb).mul_left quot
  have falls : rem < base := by
    by_contra! rise
    have lower : quot * base.totient + 1 ≤ base := by
      by_contra! no
      have strict : base < quot * base.totient := by omega
      have scaled := Nat.mul_lt_mul_of_pos_right strict pos
      omega
    have scaled := Nat.mul_le_mul_right (prime - 1) lower
    rw [Nat.add_mul, one_mul] at scaled
    have lePrime : prime ≤ rem := by omega
    have size := Nat.mul_le_mul rise lePrime
    rw [pow_two] at large
    omega
  have high : base < quot * base.totient := by
    by_contra! low
    have scaled := Nat.mul_le_mul_right (prime - 1) low
    omega
  let gap := quot * base.totient - base
  have gpos : 0 < gap := Nat.sub_pos_of_lt high
  have total : base + gap = quot * base.totient := by dsimp [gap]; omega
  have off : base - rem = gap * (prime - 1) := by
    rw [← total, Nat.add_mul] at linear
    omega
  refine ⟨falls, gap, gpos, ⟨prime - 1, off⟩, ⟨quot, total.trans (Nat.mul_comm _ _)⟩, ?_⟩
  rw [off, Nat.mul_div_cancel_left _ gpos, next]

theorem large_witness_certificate {m u : ℕ} (hm : 1 < m) (ou : Odd u) (hit : ModTotientEq m u)
    (large : (m + 1) ^ 2 < u) : ∃ scale rem base gap prime : ℕ,
    m = scale * rem ∧ u = scale * (base * prime) ∧ Odd scale ∧ 0 < rem ∧ Odd base ∧
    Squarefree base ∧ rem < base ∧ 0 < gap ∧ gap ∣ base - rem ∧ base.totient ∣ base + gap ∧
    (base - rem) / gap + 1 = prime ∧ prime.Prime ∧ Odd prime ∧ ¬ prime ∣ base ∧
    rem < base.totient * (prime - 1) ∧ scale.primeFactors ⊆ (base * prime).primeFactors ∧
    ∀ other ∈ base.primeFactors, other < prime := by
  obtain ⟨scale, seed, form, os, ob, square, support, residue⟩ := squarefree_core_of_witness ou hit
  let rem := seed % seed.totient
  have shape : m = scale * rem := residue
  have spos : 0 < scale := by obtain ⟨_, h⟩ := os; omega
  have seedPos : 0 < seed := by obtain ⟨_, h⟩ := ob; omega
  have rpos : 0 < rem := by
    by_contra! low
    have rz : rem = 0 := by omega
    rw [rz, mul_zero] at shape; omega
  have many : seed.primeFactors.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    intro empty
    rcases Nat.primeFactors_eq_empty.mp empty with zero | one
    · omega
    · simp [rem, one] at rpos)
  let prime := seed.primeFactors.max' many
  have mem : prime ∈ seed.primeFactors := Finset.max'_mem _ many
  have hp := Nat.prime_of_mem_primeFactors mem
  obtain ⟨base, fact⟩ := Nat.dvd_of_mem_primeFactors mem
  have decomp : seed = base * prime := fact.trans (Nat.mul_comm _ _)
  have odds : Odd base ∧ Odd prime := Nat.odd_mul.mp (decomp ▸ ob)
  have properties := Nat.squarefree_mul_iff.mp (decomp ▸ square)
  have fresh : ¬ prime ∣ base := hp.coprime_iff_not_dvd.mp properties.1.symm
  have productForm := form.trans (congrArg (scale * ·) decomp)
  have bgt : 2 < base := by
    by_contra! low
    have one : base = 1 := by obtain ⟨_, h⟩ := odds.1; omega
    have same : seed = prime := by simpa only [one, one_mul] using decomp
    have primeGt : 2 < prime := by obtain ⟨_, h⟩ := odds.2; have := hp.two_le; omega
    have rone : rem = 1 := by
      change seed % seed.totient = 1
      rw [same, Nat.totient_prime hp]
      exact remainder_of_expansion (quot := 1) (by omega) (by omega)
    have identical : m = scale := by simpa only [rone, mul_one] using shape
    obtain ⟨other, po, divides⟩ := Nat.exists_prime_and_dvd (show scale ≠ 1 by omega)
    have otherMem : other ∈ scale.primeFactors := Nat.mem_primeFactors.mpr ⟨po, divides, spos.ne'⟩
    have dp : other ∣ prime := by simpa only [same] using Nat.dvd_of_mem_primeFactors (support otherMem)
    have samePrime : other = prime := ((Nat.dvd_prime hp).mp dp).resolve_left po.ne_one
    have primeBound : prime ≤ scale := samePrime ▸ Nat.le_of_dvd spos divides
    have ubound : u ≤ (m + 1) ^ 2 := by
      rw [form, same, pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have coreHit : ModTotientEq rem (base * prime) := by
    rw [← decomp]; exact ⟨Nat.totient_pos.mpr seedPos, rfl⟩
  have big : rem ^ 2 < base * prime := by
    by_contra! small
    have ubound : u ≤ (m + 1) ^ 2 := calc
      u = scale * (base * prime) := productForm
      _ ≤ scale * (rem * rem) := by simpa only [pow_two] using Nat.mul_le_mul_left scale small
      _ = (scale * rem) * rem := by ring
      _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by have := Nat.le_mul_of_pos_left rem spos; omega)
      _ = (m + 1) ^ 2 := (pow_two _).symm
    omega
  obtain ⟨fall, gap, pos, divisor, multiple, recover⟩ := large_seed_drops odds.1 bgt hp fresh coreHit big
  have bound := Nat.mod_lt seed (Nat.totient_pos.mpr seedPos)
  change rem < seed.totient at bound
  rw [decomp, Nat.totient_mul properties.1, Nat.totient_prime hp] at bound
  refine ⟨scale, rem, base, gap, prime, shape, productForm, os, rpos, odds.1, properties.2.1,
    fall, pos, divisor, multiple, recover, hp, odds.2, fresh, bound, decomp ▸ support, ?_⟩
  intro other hmemb
  have membership : other ∈ seed.primeFactors := Nat.primeFactors_mono ⟨prime, decomp⟩ seedPos.ne' hmemb
  have different : other ≠ prime := fun eqn => fresh (eqn ▸ Nat.dvd_of_mem_primeFactors hmemb)
  exact lt_of_le_of_ne (Finset.le_max' _ _ membership) different

theorem pair_within_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p)
    (hoq : Odd q) (lt : p < q) :
    p * q ≤ ((p + q - 1) + 1) ^ 2 ∧ Odd (p * q) ∧ ModTotientEq (p + q - 1) (p * q) := by
  have three : 3 ≤ p := by have := hp.two_le; obtain ⟨_, h⟩ := hop; omega
  have five : 5 ≤ q := by obtain ⟨_, h⟩ := hoq; omega
  have cop : p.Coprime q := (Nat.coprime_primes hp hq).mpr lt.ne
  have tot : (p * q).totient = (p - 1) * (q - 1) := by
    rw [Nat.totient_mul cop, Nat.totient_prime hp, Nat.totient_prime hq]
  have pre : p - 1 + 1 = p := by omega
  have suf : q - 1 + 1 = q := by omega
  have both : p + q - 1 + 1 = p + q := by omega
  have repr : p * q = (p + q - 1) + 1 * (p * q).totient := by
    rw [tot]; nlinarith only [congrArg₂ Nat.mul pre suf, pre, suf, both]
  have bound : p + q - 1 < (p * q).totient := by
    rw [tot]
    have mul := Nat.mul_le_mul (show 1 ≤ p - 2 by omega) (show 3 ≤ q - 2 by omega)
    have expand : (p - 1) * (q - 1) = (p - 2) * (q - 2) + (p - 2) + (q - 2) + 1 := calc
      _ = (p - 2 + 1) * (q - 2 + 1) := congrArg₂ Nat.mul (by omega) (by omega)
      _ = _ := by ring
    omega
  refine ⟨?_, hop.mul hoq, by omega, remainder_of_expansion repr bound⟩
  rw [both, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem small_odd_witness {m : ℕ} (odd : Odd m) (small : m < 7) :
    ∃ u : ℕ, u ≤ (m + 1) ^ 2 ∧ Odd u ∧ ModTotientEq m u := by
  have cases : m = 1 ∨ m = 3 ∨ m = 5 := by obtain ⟨_, h⟩ := odd; omega
  rcases cases with rfl | rfl | rfl
  · exact ⟨3, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨25, by decide⟩

theorem distinct_pair_witness {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (op : Odd p)
    (oq : Odd q) (different : p ≠ q) (sum : p + q = m + 1) :
    ∃ u : ℕ, u ≤ (m + 1) ^ 2 ∧ Odd u ∧ ModTotientEq m u := by
  rcases lt_or_gt_of_ne different with less | greater
  · have result := pair_within_bound hp hq op oq less
    rw [show p + q - 1 = m by omega] at result
    exact ⟨_, result⟩
  · have result := pair_within_bound hq hp oq op greater
    rw [show q + p - 1 = m by omega] at result
    exact ⟨_, result⟩

theorem ordinary_goldbach_suffices_for_first
    (pairs : ∀ k : ℕ, 4 ≤ k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p + q = 2*k) : H1 := by
  intro m large odd miss
  have evenSum : 2 * ((m + 1) / 2) = m + 1 := by obtain ⟨_, h⟩ := odd; omega
  obtain ⟨p, q, hp, hq, op, oq, sum⟩ := pairs ((m + 1) / 2) (by omega)
  by_cases same : p = q
  · have diag : (m + 1) / 2 = p := by omega
    simpa only [diag] using hp
  · obtain ⟨u, bound, ou, hit⟩ := distinct_pair_witness hp hq op oq same (sum.trans evenSum)
    exact (miss u bound ou hit).elim

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem bounded_through_4095 {m : ℕ} (odd : Odd m) (small : m ≤ 4095) :
    ∃ u : ℕ, u ≤ (m + 1) ^ 2 ∧ Odd u ∧ ModTotientEq m u := by
  by_cases tiny : m < 7
  · exact small_odd_witness odd tiny
  have table : ∀ k : Fin 2049, 4 ≤ k.val → ∃ p : Fin 104, 3 ≤ p.val ∧ p.val < k.val ∧
      p.val.minFac = p.val ∧ (2*k.val-p.val).minFac = 2*k.val-p.val := by decide +kernel
  let k : Fin 2049 := ⟨(m + 1) / 2, by omega⟩
  have value : 2 * k.val = m + 1 := by obtain ⟨_, h⟩ := odd; dsimp [k]; omega
  obtain ⟨p, low, lt, primeSmall, primeBig⟩ := table k (by omega)
  let q := 2*k.val-p.val
  have above : p.val < q := by dsimp [q]; omega
  have hp : p.val.Prime := Nat.prime_def_minFac.mpr ⟨by omega, primeSmall⟩
  have hq : q.Prime := Nat.prime_def_minFac.mpr ⟨by omega, primeBig⟩
  exact distinct_pair_witness hp hq (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega))
    above.ne (by dsimp [q]; omega)

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R1.H1 := by
  intro half descent m odd
  by_cases small : m ≤ 4095
  · obtain ⟨u, _, ou, hit⟩ := bounded_through_4095 odd small
    exact ⟨u, ou, hit⟩
  by_cases found : ∃ u : ℕ, u ≤ (m + 1) ^ 2 ∧ Odd u ∧ ModTotientEq m u
  · obtain ⟨u, _, hu, hit⟩ := found
    exact ⟨u, hu, hit⟩
  have miss : ∀ u : ℕ, u ≤ (m + 1) ^ 2 → Odd u → ¬ ModTotientEq m u :=
    fun u small hu hit => found ⟨u, small, hu, hit⟩
  let primeHalf := (m + 1) / 2
  have primeH : primeHalf.Prime := half m (by omega) odd miss
  have back : 2 * primeHalf - 1 = m := by obtain ⟨_, h⟩ := odd; dsimp [primeHalf]; omega
  have desc := descent primeHalf (by omega) primeH
  dsimp only at desc
  rw [back] at desc
  obtain ⟨scale, rem, base, gap, hm, os, hr, ob, _, smaller, pos, divisor, multiple,
    pq, oq, fresh, bound, support⟩ := desc miss
  let q := (base - rem) / gap + 1
  have drop : base = rem + gap * (q - 1) := by
    have divided := Nat.div_mul_cancel divisor
    dsimp [q]; rw [Nat.mul_comm gap]; omega
  have core := falling_core (prime := q) pq fresh drop multiple bound
  have spos : 0 < scale := by obtain ⟨_, h⟩ := os; omega
  have bpos : 0 < base * q := Nat.mul_pos (by omega) pq.pos
  refine ⟨scale * (base * q), os.mul (ob.mul oq), Nat.totient_pos.mpr (Nat.mul_pos spos bpos), ?_⟩
  rw [supported_remainder spos bpos support, core.2, hm]

end OMA.R_OeisA234642_conjecture_R1_H1_R1
