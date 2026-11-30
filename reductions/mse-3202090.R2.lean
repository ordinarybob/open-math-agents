import OMAStatements.S_mse_3202090

-- uses note #625305
namespace OMA.R_mse_3202090_R2

def H1 : Prop :=
  ∀ p q n m : ℕ, p.Prime → q.Prime → Odd p → Odd q → q < p →
    2 < n → n < m → n.Coprime m → Odd m →
    p ^ n + q = q ^ m + p → n = 3 ∧ 6 ∣ m - 1

def H2 : Prop :=
  ∀ p n : ℕ, p.Prime → Odd p → 2 < n → Odd n →
    let root := (p ^ n).sqrt
    let candidate := p - (p ^ n - root ^ 2)
    let half := Nat.log candidate root
    candidate.Prime → candidate % 24 = 1 → 73 ≤ candidate → candidate < p →
    n < 2 * half → n.Coprime (2 * half) → root ≠ candidate ^ half

theorem balance {p q n m : ℕ} (hn : 1 < n) (hm : 1 < m)
    (collision : p ^ n - p = q ^ m - q) : p ^ n + q = q ^ m + p := by
  have := Nat.le_self_pow (by omega : n ≠ 0) p
  have := Nat.le_self_pow (by omega : m ≠ 0) q
  omega

theorem powerGap {upper lower degree : ℕ} (order : lower < upper) (hd : 2 ≤ degree) :
    lower ^ degree + upper ≤ upper ^ degree := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hd
  have step : 2 + extra = (1 + extra) + 1 := by omega
  rw [step, pow_succ, pow_succ]
  calc
    lower ^ (1 + extra) * lower + upper ≤ upper ^ (1 + extra) * lower + upper ^ (1 + extra) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left order.le _))
        (Nat.le_self_pow (by omega) upper)
    _ = upper ^ (1 + extra) * (lower + 1) := by ring
    _ ≤ upper ^ (1 + extra) * upper := Nat.mul_le_mul_left _ order

theorem exponentOrder {p q n m : ℕ} (hq : 0 < q) (order : q < p) (hm : 1 < m)
    (eqn : p ^ n + q = q ^ m + p) : n < m := by
  by_contra! reverse
  have := powerGap order hm
  have := Nat.pow_le_pow_right (by omega : 0 < p) reverse
  omega

theorem exponentCoprime {p q n m : ℕ} (hq : 0 < q) (order : q < p) (hn : 1 < n)
    (eqn : p ^ n + q = q ^ m + p) : n.Coprime m := by
  change n.gcd m = 1
  obtain ⟨left, hleft⟩ := Nat.gcd_dvd_left n m
  obtain ⟨right, hright⟩ := Nat.gcd_dvd_right n m
  by_contra notOne
  have nonzero : n.gcd m ≠ 0 := by
    intro zero
    simp [zero] at hleft
    omega
  have leftPos : left ≠ 0 := by
    intro zero
    simp [zero] at hleft
    omega
  have liftLeft : p ^ n = (p ^ left) ^ (n.gcd m) := by
    rw [← pow_mul, Nat.mul_comm left, ← hleft]
  have liftRight : q ^ m = (q ^ right) ^ (n.gcd m) := by
    rw [← pow_mul, Nat.mul_comm right, ← hright]
  rw [liftLeft, liftRight] at eqn
  have baseOrder : q ^ right < p ^ left := by
    by_contra! reverse
    have := Nat.pow_le_pow_left reverse (n.gcd m)
    omega
  have := powerGap baseOrder (by omega : 2 ≤ n.gcd m)
  have := Nat.le_self_pow leftPos p
  omega

theorem oddOfEvenPartner {n m half : ℕ} (hc : n.Coprime m) (evenM : m = 2 * half) : Odd n := by
  have parity : n % 2 ≠ 0 := by
    intro zero
    have common := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero zero) (show 2 ∣ m from ⟨half, evenM⟩)
    rw [hc.gcd_eq_one] at common
    norm_num at common
  exact ⟨n / 2, by omega⟩

theorem divisorOfFactor {p q n rest : ℕ} (hp : p.Prime) (hq : 0 < q) (order : q < p)
    (hn : n ≠ 0) (eqn : p ^ n = q * rest + p) : p ∣ rest := by
  have product : q * rest = p ^ n - p := by omega
  have divides : p ∣ q * rest := by
    rw [product]
    exact Nat.dvd_sub (dvd_pow_self p hn) (dvd_refl p)
  exact (hp.dvd_mul.mp divides).resolve_left (fun dividesQ => (Nat.le_of_dvd hq dividesQ).not_gt order)

theorem quadraticImpossible {p q half : ℕ} (hp : p.Prime) (hq : 3 ≤ q) (order : q < p)
    (positive : 0 < half) (eqn : p ^ 2 + q = q ^ (2 * half + 1) + p) : False := by
  have large := Nat.le_self_pow positive.ne' q
  obtain ⟨offset, power⟩ : ∃ offset, q ^ half = offset + 1 := ⟨q ^ half - 1, by omega⟩
  have size : 2 ≤ offset := by omega
  have expansion : q ^ (2 * half + 1) = q * (offset + 1) ^ 2 := by
    rw [pow_succ, Nat.mul_comm 2 half, pow_mul, power]
    ring
  rw [expansion] at eqn
  have factors : q * (offset + 1) ^ 2 = q * (offset * (offset + 2)) + q := by ring
  have divides := divisorOfFactor hp (by omega : 0 < q) order (by decide : 2 ≠ 0)
    (by omega : p ^ 2 = q * (offset * (offset + 2)) + p)
  have bound : p ≤ offset + 2 := by
    rcases hp.dvd_mul.mp divides with left | right
    · have := Nat.le_of_dvd (by omega : 0 < offset) left
      omega
    · exact Nat.le_of_dvd (by omega) right
  have upper := Nat.pow_le_pow_left bound 2
  have lower := Nat.mul_le_mul_right ((offset + 1) ^ 2) hq
  have narrow : (offset + 2) ^ 2 < 3 * (offset + 1) ^ 2 := by nlinarith [Nat.zero_le (offset ^ 2)]
  omega

theorem cubicClassify {p q block : ℕ} (hp : p.Prime) (hq : 3 ≤ q) (order : q < p)
    (positive : 0 < block) (eqn : p ^ 3 + q = q ^ (6 * block + 1) + p) :
    p = 13 ∧ q = 3 ∧ block = 1 := by
  have large := Nat.le_self_pow positive.ne' q
  obtain ⟨offset, power⟩ : ∃ offset, q ^ block = offset + 1 := ⟨q ^ block - 1, by omega⟩
  have size : 2 ≤ offset := by omega
  have expansion : q ^ (6 * block + 1) = q * (offset + 1) ^ 6 := by
    rw [pow_succ, Nat.mul_comm 6 block, pow_mul, power]
    ring
  rw [expansion] at eqn
  let small := offset ^ 2 + offset + 1
  let big := offset ^ 2 + 3 * offset + 3
  have factors : q * (offset + 1) ^ 6 = q * (offset * (offset + 2) * small * big) + q := by
    dsimp [small, big]
    ring
  have divides := divisorOfFactor hp (by omega : 0 < q) order (by decide : 3 ≠ 0)
    (by omega : p ^ 3 = q * (offset * (offset + 2) * small * big) + p)
  have bound : p ≤ big := by
    rcases hp.dvd_mul.mp divides with initial | last
    · rcases hp.dvd_mul.mp initial with first | third
      · rcases hp.dvd_mul.mp first with left | right
        · have := Nat.le_of_dvd (by omega : 0 < offset) left
          dsimp [big]; omega
        · have := Nat.le_of_dvd (by omega : 0 < offset + 2) right
          dsimp [big]; omega
      · have := Nat.le_of_dvd (by dsimp [small]; positivity : 0 < small) third
        dsimp [small, big] at *; omega
    · exact Nat.le_of_dvd (by dsimp [big]; positivity) last
  have onlyOffset : offset = 2 := by
    by_contra notTwo
    obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ offset)
    have narrow : big ^ 3 < 3 * (offset + 1) ^ 6 := by
      dsimp [big]; rw [hextra]; ring_nf; omega
    have upper := Nat.pow_le_pow_left bound 3
    have lower := Nat.mul_le_mul_right ((offset + 1) ^ 6) hq
    omega
  have qThree : q = 3 := by omega
  have blockOne : block = 1 := by
    by_contra notOne
    have larger := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 2 ≤ block)
    rw [qThree] at larger power
    norm_num at larger
    omega
  have pBound : p ≤ 13 := by simpa [big, onlyOffset] using bound
  have pThirteen : p = 13 := by
    by_contra notThirteen
    have upper := Nat.pow_le_pow_left (by omega : p ≤ 12) 3
    rw [qThree, onlyOffset] at eqn
    norm_num at upper eqn
    omega
  exact ⟨pThirteen, qThree, blockOne⟩

theorem oddRemainder {base : ℕ} (odd : Odd base) : base % 24 % 2 = 1 := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 24)]
  obtain ⟨half, eqn⟩ := odd
  omega

theorem oddCube {base : ℕ} (odd : Odd base) : base ^ 3 ≡ base [MOD 24] := by
  have oddRep := oddRemainder odd
  have bound := Nat.mod_lt base (by decide : 0 < 24)
  change base ^ 3 % 24 = base % 24
  rw [Nat.pow_mod]
  have table : ∀ residue : Fin 24, residue.val % 2 = 1 → residue.val ^ 3 % 24 = residue.val := by decide
  exact table ⟨base % 24, bound⟩ oddRep

theorem oddPower {base : ℕ} (odd : Odd base) (half : ℕ) : base ^ (2 * half + 1) ≡ base [MOD 24] := by
  induction half with
  | zero => simp [Nat.ModEq]
  | succ half ih =>
    rw [show 2 * (half + 1) + 1 = (2 * half + 1) + 2 by omega, pow_add]
    calc
      base ^ (2 * half + 1) * base ^ 2 ≡ base * base ^ 2 [MOD 24] := ih.mul_right _
      _ = base ^ 3 := by ring
      _ ≡ base [MOD 24] := oddCube odd

theorem evenResidue {p q n m half : ℕ} (hq : q.Prime) (op : Odd p) (oq : Odd q)
    (on : Odd n) (hm : 1 < m) (evenM : m = 2 * half) (eqn : p ^ n + q = q ^ m + p) :
    q % 24 = 1 := by
  obtain ⟨left, hn⟩ := on
  have pMod : p ^ n ≡ p [MOD 24] := hn ▸ oddPower op left
  have qMod : q ^ m ≡ q ^ 2 [MOD 24] := by
    rw [show m = (2 * (half - 1) + 1) + 1 by omega, pow_succ, pow_two]
    exact (oddPower oq (half - 1)).mul_right q
  have modBalance : p + q ≡ p + q ^ 2 [MOD 24] := calc
    p + q ≡ p ^ n + q [MOD 24] := pMod.symm.add_right q
    _ = q ^ m + p := eqn
    _ ≡ q ^ 2 + p [MOD 24] := qMod.add_right p
    _ = p + q ^ 2 := Nat.add_comm _ _
  have sq := Nat.ModEq.add_left_cancel' p modBalance
  have either : q % 24 = 1 ∨ q % 24 = 9 := by
    change q % 24 = q ^ 2 % 24 at sq
    rw [Nat.pow_mod] at sq
    have oddRep := oddRemainder oq
    have bound := Nat.mod_lt q (by decide : 0 < 24)
    have table : ∀ residue : Fin 24, residue.val % 2 = 1 → residue.val = residue.val ^ 2 % 24 →
        residue.val = 1 ∨ residue.val = 9 := by decide
    exact table ⟨q % 24, bound⟩ oddRep sq
  rcases either with one | nine
  · exact one
  · have divides : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have three := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 3)).mp divides
    omega

theorem primeResidueLower {q : ℕ} (hq : q.Prime) (residue : q % 24 = 1) : 73 ≤ q := by
  by_contra! small
  have few : q = 1 ∨ q = 25 ∨ q = 49 := by omega
  rcases few with one | five | seven <;> subst q <;> norm_num at hq

theorem squareCandidate {p q n m half : ℕ} (hq : 0 < q) (order : q < p) (hn : 1 < n)
    (evenM : m = 2 * half) (eqn : p ^ n + q = q ^ m + p) :
    (p ^ n).sqrt = q ^ half ∧ p - (p ^ n - (q ^ half) ^ 2) = q := by
  have splitPower : q ^ m = (q ^ half) ^ 2 := by rw [evenM, Nat.mul_comm 2 half, pow_mul]
  rw [splitPower] at eqn
  have rootBound : p ≤ q ^ half := by
    by_contra! smaller
    have := powerGap smaller (by decide : 2 ≤ 2)
    have := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ n)
    omega
  have next : (q ^ half) ^ 2 + p ≤ (q ^ half + 1) ^ 2 := by nlinarith
  exact ⟨(Nat.eq_sqrt'.mpr ⟨by omega, by omega⟩).symm, by omega⟩

theorem squareTestIff {p q n half : ℕ} (hq : 0 < q) (order : q < p) (hn : 1 < n) :
    p ^ n + q = q ^ (2 * half) + p ↔
      (p ^ n).sqrt = q ^ half ∧ p - (p ^ n - (p ^ n).sqrt ^ 2) = q := by
  constructor
  · intro eqn
    obtain ⟨root, candidate⟩ := squareCandidate hq order hn rfl eqn
    exact ⟨root, by rwa [root]⟩
  · rintro ⟨root, candidate⟩
    have floor := Nat.sqrt_le' (p ^ n)
    rw [root] at candidate floor
    rw [Nat.mul_comm 2 half, pow_mul]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_3202090.main := by
  intro oddCase squareCase p q n m hp hq op oq order hn hm collision
  have eqn := balance hn hm collision
  have expOrder := exponentOrder hq.pos order hm eqn
  have coprime := exponentCoprime hq.pos order hn eqn
  have qLarge : 3 ≤ q := by
    obtain ⟨half, parity⟩ := oq
    have := hq.two_le
    omega
  have nLarge : 2 < n := by
    by_contra! small
    have two : n = 2 := by omega
    by_cases even : m % 2 = 0
    · obtain ⟨half, parity⟩ := oddOfEvenPartner coprime (show m = 2 * (m / 2) by omega)
      omega
    · obtain ⟨half, parity⟩ : ∃ half, m = 2 * half + 1 := ⟨m / 2, by omega⟩
      exact quadraticImpossible hp qLarge order (by omega : 0 < half) (by simpa only [two, parity] using eqn)
  by_cases even : m % 2 = 0
  · obtain ⟨half, parity⟩ : ∃ half, m = 2 * half := ⟨m / 2, by omega⟩
    have on := oddOfEvenPartner coprime parity
    have residue := evenResidue hq op oq on hm parity eqn
    obtain ⟨root, candidate⟩ := squareCandidate hq.pos order hn parity eqn
    have exclude := squareCase p n hp op nLarge on
    dsimp only at exclude
    rw [root, candidate, Nat.log_pow hq.one_lt half] at exclude
    exact False.elim (exclude hq residue (primeResidueLower hq residue) order (by omega) (parity ▸ coprime) rfl)
  · have om : Odd m := ⟨m / 2, by omega⟩
    obtain ⟨three, block, multiple⟩ := oddCase p q n m hp hq op oq order nLarge expOrder coprime om eqn
    have shape : m = 6 * block + 1 := by omega
    obtain ⟨hp13, hq3, one⟩ := cubicClassify hp qLarge order (by omega : 0 < block)
      (by simpa only [three, shape] using eqn)
    exact ⟨hp13, three, hq3, by omega⟩

end OMA.R_mse_3202090_R2
