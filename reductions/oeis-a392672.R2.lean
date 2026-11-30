import OMAStatements.S_oeis_a392672

namespace OMA.R_oeis_a392672_R2

def H1 : Prop :=
  let rough := fun value : ℕ ↦ (value.primeFactors.filter (3 < ·)).card
  ∀ half : ℕ, 2 ≤ half →
    let start := 2 * half + 1
    let total := rough start + rough (start + 1) + rough (start + 2)
    (rough (start - 1) + 2 ≤ rough (start + 2) ∧
     rough (start - 2) + rough (start - 1) + 2 ≤ rough (start + 1) + rough (start + 2) ∧
     rough (start - 3) + rough (start - 2) + rough (start - 1) + 2 ≤ total) →
    (rough (half - 1) + rough half + 2 ≤ rough start + rough (start + 2) ∧
     rough half + rough (half + 2) + 2 ≤ rough start + rough (start + 2) ∧
     rough (half + 2) + rough (half + 3) + 2 ≤ rough start + rough (start + 2)) →
    ∃ earlier : ℕ, 1 ≤ earlier ∧ earlier + 3 < start ∧ ∃ primes : Finset ℕ,
      total ≤ primes.card + 1 ∧ ∀ prime ∈ primes, 3 < prime ∧ prime.Prime ∧
        (prime ∣ earlier ∨ prime ∣ earlier + 1 ∨ prime ∣ earlier + 2)

def H2 : Prop :=
  let rough := fun value : ℕ ↦ (value.primeFactors.filter (3 < ·)).card
  ∀ half : ℕ, 2 ≤ half →
    let start := 2 * half
    let total := rough start + rough (start + 1) + rough (start + 2)
    (rough (start - 1) + 2 ≤ rough (start + 2) ∧
     rough (start - 2) + rough (start - 1) + 2 ≤ rough (start + 1) + rough (start + 2) ∧
     rough (start - 3) + rough (start - 2) + rough (start - 1) + 2 ≤ total) →
    (rough (half - 1) + 2 ≤ rough (start + 1) ∧ rough (half + 2) + 2 ≤ rough (start + 1)) →
    ∃ earlier : ℕ, 1 ≤ earlier ∧ earlier + 3 < start ∧ ∃ primes : Finset ℕ,
      total ≤ primes.card + 1 ∧ ∀ prime ∈ primes, 3 < prime ∧ prime.Prime ∧
        (prime ∣ earlier ∨ prime ∣ earlier + 1 ∨ prime ∣ earlier + 2)

theorem record_criterion : H1 ∧ H2 ↔ type_of% @OMA.S_oeis_a392672.main := by
  let roughSet (value : ℕ) : Finset ℕ := value.primeFactors.filter (3 < ·)

  let rough (value : ℕ) : ℕ := (roughSet value).card

  let weight (start : ℕ) : ℕ := rough start + rough (start + 1) + rough (start + 2)

  let score (start : ℕ) : ℕ := (start * (start + 1) * (start + 2)).primeFactors.card

  let supported (start : ℕ) : Finset ℕ :=
    roughSet start ∪ roughSet (start + 1) ∪ roughSet (start + 2)

  have separated (start offset : ℕ) (positive : 0 < offset) (short : offset ≤ 2) :
      Disjoint (roughSet start) (roughSet (start + offset)) := by
    apply Finset.disjoint_left.mpr
    intro prime first second
    obtain ⟨member, large⟩ := Finset.mem_filter.mp first
    have left := Nat.dvd_of_mem_primeFactors member
    have right := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp second).1
    have divides : prime ∣ offset := (Nat.dvd_add_right left).mp right
    have := Nat.le_of_dvd positive divides
    omega

  have supported_card (start : ℕ) : (supported start).card = weight start := by
    have adjacent := separated start 1 (by decide) (by decide)
    have outside := separated start 2 (by decide) (by decide)
    have last : Disjoint (roughSet (start + 1)) (roughSet (start + 2)) :=
      separated (start + 1) 1 (by decide) (by decide)
    dsimp only [supported]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨outside, last⟩),
      Finset.card_union_of_disjoint adjacent]

  have mem_supported {start prime : ℕ} (positive : 1 ≤ start) :
      prime ∈ supported start ↔ 3 < prime ∧ prime.Prime ∧
        (prime ∣ start ∨ prime ∣ start + 1 ∨ prime ∣ start + 2) := by
    simp only [supported, roughSet, Finset.mem_union, Finset.mem_filter,
      Nat.mem_primeFactors_of_ne_zero (show start ≠ 0 by omega),
      Nat.mem_primeFactors_of_ne_zero (show start + 1 ≠ 0 by omega),
      Nat.mem_primeFactors_of_ne_zero (show start + 2 ≠ 0 by omega)]
    tauto

  have score_formula (start : ℕ) (positive : 1 ≤ start) : score start = 2 + weight start := by
    have factors : (start * (start + 1) * (start + 2)).primeFactors =
        ({2, 3} : Finset ℕ) ∪ supported start := by
      rw [Nat.primeFactors_mul (by positivity) (by omega),
        Nat.primeFactors_mul (by omega) (by omega)]
      ext prime
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_supported positive,
        Nat.mem_primeFactors_of_ne_zero (show start ≠ 0 by omega),
        Nat.mem_primeFactors_of_ne_zero (show start + 1 ≠ 0 by omega),
        Nat.mem_primeFactors_of_ne_zero (show start + 2 ≠ 0 by omega)]
      by_cases two : prime = 2
      · subst prime
        simp only [Nat.prime_two, true_and, eq_self, true_or, iff_true]
        omega
      by_cases three : prime = 3
      · subst prime
        simp only [Nat.prime_three, true_and, eq_self, or_true, true_or, iff_true]
        omega
      have big : prime.Prime → 3 < prime := fun isPrime ↦ by have := isPrime.two_le; omega
      tauto
    have apart : Disjoint ({2, 3} : Finset ℕ) (supported start) := by
      apply Finset.disjoint_left.mpr
      intro prime small large
      have := (mem_supported positive).mp large |>.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at small
      omega
    change (start * (start + 1) * (start + 2)).primeFactors.card = 2 + weight start
    rw [factors, Finset.card_union_of_disjoint apart, supported_card]
    congr 1

  have rough_double (value : ℕ) (positive : 1 ≤ value) : rough (2 * value) = rough value := by
    change ((2 * value).primeFactors.filter (3 < ·)).card = (value.primeFactors.filter (3 < ·)).card
    rw [Nat.primeFactors_mul (by decide) (by omega), Nat.prime_two.primeFactors, Finset.filter_union]
    have empty : ({2} : Finset ℕ).filter (3 < ·) = ∅ := by decide +kernel
    rw [empty, Finset.empty_union]

  let surge (start : ℕ) : Prop :=
    rough (start - 1) + 2 ≤ rough (start + 2) ∧
    rough (start - 2) + rough (start - 1) + 2 ≤ rough (start + 1) + rough (start + 2) ∧
    rough (start - 3) + rough (start - 2) + rough (start - 1) + 2 ≤ weight start

  have surge_iff (start : ℕ) (large : 4 ≤ start) : surge start ↔
      score (start - 1) + 2 ≤ score start ∧ score (start - 2) + 2 ≤ score start ∧
      score (start - 3) + 2 ≤ score start := by
    rw [score_formula start (by omega), score_formula (start - 1) (by omega),
      score_formula (start - 2) (by omega), score_formula (start - 3) (by omega)]
    simp only [surge, weight, show start - 1 + 1 = start by omega,
      show start - 1 + 2 = start + 1 by omega, show start - 2 + 1 = start - 1 by omega,
      show start - 2 + 2 = start by omega, show start - 3 + 1 = start - 2 by omega,
      show start - 3 + 2 = start - 1 by omega]
    omega

  let evenBarrier (half : ℕ) : Prop :=
    rough (half - 1) + 2 ≤ rough (2 * half + 1) ∧ rough (half + 2) + 2 ≤ rough (2 * half + 1)

  have evenBarrier_iff (half : ℕ) (large : 2 ≤ half) : evenBarrier half ↔
      score (half - 1) + 2 ≤ score (2 * half) ∧ score half + 2 ≤ score (2 * half) := by
    rw [score_formula (half - 1) (by omega), score_formula half (by omega),
      score_formula (2 * half) (by omega)]
    have right : rough (2 * half + 2) = rough (half + 1) := by
      rw [show 2 * half + 2 = 2 * (half + 1) by omega, rough_double _ (by omega)]
    simp only [evenBarrier, weight, rough_double half (by omega), right,
      show half - 1 + 1 = half by omega, show half - 1 + 2 = half + 1 by omega]
    omega

  let oddBarrier (half : ℕ) : Prop :=
    rough (half - 1) + rough half + 2 ≤ rough (2 * half + 1) + rough (2 * half + 3) ∧
    rough half + rough (half + 2) + 2 ≤ rough (2 * half + 1) + rough (2 * half + 3) ∧
    rough (half + 2) + rough (half + 3) + 2 ≤ rough (2 * half + 1) + rough (2 * half + 3)

  have oddBarrier_iff (half : ℕ) (large : 2 ≤ half) : oddBarrier half ↔
      score (half - 1) + 2 ≤ score (2 * half + 1) ∧ score half + 2 ≤ score (2 * half + 1) ∧
      score (half + 1) + 2 ≤ score (2 * half + 1) := by
    rw [score_formula (half - 1) (by omega), score_formula half (by omega),
      score_formula (half + 1) (by omega), score_formula (2 * half + 1) (by omega)]
    have middle : rough (2 * half + 1 + 1) = rough (half + 1) := by
      rw [show 2 * half + 1 + 1 = 2 * (half + 1) by omega, rough_double _ (by omega)]
    simp only [oddBarrier, weight, middle, show half - 1 + 1 = half by omega,
      show half - 1 + 2 = half + 1 by omega, show half + 1 + 1 = half + 2 by omega,
      show half + 1 + 2 = half + 3 by omega, show 2 * half + 1 + 2 = 2 * half + 3 by omega]
    omega

  let certificate (start : ℕ) : Prop :=
    ∃ earlier : ℕ, 1 ≤ earlier ∧ earlier + 3 < start ∧ ∃ primes : Finset ℕ,
      weight start ≤ primes.card + 1 ∧ ∀ prime ∈ primes, 3 < prime ∧ prime.Prime ∧
        (prime ∣ earlier ∨ prime ∣ earlier + 1 ∨ prime ∣ earlier + 2)

  have certificate_iff (start : ℕ) (positive : 1 ≤ start) : certificate start ↔
      ∃ earlier : ℕ, 1 ≤ earlier ∧ earlier + 3 < start ∧ score start ≤ score earlier + 1 := by
    constructor
    · rintro ⟨earlier, pos, gap, primes, size, hits⟩
      have subset : primes ⊆ supported earlier := fun prime member ↦ (mem_supported pos).mpr (hits prime member)
      have card := Finset.card_le_card subset
      rw [supported_card] at card
      refine ⟨earlier, pos, gap, ?_⟩
      rw [score_formula start positive, score_formula earlier pos]
      omega
    · rintro ⟨earlier, pos, gap, size⟩
      refine ⟨earlier, pos, gap, supported earlier, ?_, fun _ member ↦ (mem_supported pos).mp member⟩
      rw [supported_card]
      rw [score_formula start positive, score_formula earlier pos] at size
      omega

  let predecessors : Prop :=
    ∀ start : ℕ, 2 ≤ start → ∃ earlier : ℕ, 1 ≤ earlier ∧ earlier < start ∧ score start ≤ score earlier + 1

  have firstScore : score 1 = 2 := by change (Nat.primeFactors 6).card = 2; decide +kernel

  have predecessors_iff : predecessors ↔ H1 ∧ H2 := by
    constructor
    · intro prev
      have get (start : ℕ) (large : 4 ≤ start) (jump : surge start) : certificate start := by
        obtain ⟨earlier, pos, less, size⟩ := prev start (by omega)
        obtain ⟨first, second, third⟩ := (surge_iff start large).mp jump
        apply (certificate_iff start (by omega)).mpr
        refine ⟨earlier, pos, ?_, size⟩
        by_contra! close
        have cases : earlier = start - 1 ∨ earlier = start - 2 ∨ earlier = start - 3 := by omega
        rcases cases with same | same | same <;> rw [same] at size <;> omega
      exact ⟨fun half large jump _ ↦ get _ (by omega) jump,
        fun half large jump _ ↦ get _ (by omega) jump⟩
    · rintro ⟨oddCase, evenCase⟩ start positive
      by_cases small : start < 4
      · have cases : start = 2 ∨ start = 3 := by omega
        rcases cases with rfl | rfl <;> exact ⟨1, by decide, by decide, by dsimp [score]; decide +kernel⟩
      by_contra failed
      have beats (earlier : ℕ) (pos : 1 ≤ earlier) (less : earlier < start) : score earlier + 2 ≤ score start := by
        by_contra! close
        exact failed ⟨earlier, pos, less, by omega⟩
      have jump := (surge_iff start (by omega)).mpr ⟨beats _ (by omega) (by omega),
        beats _ (by omega) (by omega), beats _ (by omega) (by omega)⟩
      obtain ⟨half, large, rfl | rfl⟩ : ∃ half : ℕ, 2 ≤ half ∧ (start = 2 * half ∨ start = 2 * half + 1) :=
        ⟨start / 2, by omega, by omega⟩
      · have barrier := (evenBarrier_iff half large).mpr ⟨beats _ (by omega) (by omega), beats _ (by omega) (by omega)⟩
        obtain ⟨earlier, pos, gap, size⟩ := (certificate_iff _ (by omega)).mp (evenCase half large jump barrier)
        exact failed ⟨earlier, pos, by omega, size⟩
      · have barrier := (oddBarrier_iff half large).mpr ⟨beats _ (by omega) (by omega), beats _ (by omega) (by omega),
          beats _ (by omega) (by omega)⟩
        obtain ⟨earlier, pos, gap, size⟩ := (certificate_iff _ (by omega)).mp (oddCase half large jump barrier)
        exact failed ⟨earlier, pos, by omega, size⟩

  let crossings (level : ℕ) : Set ℕ := {start | 1 ≤ start ∧ level ≤ score start}

  let firstCrossing (level : ℕ) : ℕ := sInf (crossings level)

  have crossings_nonempty (level : ℕ) : (crossings level).Nonempty := by
    obtain ⟨primes, primeOnly, size⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq level
    let start := ∏ prime ∈ primes, prime
    have positive : 0 < start := Finset.prod_pos (fun prime member ↦ (show prime.Prime from primeOnly member).pos)
    have subset : primes ⊆ (start * (start + 1) * (start + 2)).primeFactors := by
      intro prime member
      have divides : prime ∣ start := Finset.dvd_prod_of_mem id member
      exact (show prime.Prime from primeOnly member).mem_primeFactors
        ((dvd_mul_of_dvd_left divides _).trans (dvd_mul_right _ _)) (by positivity)
    exact ⟨start, positive, size ▸ Finset.card_le_card subset⟩

  have crossing_spec (level : ℕ) : 1 ≤ firstCrossing level ∧ level ≤ score (firstCrossing level) :=
    Nat.sInf_mem (crossings_nonempty level)

  have exact_crossing (prev : predecessors) (level : ℕ) (large : 2 ≤ level) :
      score (firstCrossing level) = level := by
    obtain ⟨pos, above⟩ := crossing_spec level
    by_contra! different
    have notOne : firstCrossing level ≠ 1 := by rintro same; rw [same, firstScore] at above different; omega
    obtain ⟨earlier, positive, less, close⟩ := prev (firstCrossing level) (by omega)
    have witness : earlier ∈ crossings level := ⟨positive, by omega⟩
    exact (not_le_of_gt less) (Nat.sInf_le witness)

  have a_eq_crossing (prev : predecessors) (level : ℕ) (large : 2 ≤ level) :
      OMA.S_oeis_a392672.a level = firstCrossing level := by
    let exactSet : Set ℕ := {start | 1 ≤ start ∧ score start = level}
    change sInf exactSet = firstCrossing level
    have hit : firstCrossing level ∈ exactSet := ⟨(crossing_spec level).1, exact_crossing prev level large⟩
    have first : 1 ≤ sInf exactSet ∧ score (sInf exactSet) = level := Nat.sInf_mem ⟨_, hit⟩
    exact le_antisymm (Nat.sInf_le hit) (Nat.sInf_le (s := crossings level) ⟨first.1, first.2.ge⟩)

  have necessary (increasing : type_of% @OMA.S_oeis_a392672.main) : H1 ∧ H2 := by
    apply predecessors_iff.mp
    intro start positive
    by_cases low : score start ≤ 3
    · exact ⟨1, by decide, by omega, by omega⟩
    let level := score start - 1
    have large : 2 ≤ level := by dsimp [level]; omega
    have upper : level + 1 = score start := by dsimp [level]; omega
    have lower : 2 ≤ level - 1 := by dsimp [level]; omega
    have before := increasing (level - 1) lower
    rw [show level - 1 + 1 = level by omega] at before
    let exactSet : Set ℕ := {earlier | 1 ≤ earlier ∧ score earlier = level}
    have existsExact : exactSet.Nonempty := by
      by_contra missing
      have eqZero : OMA.S_oeis_a392672.a level = 0 := by
        change sInf exactSet = 0
        rw [Set.not_nonempty_iff_eq_empty.mp missing, Nat.sInf_empty]
      omega
    have earlier : 1 ≤ OMA.S_oeis_a392672.a level ∧ score (OMA.S_oeis_a392672.a level) = level :=
      Nat.sInf_mem existsExact
    have limit : OMA.S_oeis_a392672.a (score start) ≤ start :=
      Nat.sInf_le (s := {earlier : ℕ | 1 ≤ earlier ∧ score earlier = score start}) ⟨by omega, rfl⟩
    have step := increasing level large
    rw [upper] at step
    exact ⟨_, earlier.1, step.trans_le limit, by omega⟩

  have sufficient : H1 → H2 → type_of% @OMA.S_oeis_a392672.main := by
    intro oddCase evenCase level large
    have prev := predecessors_iff.mpr ⟨oddCase, evenCase⟩
    rw [a_eq_crossing prev level large, a_eq_crossing prev (level + 1) (by omega)]
    have first := exact_crossing prev level large
    have second := exact_crossing prev (level + 1) (by omega)
    have cross := crossing_spec (level + 1)
    have bound : firstCrossing level ≤ firstCrossing (level + 1) :=
      Nat.sInf_le (s := crossings level) ⟨cross.1, by omega⟩
    refine lt_of_le_of_ne bound ?_
    intro same
    rw [same, second] at first
    omega
  exact ⟨fun ⟨oddCase, evenCase⟩ ↦ sufficient oddCase evenCase, necessary⟩

theorem factor_certificate {start level : ℕ} (factors : List ℕ) (positive : 1 ≤ start)
    (product : factors.prod = start * (start + 1) * (start + 2))
    (primeOnly : ∀ prime ∈ factors, Nat.Prime prime) (count : factors.toFinset.card = level) :
    (start * (start + 1) * (start + 2)).primeFactors.card = level ∧
      0 < OMA.S_oeis_a392672.a level ∧ OMA.S_oeis_a392672.a level ≤ start := by
  have permutation := Nat.primeFactorsList_unique product primeOnly
  have same : factors.toFinset = (start * (start + 1) * (start + 2)).primeFactors := by
    ext prime
    rw [← Nat.toFinset_factors, List.mem_toFinset, List.mem_toFinset]
    exact permutation.mem_iff
  rw [same] at count
  let exactSet : Set ℕ := {earlier | 1 ≤ earlier ∧ (earlier * (earlier + 1) * (earlier + 2)).primeFactors.card = level}
  have hit : start ∈ exactSet := ⟨positive, count⟩
  have spec := Nat.sInf_mem (Set.nonempty_of_mem hit)
  exact ⟨count, spec.1, Nat.sInf_le hit⟩

theorem witness_twenty_two :
    let start : ℕ := 835962726389
    (start * (start + 1) * (start + 2)).primeFactors.card = 22 ∧
      0 < OMA.S_oeis_a392672.a 22 ∧ OMA.S_oeis_a392672.a 22 ≤ start := by
  apply factor_certificate [7, 19, 47, 97, 569, 2423, 2, 3, 5, 11, 29, 41, 53, 61, 659,
    13, 17, 31, 43, 83, 179, 191] (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel

theorem witness_twenty_five :
    let start : ℕ := 376822080825189
    (start * (start + 1) * (start + 2)).primeFactors.card = 25 ∧
      0 < OMA.S_oeis_a392672.a 25 ∧ OMA.S_oeis_a392672.a 25 ≤ start := by
  apply factor_certificate [3, 29, 47, 71, 83, 163, 197, 487, 2, 5, 7, 11, 13, 23, 67,
    353, 69203, 17, 31, 37, 41, 43, 151, 229, 317] (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a392672.main :=
  fun oddCase evenCase ↦ record_criterion.mp ⟨oddCase, evenCase⟩

end OMA.R_oeis_a392672_R2
