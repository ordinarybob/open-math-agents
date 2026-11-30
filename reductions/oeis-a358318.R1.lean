import OMAStatements.S_oeis_a358318

-- uses note #680942

namespace OMA.R_oeis_a358318_R1

def H1 : Prop :=
  ∃ bound : ℕ, ∀ scale digit : ℕ, 0 < scale → digit ∈ ([1, 3, 9] : List ℕ) →
    (10 * (255097440311 * scale) + digit).Prime → ∃ insertions : ℕ,
      1 ≤ insertions ∧ insertions ≤ bound ∧ ¬ (255097440311 * scale * 10 ^ (insertions + 1) + digit).Prime

def H2 : Prop :=
  ∃ bound : ℕ, ∀ scale : ℕ, 0 < scale → (10 * (36442491473 * scale) + 7).Prime →
    ∃ insertions : ℕ, 1 ≤ insertions ∧ insertions ≤ bound ∧
      ¬ (36442491473 * scale * 10 ^ (insertions + 1) + 7).Prime

section PrimeChain

private theorem prime_mem_product {prime : ℕ} (hp : prime.Prime) (parts : List ℕ)
    (primes : ∀ factor ∈ parts, factor.Prime) (divides : prime ∣ parts.prod) : prime ∈ parts := by
  induction parts with
  | nil => exact (hp.not_dvd_one (by simpa using divides)).elim
  | cons head tail induct =>
    rcases hp.dvd_mul.mp (by simpa only [List.prod_cons] using divides) with inHead | inTail
    · exact List.mem_cons.mpr (.inl (((primes head (by simp)).eq_one_or_self_of_dvd prime inHead).resolve_left hp.ne_one))
    · exact List.mem_cons_of_mem _ (induct (fun factor hf => primes factor (List.mem_cons_of_mem _ hf)) inTail)

private theorem certify (number root : ℕ) (parts : List ℕ) (product : parts.prod = number - 1)
    (unity : (root : ZMod number) ^ (number - 1) = 1)
    (checks : ∀ factor ∈ parts, factor.Prime ∧ (root : ZMod number) ^ ((number - 1) / factor) ≠ 1) :
    number.Prime := by
  apply lucas_primality number (root : ZMod number) unity
  intro factor hp hd
  have member := prime_mem_product hp parts (fun value hv => (checks value hv).1) (product.symm ▸ hd)
  exact (checks factor member).2

private theorem prime_119953 : Nat.Prime 119953 := by
  apply certify 119953 5 [2, 2, 2, 2, 3, 3, 7, 7, 17]
  · decide
  · change (5 : ZMod 119953) ^ 119952 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 119953) ^ 59976 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 119953) ^ 39984 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 119953) ^ 17136 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 119953) ^ 7056 ≠ 1
      reduce_mod_char; decide

private theorem prime_140317 : Nat.Prime 140317 := by
  apply certify 140317 2 [2, 2, 3, 11, 1063]
  · decide
  · change (2 : ZMod 140317) ^ 140316 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 140317) ^ 70158 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 140317) ^ 46772 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 140317) ^ 12756 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 140317) ^ 132 ≠ 1
      reduce_mod_char; decide

private theorem prime_322709 : Nat.Prime 322709 := by
  apply certify 322709 2 [2, 2, 80677]
  · decide
  · change (2 : ZMod 322709) ^ 322708 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 322709) ^ 161354 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 322709) ^ 4 ≠ 1
      reduce_mod_char; decide

private theorem prime_423853 : Nat.Prime 423853 := by
  apply certify 423853 2 [2, 2, 3, 11, 13, 13, 19]
  · decide
  · change (2 : ZMod 423853) ^ 423852 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 423853) ^ 211926 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 423853) ^ 141284 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 423853) ^ 38532 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 423853) ^ 32604 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 423853) ^ 22308 ≠ 1
      reduce_mod_char; decide

private theorem prime_599899 : Nat.Prime 599899 := by
  apply certify 599899 2 [2, 3, 13, 7691]
  · decide
  · change (2 : ZMod 599899) ^ 599898 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 599899) ^ 299949 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 599899) ^ 199966 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 599899) ^ 46146 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 599899) ^ 78 ≠ 1
      reduce_mod_char; decide

private theorem prime_849241 : Nat.Prime 849241 := by
  apply certify 849241 11 [2, 2, 2, 3, 3, 5, 7, 337]
  · decide
  · change (11 : ZMod 849241) ^ 849240 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 849241) ^ 424620 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 849241) ^ 283080 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 849241) ^ 169848 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 849241) ^ 121320 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 849241) ^ 2520 ≠ 1
      reduce_mod_char; decide

private theorem prime_898673 : Nat.Prime 898673 := by
  apply certify 898673 3 [2, 2, 2, 2, 56167]
  · decide
  · change (3 : ZMod 898673) ^ 898672 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 898673) ^ 449336 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 898673) ^ 16 ≠ 1
      reduce_mod_char; decide

private theorem prime_6002111 : Nat.Prime 6002111 := by
  apply certify 6002111 13 [2, 5, 157, 3823]
  · decide
  · change (13 : ZMod 6002111) ^ 6002110 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 6002111) ^ 3001055 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 6002111) ^ 1200422 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 6002111) ^ 38230 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 6002111) ^ 1570 ≠ 1
      reduce_mod_char; decide

private theorem prime_13501993 : Nat.Prime 13501993 := by
  apply certify 13501993 11 [2, 2, 2, 3, 7, 80369]
  · decide
  · change (11 : ZMod 13501993) ^ 13501992 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 13501993) ^ 6750996 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 13501993) ^ 4500664 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 13501993) ^ 1928856 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 13501993) ^ 168 ≠ 1
      reduce_mod_char; decide

private theorem prime_48528343 : Nat.Prime 48528343 := by
  apply certify 48528343 5 [2, 3, 3, 3, 898673]
  · decide
  · change (5 : ZMod 48528343) ^ 48528342 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 48528343) ^ 24264171 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 48528343) ^ 16176114 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_898673, ?_⟩
      change (5 : ZMod 48528343) ^ 54 ≠ 1
      reduce_mod_char; decide

private theorem prime_70788083 : Nat.Prime 70788083 := by
  apply certify 70788083 2 [2, 59, 599899]
  · decide
  · change (2 : ZMod 70788083) ^ 70788082 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 70788083) ^ 35394041 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (2 : ZMod 70788083) ^ 1199798 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_599899, ?_⟩
      change (2 : ZMod 70788083) ^ 118 ≠ 1
      reduce_mod_char; decide

private theorem prime_328251191 : Nat.Prime 328251191 := by
  apply certify 328251191 13 [2, 5, 373, 88003]
  · decide
  · change (13 : ZMod 328251191) ^ 328251190 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 328251191) ^ 164125595 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 328251191) ^ 65650238 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 328251191) ^ 880030 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 328251191) ^ 3730 ≠ 1
      reduce_mod_char; decide

private theorem prime_6512503637 : Nat.Prime 6512503637 := by
  apply certify 6512503637 3 [2, 2, 23, 70788083]
  · decide
  · change (3 : ZMod 6512503637) ^ 6512503636 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6512503637) ^ 3256251818 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 6512503637) ^ 283152332 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_70788083, ?_⟩
      change (3 : ZMod 6512503637) ^ 92 ≠ 1
      reduce_mod_char; decide

private theorem prime_10504038113 : Nat.Prime 10504038113 := by
  apply certify 10504038113 3 [2, 2, 2, 2, 2, 328251191]
  · decide
  · change (3 : ZMod 10504038113) ^ 10504038112 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 10504038113) ^ 5252019056 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_328251191, ?_⟩
      change (3 : ZMod 10504038113) ^ 32 ≠ 1
      reduce_mod_char; decide

private theorem prime_15365005391 : Nat.Prime 15365005391 := by
  apply certify 15365005391 7 [2, 5, 7, 89, 491, 5023]
  · decide
  · change (7 : ZMod 15365005391) ^ 15365005390 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 15365005391) ^ 7682502695 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 15365005391) ^ 3073001078 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 15365005391) ^ 2195000770 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 15365005391) ^ 172640510 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 15365005391) ^ 31293290 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 15365005391) ^ 3058930 ≠ 1
      reduce_mod_char; decide

private theorem prime_21924384961 : Nat.Prime 21924384961 := by
  apply certify 21924384961 11 [2, 2, 2, 2, 2, 2, 3, 5, 2903, 7867]
  · decide
  · change (11 : ZMod 21924384961) ^ 21924384960 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 21924384961) ^ 10962192480 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 21924384961) ^ 7308128320 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 21924384961) ^ 4384876992 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 21924384961) ^ 7552320 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (11 : ZMod 21924384961) ^ 2786880 ≠ 1
      reduce_mod_char; decide

private theorem prime_65125036307 : Nat.Prime 65125036307 := by
  apply certify 65125036307 5 [2, 11, 61, 48528343]
  · decide
  · change (5 : ZMod 65125036307) ^ 65125036306 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036307) ^ 32562518153 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036307) ^ 5920457846 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036307) ^ 1067623546 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_48528343, ?_⟩
      change (5 : ZMod 65125036307) ^ 1342 ≠ 1
      reduce_mod_char; decide

private theorem prime_296022892273 : Nat.Prime 296022892273 := by
  apply certify 296022892273 7 [2, 2, 2, 2, 3, 51413, 119953]
  · decide
  · change (7 : ZMod 296022892273) ^ 296022892272 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 296022892273) ^ 148011446136 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 296022892273) ^ 98674297424 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (7 : ZMod 296022892273) ^ 5757744 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_119953, ?_⟩
      change (7 : ZMod 296022892273) ^ 2467824 ≠ 1
      reduce_mod_char; decide

private theorem prime_379693541861 : Nat.Prime 379693541861 := by
  apply certify 379693541861 3 [2, 2, 5, 3163, 6002111]
  · decide
  · change (3 : ZMod 379693541861) ^ 379693541860 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 379693541861) ^ 189846770930 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 379693541861) ^ 75938708372 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 379693541861) ^ 120042220 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_6002111, ?_⟩
      change (3 : ZMod 379693541861) ^ 63260 ≠ 1
      reduce_mod_char; decide

private theorem prime_651250363007 : Nat.Prime 651250363007 := by
  apply certify 651250363007 5 [2, 31, 10504038113]
  · decide
  · change (5 : ZMod 651250363007) ^ 651250363006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363007) ^ 325625181503 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363007) ^ 21008076226 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_10504038113, ?_⟩
      change (5 : ZMod 651250363007) ^ 62 ≠ 1
      reduce_mod_char; decide

private theorem prime_768250269551 : Nat.Prime 768250269551 := by
  apply certify 768250269551 13 [2, 5, 5, 15365005391]
  · decide
  · change (13 : ZMod 768250269551) ^ 768250269550 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 768250269551) ^ 384125134775 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (13 : ZMod 768250269551) ^ 153650053910 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_15365005391, ?_⟩
      change (13 : ZMod 768250269551) ^ 50 ≠ 1
      reduce_mod_char; decide

private theorem prime_1212711561953 : Nat.Prime 1212711561953 := by
  apply certify 1212711561953 3 [2, 2, 2, 2, 2, 11, 43, 571, 140317]
  · decide
  · change (3 : ZMod 1212711561953) ^ 1212711561952 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 1212711561953) ^ 606355780976 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 1212711561953) ^ 110246505632 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 1212711561953) ^ 28202594464 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 1212711561953) ^ 2123838112 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_140317, ?_⟩
      change (3 : ZMod 1212711561953) ^ 8642656 ≠ 1
      reduce_mod_char; decide

private theorem prime_6512503630007 : Nat.Prime 6512503630007 := by
  apply certify 6512503630007 5 [2, 11, 296022892273]
  · decide
  · change (5 : ZMod 6512503630007) ^ 6512503630006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 6512503630007) ^ 3256251815003 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 6512503630007) ^ 592045784546 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_296022892273, ?_⟩
      change (5 : ZMod 6512503630007) ^ 22 ≠ 1
      reduce_mod_char; decide

private theorem prime_48600773358209 : Nat.Prime 48600773358209 := by
  apply certify 48600773358209 3 [2, 2, 2, 2, 2, 2, 2, 379693541861]
  · decide
  · change (3 : ZMod 48600773358209) ^ 48600773358208 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (3 : ZMod 48600773358209) ^ 24300386679104 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_379693541861, ?_⟩
      change (3 : ZMod 48600773358209) ^ 128 ≠ 1
      reduce_mod_char; decide

private theorem prime_65125036300007 : Nat.Prime 65125036300007 := by
  apply certify 65125036300007 5 [2, 19, 947, 2131, 849241]
  · decide
  · change (5 : ZMod 65125036300007) ^ 65125036300006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036300007) ^ 32562518150003 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036300007) ^ 3427633489474 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036300007) ^ 68769837698 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036300007) ^ 30560786626 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_849241, ?_⟩
      change (5 : ZMod 65125036300007) ^ 76686166 ≠ 1
      reduce_mod_char; decide

private theorem prime_651250363000007 : Nat.Prime 651250363000007 := by
  apply certify 651250363000007 5 [2, 7, 7, 11, 313, 5981, 322709]
  · decide
  · change (5 : ZMod 651250363000007) ^ 651250363000006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [or_self_left] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363000007) ^ 325625181500003 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363000007) ^ 93035766142858 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363000007) ^ 59204578454546 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363000007) ^ 2080672086262 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363000007) ^ 108886534526 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_322709, ?_⟩
      change (5 : ZMod 651250363000007) ^ 2018073134 ≠ 1
      reduce_mod_char; decide

private theorem prime_6512503630000007 : Nat.Prime 6512503630000007 := by
  apply certify 6512503630000007 5 [2, 67, 48600773358209]
  · decide
  · change (5 : ZMod 6512503630000007) ^ 6512503630000006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 6512503630000007) ^ 3256251815000003 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 6512503630000007) ^ 97201546716418 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_48600773358209, ?_⟩
      change (5 : ZMod 6512503630000007) ^ 134 ≠ 1
      reduce_mod_char; decide

private theorem prime_65125036300000007 : Nat.Prime 65125036300000007 := by
  apply certify 65125036300000007 5 [2, 11, 2441, 1212711561953]
  · decide
  · change (5 : ZMod 65125036300000007) ^ 65125036300000006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036300000007) ^ 32562518150000003 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036300000007) ^ 5920457845454546 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 65125036300000007) ^ 26679654362966 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_1212711561953, ?_⟩
      change (5 : ZMod 65125036300000007) ^ 53702 ≠ 1
      reduce_mod_char; decide

private theorem prime_651250363000000007 : Nat.Prime 651250363000000007 := by
  apply certify 651250363000000007 5 [2, 423853, 768250269551]
  · decide
  · change (5 : ZMod 651250363000000007) ^ 651250363000000006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 651250363000000007) ^ 325625181500000003 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_423853, ?_⟩
      change (5 : ZMod 651250363000000007) ^ 1536500539102 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_768250269551, ?_⟩
      change (5 : ZMod 651250363000000007) ^ 847706 ≠ 1
      reduce_mod_char; decide

private theorem prime_6512503630000000007 : Nat.Prime 6512503630000000007 := by
  apply certify 6512503630000000007 5 [2, 11, 13501993, 21924384961]
  · decide
  · change (5 : ZMod 6512503630000000007) ^ 6512503630000000006 = 1
    reduce_mod_char
  · intro factor member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 6512503630000000007) ^ 3256251815000000003 ≠ 1
      reduce_mod_char; decide
    · refine ⟨by norm_num1, ?_⟩
      change (5 : ZMod 6512503630000000007) ^ 592045784545454546 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_13501993, ?_⟩
      change (5 : ZMod 6512503630000000007) ^ 482336469142 ≠ 1
      reduce_mod_char; decide
    · refine ⟨prime_21924384961, ?_⟩
      change (5 : ZMod 6512503630000000007) ^ 297043846 ≠ 1
      reduce_mod_char; decide

theorem first_composite_at_ten :
    (∀ insertions : ℕ, insertions < 10 → (651250363 * 10 ^ (insertions + 1) + 7).Prime) ∧
    ¬ (651250363 * 10 ^ 11 + 7).Prime := by
  constructor
  · intro insertions below
    interval_cases insertions
    · exact prime_6512503637
    · exact prime_65125036307
    · exact prime_651250363007
    · exact prime_6512503630007
    · exact prime_65125036300007
    · exact prime_651250363000007
    · exact prime_6512503630000007
    · exact prime_65125036300000007
    · exact prime_651250363000000007
    · exact prime_6512503630000000007
  · change ¬ Nat.Prime 65125036300000000007
    intro prime
    have divides : 3857219159 ∣ 65125036300000000007 := Nat.dvd_of_mod_eq_zero (by decide)
    rcases prime.eq_one_or_self_of_dvd 3857219159 divides with one | equal <;> omega

theorem necessary_lower_bound {bound : ℕ} (stops : ∀ prime : ℕ, prime.Prime → 11 ≤ prime →
    ∃ insertions : ℕ, 1 ≤ insertions ∧ insertions ≤ bound ∧
      ¬ (prime / 10 * 10 ^ (insertions + 1) + prime % 10).Prime) : 10 ≤ bound := by
  by_contra! small
  obtain ⟨insertions, _, short, bad⟩ := stops 6512503637 prime_6512503637 (by decide)
  exact bad (first_composite_at_ten.1 insertions (by omega))

end PrimeChain

private theorem reconstruct (prime : ℕ) : 10 * (prime / 10) + prime % 10 = prime := by omega

private theorem ending_digits {prime : ℕ} (hp : prime.Prime) (large : 11 ≤ prime) :
    prime % 10 = 1 ∨ prime % 10 = 3 ∨ prime % 10 = 7 ∨ prime % 10 = 9 := by
  obtain ⟨half, odd⟩ := hp.odd_of_ne_two (by omega)
  have notFive : ¬ 5 ∣ prime := by
    intro divides
    rcases hp.eq_one_or_self_of_dvd 5 divides with one | equal <;> omega
  omega

theorem composite_at_return {prime insertions : ℕ} (hp : prime.Prime) (large : 11 ≤ prime)
    (positive : 1 ≤ insertions) (returns : 10 ^ insertions ≡ 1 [MOD prime]) :
    ¬ (prime / 10 * 10 ^ (insertions + 1) + prime % 10).Prime := by
  have congr := ((returns.mul_left (10 * (prime / 10))).add_right (prime % 10))
  have normalized : prime / 10 * 10 ^ (insertions + 1) + prime % 10 ≡ prime [MOD prime] := by
    have align : prime / 10 * 10 ^ (insertions + 1) = (10 * (prime / 10)) * 10 ^ insertions := by
      rw [pow_succ]; ring
    rw [align]
    simpa only [mul_one, one_mul, reconstruct] using congr
  have divides := Nat.modEq_zero_iff_dvd.mp (normalized.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have hundred : 100 ≤ 10 ^ (insertions + 1) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ insertions + 1)
  have growth := Nat.mul_le_mul_left (prime / 10) hundred
  intro candidate
  have same := (candidate.eq_one_or_self_of_dvd prime divides).resolve_left hp.ne_one
  omega

theorem fermat_stopping_bound {prime : ℕ} (hp : prime.Prime) (large : 11 ≤ prime) :
    ∃ insertions : ℕ, 1 ≤ insertions ∧ insertions ≤ prime - 1 ∧
      ¬ (prime / 10 * 10 ^ (insertions + 1) + prime % 10).Prime := by
  have coprime : prime.Coprime 10 := hp.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.le_of_dvd (by decide : 0 < 10) hd; omega
  exact ⟨prime - 1, by omega, le_rfl, composite_at_return hp large (by omega)
    (Nat.ModEq.pow_card_sub_one_eq_one hp coprime.symm)⟩

set_option maxRecDepth 10000 in
private theorem residue_chart (factor : ℕ) (member : factor ∈ ([7,17,19,23,29,47,59,61] : List ℕ)) :
    ∀ residue : Fin factor, ∀ digit : Fin 10, residue.val ≠ 0 → digit.val % factor ≠ 0 →
      ∃ offset : Fin (factor - 1), (residue.val * 10 ^ (offset.val + 2) + digit.val) % factor = 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem wheel_hit {leading digit factor : ℕ} (head : 0 < leading) (last : digit < 10)
    (member : factor ∈ ([7,17,19,23,29,47,59,61] : List ℕ)) (headResidue : leading % factor ≠ 0)
    (lastResidue : digit % factor ≠ 0) : ∃ insertions : ℕ, 1 ≤ insertions ∧ insertions < factor ∧
      ¬ (leading * 10 ^ (insertions + 1) + digit).Prime := by
  have bounds : 1 < factor ∧ factor ≤ 61 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
  obtain ⟨offset, root⟩ := residue_chart factor member ⟨leading % factor, Nat.mod_lt _ (by omega)⟩ ⟨digit, last⟩ headResidue lastResidue
  have congr := (((Nat.mod_modEq leading factor).symm.mul_right (10 ^ (offset.val + 2))).add_right digit)
  have divides : factor ∣ leading * 10 ^ (offset.val + 2) + digit :=
    Nat.modEq_zero_iff_dvd.mp (congr.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero root)))
  have hundred : 100 ≤ 10 ^ (offset.val + 2) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 2 ≤ offset.val + 2)
  have growth := Nat.mul_le_mul_left leading hundred
  refine ⟨offset.val + 1, by omega, by have := offset.isLt; omega, ?_⟩
  change ¬ (leading * 10 ^ (offset.val + 2) + digit).Prime
  intro prime
  rcases prime.eq_one_or_self_of_dvd factor divides with one | equal <;> omega

private theorem fold_lcm_dvd (factors : List ℕ) (number : ℕ) (each : ∀ factor ∈ factors, factor ∣ number) :
    factors.foldr Nat.lcm 1 ∣ number := by
  induction factors with
  | nil => exact one_dvd _
  | cons head tail induct =>
    exact Nat.lcm_dvd (each head (by simp)) (induct fun factor hf => each factor (List.mem_cons_of_mem _ hf))

theorem wheel_necessary {leading digit : ℕ} (head : 0 < leading) (low : 0 < digit) (last : digit < 10)
    (survives : ∀ insertions : ℕ, 1 ≤ insertions → insertions ≤ 60 →
      (leading * 10 ^ (insertions + 1) + digit).Prime) :
    36442491473 ∣ leading ∧ (digit ≠ 7 → 255097440311 ∣ leading) := by
  have forces (factor : ℕ) (mem : factor ∈ ([7,17,19,23,29,47,59,61] : List ℕ)) (residue : digit % factor ≠ 0) : factor ∣ leading := by
    by_contra hd
    obtain ⟨insertions, positive, earlier, composite⟩ := wheel_hit head last mem (fun hz => hd (Nat.dvd_of_mod_eq_zero hz)) residue
    have upper : factor ≤ 61 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem; omega
    exact composite (survives insertions positive (by omega))
  have basis : 36442491473 ∣ leading := by
    apply fold_lcm_dvd [17,19,23,29,47,59,61] leading
    intro factor member
    apply forces factor (List.mem_cons_of_mem 7 member)
    have bigger : digit < factor := by simp only [List.mem_cons, List.not_mem_nil, or_false] at member; omega
    rw [Nat.mod_eq_of_lt bigger]; omega
  refine ⟨basis, fun notSeven => ?_⟩
  have seven := forces 7 (by simp) (by omega)
  exact (by decide : Nat.Coprime 7 36442491473).mul_dvd_of_dvd_of_dvd seven basis

theorem finite_window {prime : ℕ} (hp : prime.Prime) (start : 11 ≤ prime) (small : prime < 364424914730) :
    ∃ insertions : ℕ, 1 ≤ insertions ∧ insertions ≤ 60 ∧ ¬ (prime / 10 * 10 ^ (insertions + 1) + prime % 10).Prime := by
  by_contra missing
  have digits := ending_digits hp start
  have forces := (wheel_necessary (leading := prime / 10) (digit := prime % 10) (by omega) (by omega) (by omega)
    (fun insertions lower upper => by by_contra composite; exact missing ⟨insertions, lower, upper, composite⟩)).1
  have := Nat.le_of_dvd (by omega : 0 < prime / 10) forces
  omega

theorem escape_fixed_sieve (modulus cutoff : ℕ) (positive : 0 < modulus) :
    ∃ prime : ℕ, prime.Prime ∧ cutoff < prime ∧ 11 ≤ prime ∧
      ∀ insertions : ℕ, prime / 10 * 10 ^ (insertions + 1) + prime % 10 ≡ 1 [MOD modulus] := by
  obtain ⟨prime, hp, lower, congr⟩ := Nat.exists_prime_gt_modEq_one (max cutoff 10) (k := 10 * modulus) (by positivity)
  have bound : max cutoff 10 < prime := lower
  obtain ⟨scale, size⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ prime)).mp congr.symm
  have representation : prime = 10 * (modulus * scale) + 1 := by rw [← Nat.mul_assoc]; omega
  have high : prime / 10 = modulus * scale := by rw [representation]; omega
  have low : prime % 10 = 1 := by rw [representation]; omega
  refine ⟨prime, hp, by omega, by omega, fun insertions => ?_⟩
  rw [high, low]
  have divides : modulus ∣ modulus * scale * 10 ^ (insertions + 1) := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr divides).add_right 1

theorem least_factor_escape (threshold cutoff : ℕ) :
    ∃ prime : ℕ, prime.Prime ∧ cutoff < prime ∧ 11 ≤ prime ∧ ∀ insertions : ℕ,
      threshold < (prime / 10 * 10 ^ (insertions + 1) + prime % 10).minFac := by
  obtain ⟨prime, hp, lower, start, residues⟩ := escape_fixed_sieve threshold.factorial cutoff (Nat.factorial_pos _)
  refine ⟨prime, hp, lower, start, fun insertions => ?_⟩
  let value := prime / 10 * 10 ^ (insertions + 1) + prime % 10
  have ten : 10 ≤ 10 ^ (insertions + 1) := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ insertions + 1)
  have gt : 1 < value := by dsimp [value]; have := Nat.mul_le_mul_left (prime / 10) ten; omega
  have hf := Nat.minFac_prime (ne_of_gt gt)
  by_contra! small
  have modulus : value.minFac ∣ threshold.factorial := Nat.dvd_factorial hf.pos small
  have one : value ≡ 1 [MOD value.minFac] := (residues insertions).of_dvd modulus
  have zero : value ≡ 0 [MOD value.minFac] := Nat.modEq_zero_iff_dvd.mpr (Nat.minFac_dvd _)
  exact hf.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (one.symm.trans zero))

theorem incompatible_with_prime_tuples
    (tuples : ∀ coefficients : Finset ℕ, (∀ factor ∈ coefficients, 0 < factor) →
      (∀ modulus : ℕ, modulus.Prime → ∃ residue : ℕ, ∀ factor ∈ coefficients, ¬ modulus ∣ factor * residue + 1) →
      ∃ scale : ℕ, 0 < scale ∧ ∀ factor ∈ coefficients, (factor * scale + 1).Prime) :
    ¬ (type_of% @OMA.S_oeis_a358318.main) := by
  rintro ⟨bound, claimed⟩
  let coefficients := (Finset.range (bound + 1)).image (fun offset : ℕ => 10 ^ (offset + 1))
  have member {offset : ℕ} (hle : offset ≤ bound) : 10 ^ (offset + 1) ∈ coefficients :=
    Finset.mem_image.mpr ⟨offset, Finset.mem_range.mpr (by omega), rfl⟩
  obtain ⟨scale, positive, allPrime⟩ := tuples coefficients (fun factor belongs => by
    obtain ⟨offset, _, rfl⟩ := Finset.mem_image.mp belongs; positivity)
    (fun modulus hm => ⟨0, fun _ _ => by simpa using hm.not_dvd_one⟩)
  have first : (10 * scale + 1).Prime := by simpa using allPrime _ (member (Nat.zero_le bound))
  obtain ⟨insertions, _, short, composite⟩ := claimed (10 * scale + 1) first (by omega)
  have high : (10 * scale + 1) / 10 = scale := by omega
  have low : (10 * scale + 1) % 10 = 1 := by omega
  rw [high, low] at composite
  exact composite (by simpa only [mul_comm] using allPrime _ (member short))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358318.main := by
  rintro ⟨firstBound, first⟩ ⟨secondBound, second⟩
  refine ⟨max 60 (max firstBound secondBound), fun prime hp start => ?_⟩
  let leading := prime / 10
  let digit := prime % 10
  have digits : digit = 1 ∨ digit = 3 ∨ digit = 7 ∨ digit = 9 := ending_digits hp start
  have head : 0 < leading := by dsimp [leading]; omega
  have eq : 10 * leading + digit = prime := reconstruct prime
  by_cases quick : ∃ insertions : ℕ, 1 ≤ insertions ∧ insertions ≤ 60 ∧ ¬ (leading * 10 ^ (insertions + 1) + digit).Prime
  · obtain ⟨insertions, lower, upper, dead⟩ := quick
    exact ⟨insertions, lower, by omega, dead⟩
  have forced := wheel_necessary head (by omega : 0 < digit) (by omega : digit < 10)
    (fun insertions lower upper => by by_contra composite; exact quick ⟨insertions, lower, upper, composite⟩)
  change ∃ insertions : ℕ, 1 ≤ insertions ∧ insertions ≤ max 60 (max firstBound secondBound) ∧
    ¬ (leading * 10 ^ (insertions + 1) + digit).Prime
  by_cases finalSeven : digit = 7
  · obtain ⟨scale, multiple⟩ := forced.1
    have p := second scale (by omega) (by rwa [← multiple, ← finalSeven, eq])
    obtain ⟨insertions, lower, upper, dead⟩ := p
    exact ⟨insertions, lower, by omega, by simpa only [multiple, finalSeven] using dead⟩
  · obtain ⟨scale, multiple⟩ := forced.2 finalSeven
    have valid : digit ∈ ([1,3,9] : List ℕ) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨insertions, lower, upper, dead⟩ := first scale digit (by omega) valid (by rwa [← multiple, eq])
    exact ⟨insertions, lower, by omega, by simpa only [multiple] using dead⟩

end OMA.R_oeis_a358318_R1
