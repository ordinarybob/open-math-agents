import OMAReductions.R_arxiv_2603_17434_R1
import Mathlib

namespace OMA.R_arxiv_2603_17434_R1_H2_R2

open Polynomial.Chebyshev


private theorem forward (base index : ℤ) :
    ((S ℤ (index + 2)).eval base) = base * ((S ℤ (index + 1)).eval base) - ((S ℤ index).eval base) := by
  simp only [S_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

private theorem backward (base index : ℤ) :
    ((S ℤ (index - 2)).eval base) = base * ((S ℤ (index - 1)).eval base) - ((S ℤ index).eval base) := by
  simp only [S_sub_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

private theorem traceForward (base index : ℤ) :
    ((C ℤ (index + 2)).eval base) = base * ((C ℤ (index + 1)).eval base) - ((C ℤ index).eval base) := by
  simp only [C_add_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]

private theorem mixed (base : ℤ) (width : ℕ) (index : ℤ) :
    ((C ℤ width).eval base) * ((S ℤ index).eval base) = ((S ℤ (index + width)).eval base) + ((S ℤ (index - width)).eval base) := by
  induction width using Nat.twoStepInduction with
  | zero => simp [two_mul]
  | one =>
    have h := congrArg (Polynomial.eval base) (S_add_one ℤ index)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at h
    simpa using (eq_sub_iff_add_eq.mp h).symm
  | more width previous next =>
    push_cast at next ⊢
    rw [show index + ((width : ℤ) + 1) = index + width + 1 by ring,
      show index - ((width : ℤ) + 1) = index - width - 1 by ring] at next
    rw [traceForward, show index + ((width : ℤ) + 2) = index + width + 2 by ring,
      show index - ((width : ℤ) + 2) = index - width - 2 by ring, forward, backward]
    linear_combination base * next - previous

private theorem traceRelation (base index : ℤ) :
    ((C ℤ index).eval base) = 2 * ((S ℤ index).eval base) - base * ((S ℤ (index - 1)).eval base) := by
  simp only [C_eq_S_sub_X_mul_S, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]

private theorem adjacentCoprime (base index : ℤ) :
    IsCoprime (((S ℤ index).eval base)) (((S ℤ (index - 1)).eval base)) := by
  have h := congrArg (Polynomial.eval base) (S_sq_add_S_sq ℤ (index - 1))
  simp only [sub_add_cancel, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one] at h
  refine ⟨((S ℤ index).eval base) - base * ((S ℤ (index - 1)).eval base), ((S ℤ (index - 1)).eval base), ?_⟩
  change ((S ℤ (index - 1)).eval base) ^ 2 + ((S ℤ index).eval base) ^ 2 - base * ((S ℤ (index - 1)).eval base) * ((S ℤ index).eval base) = 1 at h
  linear_combination h

private theorem evenBaseCoprime (base : ℤ) (width : ℕ) : IsCoprime (((S ℤ (2 * width)).eval base)) base := by
  induction width with
  | zero => simpa using (isCoprime_one_left : IsCoprime (1 : ℤ) base)
  | succ width ih =>
    push_cast
    rw [show 2 * ((width : ℤ) + 1) = 2 * width + 2 by ring, forward]
    obtain ⟨left, right, relation⟩ := ih
    exact ⟨-left, right + left * ((S ℤ (2 * width + 1)).eval base), by linear_combination relation⟩

private theorem evenTraceCoprime (base : ℤ) (width : ℕ) :
    IsCoprime (((S ℤ (2 * width)).eval base)) (((C ℤ (2 * width)).eval base)) := by
  obtain ⟨left, right, relation⟩ := (evenBaseCoprime base width).mul_right (adjacentCoprime base (2 * width))
  refine ⟨left + 2 * right, -right, ?_⟩
  rw [traceRelation]
  linear_combination relation

private theorem traceGrowth (base : ℤ) (hb : 2 ≤ base) (index : ℕ) :
    2 ≤ ((C ℤ index).eval base) ∧ ((C ℤ index).eval base) ≤ ((C ℤ ((index : ℤ) + 1)).eval base) := by
  induction index with
  | zero => simpa using hb
  | succ index ih =>
    push_cast
    rw [show (index : ℤ) + 1 + 1 = index + 2 by ring, traceForward]
    have nonneg : 0 ≤ ((C ℤ ((index : ℤ) + 1)).eval base) := by omega
    have product := mul_nonneg (show 0 ≤ base - 2 by omega) nonneg
    constructor <;> nlinarith [ih.1, ih.2]

private theorem traceDouble (base index : ℤ) : ((C ℤ (2 * index)).eval base) = ((C ℤ index).eval base) ^ 2 - 2 := by
  have h := congrArg (Polynomial.eval base) (C_mul_C ℤ index index)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, sub_self, C_zero, Polynomial.eval_ofNat] at h
  rw [two_mul]
  nlinarith

private theorem squareFactor {factor other root : ℤ} (coprime : IsCoprime factor other)
    (nonneg : 0 ≤ factor) (prod : factor * other = root ^ 2) : ∃ witness : ℤ, 0 ≤ witness ∧ factor = witness ^ 2 := by
  obtain ⟨witness, assoc⟩ := exists_associated_pow_of_mul_eq_pow' coprime prod
  have h := Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_iff_associated.mpr assoc)
  have equality : factor = witness ^ 2 := by rcases h with same | opposite <;> nlinarith [sq_nonneg witness]
  exact ⟨|witness|, abs_nonneg _, by simpa only [sq_abs] using equality⟩

private theorem betweenSquares {lower root : ℤ} (hl : 0 ≤ lower) (hr : 0 ≤ root)
    (left : lower ^ 2 < root ^ 2) (right : root ^ 2 < (lower + 1) ^ 2) : False := by
  have first := (sq_lt_sq₀ hl hr).mp left
  have last := (sq_lt_sq₀ hr (by omega : 0 ≤ lower + 1)).mp right
  omega

theorem fourIndexNotSquareMinusOne (base root : ℤ) (width : ℕ) (hb : 2 ≤ base) :
    ((S ℤ (4 * width)).eval base) ≠ root ^ 2 - 1 := by
  intro collision
  have product := mixed base (2 * width) (2 * (width : ℤ))
  push_cast at product
  rw [show 2 * (width : ℤ) + 2 * width = 4 * width by ring, sub_self] at product
  rw [show ((S ℤ 0).eval base) = 1 by simp, collision] at product
  have double := traceDouble base width
  have growth := (traceGrowth base hb width).1
  have nonneg : 0 ≤ ((C ℤ (2 * width)).eval base) := by nlinarith [mul_nonneg (by omega : 0 ≤ ((C ℤ width).eval base) - 2) (by omega : 0 ≤ ((C ℤ width).eval base) + 2)]
  obtain ⟨witness, hw, he⟩ := squareFactor (evenTraceCoprime base width).symm nonneg (by linarith [product] : ((C ℤ (2 * width)).eval base) * ((S ℤ (2 * width)).eval base) = root ^ 2)
  apply betweenSquares (lower := ((C ℤ width).eval base) - 1) (root := witness) (by omega) hw <;> nlinarith

private theorem secondValue (base : ℤ) : ((S ℤ 2).eval base) = base ^ 2 - 1 := by simp [S_two]

private theorem lowValues (base : ℤ) : ((S ℤ 3).eval base) = base ^ 3 - 2 * base ∧
    ((S ℤ 5).eval base) = base ^ 5 - 4 * base ^ 3 + 3 * base ∧
    ((S ℤ 6).eval base) = base ^ 6 - 5 * base ^ 4 + 6 * base ^ 2 - 1 := by
  have one : ((S ℤ 1).eval base) = base := by simp
  have three : ((S ℤ 3).eval base) = base * ((S ℤ 2).eval base) - ((S ℤ 1).eval base) := forward base 1
  have four : ((S ℤ 4).eval base) = base * ((S ℤ 3).eval base) - ((S ℤ 2).eval base) := forward base 2
  have five : ((S ℤ 5).eval base) = base * ((S ℤ 4).eval base) - ((S ℤ 3).eval base) := forward base 3
  have six : ((S ℤ 6).eval base) = base * ((S ℤ 5).eval base) - ((S ℤ 4).eval base) := forward base 4
  simp only [six, five, four, three, secondValue, one]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem thirdNotSquareMinusOne (base root : ℤ) (hb : 3 ≤ base) : ((S ℤ 3).eval base) ≠ root ^ 2 - 1 := by
  intro collision
  have h := (lowValues base).1
  have coprime : IsCoprime (base ^ 2 + base - 1) (base - 1) := ⟨1, -(base + 2), by ring⟩
  obtain ⟨witness, hw, he⟩ := squareFactor coprime (by nlinarith [sq_nonneg base])
    (by nlinarith : (base ^ 2 + base - 1) * (base - 1) = root ^ 2)
  apply betweenSquares (lower := base) (root := witness) (by omega) hw <;> nlinarith

theorem fifthNotSquareMinusOne (base root : ℤ) (hb : 3 ≤ base) : ((S ℤ 5).eval base) ≠ root ^ 2 - 1 := by
  intro collision
  have h := (lowValues base).2.1
  have coprime : IsCoprime (base ^ 2 - base - 1) (base ^ 3 + base ^ 2 - 2 * base - 1) :=
    ⟨1 + (base - 2) * (base + 2), -(base - 2), by ring⟩
  obtain ⟨witness, hw, he⟩ := squareFactor coprime (by nlinarith [sq_nonneg (base - 1)])
    (by nlinarith : (base ^ 2 - base - 1) * (base ^ 3 + base ^ 2 - 2 * base - 1) = root ^ 2)
  apply betweenSquares (lower := base - 1) (root := witness) (by omega) hw <;> nlinarith

theorem sixthNotSquareMinusOne (base root : ℤ) (hb : 3 ≤ base) (hr : 0 ≤ root) :
    ((S ℤ 6).eval base) ≠ root ^ 2 - 1 := by
  intro collision
  have h := (lowValues base).2.2
  have cubic := mul_nonneg (by omega : 0 ≤ base - 3) (sq_nonneg base)
  have quadratic := mul_nonneg (by omega : 0 ≤ base - 3) (by omega : 0 ≤ base)
  apply betweenSquares (lower := 2 * base ^ 3 - 5 * base - 1) (root := 2 * root) (by nlinarith) (by omega) <;> nlinarith

private theorem indexGrowth (base : ℤ) (hb : 2 ≤ base) (index : ℕ) :
    1 ≤ ((S ℤ index).eval base) ∧ ((S ℤ index).eval base) < ((S ℤ ((index : ℤ) + 1)).eval base) := by
  induction index with
  | zero => simp; omega
  | succ index ih =>
    push_cast
    rw [show (index : ℤ) + 1 + 1 = index + 2 by ring, forward]
    have product := mul_nonneg (show 0 ≤ base - 2 by omega) (show 0 ≤ ((S ℤ ((index : ℤ) + 1)).eval base) by omega)
    constructor <;> nlinarith [ih.1, ih.2]

private theorem baseGap (small large : ℤ) (hs : 2 ≤ small) (hlt : small < large) (index : ℕ) :
    0 ≤ ((S ℤ index).eval large) - ((S ℤ index).eval small) ∧
    ((S ℤ index).eval large) - ((S ℤ index).eval small) < ((S ℤ ((index : ℤ) + 1)).eval large) - ((S ℤ ((index : ℤ) + 1)).eval small) := by
  induction index with
  | zero => simp; omega
  | succ index ih =>
    push_cast
    rw [show (index : ℤ) + 1 + 1 = index + 2 by ring, forward, forward]
    have low := indexGrowth small hs index
    have first := mul_nonneg (by omega : 0 ≤ large - 2)
      (show 0 ≤ ((S ℤ ((index : ℤ) + 1)).eval large) - ((S ℤ ((index : ℤ) + 1)).eval small) by omega)
    have second := mul_nonneg (by omega : 0 ≤ large - small) (show 0 ≤ ((S ℤ ((index : ℤ) + 1)).eval small) by omega)
    constructor <;> nlinarith [ih.1, ih.2]

private theorem impossibleSquareResidue (modulus root : ℤ) (nonneg : 0 ≤ modulus)
    (three : modulus % 4 = 3) (congruent : root ^ 2 ≡ -1 [ZMOD modulus]) : False := by
  let size := modulus.toNat
  have castSize : (size : ℤ) = modulus := Int.toNat_of_nonneg nonneg
  have modFour : size % 4 = 3 := by omega
  have eqMod : root ^ 2 % (size : ℤ) = -1 % (size : ℤ) := by rw [castSize]; exact congruent
  have symbol := jacobiSym.mod_left' eqMod
  rw [jacobiSym.pow_left, jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three modFour)),
    ZMod.χ₄_nat_three_mod_four modFour] at symbol
  nlinarith [sq_nonneg (jacobiSym root size)]

private theorem oddSquareModEight {value : ℤ} (odd : Odd value) : value ^ 2 % 8 = 1 := by
  obtain ⟨half, rfl⟩ := odd
  rcases Int.even_or_odd half with ⟨piece, hp⟩ | ⟨piece, hp⟩
  · have h : (2 * half + 1) ^ 2 = 8 * (2 * piece ^ 2 + piece) + 1 := by rw [hp]; ring
    rw [h]; omega
  · have h : (2 * half + 1) ^ 2 = 8 * (2 * piece ^ 2 + 3 * piece + 1) + 1 := by rw [hp]; ring
    rw [h]; omega

private theorem dyadicTrace (base : ℤ) (odd : Odd base) (level : ℕ) :
    let trace := (C ℤ ((2 : ℤ) ^ (level + 1))).eval base
    trace % 8 = 7 ∧ (base - 1) ∣ trace + 1 ∧ (trace ≡ 2 [ZMOD base] ∨ trace ≡ -2 [ZMOD base]) := by
  dsimp only
  induction level with
  | zero =>
    simp only [zero_add, pow_one, C_two, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    refine ⟨by have h := oddSquareModEight odd; omega, ⟨base + 1, by ring⟩, Or.inr ?_⟩
    exact Int.modEq_iff_dvd.mpr ⟨-base, by ring⟩
  | succ level ih =>
    let old := (C ℤ ((2 : ℤ) ^ (level + 1))).eval base
    change old % 8 = 7 ∧ (base - 1) ∣ old + 1 ∧ (old ≡ 2 [ZMOD base] ∨ old ≡ -2 [ZMOD base]) at ih
    rw [pow_succ (2 : ℤ) (level + 1), mul_comm _ 2, traceDouble]
    change (old ^ 2 - 2) % 8 = 7 ∧ (base - 1) ∣ old ^ 2 - 2 + 1 ∧ _
    have oldOdd : Odd old := ⟨old / 2, by omega⟩
    obtain ⟨factor, product⟩ := ih.2.1
    refine ⟨by have h := oddSquareModEight oldOdd; omega,
      ⟨factor * (old - 1), by linear_combination (old - 1) * product⟩, Or.inl ?_⟩
    rcases ih.2.2 with positive | negative
    · exact (positive.pow 2).sub (Int.ModEq.rfl (a := 2))
    · exact (negative.pow 2).sub (Int.ModEq.rfl (a := 2))

private theorem traceAntiShift (base stride index : ℤ) :
    (C ℤ (index + 2 * stride)).eval base ≡ -(C ℤ index).eval base [ZMOD (C ℤ stride).eval base] := by
  have prod := congrArg (Polynomial.eval base) (C_mul_C ℤ (index + stride) stride)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, add_sub_cancel_right] at prod
  rw [show index + stride + stride = index + 2 * stride by ring] at prod
  exact Int.modEq_iff_dvd.mpr ⟨-(C ℤ (index + stride)).eval base, by linear_combination prod⟩

private theorem repeatAntiShift {sequence : ℤ → ℤ} {stride modulus : ℤ}
    (shift : ∀ index : ℤ, sequence (index + 2 * stride) ≡ -sequence index [ZMOD modulus])
    (start : ℤ) (turns : ℕ) : sequence (start + 2 * stride * (2 * (turns : ℤ) + 1)) ≡ -sequence start [ZMOD modulus] := by
  have period (index : ℤ) : sequence (index + 4 * stride) ≡ sequence index [ZMOD modulus] := by
    rw [show index + 4 * stride = index + 2 * stride + 2 * stride by ring]
    simpa only [neg_neg] using (shift (index + 2 * stride)).trans (shift index).neg
  induction turns with
  | zero => simpa using shift start
  | succ turns ih =>
    push_cast
    rw [show start + 2 * stride * (2 * ((turns : ℤ) + 1) + 1) = start + 2 * stride * (2 * turns + 1) + 4 * stride by ring]
    exact (period _).trans ih

private theorem oddOffset (index : ℕ) (lower : 3 ≤ index) (odd : Odd index) :
    ∃ level turns : ℕ, ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
      (index : ℤ) = sign + 2 * (2 : ℤ) ^ (level + 1) * (2 * (turns : ℤ) + 1) := by
  have oddMod := Nat.odd_iff.mp odd
  have rep : ∃ count : ℕ, ∃ sign : ℤ, count ≠ 0 ∧ (sign = 1 ∨ sign = -1) ∧ (index : ℤ) = sign + 4 * count := by
    by_cases residue : index % 4 = 1
    · exact ⟨index / 4, 1, by omega, Or.inl rfl, by omega⟩
    · exact ⟨(index + 1) / 4, -1, by omega, Or.inr rfl, by omega⟩
  obtain ⟨count, sign, nonzero, assigned, value⟩ := rep
  obtain ⟨level, multiplier, ⟨turns, hodd⟩, decomposition⟩ := Nat.exists_eq_two_pow_mul_odd nonzero
  refine ⟨level, turns, sign, assigned, ?_⟩
  rw [value, decomposition, hodd]; push_cast; rw [pow_succ]; ring

theorem oddTraceNotBaseTimesSquare (base root : ℤ) (index : ℕ) (hb : 2 ≤ base)
    (oddBase : Odd base) (lower : 3 ≤ index) (oddIndex : Odd index) :
    (C ℤ index).eval base ≠ base * root ^ 2 := by
  intro equality
  obtain ⟨level, turns, sign, assigned, offset⟩ := oddOffset index lower oddIndex
  let stride : ℤ := 2 ^ (level + 1)
  let modulus := (C ℤ stride).eval base
  have positive : 2 ≤ modulus := by
    simpa [modulus, stride] using (traceGrowth base hb ((2 : ℕ) ^ (level + 1))).1
  obtain ⟨seven, _, residue⟩ := dyadicTrace base oddBase level
  have three : modulus % 4 = 3 := by change modulus % 8 = 7 at seven; omega
  have coprime : IsCoprime modulus base := by
    obtain ⟨left, right, relation⟩ := Int.isCoprime_two_right.mpr oddBase
    rcases residue with pos | neg
    · obtain ⟨factor, hf⟩ := pos.dvd
      change 2 - modulus = base * factor at hf
      exact ⟨right, left + right * factor, by linear_combination relation - right * hf⟩
    · obtain ⟨factor, hf⟩ := neg.dvd
      change -2 - modulus = base * factor at hf
      exact ⟨-right, left - right * factor, by linear_combination relation + right * hf⟩
  have shift := repeatAntiShift (sequence := fun degree => (C ℤ degree).eval base)
    (traceAntiShift base stride) sign turns
  have eqIndex : (index : ℤ) = sign + 2 * stride * (2 * (turns : ℤ) + 1) := offset
  rw [← eqIndex, equality] at shift
  have start : (C ℤ sign).eval base = base := by rcases assigned with rfl | rfl <;> simp
  rw [start] at shift
  have divides : modulus ∣ base * (root ^ 2 + 1) := by
    obtain ⟨factor, hf⟩ := shift.dvd
    exact ⟨-factor, by dsimp [modulus]; linear_combination -hf⟩
  have small := coprime.dvd_of_dvd_mul_left divides
  obtain ⟨factor, hf⟩ := small
  exact impossibleSquareResidue modulus root (by omega) three (Int.modEq_iff_dvd.mpr ⟨-factor, by linear_combination -hf⟩)

private theorem oddBaseDivides (base : ℤ) (width : ℕ) : base ∣ (S ℤ (2 * width + 1)).eval base := by
  induction width with
  | zero => simp
  | succ width ih =>
    push_cast
    rw [show 2 * ((width : ℤ) + 1) + 1 = (2 * width + 1) + 2 by ring, forward]
    exact dvd_sub (dvd_mul_right _ _) ih

theorem twiceOddNotSquareMinusOne (base root : ℤ) (width : ℕ) (hb : 2 ≤ base)
    (oddBase : Odd base) (positiveWidth : 1 ≤ width) : (S ℤ (4 * width + 2)).eval base ≠ root ^ 2 - 1 := by
  intro equal
  let index : ℕ := 2 * width + 1
  have castIndex : (index : ℤ) = 2 * (width : ℤ) + 1 := by simp [index]
  have twice : (index : ℤ) + index = 4 * width + 2 := by omega
  have prod := mixed base index (index : ℤ)
  rw [twice, sub_self, S_zero, Polynomial.eval_one, equal] at prod
  obtain ⟨alpha, alphaEq⟩ := oddBaseDivides base width
  rw [← castIndex] at alphaEq
  let prev := (S ℤ ((index : ℤ) - 1)).eval base
  let beta := 2 * alpha - prev
  have betaEq : (C ℤ index).eval base = base * beta := by rw [traceRelation, alphaEq]; dsimp [beta, prev]; ring
  have near := adjacentCoprime base (index : ℤ)
  rw [alphaEq] at near
  obtain ⟨left, right, relation⟩ := near.of_mul_left_right
  have coprime : IsCoprime beta alpha := ⟨-right, left + 2 * right, by dsimp [beta, prev]; linear_combination relation⟩
  have tracePos := (traceGrowth base hb index).1
  rw [betaEq, alphaEq] at prod
  rw [betaEq] at tracePos
  have betaPos : 0 ≤ beta := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ base) hn.le
    omega
  have scaled : base ^ 2 * (beta * alpha) = root ^ 2 := by linear_combination prod
  obtain ⟨inner, hin⟩ := (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show base ^ 2 ∣ root ^ 2 from ⟨beta * alpha, scaled.symm⟩)
  rw [hin, mul_pow] at scaled
  have unscaled := mul_left_cancel₀ (pow_ne_zero 2 (by omega : base ≠ 0)) scaled
  obtain ⟨witness, _, equality⟩ := squareFactor coprime betaPos unscaled
  rw [equality] at betaEq
  exact oddTraceNotBaseTimesSquare base witness index hb oddBase (by dsimp [index]; omega) ⟨width, rfl⟩ betaEq

private theorem divisorJacobi (factor size : ℕ) (nonzero : factor ≠ 0)
    (modEight : size % 8 = 7) (divides : factor ∣ size + 1) : jacobiSym factor size = 1 := by
  have oddSize : Odd size := Nat.odd_iff.mpr (by omega)
  have two : jacobiSym 2 size = 1 := by
    rw [jacobiSym.at_two oddSize, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show size % 2 ≠ 0 by omega, modEight]
  obtain ⟨level, part, oddPart, decomp⟩ := Nat.exists_eq_two_pow_mul_odd nonzero
  have pd : part ∣ size + 1 := (show part ∣ factor by rw [decomp]; exact dvd_mul_left _ _).trans divides
  have pd' : (part : ℤ) ∣ (size : ℤ) + 1 := by exact_mod_cast pd
  obtain ⟨multiplier, relation⟩ := pd'
  have congr : (size : ℤ) ≡ -1 [ZMOD (part : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-multiplier, by linear_combination -relation⟩
  have reverse : jacobiSym size part = ZMod.χ₄ part := (jacobiSym.mod_left' congr).trans (jacobiSym.at_neg_one oddPart)
  have character : jacobiSym part size = 1 := by
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp oddPart) with first | last
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four first oddSize, reverse, ZMod.χ₄_nat_one_mod_four first]
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four last (by omega), reverse, ZMod.χ₄_nat_three_mod_four last]; norm_num
  rw [decomp]; push_cast; rw [jacobiSym.mul_left, jacobiSym.pow_left, two, character, one_pow, one_mul]

private theorem negativeDivisorNotSquare (modulus factor root : ℤ) (hm : 0 ≤ modulus)
    (hf : 0 < factor) (modEight : modulus % 8 = 7) (divides : factor ∣ modulus + 1)
    (congruent : root ^ 2 ≡ -factor [ZMOD modulus]) : False := by
  let size := modulus.toNat
  let part := factor.toNat
  have ms : (size : ℤ) = modulus := Int.toNat_of_nonneg hm
  have fp : (part : ℤ) = factor := Int.toNat_of_nonneg hf.le
  have mod8 : size % 8 = 7 := by omega
  have oddSize : Odd size := Nat.odd_iff.mpr (by omega)
  have pd : part ∣ size + 1 := by
    apply Int.natCast_dvd_natCast.mp
    push_cast; rwa [ms, fp]
  have eqMod : root ^ 2 % (size : ℤ) = -factor % (size : ℤ) := by rw [ms]; exact congruent
  have symbol := jacobiSym.mod_left' eqMod
  rw [jacobiSym.pow_left, jacobiSym.neg factor oddSize, ZMod.χ₄_nat_three_mod_four (by omega),
    ← fp, divisorJacobi part size (by omega) mod8 pd] at symbol
  nlinarith [sq_nonneg (jacobiSym root size)]

private theorem secondAntiShift (base index : ℤ) (stride : ℕ) :
    (S ℤ (index + 2 * stride)).eval base ≡ -(S ℤ index).eval base [ZMOD (C ℤ stride).eval base] := by
  have prod := mixed base stride (index + stride)
  rw [show index + stride + stride = index + 2 * stride by ring, add_sub_cancel_right] at prod
  exact Int.modEq_iff_dvd.mpr ⟨-(S ℤ (index + stride)).eval base, by linear_combination prod⟩

theorem oddBaseDifferenceNotSquare (base root : ℤ) (index : ℕ) (hb : 3 ≤ base)
    (odd : Odd base) (hi : 2 ≤ index) : (S ℤ index).eval base - (S ℤ ((index : ℤ) - 1)).eval base ≠ root ^ 2 := by
  intro equal
  let start : ℤ := (((index + 2) % 4 : ℕ) : ℤ) - 2
  let count := (index + 2) / 4
  have nonzero : count ≠ 0 := by dsimp [count]; omega
  have rep : (index : ℤ) = start + 4 * count := by dsimp [count, start]; omega
  obtain ⟨level, multiplier, ⟨turns, hodd⟩, hrep⟩ := Nat.exists_eq_two_pow_mul_odd nonzero
  let stride : ℕ := 2 ^ (level + 1)
  let modulus := (C ℤ stride).eval base
  let diff := fun degree : ℤ => (S ℤ degree).eval base - (S ℤ (degree - 1)).eval base
  have offset : (index : ℤ) = start + 2 * (stride : ℤ) * (2 * (turns : ℤ) + 1) := by
    rw [rep, hrep, hodd]; dsimp [stride]; rw [pow_succ]; ring
  have shift (degree : ℤ) : diff (degree + 2 * stride) ≡ -diff degree [ZMOD modulus] := by
    dsimp [diff, modulus]
    rw [show degree + 2 * stride - 1 = (degree - 1) + 2 * stride by ring]
    simpa only [neg_sub_neg, neg_sub] using (secondAntiShift base degree stride).sub (secondAntiShift base (degree - 1) stride)
  have congr := repeatAntiShift shift start turns
  rw [← offset, show diff index = root ^ 2 from equal] at congr
  have positive : 2 ≤ modulus := (traceGrowth base (by omega) stride).1
  have info : modulus % 8 = 7 ∧ (base - 1) ∣ modulus + 1 := by
    obtain ⟨modEight, divides, _⟩ := dyadicTrace base odd level
    simpa [modulus, stride] using And.intro modEight divides
  have third : (S ℤ (-3)).eval base = -base := by simpa using backward base (-1)
  have cases : start = -2 ∨ start = -1 ∨ start = 0 ∨ start = 1 := by dsimp [start]; omega
  have seed : diff start = 1 ∨ diff start = base - 1 := by
    rcases cases with h | h | h | h <;> (rw [h]; norm_num [diff, third])
    omega
  rcases seed with one | other
  · rw [one] at congr
    exact impossibleSquareResidue modulus root (by omega) (by omega) congr
  · rw [other] at congr
    exact negativeDivisorNotSquare modulus (base - 1) root (by omega) (by omega) info.1 info.2 congr

private theorem oddProduct (base : ℤ) (width : ℕ) :
    let current := (S ℤ width).eval base
    let prev := (S ℤ ((width : ℤ) - 1)).eval base
    (S ℤ (2 * width + 1)).eval base + 1 = (current - prev) * (current - prev + base * current) := by
  dsimp only
  have product := mixed base (width + 1) (width : ℤ)
  push_cast at product
  rw [show (width : ℤ) + (width + 1) = 2 * width + 1 by ring,
    show (width : ℤ) - (width + 1) = -1 by ring, S_neg_one, Polynomial.eval_zero, add_zero] at product
  have next := congrArg (Polynomial.eval base) (S_add_one ℤ (width : ℤ))
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X] at next
  have det := congrArg (Polynomial.eval base) (S_sq_add_S_sq ℤ ((width : ℤ) - 1))
  simp only [sub_add_cancel, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one] at det
  rw [← product, traceRelation, add_sub_cancel_right, next]
  linear_combination -det

private theorem differenceBaseCoprime (base : ℤ) (width : ℕ) :
    IsCoprime ((S ℤ width).eval base - (S ℤ ((width : ℤ) - 1)).eval base) base := by
  let diff := fun degree : ℤ => (S ℤ degree).eval base - (S ℤ (degree - 1)).eval base
  change IsCoprime (diff width) base
  have recur (degree : ℤ) : diff (degree + 2) = base * diff (degree + 1) - diff degree := by
    have next := congrArg (Polynomial.eval base) (S_add_one ℤ degree)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X] at next
    dsimp [diff]; rw [show degree + 2 - 1 = degree + 1 by ring, add_sub_cancel_right, forward]
    linear_combination -next
  induction width using Nat.twoStepInduction with
  | zero => simpa [diff] using (isCoprime_one_left : IsCoprime (1 : ℤ) base)
  | one => exact ⟨-1, 1, by simp [diff]⟩
  | more width previous _ =>
    push_cast; rw [recur]
    obtain ⟨left, right, relation⟩ := previous
    exact ⟨-left, right + left * diff ((width : ℤ) + 1), by linear_combination relation⟩

theorem oddIndexNotSquareMinusOne (base root : ℤ) (width : ℕ) (hb : 3 ≤ base)
    (odd : Odd base) (lower : 2 ≤ width) : (S ℤ (2 * width + 1)).eval base ≠ root ^ 2 - 1 := by
  intro equal
  let current := (S ℤ width).eval base
  let prev := (S ℤ ((width : ℤ) - 1)).eval base
  let diff := current - prev
  have near := adjacentCoprime base (width : ℤ)
  obtain ⟨one, two, relation⟩ := near
  have withCurrent : IsCoprime diff current := ⟨-two, one + two, by dsimp [diff, current, prev]; linear_combination relation⟩
  obtain ⟨left, right, hr⟩ := (differenceBaseCoprime base width).mul_right withCurrent
  have cop : IsCoprime diff (diff + base * current) := ⟨left - right, right, by change left * diff + right * (base * current) = 1 at hr; linear_combination hr⟩
  have pos : 0 ≤ diff := by
    obtain ⟨pred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show width ≠ 0 by omega)
    simpa [diff, current, prev] using (sub_nonneg.mpr (indexGrowth base (by omega) pred).2.le)
  have prod := oddProduct base width
  change (S ℤ (2 * width + 1)).eval base + 1 = diff * (diff + base * current) at prod
  obtain ⟨witness, _, square⟩ := squareFactor cop pos (by linarith : diff * (diff + base * current) = root ^ 2)
  exact oddBaseDifferenceNotSquare base witness width hb odd lower square

theorem oddBaseNotSquareMinusOne (base root : ℤ) (degree : ℕ) (hb : 3 ≤ base)
    (odd : Odd base) (lower : 3 ≤ degree) : (S ℤ degree).eval base ≠ root ^ 2 - 1 := by
  by_cases four : degree % 4 = 0
  · rw [show (degree : ℤ) = 4 * (↑(degree / 4) : ℤ) by omega]
    exact fourIndexNotSquareMinusOne base root _ (by omega)
  by_cases two : degree % 2 = 0
  · rw [show (degree : ℤ) = 4 * (↑(degree / 4) : ℤ) + 2 by omega]
    exact twiceOddNotSquareMinusOne base root _ (by omega) odd (by omega)
  by_cases three : degree = 3
  · subst degree; exact thirdNotSquareMinusOne base root hb
  rw [show (degree : ℤ) = 2 * (↑(degree / 2) : ℤ) + 1 by omega]
  exact oddIndexNotSquareMinusOne base root _ hb odd (by omega)

def H1 : Prop := ∀ base root degree : ℕ, 3 ≤ base → 3 ≤ root → 7 ≤ degree → degree % 4 ≠ 0 →
  base % 2 = 0 →
  (S ℤ degree).eval (base : ℤ) ≠ (root : ℤ) ^ 2 - 1

def H2 : Prop := ∀ narrow wide lower upper : ℕ, 3 ≤ narrow → narrow < wide →
  3 ≤ lower → lower < upper → (S ℤ upper).eval (narrow : ℤ) ≠ (S ℤ lower).eval (wide : ℤ)

theorem noCollision (squareTail : H1) (higher : H2) (small large first last : ℕ)
    (hs : 3 ≤ small) (hlt : small < large) (hf : 2 ≤ first) (hl : 2 ≤ last) :
    (S ℤ first).eval (small : ℤ) ≠ (S ℤ last).eval (large : ℤ) := by
  intro equal
  have hs' : 3 ≤ (small : ℤ) := by exact_mod_cast hs
  have hl' : (small : ℤ) < large := by exact_mod_cast hlt
  have ltIndex : last < first := by
    by_contra! order
    have monotone : StrictMono (fun index : ℕ => (S ℤ index).eval (large : ℤ)) :=
      strictMono_nat_of_lt_succ fun index => (indexGrowth large (by omega) index).2
    obtain ⟨pred, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show first ≠ 0 by omega)
    have growth := baseGap small large (by omega) hl' pred
    have order' := monotone.monotone order
    simp only [Nat.cast_succ] at equal order'
    omega
  by_cases degreeTwo : last = 2
  · subst last
    change (S ℤ first).eval (small : ℤ) = (S ℤ 2).eval (large : ℤ) at equal
    rw [secondValue] at equal
    by_cases multiple : first % 4 = 0
    · have rewriteIndex : (first : ℤ) = 4 * (↑(first / 4) : ℤ) := by omega
      rw [rewriteIndex] at equal
      exact fourIndexNotSquareMinusOne small large (first / 4) (by omega) equal
    by_cases tail : 7 ≤ first
    · by_cases residual : small % 2 = 0
      · exact squareTail small large first hs (by omega) tail multiple residual equal
      · exact oddBaseNotSquareMinusOne small large first hs' ⟨(small : ℤ) / 2, by omega⟩ (by omega) equal
    have cases : first = 3 ∨ first = 5 ∨ first = 6 := by omega
    rcases cases with rfl | rfl | rfl
    · exact thirdNotSquareMinusOne small large hs' equal
    · exact fifthNotSquareMinusOne small large hs' equal
    · exact sixthNotSquareMinusOne small large hs' (by positivity) equal
  · exact higher small large last first hs hlt (by omega) ltIndex equal

theorem main : H1 → H2 → OMA.R_arxiv_2603_17434_R1.H2 := by
  intro squareTail higher number hn
  let core : Set ℕ := {base | 3 ≤ base ∧ ∃ degree : ℕ, 2 ≤ degree ∧ (S ℤ degree).eval (base : ℤ) = number}
  have unique : core.Subsingleton := by
    intro first hf last hl
    obtain ⟨hf, degF, lowF, eqF⟩ := hf
    obtain ⟨hl, degL, lowL, eqL⟩ := hl
    rcases lt_trichotomy first last with lt | eq | gt
    · exact (noCollision squareTail higher first last degF degL hf lt lowF lowL (eqF.trans eqL.symm)).elim
    · exact eq
    · exact (noCollision squareTail higher last first degL degF hl gt lowL lowF (eqL.trans eqF.symm)).elim
  have sub : {base : ℕ | 2 ≤ base ∧ ∃ degree : ℕ, (S ℤ degree).eval (base : ℤ) = number} ⊆ insert 2 (insert number core) := by
    rintro base ⟨hb, degree, equal⟩
    simp only [Set.mem_insert_iff]
    by_cases two : base = 2
    · exact Or.inl two
    by_cases low : degree < 2
    · interval_cases degree <;> simp at equal <;> omega
    exact Or.inr (Or.inr ⟨by omega, degree, by omega, equal⟩)
  have bound := Set.ncard_le_ncard sub ((unique.finite.insert number).insert 2)
  have one := (Set.encard_le_coe_iff_finite_ncard_le.mp (Set.encard_le_one_iff_subsingleton.mpr unique : core.encard ≤ 1)).2
  have pair := Set.ncard_insert_le number core
  have triple := Set.ncard_insert_le 2 (insert number core)
  change {base : ℕ | 2 ≤ base ∧ ∃ degree : ℕ, (S ℤ degree).eval (base : ℤ) = number}.ncard ≤ 3
  omega

end OMA.R_arxiv_2603_17434_R1_H2_R2
