import OMAStatements.S_mse_3200433

namespace OMA.R_mse_3200433_R1

open OMA.S_mse_3200433

def H1 : Prop :=
  ∀ m k gap : ℕ, 37 ≤ m → 2 ≤ k → 2 ≤ gap → 2 * (k + gap) ≤ m →
    (m + 1) * (k + gap).descFactorial gap ≠ (m + 1 - k).descFactorial (1 + gap)

def H2 : Prop :=
  ∀ m k rows cols : ℕ, 37 ≤ m → 2 ≤ k → 2 ≤ rows → 1 ≤ cols → 2 * (k + cols) ≤ m →
    (m + rows).descFactorial rows * (k + cols).descFactorial cols ≠
      (m + rows - k).descFactorial (rows + cols)

theorem frame {m k rows cols : ℕ} (room : k + cols ≤ m) :
    (m + rows).choose k = m.choose (k + cols) ↔
    (m + rows).descFactorial rows * (k + cols).descFactorial cols =
      (m + rows - k).descFactorial (rows + cols) := by
  let top := (m + rows).descFactorial rows
  let side := (k + cols).descFactorial cols
  let diagonal := (m + rows - k).descFactorial (rows + cols)
  let tail := (m - (k + cols)).factorial
  have hor : m.factorial * top = (m + rows).factorial := by
    simpa [top] using (Nat.factorial_mul_descFactorial (n := m + rows) (k := rows) (by omega))
  have vert : k.factorial * side = (k + cols).factorial := by
    simpa [side] using (Nat.factorial_mul_descFactorial (n := k + cols) (k := cols) (by omega))
  have diag : tail * diagonal = (m + rows - k).factorial := by
    have boundary : m + rows - k - (rows + cols) = m - (k + cols) := by omega
    simpa only [diagonal, tail, boundary] using (Nat.factorial_mul_descFactorial (n := m + rows - k) (k := rows + cols) (by omega))
  have balanced : (m + rows).choose k * diagonal = m.choose (k + cols) * (top * side) := by
    apply Nat.mul_right_cancel (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - (k + cols))))
    calc
      _ = (m + rows).choose k * k.factorial * (tail * diagonal) := by dsimp [tail]; ring
      _ = (m + rows).factorial := by rw [diag, Nat.choose_mul_factorial_mul_factorial (by omega)]
      _ = m.factorial * top := hor.symm
      _ = (m.choose (k + cols) * (k + cols).factorial * tail) * top := by rw [← Nat.choose_mul_factorial_mul_factorial room]
      _ = _ := by rw [← vert]; dsimp [tail]; ring
  change _ ↔ top * side = diagonal
  constructor
  · intro same; rw [same] at balanced; exact (Nat.mul_left_cancel (Nat.choose_pos room) balanced).symm
  · intro same; rw [same] at balanced
    exact Nat.mul_right_cancel (Nat.descFactorial_pos.mpr (by omega : rows + cols ≤ m + rows - k)) balanced

theorem row_strict {first second column : ℕ} (positive : 0 < column) (room : column ≤ first)
    (ordered : first < second) : first.choose column < second.choose column := by
  have extra := Nat.choose_pos (show column - 1 ≤ first by omega)
  have step := Nat.choose_succ_left first column positive
  exact (show first.choose column < (first+1).choose column by omega).trans_le
    (Nat.choose_le_choose column (by omega))

theorem column_mono {n first second : ℕ} (ordered : first ≤ second) (half : 2 * second ≤ n) :
    n.choose first ≤ n.choose second := by
  obtain ⟨gap, rfl⟩ := Nat.exists_eq_add_of_le ordered
  induction gap with
  | zero => simp
  | succ gap ih => exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem columns_order {n k m l : ℕ} (lower : 0 < l) (upperHalf : 2*k ≤ n) (lowerHalf : 2*l ≤ m)
    (rows : m < n) (same : n.choose k = m.choose l) : k < l := by
  by_contra! reversed
  have less := (row_strict lower (show l ≤ m by omega) rows).trans_le (column_mono reversed upperHalf)
  omega

theorem vieta_step {x y : ℕ} (size : 3 ≤ y) (order : y ≤ x) (norm : x^2 + y^2 = 3*x*y + 5) :
    ∃ z : ℕ, x + z = 3*y ∧ 0 < z ∧ z < y ∧ y^2 + z^2 = 3*y*z + 5 := by
  have smaller : 2*y < x := by
    by_contra! reverse
    nlinarith [Nat.mul_le_mul_left x reverse, Nat.mul_le_mul_left y order]
  have larger : x < 3*y := by
    by_contra! reverse
    nlinarith [Nat.mul_le_mul_left x reverse, Nat.mul_le_mul size size]
  let z := 3*y - x
  have sum : x + z = 3*y := by dsimp [z]; omega
  refine ⟨z, sum, by omega, by omega, ?_⟩
  nlinarith [congrArg (fun t : ℕ => t*x) sum, congrArg (fun t : ℕ => t*z) sum]

theorem fib_norm (index : ℕ) : (Nat.fib (2*index+1))^2 = (Nat.fib (2*index))^2 +
    Nat.fib (2*index) * Nat.fib (2*index+1) + 1 := by
  induction index with
  | zero => decide
  | succ index ih =>
    have first := Nat.fib_add_two (n := 2*index)
    have second := Nat.fib_add_two (n := 2*index+1)
    rw [show 2 * (index + 1) = 2*index+2 by omega]
    change (Nat.fib (2*index+1+2))^2 = _
    rw [second, first]; nlinarith [ih]

theorem fib_lift (index : ℕ) :
    Nat.fib (2*(index+1)+2) * Nat.fib (2*(index+1)+3) +
      3 * (Nat.fib (2*index) * Nat.fib (2*index+3)) + 1 = 8 * (Nat.fib (2*index+2) * Nat.fib (2*index+3)) ∧
    Nat.fib (2*(index+1)) * Nat.fib (2*(index+1)+3) + Nat.fib (2*index) * Nat.fib (2*index+3) + 1 =
      3 * (Nat.fib (2*index+2) * Nat.fib (2*index+3)) := by
  rw [show 2*(index+1) = 2*index+2 by omega]
  have third : Nat.fib (2*index+3) = Nat.fib (2*index+1) + Nat.fib (2*index+2) := Nat.fib_add_two
  have fourth : Nat.fib (2*index+2+2) = Nat.fib (2*index+2) + Nat.fib (2*index+3) := Nat.fib_add_two
  have fifth : Nat.fib (2*index+2+3) = Nat.fib (2*index+3) + Nat.fib (2*index+2+2) := Nat.fib_add_two
  rw [fifth, fourth, third, Nat.fib_add_two (n := 2*index)]
  constructor <;> nlinarith [fib_norm index]

theorem norm_orbit {k n : ℕ} (ordered : 5*k+4 ≤ 5*n+1)
    (norm : (5*n+1)^2 + (5*k+4)^2 = 3*(5*n+1)*(5*k+4)+5) :
    ∃ index : ℕ, n = Nat.fib (2*index+2) * Nat.fib (2*index+3) ∧
      k = Nat.fib (2*index) * Nat.fib (2*index+3) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases zero : k = 0
    · subst k
      have eq : n*n = n*2 := by nlinarith [norm]
      have value := Nat.mul_left_cancel (by omega : 0 < n) eq
      subst n; exact ⟨0, by decide, by decide⟩
    · obtain ⟨z, first, zpos, zlt, znorm⟩ := vieta_step (by omega) ordered norm
      have large : 3 ≤ z := by
        by_contra! small
        have q : z ≤ 2 := by omega
        have y : 9 ≤ 5*k+4 := by omega
        nlinarith [Nat.mul_le_mul_left (3*(5*k+4)) q, Nat.mul_le_mul_right (5*k+4) y]
      obtain ⟨w, second, wpos, wlt, wnorm⟩ := vieta_step large zlt.le znorm
      let previousN := z / 5
      let previousK := w / 5
      have zform : z = 5*previousN+1 := by dsimp [previousN]; omega
      have wform : w = 5*previousK+4 := by dsimp [previousK]; omega
      have smaller : previousK < k := by omega
      obtain ⟨index, xn, yk⟩ := ih previousK smaller (show 5*previousK+4 ≤ 5*previousN+1 by omega)
        (show (5*previousN+1)^2 + (5*previousK+4)^2 = 3*(5*previousN+1)*(5*previousK+4)+5 by simpa only [← zform, ← wform] using wnorm)
      obtain ⟨nextN, nextK⟩ := fib_lift index
      rw [← xn, ← yk] at nextN nextK
      exact ⟨index + 1, by omega, by omega⟩

theorem adjacent_family {m k : ℕ} (minimum : 2 ≤ k) (room : 2*(k+1) ≤ m)
    (same : (m+1).choose k = m.choose (k+1)) : IsKnownPair (m+1) k m (k+1) := by
  have product := (frame (m := m) (k := k) (rows := 1) (cols := 1) (by omega)).mp same
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one] at product
  have norm : (5*(m+1)+1)^2 + (5*k+4)^2 = 3*(5*(m+1)+1)*(5*k+4)+5 := by
    zify [show k ≤ m+1 by omega, show 1 ≤ m+1-k by omega] at product ⊢
    nlinarith [product]
  obtain ⟨index, first, second⟩ := norm_orbit (by omega) norm
  refine Or.inr ⟨index, ?_, first, second, by omega, rfl⟩
  by_contra! zero
  have : index = 0 := by omega
  subst index; norm_num at second; omega

theorem fibonacci_collision (index : ℕ) :
    let n := Nat.fib (2*index+2) * Nat.fib (2*index+3)
    let k := Nat.fib (2*index) * Nat.fib (2*index+3)
    n.choose k = (n-1).choose (k+1) := by
  let first := Nat.fib (2*index)
  let second := Nat.fib (2*index+1)
  let last := first + 2*second
  let n := (first+second)*last
  let k := first*last
  have positive : 1 ≤ second := Nat.fib_pos.mpr (by omega)
  have lastPos : 2 ≤ last := by dsimp [last]; omega
  have width : 2 ≤ second*last := by simpa using Nat.mul_le_mul positive lastPos
  have space : n = k + second*last := by dsimp [n,k]; ring
  have diff : n-k = second*last := by omega
  have euclid : second^2 = first^2 + first*second + 1 := fib_norm index
  have square : (second*last)^2 = n*(k+1) + second*last := by
    calc
      (second*last)^2 = second^2*last^2 := by ring
      _ = (first^2+first*second+1)*last^2 := by rw [euclid]
      _ = _ := by dsimp [n,k,last]; ring
  have subtract := congrArg (fun value : ℕ => value*(second*last))
    (Nat.sub_add_cancel (by omega : 1 ≤ second*last))
  have product : n*(k+1) = (second*last-1)*(second*last) := by nlinarith [square, subtract]
  have third : Nat.fib (2*index+3) = Nat.fib (2*index+1) + Nat.fib (2*index+2) := Nat.fib_add_two
  have eqLast : Nat.fib (2*index+3) = last := by rw [third, Nat.fib_add_two (n := 2*index)]; dsimp [last,first,second]; omega
  dsimp only
  rw [eqLast, Nat.fib_add_two (n := 2*index)]
  change n.choose k = (n-1).choose (k+1)
  have restore : n-1+1 = n := by omega
  have collision := (frame (m := n-1) (k := k) (rows := 1) (cols := 1) (by omega)).mpr
    (by simpa only [restore, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, Nat.mul_one, diff] using product)
  simpa only [restore] using collision

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem small_rows {n k m l : ℕ} (minK : 2 ≤ k) (halfK : 2*k ≤ n) (minL : 2 ≤ l) (halfL : 2*l ≤ m)
    (rowOrder : m < n) (same : n.choose k = m.choose l) (size : m ≤ 36) : IsKnownPair n k m l := by
  let brackets : List (List (List ℕ)) := [[[]],
    [[]],
    [[],[]],
    [[],[]],
    [[],[],[]],
    [[],[],[]],
    [[],[],[],[6]],
    [[],[],[],[8]],
    [[],[],[],[11],[12,8]],
    [[],[],[],[13],[16,10]],
    [[],[],[],[16],[21,11],[22,12,10]],
    [[],[],[],[18],[26,13],[30,15,11]],
    [[],[],[],[21],[31,15],[40,17,13],[43,18,13,12]],
    [[],[],[],[24],[38,17],[51,20,14],[59,22,15,13]],
    [[],[],[],[27],[45,19],[63,23,16],[78,27,17,15],[83,28,18,15,14]],
    [[],[],[],[30],[52,21],[78,27,17],[100,32,20,16],[113,34,21,17,15]],
    [[],[],[],[33],[60,23],[93,30,19],[127,37,22,17],[151,41,24,18,16],[160,43,25,19,17,16]],
    [[],[],[],[37],[69,25],[111,34,21],[157,43,24,19],[197,49,27,20,18],[221,53,29,21,18,17]],
    [[],[],[],[40],[78,27],[131,38,22],[193,49,27,20],[252,58,31,22,19],[296,65,33,24,20,18],[312,67,34,24,20,18,18]],
    [[],[],[],[44],[88,29],[153,42,24],[233,55,29,22],[317,68,34,24,20],[389,77,38,26,22,19],[430,83,40,27,22,20,19]],
    [[],[],[],[48],[98,31],[176,46,26],[278,62,32,23],[394,78,38,26,22],[502,92,43,29,23,21],[580,101,46,30,24,21,20],[608,104,47,31,25,22,20,20]],
    [[],[],[],[52],[109,34],[202,50,27],[329,69,35,25],[482,89,42,28,23],[638,107,48,32,25,22],[767,121,53,34,26,23,21],[840,129,55,35,27,24,22,21]],
    [[],[],[],[56],[121,36],[229,55,29],[386,77,38,26],[584,101,46,31,24],[800,125,54,34,27,23],[997,144,60,37,29,25,23],[1137,158,64,39,30,25,23,22],[1188,162,65,40,30,26,23,22,22]],
    [[],[],[],[60],[133,38],[259,59,31],[449,85,40,28],[700,114,50,33,26],[990,144,60,37,29,25],[1278,170,68,41,31,26,24],[1513,191,73,44,33,27,25,23],[1644,201,76,45,34,28,25,24,23]],
    [[],[],[],[64],[146,40],[292,64,33],[519,94,43,29],[832,128,55,35,27],[1213,165,66,40,30,26],[1617,199,76,45,33,28,25],[1981,228,84,49,36,29,26,24],[2234,247,89,51,37,30,27,25,24],[2326,254,91,52,37,31,27,25,24,24]],
    [[],[],[],[68],[159,43],[326,69,35],[595,103,46,31],[981,143,59,37,29],[1471,187,72,43,32,27],[2021,231,85,49,36,30,26],[2557,270,95,54,39,31,28,26],[2986,300,103,57,40,33,29,26,25],[3225,315,107,59,41,33,29,27,25,25]],
    [[],[],[],[72],[173,45],[363,74,36],[679,112,49,32],[1147,159,64,39,30],[1768,211,79,47,34,29],[2500,266,94,53,38,31,28],[3259,318,107,59,42,33,29,27],[3931,360,118,64,44,35,30,28,26],[4395,387,124,67,46,36,31,28,27,26],[4561,397,127,67,46,37,31,29,27,26,26]],
    [[],[],[],[76],[187,48],[402,79,38],[769,122,53,34],[1333,175,69,42,31],[2107,238,86,50,36,30],[3062,305,104,58,41,33,29],[4108,370,120,65,45,36,31,28],[5106,428,134,71,48,38,32,29,27],[5896,471,144,75,50,39,33,30,28,27],[6334,494,149,77,51,40,34,30,29,27,27]],
    [[],[],[],[81],[202,50],[443,84,40],[868,132,56,35],[1539,193,74,44,33],[2493,266,94,53,38,31],[3717,347,114,62,43,35,30],[5123,429,134,71,48,38,32,29],[6553,506,152,78,52,40,34,31,29],[7800,568,165,83,55,42,36,32,30,28],[8654,608,174,87,57,43,36,32,30,29,28],[8957,623,177,88,57,44,37,33,30,29,28,28]],
    [[],[],[],[85],[218,53],[487,90,42],[975,142,59,37],[1767,211,79,47,34],[2930,296,102,57,40,33],[4475,392,126,67,46,36,31],[6329,494,149,77,51,40,34,30],[8318,593,171,85,56,43,36,32,30],[10188,678,189,92,60,45,38,33,31,29],[11650,742,202,97,62,47,39,34,32,30,29],[12455,775,209,100,64,48,40,35,32,30,29,29]],
    [[],[],[],[90],[234,55],[534,95,44],[1090,153,62,39],[2018,231,85,49,36],[3421,328,110,60,42,34],[5349,442,137,72,49,38,33],[7752,565,165,83,55,42,35,32],[10452,690,191,93,60,46,38,34,31],[13152,804,214,102,65,49,40,35,32,31],[15476,896,233,109,68,51,42,36,33,31,30],[17054,956,244,113,71,52,43,37,34,32,31,30],[17613,977,248,115,71,53,43,37,34,32,31,30,30]],
    [[],[],[],[95],[251,58],[583,101,46],[1213,165,66,40],[2293,251,90,52,37],[3972,362,118,64,44,35],[6350,495,149,77,51,40,34],[9418,644,182,90,58,44,37,33],[13013,798,213,102,65,48,40,35,32],[16800,947,242,113,70,52,42,37,34,32],[20310,1074,266,121,75,55,44,38,35,33,31],[23030,1168,283,128,78,57,46,39,36,33,32,31],[24517,1218,292,131,80,57,46,40,36,34,32,31,31]],
    [[],[],[],[100],[268,60],[635,107,48],[1346,176,69,42],[2595,273,96,54,39],[4587,399,127,68,46,37],[7490,553,162,82,54,42,35],[11359,729,199,97,62,47,39,34],[16064,919,237,111,69,51,42,37,33],[21251,1107,272,124,76,55,45,39,35,33],[26358,1278,303,135,81,59,47,40,36,34,32],[30706,1415,327,143,86,61,49,42,37,35,33,32],[33637,1503,342,148,88,63,50,43,38,35,34,32,32],[34672,1534,348,150,89,63,50,43,38,36,34,33,32,32]],
    [[],[],[],[104],[286,63],[689,113,50],[1488,189,73,44],[2923,295,102,57,40],[5270,437,136,71,48,38],[8783,614,175,87,57,44,36],[13606,822,218,104,66,49,40,35],[19674,1052,262,120,74,54,44,38,35],[26639,1287,305,135,82,59,47,41,37,34],[33858,1510,343,149,88,63,50,43,38,35,34],[40467,1700,375,159,94,66,52,44,39,36,34,33],[45545,1840,398,167,97,68,53,45,40,37,35,34,33],[48307,1914,410,171,99,69,54,46,41,37,35,34,33,33]],
    [[],[],[],[109],[305,66],[746,119,52],[1640,201,76,45],[3280,319,108,59,42],[6026,478,145,75,51,39],[10242,681,189,93,60,45,38],[16194,924,238,111,70,51,42,37],[23921,1198,289,129,79,57,46,40,36],[33117,1488,340,147,88,62,50,42,38,35],[43081,1773,387,163,96,67,53,45,40,37,35],[52763,2029,429,177,102,71,55,47,41,38,36,34],[60926,2234,460,188,107,74,57,48,42,39,37,35,34],[66392,2365,481,194,110,76,58,49,43,39,37,35,34,34],[68317,2411,487,196,111,76,59,49,43,40,37,36,35,34,34]],
    [[],[],[],[114],[324,68],[806,125,54],[1802,214,80,47],[3667,343,114,62,43],[6861,521,155,79,53,41],[11883,752,204,98,63,47,39],[19161,1033,259,119,73,54,44,38],[28887,1358,317,140,84,60,48,41,37],[40852,1711,377,160,94,66,52,44,39,36],[54339,2070,435,179,103,72,56,47,42,38,36],[68117,2406,487,196,111,76,59,49,43,40,37,36],[80597,2692,529,210,117,80,61,51,45,41,38,36,35],[90110,2899,560,219,122,82,63,52,45,41,39,37,36,35],[95264,3009,575,224,124,84,64,53,46,42,39,37,36,35,35]],
    [[],[],[],[120],[343,71],[868,132,56],[1974,227,84,49],[4086,369,120,65,45],[7780,567,165,83,55,42],[13722,827,219,104,66,49,40],[22547,1152,280,126,77,56,45,39],[34664,1534,348,150,89,63,50,43,38],[50034,1959,417,173,100,70,55,46,41,38],[67982,2403,486,196,111,76,59,49,43,39,37],[87135,2835,550,216,120,81,62,52,45,41,38,37],[105526,3221,606,233,128,86,65,54,47,42,39,38,36],[120896,3527,648,246,134,89,67,55,48,43,40,38,37,36],[131130,3723,675,254,138,91,69,56,49,44,41,39,37,36,36],[134723,3791,684,257,139,92,69,57,49,44,41,39,37,36,36,36]]]
  let bound (row col saved : ℕ) := (((brackets[row]?.getD [])[col]?.getD [])[saved-2]?.getD 0)
  let sporadic : List (ℕ × ℕ × ℕ × ℕ) := [(16,2,10,3),(21,2,10,4),(56,2,22,3),(120,2,36,3),
    (153,2,19,5),(221,2,17,8),(78,2,15,5),(78,2,14,6),(15,5,14,6)]
  have cert : ∀ row : Fin 37, ∀ col : Fin (row.val / 2 + 1), ∀ saved : Fin col.val, 2 ≤ saved.val →
      let cap := bound row.val col.val saved.val
      Nat.fast_choose cap saved.val ≤ Nat.fast_choose row.val col.val ∧
      Nat.fast_choose row.val col.val < Nat.fast_choose (cap+1) saved.val ∧
      (Nat.fast_choose cap saved.val = Nat.fast_choose row.val col.val → row.val < cap →
        (cap, saved.val, row.val, col.val) ∈ sporadic) := by
    dsimp only [bound, brackets, sporadic]
    decide +kernel
  have cols := columns_order (by omega : 0 < l) halfK halfL rowOrder same
  let row : Fin 37 := ⟨m, by omega⟩
  let col : Fin (row.val/2+1) := ⟨l, by dsimp [row]; omega⟩
  let saved : Fin col.val := ⟨k, cols⟩
  let cap := bound m l k
  obtain ⟨below, above, known⟩ := cert row col saved minK
  change Nat.fast_choose cap k ≤ Nat.fast_choose m l at below
  change Nat.fast_choose m l < Nat.fast_choose (cap+1) k at above
  change Nat.fast_choose cap k = Nat.fast_choose m l → m < cap → (cap,k,m,l) ∈ sporadic at known
  rw [← Nat.choose_eq_fast_choose] at below above known
  have exactCap : n = cap := by
    rcases lt_trichotomy n cap with low | eq | high
    · have strict := row_strict (by omega : 0 < k) (by omega : k ≤ n) low
      omega
    · exact eq
    · have weak := Nat.choose_le_choose k (show cap+1 ≤ n by omega)
      omega
  rw [← exactCap] at known
  apply Or.inl
  simpa [sporadic] using known same rowOrder

theorem main : H1 → H2 → type_of% @OMA.S_mse_3200433.main := by
  intro near far n k m l minK halfK minL halfL rowEq same
  have cols := columns_order (by omega : 0 < l) halfK halfL rowEq same
  by_cases small : m ≤ 36
  · exact small_rows minK halfK minL halfL rowEq same small
  · let rows := n - m
    let gap := l - k
    have rowForm : m + rows = n := by dsimp [rows]; omega
    have colForm : k + gap = l := by dsimp [gap]; omega
    have eq := (frame (m := m) (k := k) (rows := rows) (cols := gap) (by omega)).mp
      (show (m+rows).choose k = m.choose (k+gap) by simpa only [rowForm, colForm] using same)
    by_cases oneRow : rows = 1
    · by_cases oneCol : gap = 1
      · rw [oneRow] at rowForm; rw [oneCol] at colForm
        subst n; subst l; exact adjacent_family minK halfL same
      · rw [oneRow, Nat.descFactorial_one] at eq
        exact False.elim (near m k gap (by omega) minK (by omega) (by omega) eq)
    · exact False.elim (far m k rows gap (by omega) minK (by omega) (by omega) (by omega) eq)

end OMA.R_mse_3200433_R1
