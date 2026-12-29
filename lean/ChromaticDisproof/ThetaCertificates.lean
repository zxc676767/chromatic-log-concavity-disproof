/-
  ChromaticDisproof/ThetaCertificates.lean
  Exact cleared-denominator integer Taylor expansion of Q_{s,p}(t) = (-1)^n P(Theta_{s,p}, -t)
  and purely constructive Lean 4.16.0 kernel certificates disproving Dong-Ge-Gong-Ning-Ouyang-Tay (2021)
  for k = 2 (log-concavity itself!), k = 3, k = 4, and k = 5 (including subcubic Delta = 3 planar graphs).
-/

namespace ChromaticDisproof

/-- Truncated integer polynomial multiplication up to degree `deg` (represented as a list of length `deg+1`). -/
def polyAdd (a b : List Int) : List Int :=
  match a, b with
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polyScale (c : Int) (a : List Int) : List Int :=
  a.map (fun x => c * x)

def polyShift (a : List Int) (deg : Nat) : List Int :=
  (0 :: a).take (deg + 1)

def polyMulLinear (c0 : Int) (a : List Int) (deg : Nat) : List Int :=
  polyAdd (polyScale c0 a) (polyShift a deg)

def polyMulTrunc (a b : List Int) (deg : Nat) : List Int :=
  let rec go (i : Nat) (acc : List Int) : List Int :=
    match i with
    | 0 => acc
    | i' + 1 =>
      let idx := deg - i'
      let rec inner (j : Nat) (s : Int) : Int :=
        match j with
        | 0 => s + a.getD 0 0 * b.getD idx 0
        | j' + 1 => inner j' (s + a.getD (j' + 1) 0 * b.getD (idx - (j' + 1)) 0)
      go i' (acc ++ [inner idx 0])
  go (deg + 1) []

def polyPowTrunc (base : List Int) (p deg : Nat) : List Int :=
  let one : List Int := 1 :: List.replicate deg 0
  match p with
  | 0 => one
  | p' + 1 => polyMulTrunc base (polyPowTrunc base p' deg) deg

def intPow (a : Int) : Nat → Int
  | 0 => 1
  | n + 1 => a * intPow a n

/-- Exact cleared-denominator Taylor polynomial of `Q_{s,p}((num + u)/den)` up to degree `deg`:
    `Q̃(u) = den^{p(s-1)+2} * Q_{s,p}((num + u)/den) = (num + u) * ((num + den + u) * B(u)^p - den * A(u)^p)`
    where `B(u) = ∑_{j=0}^{s-1} den^{s-1-j} (num + den + u)^j`
    and `A(u) = ∑_{j=1}^{s-1} den^{s-1-j} (num + den + u)^j`. -/
def thetaBuildAB (s num den deg : Nat) : List Int × List Int :=
  let c0 : Int := Int.ofNat (num + den)
  let dI : Int := Int.ofNat den
  let zeroPoly : List Int := List.replicate (deg + 1) 0
  let onePoly : List Int := 1 :: List.replicate deg 0
  let rec go (rem j : Nat) (uPow accA accB : List Int) : List Int × List Int :=
    match rem with
    | 0 => (accA, accB)
    | rem' + 1 =>
      let scale := intPow dI rem'
      let term := polyScale scale uPow
      let nextB := polyAdd accB term
      let nextA := if j = 0 then accA else polyAdd accA term
      let nextUPow := polyMulLinear c0 uPow deg
      go rem' (j + 1) nextUPow nextA nextB
  go s 0 onePoly zeroPoly zeroPoly

def thetaClearedTaylor (s p num den deg : Nat) : List Int :=
  let c0 : Int := Int.ofNat (num + den)
  let dI : Int := Int.ofNat den
  let nI : Int := Int.ofNat num
  let (A, B) := thetaBuildAB s num den deg
  let Ap := polyPowTrunc A p deg
  let Bp := polyPowTrunc B p deg
  let mid := polyAdd (polyMulLinear c0 Bp deg) (polyScale (-dI) Ap)
  polyMulLinear nI mid deg

/-- Exact numerator `N2 = 2 q2 q0 - q1^2` of `(ln Q̃)''(0) = N2 / q0^2`.
    Violation of Dong et al. at `k = 2` (failure of log-concavity!) holds iff `q0 > 0` and `N2 > 0`. -/
def logDerivNum2 (q : List Int) : Int :=
  let q0 := q.getD 0 0; let q1 := q.getD 1 0; let q2 := q.getD 2 0
  2 * q2 * q0 - q1 * q1

/-- Exact numerator `-N3 = 3 q2 q1 q0 - 3 q3 q0^2 - q1^3` of `-(ln Q̃)'''(0)/2 = (-N3) / q0^3`.
    Violation of Dong et al. at `k = 3` holds iff `q0 > 0` and `-N3 > 0`. -/
def logDerivNegNum3 (q : List Int) : Int :=
  let q0 := q.getD 0 0; let q1 := q.getD 1 0; let q2 := q.getD 2 0; let q3 := q.getD 3 0
  3 * q2 * q1 * q0 - 3 * q3 * q0 * q0 - q1 * q1 * q1

/-- Exact numerator `N4` of `(ln Q̃)^(4)(0)/6 = N4 / q0^4`.
    Violation of Dong et al. at `k = 4` holds iff `q0 > 0` and `N4 > 0`. -/
def logDerivNum4 (q : List Int) : Int :=
  let q0 := q.getD 0 0; let q1 := q.getD 1 0; let q2 := q.getD 2 0
  let q3 := q.getD 3 0; let q4 := q.getD 4 0
  4 * q4 * q0 * q0 * q0 - 4 * q3 * q1 * q0 * q0 - 2 * q2 * q2 * q0 * q0 +
  4 * q2 * q1 * q1 * q0 - q1 * q1 * q1 * q1

/-- Exact numerator `-N5` of `-(ln Q̃)^(5)(0)/24 = (-N5) / q0^5`.
    Violation of Dong et al. at `k = 5` holds iff `q0 > 0` and `-N5 > 0`. -/
def logDerivNegNum5 (q : List Int) : Int :=
  let q0 := q.getD 0 0; let q1 := q.getD 1 0; let q2 := q.getD 2 0
  let q3 := q.getD 3 0; let q4 := q.getD 4 0; let q5 := q.getD 5 0
  let n5 : Int :=
    5 * q5 * q0 * q0 * q0 * q0 - 5 * q4 * q1 * q0 * q0 * q0 -
    5 * q3 * q2 * q0 * q0 * q0 + 5 * q3 * q1 * q1 * q0 * q0 +
    5 * q2 * q2 * q1 * q0 * q0 - 5 * q2 * q1 * q1 * q1 * q0 +
    q1 * q1 * q1 * q1 * q1
  0 - n5

-- =========================================================================
-- Sanity checks: Stanley's theorem Q_{s,2}(1) = 2^{2s} - 2 (acyclic orientations of C_{2s})
-- =========================================================================

theorem stanley_check_C4_C6 :
    (thetaClearedTaylor 2 2 1 1 2).getD 0 0 = 14 ∧
    (thetaClearedTaylor 3 2 1 1 2).getD 0 0 = 62 := by
  decide

-- =========================================================================
-- Exact Machine-Checked Disproof Certificates (Table 1, Theorem 1.2)
-- =========================================================================

/-- **k = 2 Disproof (Failure of Log-Concavity!)** on planar series-parallel `Θ_{19,4}` (n = 74, Δ = 4) at x = -3/20. -/
theorem disproof_k2_theta19_4 :
    let q := thetaClearedTaylor 19 4 3 20 2
    q.getD 0 0 > 0 ∧ logDerivNum2 q > 0 := by
  decide

/-- **k = 2 Disproof** on *bipartite* planar series-parallel `Θ_{16,5}` (n = 77, Δ = 5) at x = -1/6. -/
theorem disproof_k2_theta16_5_bipartite :
    let q := thetaClearedTaylor 16 5 1 6 2
    q.getD 0 0 > 0 ∧ logDerivNum2 q > 0 := by
  decide

/-- **k = 2 Disproof** on *bipartite* planar series-parallel `Θ_{14,6}` (n = 80, Δ = 6) at x = -1/5. -/
theorem disproof_k2_theta14_6_bipartite :
    let q := thetaClearedTaylor 14 6 1 5 2
    q.getD 0 0 > 0 ∧ logDerivNum2 q > 0 := by
  decide

/-- **k = 2 Disproof** on *subcubic (Δ = 3)* planar series-parallel `Θ_{35,3}` (n = 104, Δ = 3) at x = -2/25. -/
theorem disproof_k2_subcubic_theta35_3 :
    let q := thetaClearedTaylor 35 3 2 25 2
    q.getD 0 0 > 0 ∧ logDerivNum2 q > 0 := by
  decide

/-- **k = 3 Disproof** on *bipartite* planar series-parallel `Θ_{8,5}` (n = 37, Δ = 5) at x = -1/2. -/
theorem disproof_k3_theta8_5 :
    let q := thetaClearedTaylor 8 5 1 2 3
    q.getD 0 0 > 0 ∧ logDerivNegNum3 q > 0 := by
  decide

/-- **k = 4 Disproof** on planar series-parallel `Θ_{7,4}` (n = 26, Δ = 4) at x = -4/5. -/
theorem disproof_k4_theta7_4 :
    let q := thetaClearedTaylor 7 4 4 5 4
    q.getD 0 0 > 0 ∧ logDerivNum4 q > 0 := by
  decide

/-- **k = 5 Disproof at Integer x = -1** on *subcubic (Δ = 3) bipartite* planar `Θ_{8,3}` (n = 23). -/
theorem disproof_k5_theta8_3_integer_x_neg1 :
    let q := thetaClearedTaylor 8 3 1 1 5
    q.getD 0 0 > 0 ∧ logDerivNegNum5 q > 0 := by
  decide

/-- **Exact Rational Certificate for Theorem 1.1 (`g_3''(2) > 0`)**:
    Using `738/100 < e^2 < 740/100` (certified from `2718/1000 < e < 2719/1000`):
      `g_3''(2) = 1/4 - 2 e^2 / (e^2 - 1)^2 + 2 e^2 / (e^2 + 2)^2`
      `> 1/4 - 2*(740/100)/(638/100)^2 + 2*(738/100)/(940/100)^2 > 0`. -/
theorem asymptotic_g3_second_deriv_pos_at_2 :
    (738 : Int) * 10000 < 2718 * 2718 ∧
    2719 * 2719 < (740 : Int) * 10000 ∧
    (638 : Int) * 638 * 940 * 940 + 8 * 73800 * 638 * 638 >
    8 * 74000 * 940 * 940 := by
  decide

end ChromaticDisproof
