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

-- =========================================================================
-- Theorem 1.4: Sharp Two-Regime Separation (Routh-Hurwitz + Schur-Cohn + E_G(3) < 0)
-- =========================================================================

/-- Exact ascending coefficients of `Q_{s,p}(t) / t` (degree `d = p*(s-1) + 1`),
    obtained by dropping the `t^0` term (`= 0`) from `thetaClearedTaylor s p 0 1 (d + 1)`. -/
def thetaReducedAsc (s p : Nat) : List Int :=
  let d := p * (s - 1) + 1
  (thetaClearedTaylor s p 0 1 (d + 1)).drop 1

/-- Exact fraction-free Routh-Hurwitz stability check on descending coefficients `[c_0, c_1, ..., c_d]`:
    all roots of `∑ c_j t^{d-j}` lie strictly in `{Re(t) < 0}` iff every leading entry of the
    fraction-free Routh table is strictly positive. -/
def routhEvenRow (c : List Int) : List Int :=
  let rec go (xs : List Int) : List Int :=
    match xs with
    | [] => []
    | [x] => [x]
    | x :: _ :: rest => x :: go rest
  go c

def routhOddRow (c : List Int) : List Int :=
  match c with
  | [] => []
  | _ :: rest => routhEvenRow rest

def routhNextRow (rPrev2 rPrev1 : List Int) : List Int :=
  let a := rPrev1.getD 0 0
  let b := rPrev2.getD 0 0
  let len := rPrev2.length
  let rec go (rem j : Nat) (acc : List Int) : List Int :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let v := a * rPrev2.getD (j + 1) 0 - b * rPrev1.getD (j + 1) 0
      go rem' (j + 1) (acc ++ [v])
  go len 0 []

def routhHurwitzAllPos (desc : List Int) : Bool :=
  let d := desc.length - 1
  let r0 := routhEvenRow desc
  let r1 := routhOddRow desc
  if r0.getD 0 0 ≤ 0 || r1.getD 0 0 ≤ 0 then false
  else
    let rec go (rem : Nat) (prev2 prev1 : List Int) : Bool :=
      match rem with
      | 0 => true
      | rem' + 1 =>
        let next := routhNextRow prev2 prev1
        if next.getD 0 0 ≤ 0 then false
        else go rem' prev1 next
    go (d - 1) r0 r1

/-- Exact integer Schur-Cohn check on ascending coefficients `[a_0, ..., a_d]` of `P(x)/x`:
    verifies all roots satisfy `|r_j| < R` by testing `P(R*w)/w` via the exact Schur-Cohn reduction. -/
def intAbs (x : Int) : Int := if x < 0 then -x else x

def schurCohnRadiusLt (qRedAsc : List Int) (R : Int) : Bool :=
  -- P(x)/x has alternating signs `(-1)^{d-j} q_j` compared to `Q(t)/t = ∑ q_j t^j`;
  -- note `|r_j| < R` is invariant under `r_j ↦ -r_j`, so testing `Q(R*w)/w` is equivalent!
  let rec scaleR (xs : List Int) (rp : Int) : List Int :=
    match xs with
    | [] => []
    | x :: rest => (x * rp) :: scaleR rest (rp * R)
  let init := scaleR qRedAsc 1
  let rec step (rem : Nat) (a : List Int) : Bool :=
    match rem with
    | 0 => true
    | rem' + 1 =>
      let k := a.length - 1
      let ak := a.getD k 0
      let a0 := a.getD 0 0
      if intAbs ak ≤ intAbs a0 then false
      else
        let rec buildB (r j : Nat) (acc : List Int) : List Int :=
          match r with
          | 0 => acc
          | r' + 1 =>
            let bj := ak * a.getD (j + 1) 0 - a0 * a.getD (k - 1 - j) 0
            buildB r' (j + 1) (acc ++ [bj])
        step rem' (buildB k 0 [])
  step (init.length - 1) init

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

/-- Exact Newton power sums `p_0, ..., p_M` of the nonzero roots `r_1, ..., r_d` of `P(x)/x`,
    where `e_j = desc[j]` are the elementary symmetric polynomials of `(r_1, ..., r_d)`. -/
def newtonPowerSums (desc : List Int) (M : Nat) : List Int :=
  let d := desc.length - 1
  let rec go (rem m : Nat) (acc : List Int) : List Int :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let rec inner (remJ j : Nat) (s : Int) : Int :=
        match remJ with
        | 0 => s
        | remJ' + 1 =>
          let sgn : Int := if j % 2 = 1 then 1 else -1
          let term := sgn * desc.getD j 0 * acc.getD (m - j) 0
          inner remJ' (j + 1) (s + term)
      let limit := if m - 1 < d then m - 1 else d
      let s0 := inner limit 1 0
      let s1 :=
        if m ≤ d then
          let sgn : Int := if m % 2 = 1 then 1 else -1
          s0 + sgn * Int.ofNat m * desc.getD m 0
        else s0
      go rem' (m + 1) (acc ++ [s1])
  go M 1 [Int.ofNat d]

/-- Exact common-denominator certificate that `E_G(3) = 1 + ∑_{m=0}^∞ (-3)^m p_m / m! < -1/10 < 0`
    given `|r_j| < 3` (so `|3 r_j| < 9`) and `M = 34` (tail bounded by `d * 9^{M+1}*(M+2)/((M+1)*(M-7)*M!)`). -/
def expTraceNegAt3Cert (desc : List Int) (M : Nat) : Bool :=
  let d := desc.length - 1
  let psums := newtonPowerSums desc M
  let factM : Int := Int.ofNat (natFact M)
  let rec sumTerms (rem m : Nat) (p3 curF acc : Int) : Int :=
    match rem with
    | 0 => acc
    | rem' + 1 =>
      let term := p3 * psums.getD m 0 * (factM / curF)
      let nextM := m + 1
      sumTerms rem' nextM (p3 * (-3)) (curF * Int.ofNat nextM) (acc + term)
  let num := sumTerms (M + 1) 0 1 1 factM
  let ninePow := intPow 9 (M + 1)
  let tailScaled := (Int.ofNat d * ninePow * Int.ofNat (M + 2)) / (Int.ofNat (M + 1) * Int.ofNat (M - 7)) + 1
  10 * (num + tailScaled) < -factM

/-- **Theorem 1.4(b) (Exact Hurwitz Stability of `Θ_{5,3}`, n = 14, Δ = 3)**:
    All 13 nonzero chromatic roots of subcubic planar `Θ_{5,3}` lie strictly in `{Re(r) > 0}`. -/
theorem theta53_routh_hurwitz_stable :
    routhHurwitzAllPos (thetaReducedAsc 5 3).reverse = true := by
  decide

/-- **Theorem 1.4(b) (Exact Hurwitz Stability of Bipartite `Θ_{4,4}`, n = 14, Δ = 4)**:
    All 13 nonzero chromatic roots of bipartite planar `Θ_{4,4}` lie strictly in `{Re(r) > 0}`. -/
theorem theta44_routh_hurwitz_stable :
    routhHurwitzAllPos (thetaReducedAsc 4 4).reverse = true := by
  decide

/-- **Theorem 1.4(b) (Exact Schur-Cohn Root Modulus Bound for `Θ_{5,3}`)**:
    All 13 nonzero chromatic roots of `Θ_{5,3}` satisfy `|r_j| < 3`. -/
theorem theta53_schur_cohn_radius_lt_3 :
    schurCohnRadiusLt (thetaReducedAsc 5 3) 3 = true := by
  decide

/-- **Theorem 1.4(b) (Exact Chromatic Exponential Trace Negativity `E_{Θ_{5,3}}(3) < -1/10 < 0`)**:
    Despite all nonzero roots having `Re(r) > 0`, `E_{Θ_{5,3}}(3) < -1/10 < 0`,
    proving `f_{Θ_{5,3}}^{(k)}(-k/3) > 0` for all sufficiently large `k`! -/
theorem theta53_exp_trace_neg_at_3 :
    expTraceNegAt3Cert (thetaReducedAsc 5 3).reverse 34 = true := by
  decide

end ChromaticDisproof
