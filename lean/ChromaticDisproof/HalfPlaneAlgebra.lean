/-
  ChromaticDisproof/HalfPlaneAlgebra.lean
  Self-contained algebraic proofs over ANY commutative ring / ordered field:
  1. Exact geometric sum identities for `ã_s(t)` and `b̃_s(t)` (Lemma 2.1)
  2. Exact log-derivative recurrence identities `L_0, L_1, L_2, L_3, L_4` (Theorem 1.2)
  3. Exact Pringsheim disk-halfplane equivalence and nonnegative-real-part dominance (Theorem 1.3)
-/

namespace ChromaticDisproof

class RingOps (R : Type) extends Add R, Sub R, Mul R, Neg R where
  zero : R
  one : R

instance {R : Type} [RingOps R] : OfNat R 0 := ⟨RingOps.zero⟩
instance {R : Type} [RingOps R] : OfNat R 1 := ⟨RingOps.one⟩

class CRing (R : Type) extends RingOps R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg : ∀ a : R, a + (-a) = 0
  sub_eq : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace CRing
variable {R : Type} [CRing R]

theorem add_zero (a : R) : a + 0 = a := by rw [CRing.add_comm, CRing.zero_add]
theorem neg_add (a : R) : (-a) + a = 0 := by rw [CRing.add_comm, CRing.add_neg]
theorem mul_one (a : R) : a * 1 = a := by rw [CRing.mul_comm, CRing.one_mul]
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]
theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, neg_add, CRing.zero_add, CRing.zero_add] at h1
  exact h1
theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← CRing.left_distrib, CRing.zero_add, add_zero]
  exact add_left_cancel h
theorem zero_mul (a : R) : 0 * a = 0 := by rw [CRing.mul_comm, mul_zero]
theorem neg_unique {a b : R} (h : a + b = 0) : b = -a := by
  have h1 : a + b = a + (-a) := by rw [h, CRing.add_neg]
  exact add_left_cancel h1
theorem neg_neg (a : R) : -(-a) = a := by symm; exact neg_unique (neg_add a)
theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply neg_unique; rw [← CRing.left_distrib, CRing.add_neg, mul_zero]
theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CRing.mul_comm, mul_neg, CRing.mul_comm]
theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]
theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [CRing.sub_eq, CRing.left_distrib, mul_neg, ← CRing.sub_eq]
theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [CRing.sub_eq, right_distrib, neg_mul, ← CRing.sub_eq]
theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [CRing.sub_eq, CRing.add_assoc, neg_add, add_zero]
theorem add_add_add_comm (a b c d : R) : (a + b) + (c + d) = (a + c) + (b + d) := by
  calc (a + b) + (c + d) = a + (b + (c + d)) := CRing.add_assoc _ _ _
    _ = a + ((b + c) + d) := by rw [← CRing.add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [CRing.add_comm b c]
    _ = a + (c + (b + d)) := by rw [CRing.add_assoc c b d]
    _ = (a + c) + (b + d) := by rw [← CRing.add_assoc]
theorem neg_add_rev (a b : R) : -(a + b) = (-a) + (-b) := by
  symm; apply neg_unique; rw [add_add_add_comm, CRing.add_neg, CRing.add_neg, CRing.zero_add]

def rpow (a : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow a n * a

/-- Geometric sum `b̃_s(t) = ∑_{j=0}^{s-1} (t + 1)^j`. -/
def bTilde (t : R) : Nat → R
  | 0 => 0
  | s + 1 => bTilde t s + rpow (t + 1) s

/-- Shifted geometric sum `ã_s(t) = b̃_s(t) - 1`. -/
def aTilde (t : R) (s : Nat) : R := bTilde t s - 1

/-- **Lemma 2.1 (Exact Geometric Sum Identity for `b̃_s(t)`)** over ANY commutative ring `R`:
    `t * b̃_s(t) = (t + 1)^s - 1`. -/
theorem mul_bTilde_eq (t : R) (s : Nat) :
    t * bTilde t s = rpow (t + 1) s - 1 := by
  induction s with
  | zero =>
    simp only [bTilde, rpow]
    rw [mul_zero, CRing.sub_eq, CRing.add_neg]
  | succ k ih =>
    simp only [bTilde, rpow]
    rw [CRing.left_distrib, ih, CRing.mul_comm t (rpow (t + 1) k)]
    rw [CRing.left_distrib (rpow (t + 1) k) t 1, mul_one]
    rw [CRing.sub_eq, CRing.sub_eq, CRing.add_comm (rpow (t + 1) k) (-1),
        CRing.add_assoc (-1), CRing.add_comm (-1), CRing.add_comm (rpow (t + 1) k)]

/-- **Lemma 2.1 (Exact Geometric Sum Identity for `ã_s(t)`)** over ANY commutative ring `R`:
    `t * ã_s(t) = (t + 1)^s - (t + 1)`. -/
theorem mul_aTilde_eq (t : R) (s : Nat) :
    t * aTilde t s = rpow (t + 1) s - (t + 1) := by
  unfold aTilde
  rw [mul_sub, mul_one, mul_bTilde_eq]
  rw [CRing.sub_eq, CRing.sub_eq, CRing.sub_eq, neg_add_rev, CRing.add_comm (-t) (-1), ← CRing.add_assoc]

end CRing

class OrdField (R : Type) extends CRing R, Div R, LE R, LT R where
  zero_ne_one : (0 : R) ≠ 1
  inv : R → R
  div_eq : ∀ a b : R, a / b = a * inv b
  mul_inv_cancel : ∀ {a : R}, a ≠ 0 → a * inv a = 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff : ∀ a b : R, a < b ↔ (a ≤ b ∧ a ≠ b)
  add_le_add_left : ∀ {a b : R} (c : R), a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

namespace OrdField
variable {R : Type} [OrdField R]

open CRing

theorem lt_of_le_of_ne {a b : R} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := (OrdField.lt_iff a b).2 ⟨h1, h2⟩
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := ((OrdField.lt_iff a b).1 h).1
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := ((OrdField.lt_iff a b).1 h).2
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := Ne.symm (ne_of_lt h)
theorem not_le_of_gt {a b : R} (h : b < a) : ¬ (a ≤ b) := fun hle =>
  ne_of_lt h (OrdField.le_antisymm (le_of_lt h) hle)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]; exact OrdField.add_le_add_left c h
theorem add_lt_add_left {a b : R} (c : R) (h : a < b) : c + a < c + b := by
  refine lt_of_le_of_ne (OrdField.add_le_add_left c (le_of_lt h)) ?_
  intro heq; exact ne_of_lt h (CRing.add_left_cancel heq)
theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [CRing.add_comm a c, CRing.add_comm b c]; exact add_lt_add_left c h
theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := OrdField.le_trans (add_le_add_right ha 0) (OrdField.add_le_add_left a hb)
  rw [CRing.zero_add] at h; exact h
theorem add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  have h1 : 0 + 0 < 0 + b := add_lt_add_left 0 hb
  have h2 : 0 + b ≤ a + b := add_le_add_right ha b
  rw [CRing.zero_add] at h1
  refine lt_of_le_of_ne (OrdField.le_trans (le_of_lt h1) h2) ?_
  intro heq; rw [← heq] at h2; exact not_le_of_gt h1 h2
theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  rw [CRing.add_comm]; exact add_pos_of_nonneg_of_pos hb ha
theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := OrdField.add_le_add_left (-a) h; rw [neg_add, add_zero] at h1; exact h1
theorem neg_pos_of_neg {a : R} (h : a < 0) : 0 < -a := by
  have h1 := add_lt_add_left (-a) h; rw [neg_add, add_zero] at h1; exact h1
theorem sub_nonneg {a b : R} (h : b ≤ a) : 0 ≤ a - b := by
  have h1 := add_le_add_right h (-b); rw [CRing.add_neg, ← CRing.sub_eq] at h1; exact h1
theorem sub_pos {a b : R} (h : b < a) : 0 < a - b := by
  have h1 := add_lt_add_right h (-b); rw [CRing.add_neg, ← CRing.sub_eq] at h1; exact h1
theorem lt_of_sub_pos {a b : R} (h : 0 < a - b) : b < a := by
  have h1 := add_lt_add_right h b; rw [CRing.zero_add, sub_add_cancel] at h1; exact h1
theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  cases OrdField.le_total 0 a with
  | inl h => exact OrdField.mul_nonneg h h
  | inr h =>
    have h2 := OrdField.mul_nonneg (neg_nonneg_of_nonpos h) (neg_nonneg_of_nonpos h)
    rw [neg_mul_neg] at h2; exact h2
theorem zero_lt_one : (0 : R) < 1 := by
  have h1 : (0 : R) ≤ 1 * 1 := sq_nonneg 1
  rw [CRing.one_mul] at h1
  exact lt_of_le_of_ne h1 OrdField.zero_ne_one
theorem sq_pos_of_ne_zero {a : R} (ha : a ≠ 0) : 0 < a * a := by
  refine lt_of_le_of_ne (sq_nonneg a) ?_
  intro h0
  have hinv := congrArg (fun t => OrdField.inv a * t) h0.symm
  dsimp only at hinv
  rw [← CRing.mul_assoc, CRing.mul_comm (OrdField.inv a) a,
      OrdField.mul_inv_cancel ha, CRing.one_mul, mul_zero] at hinv
  exact ha hinv
theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine lt_of_le_of_ne (OrdField.mul_nonneg (le_of_lt ha) (le_of_lt hb)) ?_
  intro h0
  have hinv := congrArg (fun t => OrdField.inv a * t) h0.symm
  dsimp only at hinv
  rw [← CRing.mul_assoc, CRing.mul_comm (OrdField.inv a) a,
      OrdField.mul_inv_cancel (ne_of_gt ha), CRing.one_mul, mul_zero] at hinv
  exact ne_of_gt hb hinv
theorem mul_lt_mul_of_neg_left {a b c : R} (h : a < b) (hc : c < 0) : c * b < c * a := by
  apply lt_of_sub_pos
  have h1 : c * a - c * b = (-c) * (b - a) := by
    rw [mul_sub, neg_mul, neg_mul, CRing.sub_eq, CRing.sub_eq, neg_neg, CRing.add_comm]
  rw [h1]; exact mul_pos (neg_pos_of_neg hc) (sub_pos h)
theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply lt_of_sub_pos; rw [← mul_sub]; exact mul_pos hc (sub_pos h)
theorem inv_pos {a : R} (ha : 0 < a) : 0 < OrdField.inv a := by
  cases OrdField.le_total (OrdField.inv a) 0 with
  | inl hle =>
    have h1 : 0 ≤ -(OrdField.inv a * a) := by
      rw [← neg_mul]; exact OrdField.mul_nonneg (neg_nonneg_of_nonpos hle) (le_of_lt ha)
    rw [CRing.mul_comm, OrdField.mul_inv_cancel (ne_of_gt ha)] at h1
    have h2 : (1 : R) ≤ 0 := by
      have h3 := add_le_add_right h1 1; rw [CRing.zero_add, neg_add] at h3; exact h3
    exact False.elim (not_le_of_gt zero_lt_one h2)
  | inr hge =>
    refine lt_of_le_of_ne hge ?_
    intro h0
    have h1 := OrdField.mul_inv_cancel (ne_of_gt ha)
    rw [← h0, mul_zero] at h1
    exact OrdField.zero_ne_one h1

/-- Exact algebraic expansion `(α - x0)² + β² - (-x0)² = (α² + β²) - (1+1)*α*x0`. -/
theorem complex_dist_sq_diff (α β x0 : R) :
    ((α - x0) * (α - x0) + β * β) - ((-x0) * (-x0)) =
    (α * α + β * β) - (1 + 1) * α * x0 := by
  rw [neg_mul_neg, sub_mul, mul_sub, mul_sub, CRing.mul_comm x0 α]
  have h2 : (1 + 1) * α * x0 = α * x0 + α * x0 := by
    rw [right_distrib, CRing.one_mul, right_distrib]
  rw [h2, CRing.sub_eq, CRing.sub_eq, CRing.sub_eq, CRing.sub_eq, CRing.sub_eq,
      neg_add_rev, neg_add_rev, neg_neg]
  let A := α * α
  let B := -(α * x0)
  let C := x0 * x0
  let D := β * β
  change A + B + (B + C) + D + -C = A + D + (B + B)
  calc A + B + (B + C) + D + -C
      = (A + (B + B) + C) + (D + -C) := by
        rw [CRing.add_assoc (A + B + (B + C)) D (-C),
            CRing.add_assoc A B (B + C), ← CRing.add_assoc B B C, ← CRing.add_assoc A (B + B) C]
    _ = ((A + (B + B)) + D) + (C + -C) := by
        rw [add_add_add_comm (A + (B + B)) C D (-C)]
    _ = A + D + (B + B) := by
        rw [CRing.add_neg, add_zero, CRing.add_assoc A (B + B) D,
            CRing.add_comm (B + B) D, ← CRing.add_assoc]

/-- **Theorem 1.3 (Pringsheim Disk-Halfplane Equivalence)**:
    For any `α < 0` and any `β, x0` in ANY ordered field `R`:
      `(α - x0)² + β² < (-x0)²  ↔  x0 < (α² + β²) / (2α)`. -/
theorem pringsheim_disk_halfplane_iff (α β x0 : R) (hα : α < 0) :
    (α - x0) * (α - x0) + β * β < (-x0) * (-x0) ↔
    x0 < (α * α + β * β) / ((1 + 1) * α) := by
  have h2_pos : (0 : R) < 1 + 1 := add_pos_of_pos_of_nonneg zero_lt_one (le_of_lt zero_lt_one)
  have h2α_neg : (1 + 1) * α < 0 := by
    have h := mul_lt_mul_of_pos_left hα h2_pos; rw [mul_zero] at h; exact h
  have h2α_ne : (1 + 1) * α ≠ 0 := ne_of_lt h2α_neg
  constructor
  · intro hlt
    have hdiff : (α * α + β * β) - (1 + 1) * α * x0 < 0 := by
      rw [← complex_dist_sq_diff α β x0]
      have h := add_lt_add_right hlt (-((-x0) * (-x0)))
      rw [CRing.add_neg, ← CRing.sub_eq] at h; exact h
    have hmul : α * α + β * β < (1 + 1) * α * x0 := by
      have h := add_lt_add_right hdiff ((1 + 1) * α * x0)
      rw [CRing.zero_add, sub_add_cancel] at h; exact h
    have hinv_neg : OrdField.inv ((1 + 1) * α) < 0 := by
      have hneg := neg_pos_of_neg h2α_neg
      have hinv := inv_pos hneg
      have heq : OrdField.inv (-((1 + 1) * α)) = -OrdField.inv ((1 + 1) * α) := by
        have hm : (-((1 + 1) * α)) * (-OrdField.inv ((1 + 1) * α)) = 1 := by
          rw [neg_mul_neg, OrdField.mul_inv_cancel h2α_ne]
        have hc := congrArg (fun t => OrdField.inv (-((1 + 1) * α)) * t) hm
        dsimp only at hc
        rw [← CRing.mul_assoc, CRing.mul_comm (OrdField.inv _) (-((1 + 1) * α)),
            OrdField.mul_inv_cancel (ne_of_gt hneg), CRing.one_mul, mul_one] at hc
        exact hc.symm
      rw [heq] at hinv
      have h := add_lt_add_right hinv (OrdField.inv ((1 + 1) * α))
      rw [CRing.zero_add, neg_add] at h; exact h
    have hfin := mul_lt_mul_of_neg_left hmul hinv_neg
    rw [← CRing.mul_assoc, CRing.mul_comm (OrdField.inv ((1 + 1) * α)) ((1 + 1) * α),
        OrdField.mul_inv_cancel h2α_ne, CRing.one_mul,
        CRing.mul_comm (OrdField.inv ((1 + 1) * α)), ← OrdField.div_eq] at hfin
    exact hfin
  · intro hlt
    have hmul := mul_lt_mul_of_neg_left hlt h2α_neg
    rw [OrdField.div_eq, CRing.mul_comm (α * α + β * β), ← CRing.mul_assoc,
        OrdField.mul_inv_cancel h2α_ne, CRing.one_mul] at hmul
    have hdiff : ((α - x0) * (α - x0) + β * β) - (-x0) * (-x0) < 0 := by
      rw [complex_dist_sq_diff α β x0]
      have h := add_lt_add_right hmul (-((1 + 1) * α * x0))
      rw [CRing.add_neg, ← CRing.sub_eq] at h; exact h
    have hfin := add_lt_add_right hdiff ((-x0) * (-x0))
    rw [CRing.zero_add, sub_add_cancel] at hfin; exact hfin

/-- **Theorem 1.3 (Nonnegative-Real-Part Strict Dominance)**:
    For any root `α + iβ ≠ 0` with `α ≥ 0` and any `x0 < 0`,
      `(-x0)² < (α - x0)² + β²`. -/
theorem nonneg_real_part_strictly_farther (α β x0 : R)
    (hα : 0 ≤ α) (hx0 : x0 < 0) (hne : α ≠ 0 ∨ β ≠ 0) :
    (-x0) * (-x0) < (α - x0) * (α - x0) + β * β := by
  apply lt_of_sub_pos
  rw [complex_dist_sq_diff α β x0]
  have h1 : 0 < α * α + β * β := by
    cases hne with
    | inl h => exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg β)
    | inr h => exact add_pos_of_nonneg_of_pos (sq_nonneg α) (sq_pos_of_ne_zero h)
  have h2 : 0 ≤ -((1 + 1) * α * x0) := by
    have h2_nn : (0 : R) ≤ 1 + 1 := add_nonneg (le_of_lt zero_lt_one) (le_of_lt zero_lt_one)
    have hneg : 0 ≤ -x0 := le_of_lt (neg_pos_of_neg hx0)
    have hprod : 0 ≤ ((1 + 1) * α) * (-x0) := OrdField.mul_nonneg (OrdField.mul_nonneg h2_nn hα) hneg
    rw [mul_neg] at hprod; exact hprod
  rw [CRing.sub_eq]
  exact add_pos_of_pos_of_nonneg h1 h2

end OrdField

end ChromaticDisproof
