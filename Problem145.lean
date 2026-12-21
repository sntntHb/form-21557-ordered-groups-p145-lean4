/-!
# Disproof of Problem 1.45 from arXiv:0906.2621

Problem 1.45 (V. I. Pshenichnov, in V. V. Bludov, A. M. W. Glass, V. M. Kopytov,
and N. Ya. Medvedev, "Unsolved Problems in Ordered and Orderable Groups",
arXiv:0906.2621):
  "Is a connected t\ell-group archimedian?"

Answer: NO.

We construct the Hausdorff metric topological lattice-ordered group
G = Homeo_+([0, 1]) (uniformly continuous strictly increasing bijections
of [0, 1] fixing 0 and 1 with uniformly continuous inverse, under composition,
pointwise lattice order, and the uniform supremum metric), prove that G is a
connected (indeed path-connected) Hausdorff t\ell-group, and exhibit explicit
piecewise-linear elements a, b in G with 1 < a, 1 < b, and a^k <= b for all
integers k (and a^n <= b for all natural numbers n), refuting both the
two-sided and positive-cone archimedean properties.

All definitions and proofs are self-contained in pure Lean 4 (Init-only,
zero external imports, standard axioms only).
-/

namespace Problem145

/-! ## Section 1: Exact Rational Numbers (Q) -/

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < (n : Int) := by omega

private theorem int_natCast_mul (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) :=
  Int.natCast_mul a b

def QRaw.equiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem QRaw.equiv_refl (a : QRaw) : QRaw.equiv a a := rfl

theorem QRaw.equiv_symm {a b : QRaw} (h : QRaw.equiv a b) : QRaw.equiv b a := h.symm

theorem QRaw.equiv_trans {a b c : QRaw} (h1 : QRaw.equiv a b) (h2 : QRaw.equiv b c) :
    QRaw.equiv a c := by
  unfold QRaw.equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb hmul

def qSetoid : Setoid QRaw where
  r := QRaw.equiv
  iseqv := ⟨QRaw.equiv_refl, QRaw.equiv_symm, QRaw.equiv_trans⟩

abbrev Q := Quotient qSetoid

def Q.mk (n : Int) (d : Nat) (hd : 0 < d) : Q :=
  Quotient.mk qSetoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by omega)
def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : Zero Q := ⟨Q.ofInt 0⟩
instance : One Q := ⟨Q.ofInt 1⟩

def QRaw.add (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.neg (a : QRaw) : QRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def QRaw.mul (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def QRaw.le (a b : QRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def QRaw.lt (a b : QRaw) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem int_mul_pos_iff_le {x y z : Int} (hz : 0 < z) :
    x * z ≤ y * z ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hxy : x ≤ y
    · exact hxy
    · have h1 : y < x := by omega
      have h2 : y * z < x * z := Int.mul_lt_mul_of_pos_right h1 hz
      omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (by omega)

theorem QRaw.add_equiv {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (QRaw.add a1 b1) (QRaw.add a2 b2) := by
  unfold QRaw.equiv QRaw.add at *
  simp only [int_natCast_mul]
  calc (a1.num * ↑b1.den + b1.num * ↑a1.den) * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) + (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) + (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by
        rw [ha, hb]
    _ = (a2.num * ↑b2.den + b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
        rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem QRaw.neg_equiv {a1 a2 : QRaw} (ha : QRaw.equiv a1 a2) :
    QRaw.equiv (QRaw.neg a1) (QRaw.neg a2) := by
  unfold QRaw.equiv QRaw.neg at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem QRaw.mul_equiv {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.equiv (QRaw.mul a1 b1) (QRaw.mul a2 b2) := by
  unfold QRaw.equiv QRaw.mul at *
  simp only [int_natCast_mul]
  calc (a1.num * b1.num) * (↑a2.den * ↑b2.den)
      = (a1.num * ↑a2.den) * (b1.num * ↑b2.den) := by ac_rfl
    _ = (a2.num * ↑a1.den) * (b2.num * ↑b1.den) := by rw [ha, hb]
    _ = (a2.num * b2.num) * (↑a1.den * ↑b1.den) := by ac_rfl

theorem QRaw.le_equiv {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.le a1 b1 ↔ QRaw.le a2 b2 := by
  unfold QRaw.equiv QRaw.le at *
  have hd1 : (0 : Int) < (a2.den : Int) * (b2.den : Int) :=
    Int.mul_pos (int_ofNat_pos a2.den_pos) (int_ofNat_pos b2.den_pos)
  have hd2 : (0 : Int) < (a1.den : Int) * (b1.den : Int) :=
    Int.mul_pos (int_ofNat_pos a1.den_pos) (int_ofNat_pos b1.den_pos)
  have hL : (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by
    calc (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den)
        = (a1.num * ↑a2.den) * (↑b1.den * ↑b2.den) := by ac_rfl
      _ = (a2.num * ↑a1.den) * (↑b1.den * ↑b2.den) := by rw [ha]
      _ = (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) := by ac_rfl
  have hR : (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
    calc (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den)
        = (b1.num * ↑b2.den) * (↑a1.den * ↑a2.den) := by ac_rfl
      _ = (b2.num * ↑b1.den) * (↑a1.den * ↑a2.den) := by rw [hb]
      _ = (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by ac_rfl
  calc a1.num * ↑b1.den ≤ b1.num * ↑a1.den
      ↔ (a1.num * ↑b1.den) * (↑a2.den * ↑b2.den) ≤ (b1.num * ↑a1.den) * (↑a2.den * ↑b2.den) :=
        (int_mul_pos_iff_le hd1).symm
    _ ↔ (a2.num * ↑b2.den) * (↑a1.den * ↑b1.den) ≤ (b2.num * ↑a2.den) * (↑a1.den * ↑b1.den) := by
        rw [hL, hR]
    _ ↔ a2.num * ↑b2.den ≤ b2.num * ↑a2.den := int_mul_pos_iff_le hd2

theorem QRaw.lt_equiv {a1 a2 b1 b2 : QRaw} (ha : QRaw.equiv a1 a2) (hb : QRaw.equiv b1 b2) :
    QRaw.lt a1 b1 ↔ QRaw.lt a2 b2 := by
  have h1 : QRaw.lt a1 b1 ↔ ¬ QRaw.le b1 a1 := by unfold QRaw.lt QRaw.le; omega
  have h2 : QRaw.lt a2 b2 ↔ ¬ QRaw.le b2 a2 := by unfold QRaw.lt QRaw.le; omega
  rw [h1, h2, QRaw.le_equiv hb ha]

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (QRaw.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.add_equiv ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk qSetoid (QRaw.neg a))
    (fun _ _ ha => Quotient.sound (QRaw.neg_equiv ha))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk qSetoid (QRaw.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (QRaw.mul_equiv ha hb))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ QRaw.le (fun _ _ _ _ ha hb => propext (QRaw.le_equiv ha hb))

def Q.lt : Q → Q → Prop :=
  Quotient.lift₂ QRaw.lt (fun _ _ _ _ ha hb => propext (QRaw.lt_equiv ha hb))

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨fun a b => a + (-b)⟩
instance : Mul Q := ⟨Q.mul⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

def Q.inv (q : Q) : Q :=
  Quotient.lift
    (fun a =>
      if h : a.num > 0 then Q.mk (a.den : Int) a.num.toNat (by omega)
      else if h2 : a.num < 0 then Q.mk (-(a.den : Int)) (-a.num).toNat (by omega)
      else 0)
    (by
      intro a b hab
      change QRaw.equiv a b at hab
      unfold QRaw.equiv at hab
      have ha_pos := int_ofNat_pos a.den_pos
      have hb_pos := int_ofNat_pos b.den_pos
      by_cases h1 : a.num > 0
      · have h1b : b.num > 0 := by
          have : 0 < a.num * (b.den : Int) := Int.mul_pos h1 hb_pos
          have : 0 < b.num * (a.den : Int) := by omega
          by_cases hbn : b.num ≤ 0
          · have := Int.mul_nonpos_of_nonpos_of_nonneg hbn (by omega : (0 : Int) ≤ a.den); omega
          · omega
        simp only [h1, h1b, ↓reduceDIte]
        apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv
        have hta : ((a.num.toNat : Nat) : Int) = a.num := by omega
        have htb : ((b.num.toNat : Nat) : Int) = b.num := by omega
        simp only [hta, htb]
        calc (a.den : Int) * b.num = b.num * (a.den : Int) := by ac_rfl
          _ = a.num * (b.den : Int) := hab.symm
          _ = (b.den : Int) * a.num := by ac_rfl
      · by_cases h2 : a.num < 0
        · have h1b : ¬(b.num > 0) := by
            intro hbp
            have : b.num * (a.den : Int) > 0 := Int.mul_pos hbp ha_pos
            have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 hb_pos
            omega
          have h2b : b.num < 0 := by
            have : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 hb_pos
            have : b.num * (a.den : Int) < 0 := by omega
            by_cases hbn : b.num ≥ 0
            · have := Int.mul_nonneg hbn (by omega : (0 : Int) ≤ a.den); omega
            · omega
          simp only [h1, h2, h1b, h2b, ↓reduceDIte]
          apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv
          have hta : (((-a.num).toNat : Nat) : Int) = -a.num := by omega
          have htb : (((-b.num).toNat : Nat) : Int) = -b.num := by omega
          simp only [hta, htb]
          rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
          calc (a.den : Int) * b.num = b.num * (a.den : Int) := by ac_rfl
            _ = a.num * (b.den : Int) := hab.symm
            _ = (b.den : Int) * a.num := by ac_rfl
        · have ha0 : a.num = 0 := by omega
          have hb0 : b.num = 0 := by
            rw [ha0, Int.zero_mul] at hab
            have : (a.den : Int) ≠ 0 := by omega
            exact (Int.mul_eq_zero.mp hab.symm).resolve_right this
          have h1b : ¬(b.num > 0) := by omega
          have h2b : ¬(b.num < 0) := by omega
          simp only [h1, h2, h1b, h2b, ↓reduceDIte])
    q

theorem Q.add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add
  simp only [int_natCast_mul]
  rw [Int.add_comm (x.num * ↑y.den), Int.mul_comm (↑y.den) (↑x.den)]

theorem Q.add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add
  simp only [int_natCast_mul]
  have h1 : (x.num * ↑y.den + y.num * ↑x.den) * ↑z.den + z.num * (↑x.den * ↑y.den) =
      x.num * (↑y.den * ↑z.den) + (y.num * ↑z.den + z.num * ↑y.den) * ↑x.den := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  rw [h1, Int.mul_assoc (↑x.den)]

theorem Q.zero_add (a : Q) : (0 : Q) + a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add
  simp [Int.zero_mul, Int.zero_add, Int.mul_one]

theorem Q.add_zero (a : Q) : a + 0 = a := by rw [Q.add_comm, Q.zero_add]

theorem Q.add_left_neg (a : Q) : -a + a = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add QRaw.neg
  simp [Int.neg_mul, Int.add_left_neg, Int.zero_mul]

theorem Q.add_right_neg (a : Q) : a + (-a) = 0 := by rw [Q.add_comm, Q.add_left_neg]
theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_right_neg a

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.neg; simp

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b fun x y => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp only [int_natCast_mul]
  ac_rfl

theorem Q.mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp only [int_natCast_mul]
  ac_rfl

theorem Q.one_mul (a : Q) : (1 : Q) * a = a := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp

theorem Q.mul_one (a : Q) : a * 1 = a := by rw [Q.mul_comm, Q.one_mul]

theorem Q.zero_mul (a : Q) : (0 : Q) * a = 0 := by
  refine Quotient.inductionOn a fun x => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul; simp

theorem Q.mul_zero (a : Q) : a * 0 = 0 := by rw [Q.mul_comm, Q.zero_mul]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c fun x y z => Quotient.sound ?_
  change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul QRaw.add; simp only [int_natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  congr 1 <;> ac_rfl

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  revert ha
  refine Quotient.inductionOn a fun x hx => ?_
  have hne : x.num ≠ 0 := by
    intro h0
    apply hx
    apply Quotient.sound
    change QRaw.equiv _ _; unfold QRaw.equiv; simp [h0]
  by_cases h1 : x.num > 0
  · change Q.mul (Quotient.mk qSetoid x)
      (if h : x.num > 0 then Q.mk (x.den : Int) x.num.toNat (by omega)
       else if h2 : x.num < 0 then Q.mk (-(x.den : Int)) (-x.num).toNat (by omega)
       else 0) = 1
    simp only [h1, ↓reduceDIte]
    apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul
    simp only [int_natCast_mul]
    have hta : ((x.num.toNat : Nat) : Int) = x.num := by omega
    simp only [hta, Int.one_mul]; ac_rfl
  · have h2 : x.num < 0 := by omega
    change Q.mul (Quotient.mk qSetoid x)
      (if h : x.num > 0 then Q.mk (x.den : Int) x.num.toNat (by omega)
       else if h2 : x.num < 0 then Q.mk (-(x.den : Int)) (-x.num).toNat (by omega)
       else 0) = 1
    simp only [h1, h2, ↓reduceDIte]
    apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.mul
    simp only [int_natCast_mul]
    have hta : (((-x.num).toNat : Nat) : Int) = -x.num := by omega
    simp only [hta, Int.mul_neg, Int.one_mul]
    rw [Int.mul_comm x.num (↑x.den)]; omega

theorem Q.le_refl (a : Q) : a ≤ a := by
  refine Quotient.inductionOn a fun x => Int.le_refl _

theorem Q.le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  revert h1 h2
  refine Quotient.inductionOn₃ a b c fun x y z h1 h2 => ?_
  change QRaw.le x y at h1; change QRaw.le y z at h2; change QRaw.le x z
  unfold QRaw.le at *
  have hy : (0 : Int) < (y.den : Int) := int_ofNat_pos y.den_pos
  rw [← int_mul_pos_iff_le hy]
  have h1' : (x.num * ↑y.den) * ↑z.den ≤ (y.num * ↑x.den) * ↑z.den :=
    Int.mul_le_mul_of_nonneg_right h1 (by have := z.den_pos; omega)
  have h2' : (y.num * ↑z.den) * ↑x.den ≤ (z.num * ↑y.den) * ↑x.den :=
    Int.mul_le_mul_of_nonneg_right h2 (by have := x.den_pos; omega)
  have e1 : (x.num * ↑z.den) * ↑y.den = (x.num * ↑y.den) * ↑z.den := by ac_rfl
  have e2 : (y.num * ↑x.den) * ↑z.den = (y.num * ↑z.den) * ↑x.den := by ac_rfl
  have e3 : (z.num * ↑y.den) * ↑x.den = (z.num * ↑x.den) * ↑y.den := by ac_rfl
  omega

theorem Q.le_antisymm {a b : Q} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  revert h1 h2
  refine Quotient.inductionOn₂ a b fun x y h1 h2 => Quotient.sound ?_
  change QRaw.le x y at h1; change QRaw.le y x at h2
  change QRaw.equiv x y; unfold QRaw.equiv QRaw.le at *; omega

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change QRaw.le x y ∨ QRaw.le y x; unfold QRaw.le; omega

theorem Q.lt_iff_le_not_le (a b : Q) : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  refine Quotient.inductionOn₂ a b fun x y => ?_
  change QRaw.lt x y ↔ QRaw.le x y ∧ ¬ QRaw.le y x
  unfold QRaw.lt QRaw.le; omega

theorem Q.not_le {a b : Q} : ¬(a ≤ b) ↔ b < a := by
  rw [Q.lt_iff_le_not_le]
  cases Q.le_total a b with
  | inl h => exact ⟨fun h1 => absurd h h1, fun h1 => h1.2⟩
  | inr h => exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩

theorem Q.not_lt {a b : Q} : ¬(a < b) ↔ b ≤ a := by
  rw [Q.lt_iff_le_not_le]
  cases Q.le_total a b with
  | inl h =>
    constructor
    · intro h1
      by_cases h2 : b ≤ a
      · exact h2
      · exact absurd ⟨h, h2⟩ h1
    · intro h2 h1; exact h1.2 h2
  | inr h => exact ⟨fun _ => h, fun h2 h1 => h1.2 h2⟩

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans h1.1 h2, fun hca => h1.2 (Q.le_trans h2 hca)⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [Q.lt_iff_le_not_le] at *
  exact ⟨Q.le_trans h1 h2.1, fun hca => h2.2 (Q.le_trans hca h1)⟩

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  Q.lt_of_lt_of_le h1 (Q.lt_iff_le_not_le b c |>.mp h2).1

theorem Q.lt_irrefl (a : Q) : ¬(a < a) := by
  rw [Q.lt_iff_le_not_le]; intro h; exact h.2 h.1

theorem Q.ne_of_lt {a b : Q} (h : a < b) : a ≠ b := by
  intro heq; rw [heq] at h; exact Q.lt_irrefl b h

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  revert h
  refine Quotient.inductionOn₃ a b c fun x y z h => ?_
  change QRaw.le x y at h; change QRaw.le (QRaw.add x z) (QRaw.add y z)
  unfold QRaw.le QRaw.add at *; simp only [int_natCast_mul]
  have hz : (0 : Int) < (z.den : Int) * (z.den : Int) :=
    Int.mul_pos (int_ofNat_pos z.den_pos) (int_ofNat_pos z.den_pos)
  have h1 : (x.num * ↑y.den) * (↑z.den * ↑z.den) ≤ (y.num * ↑x.den) * (↑z.den * ↑z.den) :=
    Int.mul_le_mul_of_nonneg_right h (by omega)
  rw [Int.add_mul, Int.add_mul]
  have e1 : (x.num * ↑z.den) * (↑y.den * ↑z.den) = (x.num * ↑y.den) * (↑z.den * ↑z.den) := by ac_rfl
  have e2 : (y.num * ↑z.den) * (↑x.den * ↑z.den) = (y.num * ↑x.den) * (↑z.den * ↑z.den) := by ac_rfl
  have e3 : (z.num * ↑x.den) * (↑y.den * ↑z.den) = (z.num * ↑y.den) * (↑x.den * ↑z.den) := by ac_rfl
  omega

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [Q.lt_iff_le_not_le] at *
  refine ⟨Q.add_le_add_right h.1 c, fun hbc => h.2 ?_⟩
  have h' := Q.add_le_add_right hbc (-c)
  rwa [Q.add_assoc, Q.add_right_neg, Q.add_zero, Q.add_assoc, Q.add_right_neg, Q.add_zero] at h'

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d := by
  have h3 := Q.add_lt_add_right h1 c
  have h4 := Q.add_lt_add_right h2 b
  rw [Q.add_comm c b, Q.add_comm d b] at h4
  exact Q.lt_trans h3 h4

theorem Q.neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  have h1 := Q.add_lt_add_right h (-a + -b)
  have e1 : a + (-a + -b) = -b := by rw [← Q.add_assoc, Q.add_right_neg, Q.zero_add]
  have e2 : b + (-a + -b) = -a := by rw [Q.add_comm (-a) (-b), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
  rwa [e1, e2] at h1

theorem Q.mul_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a * b := by
  revert ha hb
  refine Quotient.inductionOn₂ a b fun x y ha hb => ?_
  change QRaw.lt ⟨0, 1, _⟩ x at ha
  change QRaw.lt ⟨0, 1, _⟩ y at hb
  change QRaw.lt ⟨0, 1, _⟩ (QRaw.mul x y)
  unfold QRaw.lt QRaw.mul at *
  dsimp only at ha hb ⊢
  have hx : 0 < x.num := by omega
  have hy : 0 < y.num := by omega
  have hxy : 0 < x.num * y.num := Int.mul_pos hx hy
  omega

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : c * a < c * b := by
  have hba : (0 : Q) < b + -a := by
    have := Q.add_lt_add_right h (-a)
    rwa [Q.add_right_neg] at this
  have hmul := Q.mul_pos hc hba
  have hdist : c * (b + -a) = c * b + -(c * a) := by
    rw [Q.left_distrib]
    congr 1
    have h0 : c * a + c * (-a) = 0 := by rw [← Q.left_distrib, Q.add_right_neg, Q.mul_zero]
    have hstep : -(c * a) + (c * a + c * (-a)) = -(c * a) + 0 := congrArg (fun z => -(c * a) + z) h0
    rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at hstep
    exact hstep
  rw [hdist] at hmul
  have := Q.add_lt_add_right hmul (c * a)
  rwa [Q.zero_add, Q.add_assoc, Q.add_left_neg, Q.add_zero] at this

theorem Q.mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : (0 : Q) < c) : a * c < b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]
  exact Q.mul_lt_mul_of_pos_left h hc

theorem Q.zero_lt_one : (0 : Q) < 1 := by
  change QRaw.lt ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩
  unfold QRaw.lt; decide

theorem Q.inv_pos {a : Q} (ha : (0 : Q) < a) : (0 : Q) < Q.inv a := by
  have hne : a ≠ 0 := (Q.ne_of_lt ha).symm
  by_cases h : (0 : Q) < Q.inv a
  · exact h
  · have hle : Q.inv a ≤ 0 := Q.not_lt.mp h
    have h1 : a * Q.inv a ≤ a * 0 := by
      by_cases heq : Q.inv a = 0
      · rw [heq]; exact Q.le_refl _
      · have hlt : Q.inv a < 0 := by
          rw [Q.lt_iff_le_not_le]; exact ⟨hle, fun h3 => heq (Q.le_antisymm hle h3)⟩
        exact (Q.lt_iff_le_not_le _ _ |>.mp (Q.mul_lt_mul_of_pos_left hlt ha)).1
    rw [Q.mul_inv_cancel hne, Q.mul_zero] at h1
    exact absurd h1 (Q.lt_iff_le_not_le 0 1 |>.mp Q.zero_lt_one).2

theorem Q.half_pos {a : Q} (ha : (0 : Q) < a) : ∃ b : Q, (0 : Q) < b ∧ b + b = a := by
  let two : Q := Q.ofInt 2
  have htwo : (0 : Q) < two := by
    change QRaw.lt ⟨0, 1, by omega⟩ ⟨2, 1, by omega⟩; unfold QRaw.lt; decide
  have htwo_ne : two ≠ 0 := (Q.ne_of_lt htwo).symm
  refine ⟨a * Q.inv two, Q.mul_pos ha (Q.inv_pos htwo), ?_⟩
  have h11 : (1 : Q) + 1 = two := by
    apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; decide
  calc a * Q.inv two + a * Q.inv two
      = (a * Q.inv two) * 1 + (a * Q.inv two) * 1 := by rw [Q.mul_one]
    _ = (a * Q.inv two) * (1 + 1) := by rw [← Q.left_distrib]
    _ = a * (Q.inv two * two) := by rw [h11, Q.mul_assoc]
    _ = a * (two * Q.inv two) := by rw [Q.mul_comm (Q.inv two) two]
    _ = a := by rw [Q.mul_inv_cancel htwo_ne, Q.mul_one]

theorem Q.exists_between {a b : Q} (h : a < b) : ∃ c : Q, a < c ∧ c < b := by
  have hba : (0 : Q) < b + -a := by
    have := Q.add_lt_add_right h (-a); rwa [Q.add_right_neg] at this
  obtain ⟨d, hd0, hdd⟩ := Q.half_pos hba
  refine ⟨a + d, ?_, ?_⟩
  · have := Q.add_lt_add_right hd0 a; rwa [Q.zero_add, Q.add_comm] at this
  · have h1 := Q.add_lt_add_right hd0 (a + d)
    rw [Q.zero_add, Q.add_comm d (a + d), Q.add_assoc, hdd] at h1
    have h2 : a + (b + -a) = b := by
      rw [Q.add_comm b (-a), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
    rwa [h2] at h1

theorem Q.archimedean (a : Q) : ∃ n : Nat, a < Q.ofNat n := by
  refine Quotient.inductionOn a fun x => ?_
  refine ⟨x.num.toNat + 1, ?_⟩
  change QRaw.lt x ⟨((x.num.toNat + 1 : Nat) : Int), 1, by omega⟩
  unfold QRaw.lt
  dsimp only
  have hd : 1 ≤ x.den := x.den_pos
  have h1 : x.num < ((x.num.toNat + 1 : Nat) : Int) := by omega
  have h2 : ((x.num.toNat + 1 : Nat) : Int) * 1 ≤ ((x.num.toNat + 1 : Nat) : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  omega

/-! ## Section 2: Dedekind Real Numbers (R) -/

attribute [local instance] Classical.propDecidable

structure R where
  cut : Q → Prop
  nonempty : ∃ q, cut q
  bounded : ∃ q, ¬ cut q
  down : ∀ {p q}, p < q → cut q → cut p
  no_max : ∀ {p}, cut p → ∃ q, p < q ∧ cut q

theorem R.ext {x y : R} (h : ∀ q, x.cut q ↔ y.cut q) : x = y := by
  cases x; cases y; congr 1; funext q; exact propext (h q)

def R.ofQ (r : Q) : R where
  cut := fun q => q < r
  nonempty := ⟨r + -1, by
    have h := Q.add_lt_add_right (Q.neg_lt_neg Q.zero_lt_one) r
    have h0 : -(0 : Q) = 0 := by
      have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
    rw [h0, Q.zero_add, Q.add_comm] at h; exact h⟩
  bounded := ⟨r, Q.lt_irrefl r⟩
  down := fun h1 h2 => Q.lt_trans h1 h2
  no_max := fun h => Q.exists_between h

instance : Zero R := ⟨R.ofQ 0⟩
instance : One R := ⟨R.ofQ 1⟩

def R.le (x y : R) : Prop := ∀ q, x.cut q → y.cut q
def R.lt (x y : R) : Prop := ∃ q, y.cut q ∧ ¬ x.cut q

instance : LE R := ⟨R.le⟩
instance : LT R := ⟨R.lt⟩

theorem R.le_refl (x : R) : x ≤ x := fun _ h => h
theorem R.le_trans {x y z : R} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := fun q h => h2 q (h1 q h)
theorem R.le_antisymm {x y : R} (h1 : x ≤ y) (h2 : y ≤ x) : x = y :=
  R.ext fun q => ⟨h1 q, h2 q⟩

theorem R.le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · right
    have hne : ∃ q, x.cut q ∧ ¬ y.cut q := by
      apply Classical.byContradiction; intro hall
      apply h
      intro q hq
      apply Classical.byContradiction; intro hny
      exact hall ⟨q, hq, hny⟩
    obtain ⟨q0, hxq0, hnyq0⟩ := hne
    intro q hyq
    cases Q.le_total q q0 with
    | inl hle =>
      by_cases heq : q = q0
      · rwa [heq]
      · exact x.down ((Q.lt_iff_le_not_le q q0).mpr ⟨hle, fun h2 => heq (Q.le_antisymm hle h2)⟩) hxq0
    | inr hle =>
      by_cases heq : q = q0
      · exact absurd (heq ▸ hyq) hnyq0
      · exact absurd (y.down ((Q.lt_iff_le_not_le q0 q).mpr ⟨hle, fun h2 => heq (Q.le_antisymm h2 hle)⟩) hyq) hnyq0

theorem R.not_le {x y : R} : ¬(x ≤ y) ↔ y < x := by
  constructor
  · intro h
    apply Classical.byContradiction; intro hne
    apply h
    intro q hxq
    apply Classical.byContradiction; intro hnyq
    exact hne ⟨q, hxq, hnyq⟩
  · intro ⟨q, hxq, hnyq⟩ hle
    exact hnyq (hle q hxq)

theorem R.lt_iff_le_not_le (x y : R) : x < y ↔ x ≤ y ∧ ¬(y ≤ x) := by
  constructor
  · intro h
    have hnyx : ¬(y ≤ x) := R.not_le.mpr h
    cases R.le_total x y with
    | inl hxy => exact ⟨hxy, hnyx⟩
    | inr hyx => exact absurd hyx hnyx
  · intro ⟨_, hnyx⟩; exact R.not_le.mp hnyx

theorem R.not_lt {x y : R} : ¬(x < y) ↔ y ≤ x := by
  rw [← R.not_le]
  exact ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩

theorem R.le_of_lt {x y : R} (h : x < y) : x ≤ y := (R.lt_iff_le_not_le x y).mp h |>.1
theorem R.lt_irrefl (x : R) : ¬(x < x) := fun h => ((R.lt_iff_le_not_le x x).mp h).2 (R.le_refl x)
theorem R.ne_of_lt {x y : R} (h : x < y) : x ≠ y := fun heq => R.lt_irrefl y (heq ▸ h)
theorem R.lt_of_lt_of_le {x y z : R} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  obtain ⟨q, hyq, hnxq⟩ := h1; exact ⟨q, h2 q hyq, hnxq⟩
theorem R.lt_of_le_of_lt {x y z : R} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  obtain ⟨q, hzq, hnyq⟩ := h2; exact ⟨q, hzq, fun hxq => hnyq (h1 q hxq)⟩
theorem R.lt_trans {x y z : R} (h1 : x < y) (h2 : y < z) : x < z :=
  R.lt_of_lt_of_le h1 (R.le_of_lt h2)

theorem R.ofQ_lt_ofQ {a b : Q} : R.ofQ a < R.ofQ b ↔ a < b := by
  constructor
  · intro ⟨q, hqb, hnqa⟩
    have haq : a ≤ q := Q.not_lt.mp hnqa
    exact Q.lt_of_le_of_lt haq hqb
  · intro hab
    exact ⟨a, hab, Q.lt_irrefl a⟩

theorem R.ofQ_le_ofQ {a b : Q} : R.ofQ a ≤ R.ofQ b ↔ a ≤ b := by
  rw [← R.not_lt, R.ofQ_lt_ofQ, Q.not_lt]

theorem R.zero_lt_one : (0 : R) < 1 := R.ofQ_lt_ofQ.mpr Q.zero_lt_one

theorem R.exists_rat_between {x y : R} (h : x < y) : ∃ q : Q, x < R.ofQ q ∧ R.ofQ q < y := by
  obtain ⟨q1, hyq1, hnxq1⟩ := h
  obtain ⟨q2, hq12, hyq2⟩ := y.no_max hyq1
  refine ⟨q2, ⟨q1, hq12, hnxq1⟩, ⟨q2, hyq2, Q.lt_irrefl q2⟩⟩

theorem R.cut_of_not_cut {x : R} {p q : Q} (hp : x.cut p) (hq : ¬ x.cut q) : p < q := by
  apply Classical.byContradiction; intro h
  have hqp : q ≤ p := Q.not_lt.mp h
  by_cases heq : q = p
  · exact hq (heq ▸ hp)
  · exact hq (x.down ((Q.lt_iff_le_not_le q p).mpr ⟨hqp, fun h2 => heq (Q.le_antisymm hqp h2)⟩) hp)

/-! ### Dedekind completeness (sSup) -/

def R.sSup (S : R → Prop) (hne : ∃ x, S x) (hbd : ∃ u, ∀ x, S x → x ≤ u) : R where
  cut := fun q => ∃ x, S x ∧ x.cut q
  nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq⟩ := x.nonempty
    exact ⟨q, x, hx, hq⟩
  bounded := by
    obtain ⟨u, hu⟩ := hbd
    obtain ⟨q, hq⟩ := u.bounded
    exact ⟨q, fun ⟨x, hx, hxq⟩ => hq (hu x hx q hxq)⟩
  down := fun hpq ⟨x, hx, hxq⟩ => ⟨x, hx, x.down hpq hxq⟩
  no_max := fun ⟨x, hx, hxp⟩ => by
    obtain ⟨q, hpq, hxq⟩ := x.no_max hxp
    exact ⟨q, hpq, x, hx, hxq⟩

theorem R.le_sSup {S : R → Prop} {hne hbd} {x : R} (hx : S x) : x ≤ R.sSup S hne hbd :=
  fun _ hq => ⟨x, hx, hq⟩

theorem R.sSup_le {S : R → Prop} {hne hbd} {u : R} (hu : ∀ x, S x → x ≤ u) :
    R.sSup S hne hbd ≤ u :=
  fun q ⟨x, hx, hxq⟩ => hu x hx q hxq

/-! ### Max and Min on R -/

def R.max (x y : R) : R where
  cut := fun q => x.cut q ∨ y.cut q
  nonempty := by obtain ⟨q, hq⟩ := x.nonempty; exact ⟨q, Or.inl hq⟩
  bounded := by
    obtain ⟨qx, hqx⟩ := x.bounded
    obtain ⟨qy, hqy⟩ := y.bounded
    cases Q.le_total qx qy with
    | inl hle =>
      refine ⟨qy, fun h => ?_⟩
      cases h with
      | inl hx =>
        by_cases heq : qx = qy
        · exact hqx (heq ▸ hx)
        · exact hqx (x.down ((Q.lt_iff_le_not_le qx qy).mpr ⟨hle, fun h2 => heq (Q.le_antisymm hle h2)⟩) hx)
      | inr hy => exact hqy hy
    | inr hle =>
      refine ⟨qx, fun h => ?_⟩
      cases h with
      | inl hx => exact hqx hx
      | inr hy =>
        by_cases heq : qy = qx
        · exact hqy (heq ▸ hy)
        · exact hqy (y.down ((Q.lt_iff_le_not_le qy qx).mpr ⟨hle, fun h2 => heq (Q.le_antisymm hle h2)⟩) hy)
  down := fun hpq h => h.elim (fun hx => Or.inl (x.down hpq hx)) (fun hy => Or.inr (y.down hpq hy))
  no_max := fun h => h.elim
    (fun hx => by obtain ⟨q, hpq, hxq⟩ := x.no_max hx; exact ⟨q, hpq, Or.inl hxq⟩)
    (fun hy => by obtain ⟨q, hpq, hyq⟩ := y.no_max hy; exact ⟨q, hpq, Or.inr hyq⟩)

def R.min (x y : R) : R where
  cut := fun q => x.cut q ∧ y.cut q
  nonempty := by
    obtain ⟨qx, hqx⟩ := x.nonempty
    obtain ⟨qy, hqy⟩ := y.nonempty
    cases Q.le_total qx qy with
    | inl hle =>
      refine ⟨qx, hqx, ?_⟩
      by_cases heq : qx = qy
      · exact heq ▸ hqy
      · exact y.down ((Q.lt_iff_le_not_le qx qy).mpr ⟨hle, fun h2 => heq (Q.le_antisymm hle h2)⟩) hqy
    | inr hle =>
      refine ⟨qy, ?_, hqy⟩
      by_cases heq : qy = qx
      · exact heq ▸ hqx
      · exact x.down ((Q.lt_iff_le_not_le qy qx).mpr ⟨hle, fun h2 => heq (Q.le_antisymm hle h2)⟩) hqx
  bounded := by obtain ⟨q, hq⟩ := x.bounded; exact ⟨q, fun h => hq h.1⟩
  down := fun hpq h => ⟨x.down hpq h.1, y.down hpq h.2⟩
  no_max := fun ⟨hx, hy⟩ => by
    obtain ⟨q1, hp1, hxq1⟩ := x.no_max hx
    obtain ⟨q2, hp2, hyq2⟩ := y.no_max hy
    cases Q.le_total q1 q2 with
    | inl hle =>
      refine ⟨q1, hp1, hxq1, ?_⟩
      by_cases heq : q1 = q2
      · exact heq ▸ hyq2
      · exact y.down ((Q.lt_iff_le_not_le q1 q2).mpr ⟨hle, fun h2 => heq (Q.le_antisymm hle h2)⟩) hyq2
    | inr hle =>
      refine ⟨q2, hp2, ?_, hyq2⟩
      by_cases heq : q2 = q1
      · exact heq ▸ hxq1
      · exact x.down ((Q.lt_iff_le_not_le q2 q1).mpr ⟨hle, fun h2 => heq (Q.le_antisymm hle h2)⟩) hxq1

theorem R.le_max_left (x y : R) : x ≤ R.max x y := fun _ h => Or.inl h
theorem R.le_max_right (x y : R) : y ≤ R.max x y := fun _ h => Or.inr h
theorem R.max_le {x y z : R} (hx : x ≤ z) (hy : y ≤ z) : R.max x y ≤ z :=
  fun q h => h.elim (hx q) (hy q)
theorem R.min_le_left (x y : R) : R.min x y ≤ x := fun _ h => h.1
theorem R.min_le_right (x y : R) : R.min x y ≤ y := fun _ h => h.2
theorem R.le_min {x y z : R} (hx : z ≤ x) (hy : z ≤ y) : z ≤ R.min x y :=
  fun q h => ⟨hx q h, hy q h⟩

theorem R.max_eq_left {x y : R} (h : y ≤ x) : R.max x y = x :=
  R.le_antisymm (R.max_le (R.le_refl x) h) (R.le_max_left x y)
theorem R.max_eq_right {x y : R} (h : x ≤ y) : R.max x y = y :=
  R.le_antisymm (R.max_le h (R.le_refl y)) (R.le_max_right x y)
theorem R.min_eq_left {x y : R} (h : x ≤ y) : R.min x y = x :=
  R.le_antisymm (R.min_le_left x y) (R.le_min (R.le_refl x) h)
theorem R.min_eq_right {x y : R} (h : y ≤ x) : R.min x y = y :=
  R.le_antisymm (R.min_le_right x y) (R.le_min h (R.le_refl y))

/-! ### Addition, Negation, Subtraction, and Absolute Value on R -/

def R.add (x y : R) : R where
  cut := fun q => ∃ a b, x.cut a ∧ y.cut b ∧ q = a + b
  nonempty := by
    obtain ⟨a, ha⟩ := x.nonempty
    obtain ⟨b, hb⟩ := y.nonempty
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  bounded := by
    obtain ⟨a, ha⟩ := x.bounded
    obtain ⟨b, hb⟩ := y.bounded
    refine ⟨a + b, fun ⟨a', b', ha', hb', heq⟩ => ?_⟩
    have h1 := R.cut_of_not_cut ha' ha
    have h2 := R.cut_of_not_cut hb' hb
    have h3 := Q.add_lt_add h1 h2
    exact Q.lt_irrefl (a + b) (heq ▸ h3)
  down := fun {p q} hpq ⟨a, b, ha, hb, heq⟩ => by
    refine ⟨p + -b, b, ?_, hb, ?_⟩
    · have h1 := Q.add_lt_add_right (heq ▸ hpq) (-b)
      rw [Q.add_assoc, Q.add_right_neg, Q.add_zero] at h1
      exact x.down h1 ha
    · rw [Q.add_assoc, Q.add_left_neg, Q.add_zero]
  no_max := fun {p} ⟨a, b, ha, hb, heq⟩ => by
    obtain ⟨a', haa', ha'⟩ := x.no_max ha
    refine ⟨a' + b, ?_, a', b, ha', hb, rfl⟩
    rw [heq]; exact Q.add_lt_add_right haa' b

def R.neg (x : R) : R where
  cut := fun q => ∃ r, q < r ∧ ¬ x.cut (-r)
  nonempty := by
    obtain ⟨a, ha⟩ := x.bounded
    refine ⟨-a + -1, -a, ?_, by rwa [Q.neg_neg]⟩
    have h := Q.add_lt_add_right (Q.neg_lt_neg Q.zero_lt_one) (-a)
    have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
    rw [h0, Q.zero_add, Q.add_comm] at h; exact h
  bounded := by
    obtain ⟨a, ha⟩ := x.nonempty
    refine ⟨-a, fun ⟨r, har, hnr⟩ => ?_⟩
    have hlt := Q.neg_lt_neg har
    rw [Q.neg_neg] at hlt
    exact hnr (x.down hlt ha)
  down := fun hpq ⟨r, hqr, hnr⟩ => ⟨r, Q.lt_trans hpq hqr, hnr⟩
  no_max := fun ⟨r, hpr, hnr⟩ => by
    obtain ⟨m, hpm, hmr⟩ := Q.exists_between hpr
    exact ⟨m, hpm, r, hmr, hnr⟩

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨fun x y => x + (-y)⟩

theorem R.add_comm (x y : R) : x + y = y + x := by
  apply R.ext; intro q; constructor
  · intro ⟨a, b, ha, hb, heq⟩; exact ⟨b, a, hb, ha, by rw [heq, Q.add_comm]⟩
  · intro ⟨a, b, ha, hb, heq⟩; exact ⟨b, a, hb, ha, by rw [heq, Q.add_comm]⟩

theorem R.add_assoc (x y z : R) : x + y + z = x + (y + z) := by
  apply R.ext; intro q; constructor
  · intro ⟨ab, c, ⟨a, b, ha, hb, hab⟩, hc, hq⟩
    exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by rw [hq, hab, Q.add_assoc]⟩
  · intro ⟨a, bc, ha, ⟨b, c, hb, hc, hbc⟩, hq⟩
    exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, by rw [hq, hbc, Q.add_assoc]⟩

theorem R.add_zero (x : R) : x + 0 = x := by
  apply R.ext; intro q; constructor
  · intro ⟨a, b, ha, hb, hq⟩
    have hb0 : b < 0 := hb
    have h1 := Q.add_lt_add_right hb0 a
    rw [Q.zero_add, Q.add_comm] at h1
    exact x.down (hq ▸ h1) ha
  · intro hq
    obtain ⟨a, hqa, ha⟩ := x.no_max hq
    refine ⟨a, q + -a, ha, ?_, ?_⟩
    · change q + -a < 0
      have := Q.add_lt_add_right hqa (-a); rwa [Q.add_right_neg] at this
    · rw [Q.add_comm q (-a), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]

theorem R.zero_add (x : R) : (0 : R) + x = x := by rw [R.add_comm, R.add_zero]

private theorem R.exists_gap (x : R) {e : Q} (he : (0 : Q) < e) :
    ∃ a b : Q, x.cut a ∧ ¬ x.cut b ∧ b + -a < e := by
  obtain ⟨a0, ha0⟩ := x.nonempty
  obtain ⟨b0, hb0⟩ := x.bounded
  have hab : a0 < b0 := R.cut_of_not_cut ha0 hb0
  have hba : (0 : Q) < b0 + -a0 := by
    have := Q.add_lt_add_right hab (-a0); rwa [Q.add_right_neg] at this
  obtain ⟨d, hd0, hdd⟩ := Q.half_pos he
  -- Step from a0 by multiples of d until leaving x.cut
  have hN : ∃ n : Nat, ¬ x.cut (a0 + Q.ofNat n * d) := by
    obtain ⟨n, hn⟩ := Q.archimedean ((b0 + -a0) * Q.inv d)
    refine ⟨n, fun hcut => ?_⟩
    have h1 := Q.mul_lt_mul_of_pos_right hn hd0
    rw [Q.mul_assoc, Q.mul_comm (Q.inv d) d, Q.mul_inv_cancel (Q.ne_of_lt hd0).symm, Q.mul_one] at h1
    have h2 := Q.add_lt_add_right h1 a0
    rw [Q.add_comm (b0 + -a0) a0, Q.add_comm b0 (-a0), ← Q.add_assoc, Q.add_right_neg, Q.zero_add,
        Q.add_comm (Q.ofNat n * d) a0] at h2
    exact hb0 (x.down h2 hcut)
  -- Find smallest n with ¬ x.cut (a0 + n * d)
  have hmin : ∀ k : Nat, ¬ x.cut (a0 + Q.ofNat k * d) →
      ∃ m : Nat, x.cut (a0 + Q.ofNat m * d) ∧ ¬ x.cut (a0 + Q.ofNat (m + 1) * d) := by
    intro k
    induction k with
    | zero =>
      intro h0
      have hof0 : Q.ofNat 0 = 0 := rfl
      rw [hof0, Q.zero_mul, Q.add_zero] at h0
      exact absurd ha0 h0
    | succ k ih =>
      intro hk1
      by_cases hk : x.cut (a0 + Q.ofNat k * d)
      · exact ⟨k, hk, hk1⟩
      · exact ih hk
  obtain ⟨n, hn⟩ := hN
  obtain ⟨m, hm1, hm2⟩ := hmin n hn
  refine ⟨a0 + Q.ofNat m * d, a0 + Q.ofNat (m + 1) * d, hm1, hm2, ?_⟩
  have hsucc : Q.ofNat (m + 1) = Q.ofNat m + 1 := by
    apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; dsimp only; omega
  have hdiff : (a0 + Q.ofNat (m + 1) * d) + -(a0 + Q.ofNat m * d) = d := by
    rw [hsucc, Q.right_distrib, Q.one_mul, ← Q.add_assoc]
    rw [Q.add_comm (a0 + Q.ofNat m * d) d, Q.add_assoc, Q.add_right_neg, Q.add_zero]
  rw [hdiff]
  have := Q.add_lt_add_right hd0 d
  rwa [Q.zero_add, hdd] at this

theorem R.add_right_neg (x : R) : x + (-x) = 0 := by
  apply R.ext; intro q; constructor
  · intro ⟨a, b, ha, ⟨r, hbr, hnr⟩, hq⟩
    change q < 0
    have har : a < -r := R.cut_of_not_cut ha hnr
    have h1 := Q.add_lt_add har hbr
    rw [Q.add_comm (-r) r, Q.add_right_neg] at h1
    rwa [hq]
  · intro hq0
    change q < 0 at hq0
    have hpos : (0 : Q) < -q := by
      have := Q.neg_lt_neg hq0
      have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
      rwa [h0] at this
    obtain ⟨e, he0, hee⟩ := Q.half_pos hpos
    obtain ⟨a, b, ha, hnb, hba⟩ := R.exists_gap x he0
    refine ⟨a, q + -a, ha, ⟨-b, ?_, by rwa [Q.neg_neg]⟩, ?_⟩
    · -- show q + -a < -b, i.e., b + -a < -q
      have hlt : b + -a < -q := by
        have := Q.add_lt_add_right he0 e; rw [Q.zero_add, hee] at this
        exact Q.lt_trans hba this
      have h1 := Q.add_lt_add_right hlt (q + -b)
      have eL : (b + -a) + (q + -b) = q + -a := by
        calc (b + -a) + (q + -b) = (-a + b) + (-b + q) := by rw [Q.add_comm b (-a), Q.add_comm q (-b)]
          _ = -a + (b + -b) + q := by rw [Q.add_assoc, ← Q.add_assoc b (-b) q, ← Q.add_assoc]
          _ = -a + 0 + q := by rw [Q.add_right_neg]
          _ = q + -a := by rw [Q.add_zero, Q.add_comm]
      have eR : -q + (q + -b) = -b := by rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add]
      rwa [eL, eR] at h1
    · rw [Q.add_comm q (-a), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]

theorem R.add_left_neg (x : R) : -x + x = 0 := by rw [R.add_comm, R.add_right_neg]
theorem R.sub_self (x : R) : x - x = 0 := R.add_right_neg x

theorem R.neg_neg (x : R) : -(-x) = x := by
  have h1 : -(-x) + (-x) = 0 := R.add_left_neg (-x)
  have h2 := congrArg (fun z => z + x) h1
  rw [R.add_assoc, R.add_left_neg, R.add_zero, R.zero_add] at h2
  exact h2

theorem R.add_le_add_right {x y : R} (h : x ≤ y) (z : R) : x + z ≤ y + z := by
  intro q ⟨a, b, ha, hb, hq⟩; exact ⟨a, b, h a ha, hb, hq⟩

theorem R.add_le_add_left {x y : R} (h : x ≤ y) (z : R) : z + x ≤ z + y := by
  rw [R.add_comm z x, R.add_comm z y]; exact R.add_le_add_right h z

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

theorem R.add_lt_add_right {x y : R} (h : x < y) (z : R) : x + z < y + z := by
  rw [R.lt_iff_le_not_le] at *
  refine ⟨R.add_le_add_right h.1 z, fun hle => h.2 ?_⟩
  have h' := R.add_le_add_right hle (-z)
  rwa [R.add_assoc, R.add_right_neg, R.add_zero, R.add_assoc, R.add_right_neg, R.add_zero] at h'

theorem R.add_lt_add_left {x y : R} (h : x < y) (z : R) : z + x < z + y := by
  rw [R.add_comm z x, R.add_comm z y]; exact R.add_lt_add_right h z

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  R.lt_trans (R.add_lt_add_right h1 c) (R.add_lt_add_left h2 b)

theorem R.neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := by
  have h1 := R.add_le_add_right h (-x + -y)
  have e1 : x + (-x + -y) = -y := by rw [← R.add_assoc, R.add_right_neg, R.zero_add]
  have e2 : y + (-x + -y) = -x := by rw [R.add_comm (-x) (-y), ← R.add_assoc, R.add_right_neg, R.zero_add]
  rwa [e1, e2] at h1

theorem R.neg_lt_neg {x y : R} (h : x < y) : -y < -x := by
  have h1 := R.add_lt_add_right h (-x + -y)
  have e1 : x + (-x + -y) = -y := by rw [← R.add_assoc, R.add_right_neg, R.zero_add]
  have e2 : y + (-x + -y) = -x := by rw [R.add_comm (-x) (-y), ← R.add_assoc, R.add_right_neg, R.zero_add]
  rwa [e1, e2] at h1

theorem R.neg_zero : -(0 : R) = 0 := by
  have := R.add_right_neg (0 : R); rwa [R.zero_add] at this

theorem R.neg_add (x y : R) : -(x + y) = -x + -y := by
  have h : (x + y) + (-x + -y) = 0 := by
    calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by
          rw [R.add_assoc, ← R.add_assoc y (-x) (-y), R.add_comm y (-x),
              R.add_assoc (-x) y (-y), ← R.add_assoc]
      _ = 0 := by rw [R.add_right_neg, R.add_right_neg, R.add_zero]
  have h2 := congrArg (fun z => -(x + y) + z) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_zero] at h2
  exact h2.symm

theorem R.sub_nonneg {x y : R} : (0 : R) ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have h1 := R.add_le_add_right h y
    rwa [R.zero_add, show x - y + y = x by change x + -y + y = x; rw [R.add_assoc, R.add_left_neg, R.add_zero]] at h1
  · intro h
    have h1 := R.add_le_add_right h (-y)
    rwa [R.add_right_neg] at h1

theorem R.sub_pos {x y : R} : (0 : R) < x - y ↔ y < x := by
  constructor
  · intro h
    have h1 := R.add_lt_add_right h y
    rwa [R.zero_add, show x - y + y = x by change x + -y + y = x; rw [R.add_assoc, R.add_left_neg, R.add_zero]] at h1
  · intro h
    have h1 := R.add_lt_add_right h (-y)
    rwa [R.add_right_neg] at h1

theorem R.half_pos {e : R} (he : (0 : R) < e) : ∃ d : R, (0 : R) < d ∧ d + d < e := by
  obtain ⟨q, hq0, hqe⟩ := R.exists_rat_between he
  have hq_pos : (0 : Q) < q := R.ofQ_lt_ofQ.mp hq0
  obtain ⟨r, hr0, hrr⟩ := Q.half_pos hq_pos
  refine ⟨R.ofQ r, R.ofQ_lt_ofQ.mpr hr0, ?_⟩
  have hsum : R.ofQ r + R.ofQ r = R.ofQ q := by
    apply R.ext; intro s; constructor
    · intro ⟨a, b, ha, hb, hs⟩
      change s < q; rw [hs, ← hrr]; exact Q.add_lt_add ha hb
    · intro hsq
      change s < q at hsq
      rw [← hrr] at hsq
      have hdiff : (0 : Q) < r + r + -s := by
        have := Q.add_lt_add_right hsq (-s); rwa [Q.add_right_neg] at this
      obtain ⟨t, ht0, htt⟩ := Q.half_pos hdiff
      refine ⟨r + -t, r + -t, ?_, ?_, ?_⟩
      · change r + -t < r
        have := Q.add_lt_add_right (Q.neg_lt_neg ht0) r
        have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
        rwa [h0, Q.zero_add, Q.add_comm] at this
      · change r + -t < r
        have := Q.add_lt_add_right (Q.neg_lt_neg ht0) r
        have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
        rwa [h0, Q.zero_add, Q.add_comm] at this
      · have hneg : -(t + t) = -t + -t := by
          have h0 : (t + t) + (-t + -t) = 0 := by
            rw [Q.add_assoc, ← Q.add_assoc t (-t), Q.add_right_neg, Q.zero_add, Q.add_right_neg]
          have h2 := congrArg (fun z => -(t + t) + z) h0
          rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h2
          exact h2.symm
        have h1 : (r + -t) + (r + -t) = (r + r) + -(t + t) := by
          rw [hneg, Q.add_assoc, ← Q.add_assoc (-t) r (-t), Q.add_comm (-t) r,
              Q.add_assoc r (-t) (-t), ← Q.add_assoc]
        rw [h1, htt]
        have h2 : -(r + r + -s) = -(r + r) + s := by
          have h0 : (r + r + -s) + (-(r + r) + s) = 0 := by
            rw [Q.add_assoc, ← Q.add_assoc (-s), Q.add_comm (-s) (-(r + r)),
                Q.add_assoc (-(r + r)) (-s) s, Q.add_left_neg, Q.add_zero, Q.add_right_neg]
          have h3 := congrArg (fun z => -(r + r + -s) + z) h0
          rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h3
          exact h3.symm
        rw [h2, ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
  rwa [hsum]

def R.abs (x : R) : R := R.max x (-x)

theorem R.abs_nonneg (x : R) : (0 : R) ≤ R.abs x := by
  cases R.le_total 0 x with
  | inl h => exact R.le_trans h (R.le_max_left x (-x))
  | inr h =>
    have hn : (0 : R) ≤ -x := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
    exact R.le_trans hn (R.le_max_right x (-x))

theorem R.abs_le {x y : R} : R.abs x ≤ y ↔ -y ≤ x ∧ x ≤ y := by
  constructor
  · intro h
    have h1 : x ≤ y := R.le_trans (R.le_max_left x (-x)) h
    have h2 : -x ≤ y := R.le_trans (R.le_max_right x (-x)) h
    have h3 := R.neg_le_neg h2; rw [R.neg_neg] at h3
    exact ⟨h3, h1⟩
  · intro ⟨h1, h2⟩
    have h3 := R.neg_le_neg h1; rw [R.neg_neg] at h3
    exact R.max_le h2 h3

theorem R.abs_lt {x y : R} : R.abs x < y ↔ -y < x ∧ x < y := by
  constructor
  · intro h
    have h1 : x < y := R.lt_of_le_of_lt (R.le_max_left x (-x)) h
    have h2 : -x < y := R.lt_of_le_of_lt (R.le_max_right x (-x)) h
    have h3 := R.neg_lt_neg h2; rw [R.neg_neg] at h3
    exact ⟨h3, h1⟩
  · intro ⟨h1, h2⟩
    have h3 := R.neg_lt_neg h1; rw [R.neg_neg] at h3
    unfold R.abs
    cases R.le_total x (-x) with
    | inl hle => rwa [R.max_eq_right hle]
    | inr hle => rwa [R.max_eq_left hle]

theorem R.abs_zero : R.abs 0 = 0 := by
  unfold R.abs; rw [R.neg_zero]; exact R.max_eq_left (R.le_refl 0)

theorem R.abs_neg (x : R) : R.abs (-x) = R.abs x := by
  unfold R.abs; rw [R.neg_neg]
  exact R.le_antisymm (R.max_le (R.le_max_right _ _) (R.le_max_left _ _))
                      (R.max_le (R.le_max_right _ _) (R.le_max_left _ _))

theorem R.abs_sub_comm (x y : R) : R.abs (x - y) = R.abs (y - x) := by
  have h : -(x - y) = y - x := by
    change -(x + -y) = y + -x; rw [R.neg_add, R.neg_neg, R.add_comm]
  rw [← h, R.abs_neg]

theorem R.abs_add_le (x y : R) : R.abs (x + y) ≤ R.abs x + R.abs y := by
  rw [R.abs_le]
  have hx := R.abs_le.mp (R.le_refl (R.abs x))
  have hy := R.abs_le.mp (R.le_refl (R.abs y))
  exact ⟨by rw [R.neg_add]; exact R.add_le_add hx.1 hy.1, R.add_le_add hx.2 hy.2⟩

theorem R.abs_sub_le (x y z : R) : R.abs (x - z) ≤ R.abs (x - y) + R.abs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by
    change x + -z = (x + -y) + (y + -z)
    rw [R.add_assoc, ← R.add_assoc (-y) y (-z), R.add_left_neg, R.zero_add]
  rw [h]; exact R.abs_add_le (x - y) (y - z)

theorem R.abs_eq_zero {x : R} : R.abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have ⟨h1, h2⟩ := R.abs_le.mp (show R.abs x ≤ 0 by rw [h]; exact R.le_refl 0)
    rw [R.neg_zero] at h1
    exact R.le_antisymm h2 h1
  · intro h; rw [h]; exact R.abs_zero

theorem R.abs_max_sub_max_le (a b c d : R) :
    R.abs (R.max a b - R.max c d) ≤ R.max (R.abs (a - c)) (R.abs (b - d)) := by
  let M := R.max (R.abs (a - c)) (R.abs (b - d))
  have hac : a - c ≤ M := R.le_trans (R.le_max_left _ _) (R.le_max_left _ _)
  have hca : c - a ≤ M :=
    R.le_trans (R.le_max_left (c - a) (-(c - a)))
      (show R.abs (c - a) ≤ M by rw [R.abs_sub_comm]; exact R.le_max_left _ _)
  have hbd : b - d ≤ M := R.le_trans (R.le_max_left _ _) (R.le_max_right _ _)
  have hdb : d - b ≤ M :=
    R.le_trans (R.le_max_left (d - b) (-(d - b)))
      (show R.abs (d - b) ≤ M by rw [R.abs_sub_comm]; exact R.le_max_right _ _)
  have step1 : R.max a b ≤ R.max c d + M := by
    apply R.max_le
    · have h1 := R.add_le_add_right hac c
      rw [show a - c + c = a by change a + -c + c = a; rw [R.add_assoc, R.add_left_neg, R.add_zero],
          R.add_comm M c] at h1
      exact R.le_trans h1 (R.add_le_add_right (R.le_max_left c d) M)
    · have h1 := R.add_le_add_right hbd d
      rw [show b - d + d = b by change b + -d + d = b; rw [R.add_assoc, R.add_left_neg, R.add_zero],
          R.add_comm M d] at h1
      exact R.le_trans h1 (R.add_le_add_right (R.le_max_right c d) M)
  have step2 : R.max c d ≤ R.max a b + M := by
    apply R.max_le
    · have h1 := R.add_le_add_right hca a
      rw [show c - a + a = c by change c + -a + a = c; rw [R.add_assoc, R.add_left_neg, R.add_zero],
          R.add_comm M a] at h1
      exact R.le_trans h1 (R.add_le_add_right (R.le_max_left a b) M)
    · have h1 := R.add_le_add_right hdb b
      rw [show d - b + b = d by change d + -b + b = d; rw [R.add_assoc, R.add_left_neg, R.add_zero],
          R.add_comm M b] at h1
      exact R.le_trans h1 (R.add_le_add_right (R.le_max_right a b) M)
  rw [R.abs_le]
  constructor
  · have h := R.add_le_add_right step2 (-R.max a b + -M)
    have eL : R.max c d + (-R.max a b + -M) = -(R.max a b - R.max c d) + -M := by
      change R.max c d + (-R.max a b + -M) = -(R.max a b + -R.max c d) + -M
      rw [R.neg_add, R.neg_neg, R.add_comm (-R.max a b) (R.max c d), R.add_assoc]
    have eR : R.max a b + M + (-R.max a b + -M) = 0 := by
      rw [R.add_assoc, ← R.add_assoc M (-R.max a b) (-M), R.add_comm M (-R.max a b),
          R.add_assoc (-R.max a b) M (-M), R.add_right_neg, R.add_zero, R.add_right_neg]
    rw [eL, eR] at h
    have h2 := R.add_le_add_right h (R.max a b - R.max c d)
    rw [R.zero_add, R.add_comm (-(R.max a b - R.max c d)) (-M), R.add_assoc, R.add_left_neg, R.add_zero] at h2
    exact h2
  · have h := R.add_le_add_right step1 (-R.max c d)
    rwa [R.add_comm (R.max c d) M, R.add_assoc, R.add_right_neg, R.add_zero] at h

theorem R.abs_min_sub_min_le (a b c d : R) :
    R.abs (R.min a b - R.min c d) ≤ R.max (R.abs (a - c)) (R.abs (b - d)) := by
  have hmin : ∀ u v : R, -R.min u v = R.max (-u) (-v) := by
    intro u v
    apply R.le_antisymm
    · have h1 : R.min u v ≤ u := R.min_le_left u v
      have h2 : R.min u v ≤ v := R.min_le_right u v
      cases R.le_total u v with
      | inl huv => rw [R.min_eq_left huv]; exact R.le_max_left (-u) (-v)
      | inr hvu => rw [R.min_eq_right hvu]; exact R.le_max_right (-u) (-v)
    · exact R.max_le (R.neg_le_neg (R.min_le_left u v)) (R.neg_le_neg (R.min_le_right u v))
  have heq : R.abs (R.min a b - R.min c d) = R.abs (R.max (-c) (-d) - R.max (-a) (-b)) := by
    rw [← hmin c d, ← hmin a b]
    change R.abs (R.min a b + -R.min c d) = R.abs (-R.min c d + -(-R.min a b))
    rw [R.neg_neg, R.add_comm]
  rw [heq]
  have h1 := R.abs_max_sub_max_le (-c) (-d) (-a) (-b)
  have e1 : R.abs (-c - -a) = R.abs (a - c) := by
    change R.abs (-c + -(-a)) = R.abs (a + -c); rw [R.neg_neg, R.add_comm]
  have e2 : R.abs (-d - -b) = R.abs (b - d) := by
    change R.abs (-d + -(-b)) = R.abs (b + -d); rw [R.neg_neg, R.add_comm]
  rwa [e1, e2] at h1

/-! ### Non-negative multiplication on R (mulNN) -/

def R.mulNN (x y : R) : R where
  cut := fun q => q < 0 ∨ ∃ a b : Q, x.cut a ∧ y.cut b ∧ (0 : Q) < a ∧ (0 : Q) < b ∧ q < a * b
  nonempty := ⟨-1, Or.inl (by
    have h := Q.neg_lt_neg Q.zero_lt_one
    have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
    rwa [h0] at h)⟩
  bounded := by
    obtain ⟨ux, hux⟩ := x.bounded
    obtain ⟨uy, huy⟩ := y.bounded
    -- choose positive upper bounds
    let bx : Q := if (0 : Q) < ux then ux else 1
    let by_ : Q := if (0 : Q) < uy then uy else 1
    have hbx_pos : (0 : Q) < bx := by
      dsimp only [bx]; split
      · assumption
      · exact Q.zero_lt_one
    have hby_pos : (0 : Q) < by_ := by
      dsimp only [by_]; split
      · assumption
      · exact Q.zero_lt_one
    have hbx_bd : ¬ x.cut bx := by
      dsimp only [bx]; split
      · exact hux
      · intro h1
        have hlt := R.cut_of_not_cut h1 hux
        have hle : ux ≤ 0 := Q.not_lt.mp ‹_›
        exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le (Q.lt_trans Q.zero_lt_one hlt) hle)
    have hby_bd : ¬ y.cut by_ := by
      dsimp only [by_]; split
      · exact huy
      · intro h1
        have hlt := R.cut_of_not_cut h1 huy
        have hle : uy ≤ 0 := Q.not_lt.mp ‹_›
        exact Q.lt_irrefl 0 (Q.lt_of_lt_of_le (Q.lt_trans Q.zero_lt_one hlt) hle)
    refine ⟨bx * by_, fun h => ?_⟩
    cases h with
    | inl hneg => exact Q.lt_irrefl 0 (Q.lt_trans (Q.mul_pos hbx_pos hby_pos) hneg)
    | inr hpos =>
      obtain ⟨a, b, ha, hb, ha0, hb0, hq⟩ := hpos
      have h1 := R.cut_of_not_cut ha hbx_bd
      have h2 := R.cut_of_not_cut hb hby_bd
      have h3 := Q.lt_trans (Q.mul_lt_mul_of_pos_right h1 hb0) (Q.mul_lt_mul_of_pos_left h2 hbx_pos)
      exact Q.lt_irrefl (bx * by_) (Q.lt_trans hq h3)
  down := fun hpq h => h.elim (fun h0 => Or.inl (Q.lt_trans hpq h0))
    (fun ⟨a, b, ha, hb, ha0, hb0, hq⟩ => Or.inr ⟨a, b, ha, hb, ha0, hb0, Q.lt_trans hpq hq⟩)
  no_max := fun {p} h => by
    cases h with
    | inl hp0 =>
      obtain ⟨m, hpm, hm0⟩ := Q.exists_between hp0
      exact ⟨m, hpm, Or.inl hm0⟩
    | inr hpos =>
      obtain ⟨a, b, ha, hb, ha0, hb0, hpab⟩ := hpos
      obtain ⟨m, hpm, hmab⟩ := Q.exists_between hpab
      exact ⟨m, hpm, Or.inr ⟨a, b, ha, hb, ha0, hb0, hmab⟩⟩

theorem R.mulNN_nonneg (x y : R) : (0 : R) ≤ R.mulNN x y := fun _ hq => Or.inl hq

theorem R.mulNN_comm (x y : R) : R.mulNN x y = R.mulNN y x := by
  apply R.ext; intro q; constructor
  · intro h; cases h with
    | inl h0 => exact Or.inl h0
    | inr h_inr => obtain ⟨a, b, ha, hb, ha0, hb0, hq⟩ := h_inr; exact Or.inr ⟨b, a, hb, ha, hb0, ha0, by rwa [Q.mul_comm]⟩
  · intro h; cases h with
    | inl h0 => exact Or.inl h0
    | inr h_inr => obtain ⟨a, b, ha, hb, ha0, hb0, hq⟩ := h_inr; exact Or.inr ⟨b, a, hb, ha, hb0, ha0, by rwa [Q.mul_comm]⟩

theorem R.mulNN_zero_left (y : R) : R.mulNN 0 y = 0 := by
  apply R.ext; intro q; constructor
  · intro h; cases h with
    | inl h0 => exact h0
    | inr h_inr => obtain ⟨a, _, ha, _, ha0, _, _⟩ := h_inr; exact absurd ha0 (Q.not_lt.mpr (Q.lt_iff_le_not_le a 0 |>.mp ha).1)
  · intro h0; exact Or.inl h0

theorem R.mulNN_zero_right (x : R) : R.mulNN x 0 = 0 := by
  rw [R.mulNN_comm]; exact R.mulNN_zero_left x

theorem R.mulNN_one_left {x : R} (hx : (0 : R) ≤ x) : R.mulNN 1 x = x := by
  apply R.ext; intro q; constructor
  · intro h; cases h with
    | inl h0 => exact hx q h0
    | inr h_inr =>
      obtain ⟨a, b, ha, hb, ha0, hb0, hq⟩ := h_inr
      have ha1 : a < 1 := ha
      have hab : a * b < b := by
        have := Q.mul_lt_mul_of_pos_right ha1 hb0; rwa [Q.one_mul] at this
      exact x.down (Q.lt_trans hq hab) hb
  · intro hq
    by_cases h0 : q < 0
    · exact Or.inl h0
    · have hq0 : (0 : Q) ≤ q := Q.not_lt.mp h0
      obtain ⟨b, hqb, hb⟩ := x.no_max hq
      have hb0 : (0 : Q) < b := Q.lt_of_le_of_lt hq0 hqb
      -- pick a ∈ (0, 1) with q < a * b, i.e., q * b⁻¹ < a < 1
      have hqb1 : q * Q.inv b < 1 := by
        have := Q.mul_lt_mul_of_pos_right hqb (Q.inv_pos hb0)
        rwa [Q.mul_inv_cancel (Q.ne_of_lt hb0).symm] at this
      let lo : Q := if (0 : Q) < q * Q.inv b then q * Q.inv b else 0
      have hlo_lt : lo < 1 := by
        dsimp only [lo]; split
        · exact hqb1
        · exact Q.zero_lt_one
      obtain ⟨a, hloa, ha1⟩ := Q.exists_between hlo_lt
      have ha0 : (0 : Q) < a := by
        dsimp only [lo] at hloa; split at hloa
        · exact Q.lt_trans ‹_› hloa
        · exact hloa
      have hqab : q < a * b := by
        have hqba : q * Q.inv b < a := by
          dsimp only [lo] at hloa; split at hloa
          · exact hloa
          · exact Q.lt_of_le_of_lt (Q.not_lt.mp ‹_›) hloa
        have := Q.mul_lt_mul_of_pos_right hqba hb0
        rwa [Q.mul_assoc, Q.mul_comm (Q.inv b) b, Q.mul_inv_cancel (Q.ne_of_lt hb0).symm, Q.mul_one] at this
      exact Or.inr ⟨a, b, ha1, hb, ha0, hb0, hqab⟩

theorem R.mulNN_one_right {x : R} (hx : (0 : R) ≤ x) : R.mulNN x 1 = x := by
  rw [R.mulNN_comm]; exact R.mulNN_one_left hx

theorem R.mulNN_le_mulNN {x1 x2 y1 y2 : R} (hx : x1 ≤ x2) (hy : y1 ≤ y2) :
    R.mulNN x1 y1 ≤ R.mulNN x2 y2 := by
  intro q h; cases h with
  | inl h0 => exact Or.inl h0
  | inr h_inr => obtain ⟨a, b, ha, hb, ha0, hb0, hq⟩ := h_inr; exact Or.inr ⟨a, b, hx a ha, hy b hb, ha0, hb0, hq⟩

theorem R.mulNN_lt_mulNN_of_pos_left {t x y : R} (ht : (0 : R) < t) (hx : (0 : R) ≤ x) (hxy : x < y) :
    R.mulNN t x < R.mulNN t y := by
  obtain ⟨q1, hq1y, hnq1x⟩ := hxy
  obtain ⟨q2, hq12, hq2y⟩ := y.no_max hq1y
  have hq1_nn : (0 : Q) ≤ q1 := by
    apply Classical.byContradiction; intro hneg
    exact hnq1x (hx q1 (Q.not_le.mp hneg))
  have hq2_pos : (0 : Q) < q2 := Q.lt_of_le_of_lt hq1_nn hq12
  obtain ⟨t1, ht1t, hnt10⟩ := ht
  obtain ⟨t2, ht12, ht2t⟩ := t.no_max ht1t
  have ht2_pos : (0 : Q) < t2 := Q.lt_of_le_of_lt (Q.not_lt.mp hnt10) ht12
  -- Pick a2 > t2? No, we want some q in mulNN t y not in mulNN t x.
  -- Since t > 0 and q1 < q2, pick t_hi not in t.cut? Easier: pick e = (q2 - q1) * ...
  -- Use R.exists_gap on t!
  have hqdiff : (0 : Q) < q2 + -q1 := by
    have := Q.add_lt_add_right hq12 (-q1); rwa [Q.add_right_neg] at this
  by_cases hq1_zero : q1 = 0
  · -- x = 0, so mulNN t x = 0 < t2 * q2 in mulNN t y
    have hmul_pos : (0 : Q) < t2 * q2 := Q.mul_pos ht2_pos hq2_pos
    refine ⟨0, Or.inr ⟨t2, q2, ht2t, hq2y, ht2_pos, hq2_pos, hmul_pos⟩, ?_⟩
    intro h0; cases h0 with
    | inl hlt => exact Q.lt_irrefl 0 hlt
    | inr h_inr =>
      obtain ⟨a, b, _, hb, _, hb0, _⟩ := h_inr
      have hbq1 := R.cut_of_not_cut hb hnq1x
      rw [hq1_zero] at hbq1
      exact Q.lt_irrefl 0 (Q.lt_trans hb0 hbq1)
  · have hq1_pos : (0 : Q) < q1 := by
      rw [Q.lt_iff_le_not_le]; exact ⟨hq1_nn, fun hle => hq1_zero (Q.le_antisymm hle hq1_nn)⟩
    -- We want a ∈ t.cut, b ∉ t.cut with b * q1 < a * q2, i.e., (b - a) * q1 < a * (q2 - q1)
    -- Suffices b - a < t2 * (q2 - q1) * q1⁻¹ AND t2 ≤ a!
    let eps : Q := t2 * (q2 + -q1) * Q.inv q1
    have heps : (0 : Q) < eps := Q.mul_pos (Q.mul_pos ht2_pos hqdiff) (Q.inv_pos hq1_pos)
    obtain ⟨a0, b0, ha0, hnb0, hba0⟩ := R.exists_gap t heps
    -- ensure a := max a0 t2 (in t.cut)
    let a : Q := if t2 ≤ a0 then a0 else t2
    have ha : t.cut a := by dsimp only [a]; split <;> assumption
    have ha_pos : (0 : Q) < a := by
      dsimp only [a]; split
      · exact Q.lt_of_lt_of_le ht2_pos ‹_›
      · exact ht2_pos
    have hba : b0 + -a < eps := by
      dsimp only [a]; split
      · exact hba0
      · have hlt : a0 < t2 := Q.not_le.mp ‹_›
        have h1 := Q.add_lt_add_right (Q.neg_lt_neg hlt) b0
        rw [Q.add_comm (-t2) b0, Q.add_comm (-a0) b0] at h1
        exact Q.lt_trans h1 hba0
    have hlt_prod : b0 * q1 < a * q2 := by
      have h1 := Q.mul_lt_mul_of_pos_right hba hq1_pos
      dsimp only [eps] at h1
      rw [Q.mul_assoc (t2 * (q2 + -q1)), Q.mul_comm (Q.inv q1) q1,
          Q.mul_inv_cancel (Q.ne_of_lt hq1_pos).symm, Q.mul_one] at h1
      have ht2a : t2 ≤ a := by
        dsimp only [a]; split
        · assumption
        · exact Q.le_refl t2
      have h2 : t2 * (q2 + -q1) ≤ a * (q2 + -q1) := by
        by_cases heq : t2 = a
        · rw [heq]; exact Q.le_refl _
        · exact (Q.lt_iff_le_not_le _ _ |>.mp (Q.mul_lt_mul_of_pos_right
            ((Q.lt_iff_le_not_le t2 a).mpr ⟨ht2a, fun h => heq (Q.le_antisymm ht2a h)⟩) hqdiff)).1
      have h3 := Q.lt_of_lt_of_le h1 h2
      have hneg1 : (-a) * q1 = -(a * q1) := by
        have h0 : a * q1 + (-a) * q1 = 0 := by rw [← Q.right_distrib, Q.add_right_neg, Q.zero_mul]
        have h4 := congrArg (fun z => -(a * q1) + z) h0
        rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h4; exact h4
      have hneg2 : a * (-q1) = -(a * q1) := by
        have h0 : a * q1 + a * (-q1) = 0 := by rw [← Q.left_distrib, Q.add_right_neg, Q.mul_zero]
        have h4 := congrArg (fun z => -(a * q1) + z) h0
        rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h4; exact h4
      rw [Q.right_distrib, Q.left_distrib, hneg1, hneg2] at h3
      have h4 := Q.add_lt_add_right h3 (a * q1)
      rwa [Q.add_assoc, Q.add_left_neg, Q.add_zero, Q.add_assoc, Q.add_left_neg, Q.add_zero] at h4
    refine ⟨b0 * q1, Or.inr ⟨a, q2, ha, hq2y, ha_pos, hq2_pos, hlt_prod⟩, ?_⟩
    intro hmem; cases hmem with
    | inl hneg =>
      have hb0_pos : (0 : Q) < b0 := Q.lt_trans ha_pos (R.cut_of_not_cut ha hnb0)
      exact Q.lt_irrefl 0 (Q.lt_trans (Q.mul_pos hb0_pos hq1_pos) hneg)
    | inr h_inr =>
      obtain ⟨a', b', ha', hb', ha'0, hb'0, hlt⟩ := h_inr
      have h1 := R.cut_of_not_cut ha' hnb0
      have h2 := R.cut_of_not_cut hb' hnq1x
      have hb0_pos : (0 : Q) < b0 := Q.lt_trans ha'0 h1
      have h3 := Q.lt_trans (Q.mul_lt_mul_of_pos_right h1 hb'0) (Q.mul_lt_mul_of_pos_left h2 hb0_pos)
      exact Q.lt_irrefl (b0 * q1) (Q.lt_trans hlt h3)

theorem R.mulNN_left_distrib {t x y : R} (_ht : (0 : R) ≤ t) (hx : (0 : R) ≤ x) (hy : (0 : R) ≤ y) :
    R.mulNN t (x + y) = R.mulNN t x + R.mulNN t y := by
  apply R.le_antisymm
  · intro q hq
    cases hq with
    | inl hneg =>
      have h00 : (0 : R) ≤ R.mulNN t x + R.mulNN t y := by
        have h := R.add_le_add (R.mulNN_nonneg t x) (R.mulNN_nonneg t y); rwa [R.add_zero] at h
      exact h00 q hneg
    | inr h_inr =>
      obtain ⟨a, b, ha, ⟨b1, b2, hb1, hb2, hbb⟩, ha0, hb0, hqab⟩ := h_inr
      -- b = b1 + b2 > 0, so pick b1' > b1 in x.cut, b2' > b2 in y.cut
      -- Actually, even simpler: handle signs of b1, b2!
      by_cases h1 : (0 : Q) < b1
      · by_cases h2 : (0 : Q) < b2
        · -- both positive: q < a * (b1 + b2) = a * b1 + a * b2
          have hsum : a * b = a * b1 + a * b2 := by rw [hbb, Q.left_distrib]
          rw [hsum] at hqab
          have hdiff : (0 : Q) < (a * b1 + a * b2) + -q := by
            have := Q.add_lt_add_right hqab (-q); rwa [Q.add_right_neg] at this
          obtain ⟨d, hd0, hdd⟩ := Q.half_pos hdiff
          refine ⟨a * b1 + -d, a * b2 + -d,
            Or.inr ⟨a, b1, ha, hb1, ha0, h1, ?_⟩,
            Or.inr ⟨a, b2, ha, hb2, ha0, h2, ?_⟩, ?_⟩
          · have := Q.add_lt_add_right (Q.neg_lt_neg hd0) (a * b1)
            have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
            rwa [h0, Q.zero_add, Q.add_comm] at this
          · have := Q.add_lt_add_right (Q.neg_lt_neg hd0) (a * b2)
            have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
            rwa [h0, Q.zero_add, Q.add_comm] at this
          · have hneg : -(d + d) = -d + -d := by
              have h0 : (d + d) + (-d + -d) = 0 := by
                rw [Q.add_assoc, ← Q.add_assoc d (-d), Q.add_right_neg, Q.zero_add, Q.add_right_neg]
              have h3 := congrArg (fun z => -(d + d) + z) h0
              rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h3; exact h3.symm
            have he1 : (a * b1 + -d) + (a * b2 + -d) = (a * b1 + a * b2) + -(d + d) := by
              rw [hneg, Q.add_assoc, ← Q.add_assoc (-d) (a * b2) (-d), Q.add_comm (-d) (a * b2),
                  Q.add_assoc (a * b2) (-d) (-d), ← Q.add_assoc]
            rw [he1, hdd]
            have he2 : -((a * b1 + a * b2) + -q) = -(a * b1 + a * b2) + q := by
              have h0 : ((a * b1 + a * b2) + -q) + (-(a * b1 + a * b2) + q) = 0 := by
                rw [Q.add_assoc, ← Q.add_assoc (-q), Q.add_comm (-q),
                    Q.add_assoc (-(a * b1 + a * b2)) (-q) q, Q.add_left_neg, Q.add_zero, Q.add_right_neg]
              have h3 := congrArg (fun z => -((a * b1 + a * b2) + -q) + z) h0
              rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h3; exact h3.symm
            rw [he2, ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
        · -- b2 ≤ 0, so b = b1 + b2 ≤ b1, hence q < a * b ≤ a * b1
          have hb2le : b2 ≤ 0 := Q.not_lt.mp h2
          have hble : b ≤ b1 := by
            rw [hbb]; have := Q.add_le_add_right hb2le b1; rwa [Q.zero_add, Q.add_comm] at this
          have hqab1 : q < a * b1 := by
            by_cases heq : b = b1
            · rwa [← heq]
            · exact Q.lt_trans hqab (Q.mul_lt_mul_of_pos_left
                ((Q.lt_iff_le_not_le b b1).mpr ⟨hble, fun h => heq (Q.le_antisymm hble h)⟩) ha0)
          obtain ⟨m, hqm, hmab1⟩ := Q.exists_between hqab1
          refine ⟨m, q + -m, Or.inr ⟨a, b1, ha, hb1, ha0, h1, hmab1⟩, Or.inl ?_, ?_⟩
          · have := Q.add_lt_add_right hqm (-m); rwa [Q.add_right_neg] at this
          · rw [Q.add_comm q (-m), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
      · -- b1 ≤ 0, so b2 = b - b1 ≥ b > 0, hence q < a * b ≤ a * b2
        have hb1le : b1 ≤ 0 := Q.not_lt.mp h1
        have hble : b ≤ b2 := by
          rw [hbb]; have := Q.add_le_add_right hb1le b2; rwa [Q.zero_add] at this
        have hb2pos : (0 : Q) < b2 := Q.lt_of_lt_of_le hb0 hble
        have hqab2 : q < a * b2 := by
          by_cases heq : b = b2
          · rwa [← heq]
          · exact Q.lt_trans hqab (Q.mul_lt_mul_of_pos_left
              ((Q.lt_iff_le_not_le b b2).mpr ⟨hble, fun h => heq (Q.le_antisymm hble h)⟩) ha0)
        obtain ⟨m, hqm, hmab2⟩ := Q.exists_between hqab2
        refine ⟨q + -m, m, Or.inl ?_, Or.inr ⟨a, b2, ha, hb2, ha0, hb2pos, hmab2⟩, ?_⟩
        · have := Q.add_lt_add_right hqm (-m); rwa [Q.add_right_neg] at this
        · rw [Q.add_assoc, Q.add_left_neg, Q.add_zero]
  · intro q ⟨q1, q2, hq1, hq2, hqq⟩
    cases hq1 with
    | inl h1neg =>
      cases hq2 with
      | inl h2neg =>
        refine Or.inl ?_
        rw [hqq]; have := Q.add_lt_add h1neg h2neg; rwa [Q.add_zero] at this
      | inr h_inr =>
        obtain ⟨a, b2, ha, hb2, ha0, hb20, hq2ab⟩ := h_inr
        -- q = q1 + q2 < q2 < a * b2; pick b1 < 0 in x.cut close enough to 0!
        have hdiff : (0 : Q) < a * b2 + -q := by
          have hqq2 : q < q2 := by
            rw [hqq]; have := Q.add_lt_add_right h1neg q2; rwa [Q.zero_add] at this
          have := Q.add_lt_add_right (Q.lt_trans hqq2 hq2ab) (-q); rwa [Q.add_right_neg] at this
        -- Choose negative b1 in x.cut with -b1 < min(b2, (a * b2 - q) * a⁻¹)
        let e1 : Q := (a * b2 + -q) * Q.inv a
        have he1 : (0 : Q) < e1 := Q.mul_pos hdiff (Q.inv_pos ha0)
        let e : Q := if e1 < b2 then e1 else b2
        have he : (0 : Q) < e := by dsimp only [e]; split <;> assumption
        obtain ⟨d, hd0, hdd⟩ := Q.half_pos he
        have hd_lt_e : d < e := by have := Q.add_lt_add_right hd0 d; rwa [Q.zero_add, hdd] at this
        have hnegd : -d < 0 := by
          have := Q.neg_lt_neg hd0
          have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
          rwa [h0] at this
        have hxb1 : x.cut (-d) := hx (-d) hnegd
        have hsum_pos : (0 : Q) < -d + b2 := by
          have hdb2 : d < b2 := by
            dsimp only [e] at hd_lt_e; split at hd_lt_e
            · exact Q.lt_trans hd_lt_e ‹_›
            · exact hd_lt_e
          have := Q.add_lt_add_right hdb2 (-d); rwa [Q.add_right_neg, Q.add_comm] at this
        have hqlt : q < a * (-d + b2) := by
          have hde1 : d < e1 := by
            dsimp only [e] at hd_lt_e; split at hd_lt_e
            · exact hd_lt_e
            · exact Q.lt_of_lt_of_le hd_lt_e (Q.not_lt.mp ‹_›)
          have h1 := Q.mul_lt_mul_of_pos_left hde1 ha0
          dsimp only [e1] at h1
          rw [Q.mul_comm a ((a * b2 + -q) * Q.inv a), Q.mul_assoc, Q.mul_comm (Q.inv a) a,
              Q.mul_inv_cancel (Q.ne_of_lt ha0).symm, Q.mul_one] at h1
          have hneg : a * (-d) = -(a * d) := by
            have h0 : a * d + a * (-d) = 0 := by rw [← Q.left_distrib, Q.add_right_neg, Q.mul_zero]
            have h3 := congrArg (fun z => -(a * d) + z) h0
            rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h3; exact h3
          rw [Q.left_distrib, hneg]
          have h2 := Q.add_lt_add_right h1 (q + -(a * d))
          have eL : a * d + (q + -(a * d)) = q := by
            rw [Q.add_comm q (-(a * d)), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
          have eR : (a * b2 + -q) + (q + -(a * d)) = -(a * d) + a * b2 := by
            rw [Q.add_assoc, ← Q.add_assoc (-q) q (-(a * d)), Q.add_left_neg, Q.zero_add, Q.add_comm]
          rwa [eL, eR] at h2
        exact Or.inr ⟨a, -d + b2, ha, ⟨-d, b2, hxb1, hb2, rfl⟩, ha0, hsum_pos, hqlt⟩
    | inr h_inr =>
      obtain ⟨a1, b1, ha1, hb1, ha10, hb10, hq1ab⟩ := h_inr
      cases hq2 with
      | inl h2neg =>
        -- Symmetric to the previous case
        have hdiff : (0 : Q) < a1 * b1 + -q := by
          have hqq1 : q < q1 := by
            rw [hqq]; have := Q.add_lt_add_right h2neg q1; rwa [Q.zero_add, Q.add_comm] at this
          have := Q.add_lt_add_right (Q.lt_trans hqq1 hq1ab) (-q); rwa [Q.add_right_neg] at this
        let e1 : Q := (a1 * b1 + -q) * Q.inv a1
        have he1 : (0 : Q) < e1 := Q.mul_pos hdiff (Q.inv_pos ha10)
        let e : Q := if e1 < b1 then e1 else b1
        have he : (0 : Q) < e := by dsimp only [e]; split <;> assumption
        obtain ⟨d, hd0, hdd⟩ := Q.half_pos he
        have hd_lt_e : d < e := by have := Q.add_lt_add_right hd0 d; rwa [Q.zero_add, hdd] at this
        have hnegd : -d < 0 := by
          have := Q.neg_lt_neg hd0
          have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
          rwa [h0] at this
        have hyb2 : y.cut (-d) := hy (-d) hnegd
        have hsum_pos : (0 : Q) < b1 + -d := by
          have hdb1 : d < b1 := by
            dsimp only [e] at hd_lt_e; split at hd_lt_e
            · exact Q.lt_trans hd_lt_e ‹_›
            · exact hd_lt_e
          have := Q.add_lt_add_right hdb1 (-d); rwa [Q.add_right_neg] at this
        have hqlt : q < a1 * (b1 + -d) := by
          have hde1 : d < e1 := by
            dsimp only [e] at hd_lt_e; split at hd_lt_e
            · exact hd_lt_e
            · exact Q.lt_of_lt_of_le hd_lt_e (Q.not_lt.mp ‹_›)
          have h1 := Q.mul_lt_mul_of_pos_left hde1 ha10
          dsimp only [e1] at h1
          rw [Q.mul_comm a1 ((a1 * b1 + -q) * Q.inv a1), Q.mul_assoc, Q.mul_comm (Q.inv a1) a1,
              Q.mul_inv_cancel (Q.ne_of_lt ha10).symm, Q.mul_one] at h1
          have hneg : a1 * (-d) = -(a1 * d) := by
            have h0 : a1 * d + a1 * (-d) = 0 := by rw [← Q.left_distrib, Q.add_right_neg, Q.mul_zero]
            have h3 := congrArg (fun z => -(a1 * d) + z) h0
            rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h3; exact h3
          rw [Q.left_distrib, hneg]
          have h2 := Q.add_lt_add_right h1 (q + -(a1 * d))
          have eL : a1 * d + (q + -(a1 * d)) = q := by
            rw [Q.add_comm q (-(a1 * d)), ← Q.add_assoc, Q.add_right_neg, Q.zero_add]
          have eR : (a1 * b1 + -q) + (q + -(a1 * d)) = a1 * b1 + -(a1 * d) := by
            rw [Q.add_assoc, ← Q.add_assoc (-q) q (-(a1 * d)), Q.add_left_neg, Q.zero_add]
          rwa [eL, eR] at h2
        exact Or.inr ⟨a1, b1 + -d, ha1, ⟨b1, -d, hb1, hyb2, rfl⟩, ha10, hsum_pos, hqlt⟩
      | inr h_inr =>
        obtain ⟨a2, b2, ha2, hb2, ha20, hb20, hq2ab⟩ := h_inr
        let a : Q := if a1 ≤ a2 then a2 else a1
        have ha : t.cut a := by dsimp only [a]; split <;> assumption
        have ha0 : (0 : Q) < a := by dsimp only [a]; split <;> assumption
        have ha1a : a1 ≤ a := by
          dsimp only [a]; split
          · assumption
          · exact Q.le_refl a1
        have ha2a : a2 ≤ a := by
          dsimp only [a]; split
          · exact Q.le_refl a2
          · exact (Q.lt_iff_le_not_le a2 a1 |>.mp (Q.not_le.mp ‹_›)).1
        have h1 : a1 * b1 ≤ a * b1 := by
          by_cases heq : a1 = a
          · rw [heq]; exact Q.le_refl _
          · exact (Q.lt_iff_le_not_le _ _ |>.mp (Q.mul_lt_mul_of_pos_right
              ((Q.lt_iff_le_not_le a1 a).mpr ⟨ha1a, fun h => heq (Q.le_antisymm ha1a h)⟩) hb10)).1
        have h2 : a2 * b2 ≤ a * b2 := by
          by_cases heq : a2 = a
          · rw [heq]; exact Q.le_refl _
          · exact (Q.lt_iff_le_not_le _ _ |>.mp (Q.mul_lt_mul_of_pos_right
              ((Q.lt_iff_le_not_le a2 a).mpr ⟨ha2a, fun h => heq (Q.le_antisymm ha2a h)⟩) hb20)).1
        have hsum : q < a * (b1 + b2) := by
          rw [hqq, Q.left_distrib]
          exact Q.add_lt_add (Q.lt_of_lt_of_le hq1ab h1) (Q.lt_of_lt_of_le hq2ab h2)
        have hb12 : (0 : Q) < b1 + b2 := by
          have := Q.add_lt_add hb10 hb20; rwa [Q.add_zero] at this
        exact Or.inr ⟨a, b1 + b2, ha, ⟨b1, b2, hb1, hb2, rfl⟩, ha0, hb12, hsum⟩

theorem R.mulNN_right_distrib {s t x : R} (hs : (0 : R) ≤ s) (ht : (0 : R) ≤ t) (hx : (0 : R) ≤ x) :
    R.mulNN (s + t) x = R.mulNN s x + R.mulNN t x := by
  rw [R.mulNN_comm, R.mulNN_left_distrib hx hs ht, R.mulNN_comm x s, R.mulNN_comm x t]

theorem R.mulNN_assoc (x y z : R) :
    R.mulNN (R.mulNN x y) z = R.mulNN x (R.mulNN y z) := by
  apply R.ext; intro q; constructor
  · intro h; cases h with
    | inl h0 => exact Or.inl h0
    | inr h_inr =>
      obtain ⟨ab, c, hab, hc, hab0, hc0, hq⟩ := h_inr
      cases hab with
      | inl hneg => exact absurd hneg (Q.not_lt.mpr (Q.lt_iff_le_not_le 0 ab |>.mp hab0).1)
      | inr h_inr =>
        obtain ⟨a, b, ha, hb, ha0, hb0, hab_lt⟩ := h_inr
        have hbc0 : (0 : Q) < b * c := Q.mul_pos hb0 hc0
        obtain ⟨bc, hbc_lt, hbc_gt⟩ := Q.exists_between (Q.mul_lt_mul_of_pos_right hab_lt hc0)
        -- simpler: ab * c < a * (b * c), pick bc ∈ (0, b*c) with q < a * bc
        have hqabc : q < a * (b * c) := by
          rw [← Q.mul_assoc]; exact Q.lt_trans hq (Q.mul_lt_mul_of_pos_right hab_lt hc0)
        have hqa_lt : q * Q.inv a < b * c := by
          have := Q.mul_lt_mul_of_pos_right hqabc (Q.inv_pos ha0)
          rwa [Q.mul_comm a (b * c), Q.mul_assoc, Q.mul_inv_cancel (Q.ne_of_lt ha0).symm, Q.mul_one] at this
        let lo : Q := if (0 : Q) < q * Q.inv a then q * Q.inv a else 0
        have hlo_lt : lo < b * c := by
          dsimp only [lo]; split
          · exact hqa_lt
          · exact hbc0
        obtain ⟨u, hlou, hubc⟩ := Q.exists_between hlo_lt
        have hu0 : (0 : Q) < u := by
          dsimp only [lo] at hlou; split at hlou
          · exact Q.lt_trans ‹_› hlou
          · exact hlou
        have hqau : q < a * u := by
          have hqau' : q * Q.inv a < u := by
            dsimp only [lo] at hlou; split at hlou
            · exact hlou
            · exact Q.lt_of_le_of_lt (Q.not_lt.mp ‹_›) hlou
          have := Q.mul_lt_mul_of_pos_right hqau' ha0
          rwa [Q.mul_assoc, Q.mul_comm (Q.inv a) a, Q.mul_inv_cancel (Q.ne_of_lt ha0).symm,
               Q.mul_one, Q.mul_comm u a] at this
        exact Or.inr ⟨a, u, ha, Or.inr ⟨b, c, hb, hc, hb0, hc0, hubc⟩, ha0, hu0, hqau⟩
  · intro h; cases h with
    | inl h0 => exact Or.inl h0
    | inr h_inr =>
      obtain ⟨a, bc, ha, hbc, ha0, hbc0, hq⟩ := h_inr
      cases hbc with
      | inl hneg => exact absurd hneg (Q.not_lt.mpr (Q.lt_iff_le_not_le 0 bc |>.mp hbc0).1)
      | inr h_inr =>
        obtain ⟨b, c, hb, hc, hb0, hc0, hbc_lt⟩ := h_inr
        have hab0 : (0 : Q) < a * b := Q.mul_pos ha0 hb0
        have hqabc : q < (a * b) * c := by
          rw [Q.mul_assoc]; exact Q.lt_trans hq (Q.mul_lt_mul_of_pos_left hbc_lt ha0)
        have hqc_lt : q * Q.inv c < a * b := by
          have := Q.mul_lt_mul_of_pos_right hqabc (Q.inv_pos hc0)
          rwa [Q.mul_assoc, Q.mul_inv_cancel (Q.ne_of_lt hc0).symm, Q.mul_one] at this
        let lo : Q := if (0 : Q) < q * Q.inv c then q * Q.inv c else 0
        have hlo_lt : lo < a * b := by
          dsimp only [lo]; split
          · exact hqc_lt
          · exact hab0
        obtain ⟨u, hlou, huab⟩ := Q.exists_between hlo_lt
        have hu0 : (0 : Q) < u := by
          dsimp only [lo] at hlou; split at hlou
          · exact Q.lt_trans ‹_› hlou
          · exact hlou
        have hquc : q < u * c := by
          have hquc' : q * Q.inv c < u := by
            dsimp only [lo] at hlou; split at hlou
            · exact hlou
            · exact Q.lt_of_le_of_lt (Q.not_lt.mp ‹_›) hlou
          have := Q.mul_lt_mul_of_pos_right hquc' hc0
          rwa [Q.mul_assoc, Q.mul_comm (Q.inv c) c, Q.mul_inv_cancel (Q.ne_of_lt hc0).symm, Q.mul_one] at this
        exact Or.inr ⟨u, c, Or.inr ⟨a, b, ha, hb, ha0, hb0, huab⟩, hc, hu0, hc0, hquc⟩

theorem R.mulNN_ofQ {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) :
    R.mulNN (R.ofQ a) (R.ofQ b) = R.ofQ (a * b) := by
  apply R.ext; intro q; constructor
  · intro h; cases h with
    | inl h0 =>
      change q < a * b
      have hab : (0 : Q) ≤ a * b := by
        by_cases ha0 : a = 0
        · rw [ha0, Q.zero_mul]; exact Q.le_refl 0
        · by_cases hb0 : b = 0
          · rw [hb0, Q.mul_zero]; exact Q.le_refl 0
          · have ha' : (0 : Q) < a := (Q.lt_iff_le_not_le 0 a).mpr ⟨ha, fun h => ha0 (Q.le_antisymm h ha)⟩
            have hb' : (0 : Q) < b := (Q.lt_iff_le_not_le 0 b).mpr ⟨hb, fun h => hb0 (Q.le_antisymm h hb)⟩
            exact (Q.lt_iff_le_not_le _ _ |>.mp (Q.mul_pos ha' hb')).1
      exact Q.lt_of_lt_of_le h0 hab
    | inr h_inr =>
      obtain ⟨a', b', ha', hb', ha'0, hb'0, hq⟩ := h_inr
      change q < a * b
      have ha_pos : (0 : Q) < a := Q.lt_trans ha'0 ha'
      exact Q.lt_trans hq (Q.lt_trans (Q.mul_lt_mul_of_pos_right ha' hb'0) (Q.mul_lt_mul_of_pos_left hb' ha_pos))
  · intro hqab
    change q < a * b at hqab
    by_cases h0 : q < 0
    · exact Or.inl h0
    · have hq0 : (0 : Q) ≤ q := Q.not_lt.mp h0
      have hab_pos : (0 : Q) < a * b := Q.lt_of_le_of_lt hq0 hqab
      have ha_pos : (0 : Q) < a := by
        apply Classical.byContradiction; intro h
        have ha0 : a = 0 := Q.le_antisymm (Q.not_lt.mp h) ha
        rw [ha0, Q.zero_mul] at hab_pos; exact Q.lt_irrefl 0 hab_pos
      have hb_pos : (0 : Q) < b := by
        apply Classical.byContradiction; intro h
        have hb0 : b = 0 := Q.le_antisymm (Q.not_lt.mp h) hb
        rw [hb0, Q.mul_zero] at hab_pos; exact Q.lt_irrefl 0 hab_pos
      -- pick b' ∈ (0, b) with q < a * b', then a' ∈ (0, a) with q < a' * b'
      have hqa : q * Q.inv a < b := by
        have := Q.mul_lt_mul_of_pos_right hqab (Q.inv_pos ha_pos)
        rwa [Q.mul_comm a b, Q.mul_assoc, Q.mul_inv_cancel (Q.ne_of_lt ha_pos).symm, Q.mul_one] at this
      let lob : Q := if (0 : Q) < q * Q.inv a then q * Q.inv a else 0
      have hlob : lob < b := by dsimp only [lob]; split <;> assumption
      obtain ⟨b', hlob', hb'b⟩ := Q.exists_between hlob
      have hb'0 : (0 : Q) < b' := by
        dsimp only [lob] at hlob'; split at hlob'
        · exact Q.lt_trans ‹_› hlob'
        · exact hlob'
      have hqb' : q * Q.inv b' < a := by
        have h1 : q * Q.inv a < b' := by
          dsimp only [lob] at hlob'; split at hlob'
          · exact hlob'
          · exact Q.lt_of_le_of_lt (Q.not_lt.mp ‹_›) hlob'
        have h2 := Q.mul_lt_mul_of_pos_right h1 ha_pos
        rw [Q.mul_assoc, Q.mul_comm (Q.inv a) a, Q.mul_inv_cancel (Q.ne_of_lt ha_pos).symm, Q.mul_one] at h2
        have h3 := Q.mul_lt_mul_of_pos_right h2 (Q.inv_pos hb'0)
        rwa [Q.mul_comm b' a, Q.mul_assoc, Q.mul_inv_cancel (Q.ne_of_lt hb'0).symm, Q.mul_one] at h3
      let loa : Q := if (0 : Q) < q * Q.inv b' then q * Q.inv b' else 0
      have hloa : loa < a := by dsimp only [loa]; split <;> assumption
      obtain ⟨a', hloa', ha'a⟩ := Q.exists_between hloa
      have ha'0 : (0 : Q) < a' := by
        dsimp only [loa] at hloa'; split at hloa'
        · exact Q.lt_trans ‹_› hloa'
        · exact hloa'
      have hqab' : q < a' * b' := by
        have h1 : q * Q.inv b' < a' := by
          dsimp only [loa] at hloa'; split at hloa'
          · exact hloa'
          · exact Q.lt_of_le_of_lt (Q.not_lt.mp ‹_›) hloa'
        have h2 := Q.mul_lt_mul_of_pos_right h1 hb'0
        rwa [Q.mul_assoc, Q.mul_comm (Q.inv b') b', Q.mul_inv_cancel (Q.ne_of_lt hb'0).symm, Q.mul_one] at h2
      exact Or.inr ⟨a', b', ha'a, hb'b, ha'0, hb'0, hqab'⟩

theorem R.ofQ_add (a b : Q) : R.ofQ a + R.ofQ b = R.ofQ (a + b) := by
  apply R.ext; intro q; constructor
  · intro ⟨a', b', ha', hb', hq⟩; change q < a + b; rw [hq]; exact Q.add_lt_add ha' hb'
  · intro hq; change q < a + b at hq
    have hdiff : (0 : Q) < a + b + -q := by
      have := Q.add_lt_add_right hq (-q); rwa [Q.add_right_neg] at this
    obtain ⟨d, hd0, hdd⟩ := Q.half_pos hdiff
    refine ⟨a + -d, b + -d, ?_, ?_, ?_⟩
    · change a + -d < a
      have := Q.add_lt_add_right (Q.neg_lt_neg hd0) a
      have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
      rwa [h0, Q.zero_add, Q.add_comm] at this
    · change b + -d < b
      have := Q.add_lt_add_right (Q.neg_lt_neg hd0) b
      have h0 : -(0 : Q) = 0 := by have := Q.add_right_neg (0 : Q); rwa [Q.zero_add] at this
      rwa [h0, Q.zero_add, Q.add_comm] at this
    · have hneg : -(d + d) = -d + -d := by
        have h0 : (d + d) + (-d + -d) = 0 := by
          rw [Q.add_assoc, ← Q.add_assoc d (-d), Q.add_right_neg, Q.zero_add, Q.add_right_neg]
        have h3 := congrArg (fun z => -(d + d) + z) h0
        rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h3; exact h3.symm
      have he1 : (a + -d) + (b + -d) = (a + b) + -(d + d) := by
        rw [hneg, Q.add_assoc, ← Q.add_assoc (-d) b (-d), Q.add_comm (-d) b,
            Q.add_assoc b (-d) (-d), ← Q.add_assoc]
      rw [he1, hdd]
      have he2 : -(a + b + -q) = -(a + b) + q := by
        have h0 : (a + b + -q) + (-(a + b) + q) = 0 := by
          rw [Q.add_assoc, ← Q.add_assoc (-q), Q.add_comm (-q),
              Q.add_assoc (-(a + b)) (-q) q, Q.add_left_neg, Q.add_zero, Q.add_right_neg]
        have h3 := congrArg (fun z => -(a + b + -q) + z) h0
        rw [← Q.add_assoc, Q.add_left_neg, Q.zero_add, Q.add_zero] at h3; exact h3.symm
      rw [he2, ← Q.add_assoc, Q.add_right_neg, Q.zero_add]

theorem R.ofQ_neg (a : Q) : -R.ofQ a = R.ofQ (-a) := by
  have h : R.ofQ a + R.ofQ (-a) = 0 := by rw [R.ofQ_add, Q.add_right_neg]; rfl
  have h2 := congrArg (fun z => -R.ofQ a + z) h
  rw [← R.add_assoc, R.add_left_neg, R.zero_add, R.add_zero] at h2
  exact h2.symm

theorem R.mulNN_sub {t x y : R} (ht : (0 : R) ≤ t) (hy : (0 : R) ≤ y) (hyx : y ≤ x) :
    R.mulNN t (x - y) = R.mulNN t x - R.mulNN t y := by
  have hxy : (0 : R) ≤ x - y := R.sub_nonneg.mpr hyx
  have hsum : R.mulNN t (x - y) + R.mulNN t y = R.mulNN t x := by
    rw [← R.mulNN_left_distrib ht hxy hy]
    congr 1; change x + -y + y = x; rw [R.add_assoc, R.add_left_neg, R.add_zero]
  have h2 := congrArg (fun z => z + -R.mulNN t y) hsum
  rw [R.add_assoc, R.add_right_neg, R.add_zero] at h2
  exact h2

theorem R.exists_mulNN_lt {a e : R} (_ha : (0 : R) ≤ a) (he : (0 : R) < e) :
    ∃ d : R, (0 : R) < d ∧ R.mulNN a d < e := by
  obtain ⟨qa, hqa⟩ := a.bounded
  let A : Q := if (0 : Q) < qa then qa else 1
  have hA_pos : (0 : Q) < A := by
    dsimp only [A]; split
    · assumption
    · exact Q.zero_lt_one
  have haA : a ≤ R.ofQ A := by
    intro q hq; change q < A
    dsimp only [A]; split
    · exact R.cut_of_not_cut hq hqa
    · have hlt := R.cut_of_not_cut hq hqa
      have hle : qa ≤ 0 := Q.not_lt.mp ‹_›
      exact Q.lt_trans (Q.lt_of_lt_of_le hlt hle) Q.zero_lt_one
  obtain ⟨qe, hqe0, hqee⟩ := R.exists_rat_between he
  have hqe_pos : (0 : Q) < qe := R.ofQ_lt_ofQ.mp hqe0
  let dQ : Q := qe * Q.inv A
  have hdQ_pos : (0 : Q) < dQ := Q.mul_pos hqe_pos (Q.inv_pos hA_pos)
  refine ⟨R.ofQ dQ, R.ofQ_lt_ofQ.mpr hdQ_pos, ?_⟩
  have h1 : R.mulNN a (R.ofQ dQ) ≤ R.mulNN (R.ofQ A) (R.ofQ dQ) :=
    R.mulNN_le_mulNN haA (R.le_refl _)
  rw [R.mulNN_ofQ (Q.lt_iff_le_not_le 0 A |>.mp hA_pos).1 (Q.lt_iff_le_not_le 0 dQ |>.mp hdQ_pos).1] at h1
  have hAd : A * dQ = qe := by
    dsimp only [dQ]
    rw [Q.mul_comm A (qe * Q.inv A), Q.mul_assoc, Q.mul_comm (Q.inv A) A,
        Q.mul_inv_cancel (Q.ne_of_lt hA_pos).symm, Q.mul_one]
  rw [hAd] at h1
  exact R.lt_of_le_of_lt h1 hqee

/-! ## Section 3: Abstract Hausdorff Topological Lattice-Ordered Group (TLGroup) -/

/-- A Hausdorff topological lattice-ordered group (t\ell-group):
a group equipped with a compatible lattice order and a Hausdorff topology
such that group multiplication, inversion, lattice join, and lattice meet
are all continuous (with respect to the product topology for binary operations). -/
structure TLGroup (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  le : G → G → Prop
  sup : G → G → G
  inf : G → G → G
  -- Group axioms
  mul_assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : G, mul one x = x
  mul_one : ∀ x : G, mul x one = x
  mul_left_inv : ∀ x : G, mul (inv x) x = one
  mul_right_inv : ∀ x : G, mul x (inv x) = one
  -- Partial order axioms
  le_refl : ∀ x : G, le x x
  le_antisymm : ∀ x y : G, le x y → le y x → x = y
  le_trans : ∀ x y z : G, le x y → le y z → le x z
  -- Lattice axioms
  le_sup_left : ∀ x y : G, le x (sup x y)
  le_sup_right : ∀ x y : G, le y (sup x y)
  sup_le : ∀ x y z : G, le x z → le y z → le (sup x y) z
  inf_le_left : ∀ x y : G, le (inf x y) x
  inf_le_right : ∀ x y : G, le (inf x y) y
  le_inf : ∀ x y z : G, le z x → le z y → le z (inf x y)
  -- Translation invariance of the lattice order
  mul_le_mul_left : ∀ x y z : G, le x y → le (mul z x) (mul z y)
  mul_le_mul_right : ∀ x y z : G, le x y → le (mul x z) (mul y z)
  -- Topology axioms
  IsOpen : (G → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_empty : IsOpen (fun _ => False)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ F : (G → Prop) → Prop, (∀ U, F U → IsOpen U) →
    IsOpen (fun x => ∃ U, F U ∧ U x)
  -- Hausdorff (T2) separation
  t2 : ∀ x y : G, x ≠ y → ∃ U V, IsOpen U ∧ IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬(U z ∧ V z)
  -- Continuity of group and lattice operations
  continuous_mul : ∀ W, IsOpen W → ∀ x y, W (mul x y) →
    ∃ U V, IsOpen U ∧ IsOpen V ∧ U x ∧ V y ∧ ∀ x' y', U x' → V y' → W (mul x' y')
  continuous_inv : ∀ W, IsOpen W → IsOpen (fun x => W (inv x))
  continuous_sup : ∀ W, IsOpen W → ∀ x y, W (sup x y) →
    ∃ U V, IsOpen U ∧ IsOpen V ∧ U x ∧ V y ∧ ∀ x' y', U x' → V y' → W (sup x' y')
  continuous_inf : ∀ W, IsOpen W → ∀ x y, W (inf x y) →
    ∃ U V, IsOpen U ∧ IsOpen V ∧ U x ∧ V y ∧ ∀ x' y', U x' → V y' → W (inf x' y')

/-- Natural-number powers in a TLGroup. -/
def TLGroup.npow {G : Type} (S : TLGroup G) (a : G) : Nat → G
  | 0 => S.one
  | n + 1 => S.mul a (S.npow a n)

/-- Integer powers in a TLGroup. -/
def TLGroup.zpow {G : Type} (S : TLGroup G) (a : G) : Int → G
  | Int.ofNat n => S.npow a n
  | Int.negSucc n => S.inv (S.npow a (n + 1))

/-- Topological connectedness: no partition into two disjoint nonempty open sets. -/
def TLGroup.IsConnected {G : Type} (S : TLGroup G) : Prop :=
  ∀ U V : G → Prop,
    S.IsOpen U → S.IsOpen V →
    (∀ x, U x ∨ V x) →
    (∀ x, ¬(U x ∧ V x)) →
    (∃ x, U x) →
    (∃ x, V x) →
    False

/-- Strict order on a TLGroup. -/
def TLGroup.lt {G : Type} (S : TLGroup G) (x y : G) : Prop :=
  S.le x y ∧ x ≠ y

/-- Standard two-sided archimedean property for l-groups:
if a^k <= b for all integers k, then a = 1. -/
def TLGroup.IsArchimedean {G : Type} (S : TLGroup G) : Prop :=
  ∀ a b : G, (∀ k : Int, S.le (S.zpow a k) b) → a = S.one

/-- Positive-cone archimedean property for l-groups:
if 1 < a and 1 < b, then there exists n : Nat with ¬(a^n <= b). -/
def TLGroup.IsArchimedeanPos {G : Type} (S : TLGroup G) : Prop :=
  ∀ a b : G, S.lt S.one a → S.lt S.one b → ∃ n : Nat, ¬ S.le (S.npow a n) b

/-! ## Section 4: Unit Interval [0, 1], Connectedness, and IVT -/

structure I01 where
  val : R
  ge0 : (0 : R) ≤ val
  le1 : val ≤ 1

theorem I01.ext {x y : I01} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

def I01.zero : I01 := ⟨0, R.le_refl 0, R.le_of_lt R.zero_lt_one⟩
def I01.one : I01 := ⟨1, R.le_of_lt R.zero_lt_one, R.le_refl 1⟩

/-- Open sets in [0, 1] with the standard metric topology. -/
def I01.IsOpen (U : I01 → Prop) : Prop :=
  ∀ t : I01, U t → ∃ e : R, (0 : R) < e ∧ ∀ s : I01, R.abs (s.val - t.val) < e → U s

/-- Connectedness of the closed unit interval [0, 1]. -/
theorem I01.connected (U V : I01 → Prop)
    (hU : I01.IsOpen U) (hV : I01.IsOpen V)
    (hcov : ∀ t, U t ∨ V t) (hdisj : ∀ t, ¬(U t ∧ V t))
    (h0 : U I01.zero) (h1 : V I01.one) : False := by
  -- Let S = { r ∈ R | ∃ t : I01, t.val = r ∧ ∀ s : I01, s.val ≤ t.val → U s }
  let S : R → Prop := fun r => ∃ t : I01, t.val = r ∧ ∀ s : I01, s.val ≤ t.val → U s
  have hne : ∃ r, S r := ⟨0, I01.zero, rfl, fun s hs => by
    have : s = I01.zero := I01.ext (R.le_antisymm hs s.ge0)
    rwa [this]⟩
  have hbd : ∃ u, ∀ r, S r → r ≤ u := ⟨1, fun r ⟨t, ht, _⟩ => ht ▸ t.le1⟩
  let cR : R := R.sSup S hne hbd
  have hc0 : (0 : R) ≤ cR := R.le_sSup (hne := hne) (hbd := hbd)
    ⟨I01.zero, rfl, fun s hs => by
      have : s = I01.zero := I01.ext (R.le_antisymm hs s.ge0)
      rwa [this]⟩
  have hc1 : cR ≤ 1 := R.sSup_le (hne := hne) (hbd := hbd) (fun r ⟨t, ht, _⟩ => ht ▸ t.le1)
  let c : I01 := ⟨cR, hc0, hc1⟩
  cases hcov c with
  | inl hUc =>
    -- c ∈ U, so c < 1 (since 1 ∈ V), and a small neighborhood of c lies in U, contradicting c = sSup S
    have hc_lt1 : cR < 1 := by
      rw [R.lt_iff_le_not_le]; refine ⟨hc1, fun h1c => ?_⟩
      have heq : c = I01.one := I01.ext (R.le_antisymm hc1 h1c)
      exact hdisj I01.one ⟨heq ▸ hUc, h1⟩
    obtain ⟨e, he0, hball⟩ := hU c hUc
    -- Pick d > 0 with d < e and cR + d ≤ 1
    let e' : R := R.min e (1 - cR)
    have he'0 : (0 : R) < e' := by
      dsimp only [e']
      cases R.le_total e (1 - cR) with
      | inl hle => rw [R.min_eq_left hle]; exact he0
      | inr hle => rw [R.min_eq_right hle]; exact R.sub_pos.mpr hc_lt1
    obtain ⟨d, hd0, hdd⟩ := R.half_pos he'0
    have hd_lt_e' : d < e' := by
      have := R.add_lt_add_right hd0 d; rw [R.zero_add] at this; exact R.lt_trans this hdd
    have hd_lt_e : d < e := R.lt_of_lt_of_le hd_lt_e' (R.min_le_left _ _)
    have hd_lt_1c : d < 1 - cR := R.lt_of_lt_of_le hd_lt_e' (R.min_le_right _ _)
    have hcd_le1 : cR + d ≤ 1 := by
      have h := R.add_le_add_right (R.le_of_lt hd_lt_1c) cR
      rwa [show 1 - cR + cR = 1 by change 1 + -cR + cR = 1; rw [R.add_assoc, R.add_left_neg, R.add_zero],
           R.add_comm d cR] at h
    let c2 : I01 := ⟨cR + d, R.le_trans hc0 (by have := R.add_le_add_left (R.le_of_lt hd0) cR; rwa [R.add_zero] at this), hcd_le1⟩
    -- Show cR + d ∈ S, i.e., ∀ s ≤ cR + d, U s
    have hc2S : S (cR + d) := by
      refine ⟨c2, rfl, fun s hs => ?_⟩
      by_cases hsc : s.val ≤ cR - d
      · -- s.val < cR, so there is r ∈ S with s.val < r (otherwise cR - d is an upper bound of S)
        have hlt_c : cR - d < cR := by
          have := R.add_lt_add_left (R.neg_lt_neg hd0) cR
          rwa [R.neg_zero, R.add_zero] at this
        have hex : ∃ r, S r ∧ cR - d < r := by
          apply Classical.byContradiction; intro hno
          have hub : ∀ r, S r → r ≤ cR - d := fun r hr =>
            R.not_lt.mp (fun hgt => hno ⟨r, hr, hgt⟩)
          exact R.lt_irrefl cR (R.lt_of_le_of_lt (R.sSup_le hub) hlt_c)
        obtain ⟨r, ⟨t, ht, hUt⟩, hrgt⟩ := hex
        exact hUt s (R.le_trans hsc (R.le_of_lt (ht ▸ hrgt)))
      · -- s.val > cR - d and s.val ≤ cR + d, so |s.val - cR| ≤ d < e
        have hgt : cR - d < s.val := R.not_le.mp hsc
        have habs : R.abs (s.val - cR) < e := by
          rw [R.abs_lt]; constructor
          · have h1 := R.add_lt_add_right hgt (-cR)
            rw [show cR - d + -cR = -d by change cR + -d + -cR = -d; rw [R.add_comm cR (-d), R.add_assoc, R.add_right_neg, R.add_zero]] at h1
            exact R.lt_trans (R.neg_lt_neg hd_lt_e) h1
          · have h1 := R.add_le_add_right hs (-cR)
            rw [show cR + d + -cR = d by rw [R.add_comm cR d, R.add_assoc, R.add_right_neg, R.add_zero]] at h1
            exact R.lt_of_le_of_lt h1 hd_lt_e
        exact hball s habs
    have hle : cR + d ≤ cR := R.le_sSup (hne := hne) (hbd := hbd) hc2S
    have hgt : cR < cR + d := by have := R.add_lt_add_left hd0 cR; rwa [R.add_zero] at this
    exact R.lt_irrefl cR (R.lt_of_lt_of_le hgt hle)
  | inr hVc =>
    -- c ∈ V, so a neighborhood of c lies in V, hence no r ∈ S can be > cR - e
    obtain ⟨e, he0, hball⟩ := hV c hVc
    have hlt_c : cR - e < cR := by
      have := R.add_lt_add_left (R.neg_lt_neg he0) cR; rwa [R.neg_zero, R.add_zero] at this
    have hub : ∀ r, S r → r ≤ cR - e := by
      intro r ⟨t, ht, hUt⟩
      apply Classical.byContradiction; intro hnot
      have hgt : cR - e < r := R.not_le.mp hnot
      have hle_c : t.val ≤ cR := ht ▸ R.le_sSup (hne := hne) (hbd := hbd) ⟨t, ht, hUt⟩
      have habs : R.abs (t.val - cR) < e := by
        rw [R.abs_lt]; constructor
        · have h1 := R.add_lt_add_right (ht ▸ hgt) (-cR)
          rwa [show cR - e + -cR = -e by change cR + -e + -cR = -e; rw [R.add_comm cR (-e), R.add_assoc, R.add_right_neg, R.add_zero]] at h1
        · have h1 : t.val - cR ≤ 0 := by
            have := R.add_le_add_right hle_c (-cR); rwa [R.add_right_neg] at this
          exact R.lt_of_le_of_lt h1 he0
      exact hdisj t ⟨hUt t (R.le_refl _), hball t habs⟩
    exact R.lt_irrefl cR (R.lt_of_le_of_lt (R.sSup_le hub) hlt_c)

/-- Intermediate Value Theorem on [0, 1] for strictly increasing continuous functions
with f(0) = 0 and f(1) = 1. -/
theorem I01.ivt_surj (f : I01 → I01)
    (_hmono : ∀ x y : I01, x.val < y.val → (f x).val < (f y).val)
    (hcont : ∀ x : I01, ∀ e : R, (0 : R) < e →
      ∃ d : R, (0 : R) < d ∧ ∀ y : I01, R.abs (y.val - x.val) < d → R.abs ((f y).val - (f x).val) < e)
    (hf0 : f I01.zero = I01.zero) (hf1 : f I01.one = I01.one)
    (y : I01) : ∃ x : I01, f x = y := by
  let S : R → Prop := fun r => ∃ x : I01, x.val = r ∧ (f x).val ≤ y.val
  have hne : ∃ r, S r := ⟨0, I01.zero, rfl, by rw [hf0]; exact y.ge0⟩
  have hbd : ∃ u, ∀ r, S r → r ≤ u := ⟨1, fun r ⟨x, hx, _⟩ => hx ▸ x.le1⟩
  let cR : R := R.sSup S hne hbd
  have hc0 : (0 : R) ≤ cR := R.le_sSup (hne := hne) (hbd := hbd) ⟨I01.zero, rfl, by rw [hf0]; exact y.ge0⟩
  have hc1 : cR ≤ 1 := R.sSup_le (hne := hne) (hbd := hbd) (fun r ⟨x, hx, _⟩ => hx ▸ x.le1)
  let c : I01 := ⟨cR, hc0, hc1⟩
  refine ⟨c, I01.ext ?_⟩
  apply R.le_antisymm
  · -- Show (f c).val ≤ y.val
    apply Classical.byContradiction; intro hnot
    have hgt : y.val < (f c).val := R.not_le.mp hnot
    have he : (0 : R) < (f c).val - y.val := R.sub_pos.mpr hgt
    obtain ⟨d, hd0, hball⟩ := hcont c ((f c).val - y.val) he
    have hlt_c : cR - d < cR := by
      have := R.add_lt_add_left (R.neg_lt_neg hd0) cR; rwa [R.neg_zero, R.add_zero] at this
    have hex : ∃ r, S r ∧ cR - d < r := by
      apply Classical.byContradiction; intro hno
      have hub : ∀ r, S r → r ≤ cR - d := fun r hr => R.not_lt.mp (fun h => hno ⟨r, hr, h⟩)
      exact R.lt_irrefl cR (R.lt_of_le_of_lt (R.sSup_le hub) hlt_c)
    obtain ⟨r, ⟨x, hx, hfx⟩, hrgt⟩ := hex
    have hxc : x.val ≤ cR := hx ▸ R.le_sSup (hne := hne) (hbd := hbd) ⟨x, hx, hfx⟩
    have habs : R.abs (x.val - cR) < d := by
      rw [R.abs_lt]; constructor
      · have h1 := R.add_lt_add_right (hx ▸ hrgt) (-cR)
        rwa [show cR - d + -cR = -d by change cR + -d + -cR = -d; rw [R.add_comm cR (-d), R.add_assoc, R.add_right_neg, R.add_zero]] at h1
      · have h1 : x.val - cR ≤ 0 := by have := R.add_le_add_right hxc (-cR); rwa [R.add_right_neg] at this
        exact R.lt_of_le_of_lt h1 hd0
    have hfb := (R.abs_lt.mp (hball x habs)).1
    -- -(fc - y) < fx - fc  =>  y < fx, contradicting fx ≤ y
    have h1 := R.add_lt_add_right hfb (f c).val
    have eL : -((f c).val - y.val) + (f c).val = y.val := by
      change -((f c).val + -y.val) + (f c).val = y.val
      rw [R.neg_add, R.neg_neg, R.add_comm (-(f c).val) y.val, R.add_assoc, R.add_left_neg, R.add_zero]
    have eR : (f x).val - (f c).val + (f c).val = (f x).val := by
      change (f x).val + -(f c).val + (f c).val = (f x).val
      rw [R.add_assoc, R.add_left_neg, R.add_zero]
    rw [eL, eR] at h1
    exact R.lt_irrefl y.val (R.lt_of_lt_of_le h1 hfx)
  · -- Show y.val ≤ (f c).val
    apply Classical.byContradiction; intro hnot
    have hlt : (f c).val < y.val := R.not_le.mp hnot
    have hc_lt1 : cR < 1 := by
      rw [R.lt_iff_le_not_le]; refine ⟨hc1, fun h1c => ?_⟩
      have heq : c = I01.one := I01.ext (R.le_antisymm hc1 h1c)
      rw [heq, hf1] at hlt
      exact R.lt_irrefl 1 (R.lt_of_lt_of_le hlt y.le1)
    have he : (0 : R) < y.val - (f c).val := R.sub_pos.mpr hlt
    obtain ⟨d0, hd0, hball⟩ := hcont c (y.val - (f c).val) he
    let e' : R := R.min d0 (1 - cR)
    have he'0 : (0 : R) < e' := by
      dsimp only [e']
      cases R.le_total d0 (1 - cR) with
      | inl hle => rw [R.min_eq_left hle]; exact hd0
      | inr hle => rw [R.min_eq_right hle]; exact R.sub_pos.mpr hc_lt1
    obtain ⟨d, hd_pos, hdd⟩ := R.half_pos he'0
    have hd_lt_e' : d < e' := by
      have := R.add_lt_add_right hd_pos d; rw [R.zero_add] at this; exact R.lt_trans this hdd
    have hd_lt_d0 : d < d0 := R.lt_of_lt_of_le hd_lt_e' (R.min_le_left _ _)
    have hd_lt_1c : d < 1 - cR := R.lt_of_lt_of_le hd_lt_e' (R.min_le_right _ _)
    have hcd_le1 : cR + d ≤ 1 := by
      have h := R.add_le_add_right (R.le_of_lt hd_lt_1c) cR
      rwa [show 1 - cR + cR = 1 by change 1 + -cR + cR = 1; rw [R.add_assoc, R.add_left_neg, R.add_zero],
           R.add_comm d cR] at h
    let c2 : I01 := ⟨cR + d, R.le_trans hc0 (by have := R.add_le_add_left (R.le_of_lt hd_pos) cR; rwa [R.add_zero] at this), hcd_le1⟩
    have habs : R.abs (c2.val - cR) < d0 := by
      have hsub : c2.val - cR = d := by
        change cR + d + -cR = d; rw [R.add_comm cR d, R.add_assoc, R.add_right_neg, R.add_zero]
      rw [hsub, R.abs_lt]
      exact ⟨R.lt_trans (R.neg_lt_neg hd_lt_d0) (R.lt_trans (by have := R.neg_lt_neg hd_pos; rwa [R.neg_zero] at this) hd_pos), hd_lt_d0⟩
    have hfb := (R.abs_lt.mp (hball c2 habs)).2
    have hfc2_le : (f c2).val ≤ y.val := by
      have h1 := R.add_lt_add_right hfb (f c).val
      have eL : (f c2).val - (f c).val + (f c).val = (f c2).val := by
        change (f c2).val + -(f c).val + (f c).val = (f c2).val; rw [R.add_assoc, R.add_left_neg, R.add_zero]
      have eR : y.val - (f c).val + (f c).val = y.val := by
        change y.val + -(f c).val + (f c).val = y.val; rw [R.add_assoc, R.add_left_neg, R.add_zero]
      rw [eL, eR] at h1; exact R.le_of_lt h1
    have hle : cR + d ≤ cR := R.le_sSup (hne := hne) (hbd := hbd) ⟨c2, rfl, hfc2_le⟩
    have hgt : cR < cR + d := by have := R.add_lt_add_left hd_pos cR; rwa [R.add_zero] at this
    exact R.lt_irrefl cR (R.lt_of_lt_of_le hgt hle)

/-! ## Section 5: Homeo_+([0, 1]) as a Hausdorff Metric TLGroup -/

/-- Uniform continuity on [0, 1]. -/
def UnifCont (f : I01 → I01) : Prop :=
  ∀ e : R, (0 : R) < e → ∃ d : R, (0 : R) < d ∧
    ∀ x y : I01, R.abs (x.val - y.val) < d → R.abs ((f x).val - (f y).val) < e

/-- The group Homeo_+([0, 1]) of uniformly continuous strictly increasing
bijections of [0, 1] fixing 0 and 1 with uniformly continuous inverse. -/
structure Homeo01 where
  toFun : I01 → I01
  invFun : I01 → I01
  left_inv : ∀ x : I01, invFun (toFun x) = x
  right_inv : ∀ y : I01, toFun (invFun y) = y
  strict_mono : ∀ x y : I01, x.val < y.val → (toFun x).val < (toFun y).val
  map_zero : toFun I01.zero = I01.zero
  map_one : toFun I01.one = I01.one
  uc_to : UnifCont toFun
  uc_inv : UnifCont invFun

theorem Homeo01.ext {f g : Homeo01} (h : ∀ x : I01, f.toFun x = g.toFun x) : f = g := by
  have hto : f.toFun = g.toFun := funext h
  have hinv : f.invFun = g.invFun := by
    funext y
    have h1 := f.right_inv y
    rw [hto] at h1
    have h2 := congrArg g.invFun h1
    rw [g.left_inv] at h2
    exact h2
  cases f; cases g; cases hto; cases hinv; rfl

theorem Homeo01.mono (f : Homeo01) {x y : I01} (h : x.val ≤ y.val) : (f.toFun x).val ≤ (f.toFun y).val := by
  by_cases heq : x.val = y.val
  · rw [I01.ext heq]; exact R.le_refl _
  · exact R.le_of_lt (f.strict_mono x y ((R.lt_iff_le_not_le _ _).mpr ⟨h, fun h2 => heq (R.le_antisymm h h2)⟩))

theorem Homeo01.inv_strict_mono (f : Homeo01) {x y : I01} (h : x.val < y.val) :
    (f.invFun x).val < (f.invFun y).val := by
  apply Classical.byContradiction; intro hnot
  have hle : (f.invFun y).val ≤ (f.invFun x).val := R.not_lt.mp hnot
  have h2 := f.mono hle
  rw [f.right_inv y, f.right_inv x] at h2
  exact R.lt_irrefl _ (R.lt_of_lt_of_le h h2)

theorem Homeo01.inv_mono (f : Homeo01) {x y : I01} (h : x.val ≤ y.val) :
    (f.invFun x).val ≤ (f.invFun y).val := by
  by_cases heq : x.val = y.val
  · rw [I01.ext heq]; exact R.le_refl _
  · exact R.le_of_lt (f.inv_strict_mono ((R.lt_iff_le_not_le _ _).mpr ⟨h, fun h2 => heq (R.le_antisymm h h2)⟩))

theorem Homeo01.inv_map_zero (f : Homeo01) : f.invFun I01.zero = I01.zero := by
  have h := congrArg f.invFun f.map_zero; rw [f.left_inv] at h; exact h.symm

theorem Homeo01.inv_map_one (f : Homeo01) : f.invFun I01.one = I01.one := by
  have h := congrArg f.invFun f.map_one; rw [f.left_inv] at h; exact h.symm

theorem UnifCont.comp {f g : I01 → I01} (hf : UnifCont f) (hg : UnifCont g) :
    UnifCont (fun x => f (g x)) := by
  intro e he
  obtain ⟨d1, hd1, hf1⟩ := hf e he
  obtain ⟨d2, hd2, hg2⟩ := hg d1 hd1
  exact ⟨d2, hd2, fun x y hxy => hf1 (g x) (g y) (hg2 x y hxy)⟩

def Homeo01.one : Homeo01 where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  strict_mono := fun _ _ h => h
  map_zero := rfl
  map_one := rfl
  uc_to := fun e he => ⟨e, he, fun _ _ h => h⟩
  uc_inv := fun e he => ⟨e, he, fun _ _ h => h⟩

def Homeo01.mul (f g : Homeo01) : Homeo01 where
  toFun := fun x => f.toFun (g.toFun x)
  invFun := fun y => g.invFun (f.invFun y)
  left_inv := fun x => by rw [f.left_inv, g.left_inv]
  right_inv := fun y => by rw [g.right_inv, f.right_inv]
  strict_mono := fun x y h => f.strict_mono _ _ (g.strict_mono x y h)
  map_zero := by rw [g.map_zero, f.map_zero]
  map_one := by rw [g.map_one, f.map_one]
  uc_to := UnifCont.comp f.uc_to g.uc_to
  uc_inv := UnifCont.comp g.uc_inv f.uc_inv

def Homeo01.inv (f : Homeo01) : Homeo01 where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv
  strict_mono := fun _ _ h => f.inv_strict_mono h
  map_zero := f.inv_map_zero
  map_one := f.inv_map_one
  uc_to := f.uc_inv
  uc_inv := f.uc_to

def I01.max (x y : I01) : I01 :=
  ⟨R.max x.val y.val, R.le_trans x.ge0 (R.le_max_left _ _), R.max_le x.le1 y.le1⟩

def I01.min (x y : I01) : I01 :=
  ⟨R.min x.val y.val, R.le_min x.ge0 y.ge0, R.le_trans (R.min_le_left _ _) x.le1⟩

theorem UnifCont.max {f g : I01 → I01} (hf : UnifCont f) (hg : UnifCont g) :
    UnifCont (fun x => I01.max (f x) (g x)) := by
  intro e he
  obtain ⟨d1, hd1, hf1⟩ := hf e he
  obtain ⟨d2, hd2, hg2⟩ := hg e he
  let d : R := R.min d1 d2
  have hd : (0 : R) < d := by
    dsimp only [d]; cases R.le_total d1 d2 with
    | inl hle => rw [R.min_eq_left hle]; exact hd1
    | inr hle => rw [R.min_eq_right hle]; exact hd2
  refine ⟨d, hd, fun x y hxy => ?_⟩
  have h1 := hf1 x y (R.lt_of_lt_of_le hxy (R.min_le_left _ _))
  have h2 := hg2 x y (R.lt_of_lt_of_le hxy (R.min_le_right _ _))
  have h3 := R.abs_max_sub_max_le (f x).val (g x).val (f y).val (g y).val
  have h4 : R.max (R.abs ((f x).val - (f y).val)) (R.abs ((g x).val - (g y).val)) < e := by
    cases R.le_total (R.abs ((f x).val - (f y).val)) (R.abs ((g x).val - (g y).val)) with
    | inl hle => rwa [R.max_eq_right hle]
    | inr hle => rwa [R.max_eq_left hle]
  exact R.lt_of_le_of_lt h3 h4

theorem UnifCont.min {f g : I01 → I01} (hf : UnifCont f) (hg : UnifCont g) :
    UnifCont (fun x => I01.min (f x) (g x)) := by
  intro e he
  obtain ⟨d1, hd1, hf1⟩ := hf e he
  obtain ⟨d2, hd2, hg2⟩ := hg e he
  let d : R := R.min d1 d2
  have hd : (0 : R) < d := by
    dsimp only [d]; cases R.le_total d1 d2 with
    | inl hle => rw [R.min_eq_left hle]; exact hd1
    | inr hle => rw [R.min_eq_right hle]; exact hd2
  refine ⟨d, hd, fun x y hxy => ?_⟩
  have h1 := hf1 x y (R.lt_of_lt_of_le hxy (R.min_le_left _ _))
  have h2 := hg2 x y (R.lt_of_lt_of_le hxy (R.min_le_right _ _))
  have h3 := R.abs_min_sub_min_le (f x).val (g x).val (f y).val (g y).val
  have h4 : R.max (R.abs ((f x).val - (f y).val)) (R.abs ((g x).val - (g y).val)) < e := by
    cases R.le_total (R.abs ((f x).val - (f y).val)) (R.abs ((g x).val - (g y).val)) with
    | inl hle => rwa [R.max_eq_right hle]
    | inr hle => rwa [R.max_eq_left hle]
  exact R.lt_of_le_of_lt h3 h4

def Homeo01.sup (f g : Homeo01) : Homeo01 where
  toFun := fun x => I01.max (f.toFun x) (g.toFun x)
  invFun := fun y => I01.min (f.invFun y) (g.invFun y)
  left_inv := fun x => by
    apply I01.ext; change R.min (f.invFun (I01.max (f.toFun x) (g.toFun x))).val
                                (g.invFun (I01.max (f.toFun x) (g.toFun x))).val = x.val
    cases R.le_total (f.toFun x).val (g.toFun x).val with
    | inl hle =>
      have hmax : I01.max (f.toFun x) (g.toFun x) = g.toFun x := I01.ext (R.max_eq_right hle)
      rw [hmax, g.left_inv]
      have hxle : x.val ≤ (f.invFun (g.toFun x)).val := by
        have h := f.inv_mono hle; rwa [f.left_inv] at h
      exact R.min_eq_right hxle
    | inr hle =>
      have hmax : I01.max (f.toFun x) (g.toFun x) = f.toFun x := I01.ext (R.max_eq_left hle)
      rw [hmax, f.left_inv]
      have hxle : x.val ≤ (g.invFun (f.toFun x)).val := by
        have h := g.inv_mono hle; rwa [g.left_inv] at h
      exact R.min_eq_left hxle
  right_inv := fun y => by
    apply I01.ext; change R.max (f.toFun (I01.min (f.invFun y) (g.invFun y))).val
                                (g.toFun (I01.min (f.invFun y) (g.invFun y))).val = y.val
    cases R.le_total (f.invFun y).val (g.invFun y).val with
    | inl hle =>
      have hmin : I01.min (f.invFun y) (g.invFun y) = f.invFun y := I01.ext (R.min_eq_left hle)
      rw [hmin, f.right_inv]
      have hgle : (g.toFun (f.invFun y)).val ≤ y.val := by
        have h := g.mono hle; rwa [g.right_inv] at h
      exact R.max_eq_left hgle
    | inr hle =>
      have hmin : I01.min (f.invFun y) (g.invFun y) = g.invFun y := I01.ext (R.min_eq_right hle)
      rw [hmin, g.right_inv]
      have hfle : (f.toFun (g.invFun y)).val ≤ y.val := by
        have h := f.mono hle; rwa [f.right_inv] at h
      exact R.max_eq_right hfle
  strict_mono := fun x y hxy => by
    change R.max (f.toFun x).val (g.toFun x).val < R.max (f.toFun y).val (g.toFun y).val
    have hf := f.strict_mono x y hxy
    have hg := g.strict_mono x y hxy
    cases R.le_total (f.toFun x).val (g.toFun x).val with
    | inl hle => rw [R.max_eq_right hle]; exact R.lt_of_lt_of_le hg (R.le_max_right _ _)
    | inr hle => rw [R.max_eq_left hle]; exact R.lt_of_lt_of_le hf (R.le_max_left _ _)
  map_zero := by
    apply I01.ext; change R.max (f.toFun I01.zero).val (g.toFun I01.zero).val = 0
    rw [f.map_zero, g.map_zero]; exact R.max_eq_left (R.le_refl 0)
  map_one := by
    apply I01.ext; change R.max (f.toFun I01.one).val (g.toFun I01.one).val = 1
    rw [f.map_one, g.map_one]; exact R.max_eq_left (R.le_refl 1)
  uc_to := UnifCont.max f.uc_to g.uc_to
  uc_inv := UnifCont.min f.uc_inv g.uc_inv

def Homeo01.inf (f g : Homeo01) : Homeo01 where
  toFun := fun x => I01.min (f.toFun x) (g.toFun x)
  invFun := fun y => I01.max (f.invFun y) (g.invFun y)
  left_inv := fun x => by
    apply I01.ext; change R.max (f.invFun (I01.min (f.toFun x) (g.toFun x))).val
                                (g.invFun (I01.min (f.toFun x) (g.toFun x))).val = x.val
    cases R.le_total (f.toFun x).val (g.toFun x).val with
    | inl hle =>
      have hmin : I01.min (f.toFun x) (g.toFun x) = f.toFun x := I01.ext (R.min_eq_left hle)
      rw [hmin, f.left_inv]
      have hgle : (g.invFun (f.toFun x)).val ≤ x.val := by
        have h := g.inv_mono hle; rwa [g.left_inv] at h
      exact R.max_eq_left hgle
    | inr hle =>
      have hmin : I01.min (f.toFun x) (g.toFun x) = g.toFun x := I01.ext (R.min_eq_right hle)
      rw [hmin, g.left_inv]
      have hfle : (f.invFun (g.toFun x)).val ≤ x.val := by
        have h := f.inv_mono hle; rwa [f.left_inv] at h
      exact R.max_eq_right hfle
  right_inv := fun y => by
    apply I01.ext; change R.min (f.toFun (I01.max (f.invFun y) (g.invFun y))).val
                                (g.toFun (I01.max (f.invFun y) (g.invFun y))).val = y.val
    cases R.le_total (f.invFun y).val (g.invFun y).val with
    | inl hle =>
      have hmax : I01.max (f.invFun y) (g.invFun y) = g.invFun y := I01.ext (R.max_eq_right hle)
      rw [hmax, g.right_inv]
      have hfle : y.val ≤ (f.toFun (g.invFun y)).val := by
        have h := f.mono hle; rwa [f.right_inv] at h
      exact R.min_eq_right hfle
    | inr hle =>
      have hmax : I01.max (f.invFun y) (g.invFun y) = f.invFun y := I01.ext (R.max_eq_left hle)
      rw [hmax, f.right_inv]
      have hgle : y.val ≤ (g.toFun (f.invFun y)).val := by
        have h := g.mono hle; rwa [g.right_inv] at h
      exact R.min_eq_left hgle
  strict_mono := fun x y hxy => by
    change R.min (f.toFun x).val (g.toFun x).val < R.min (f.toFun y).val (g.toFun y).val
    have hf := f.strict_mono x y hxy
    have hg := g.strict_mono x y hxy
    cases R.le_total (f.toFun y).val (g.toFun y).val with
    | inl hle => rw [R.min_eq_left hle]; exact R.lt_of_le_of_lt (R.min_le_left _ _) hf
    | inr hle => rw [R.min_eq_right hle]; exact R.lt_of_le_of_lt (R.min_le_right _ _) hg
  map_zero := by
    apply I01.ext; change R.min (f.toFun I01.zero).val (g.toFun I01.zero).val = 0
    rw [f.map_zero, g.map_zero]; exact R.min_eq_left (R.le_refl 0)
  map_one := by
    apply I01.ext; change R.min (f.toFun I01.one).val (g.toFun I01.one).val = 1
    rw [f.map_one, g.map_one]; exact R.min_eq_left (R.le_refl 1)
  uc_to := UnifCont.min f.uc_to g.uc_to
  uc_inv := UnifCont.max f.uc_inv g.uc_inv

def Homeo01.le (f g : Homeo01) : Prop :=
  ∀ x : I01, (f.toFun x).val ≤ (g.toFun x).val

/-! ### Uniform supremum metric on Homeo_+([0, 1]) -/

private theorem I01.abs_sub_le_one (x y : I01) : R.abs (x.val - y.val) ≤ 1 := by
  rw [R.abs_le]; constructor
  · have h1 : -1 ≤ -y.val := R.neg_le_neg y.le1
    have h2 := R.add_le_add x.ge0 h1
    rwa [R.zero_add] at h2
  · have h1 : -y.val ≤ 0 := by have := R.neg_le_neg y.ge0; rwa [R.neg_zero] at this
    have h2 := R.add_le_add x.le1 h1
    rwa [R.add_zero] at h2

def Homeo01.dist (f g : Homeo01) : R :=
  R.sSup (fun r => ∃ x : I01, r = R.abs ((f.toFun x).val - (g.toFun x).val))
    ⟨R.abs ((f.toFun I01.zero).val - (g.toFun I01.zero).val), I01.zero, rfl⟩
    ⟨1, fun _ ⟨x, hx⟩ => hx ▸ I01.abs_sub_le_one (f.toFun x) (g.toFun x)⟩

theorem Homeo01.pt_le_dist (f g : Homeo01) (x : I01) :
    R.abs ((f.toFun x).val - (g.toFun x).val) ≤ Homeo01.dist f g :=
  R.le_sSup ⟨x, rfl⟩

theorem Homeo01.dist_le {f g : Homeo01} {u : R}
    (h : ∀ x : I01, R.abs ((f.toFun x).val - (g.toFun x).val) ≤ u) :
    Homeo01.dist f g ≤ u :=
  R.sSup_le fun _ ⟨x, hx⟩ => hx ▸ h x

theorem Homeo01.dist_nonneg (f g : Homeo01) : (0 : R) ≤ Homeo01.dist f g :=
  R.le_trans (R.abs_nonneg _) (Homeo01.pt_le_dist f g I01.zero)

theorem Homeo01.dist_self (f : Homeo01) : Homeo01.dist f f = 0 :=
  R.le_antisymm (Homeo01.dist_le fun x => by rw [R.sub_self, R.abs_zero]; exact R.le_refl 0)
    (Homeo01.dist_nonneg f f)

theorem Homeo01.dist_comm (f g : Homeo01) : Homeo01.dist f g = Homeo01.dist g f := by
  apply R.le_antisymm
  · exact Homeo01.dist_le fun x => by rw [R.abs_sub_comm]; exact Homeo01.pt_le_dist g f x
  · exact Homeo01.dist_le fun x => by rw [R.abs_sub_comm]; exact Homeo01.pt_le_dist f g x

theorem Homeo01.dist_triangle (f g h : Homeo01) :
    Homeo01.dist f h ≤ Homeo01.dist f g + Homeo01.dist g h :=
  Homeo01.dist_le fun x =>
    R.le_trans (R.abs_sub_le (f.toFun x).val (g.toFun x).val (h.toFun x).val)
      (R.add_le_add (Homeo01.pt_le_dist f g x) (Homeo01.pt_le_dist g h x))

theorem Homeo01.dist_pos_of_ne {f g : Homeo01} (hne : f ≠ g) : (0 : R) < Homeo01.dist f g := by
  apply Classical.byContradiction; intro hnot
  have h0 : Homeo01.dist f g = 0 := R.le_antisymm (R.not_lt.mp hnot) (Homeo01.dist_nonneg f g)
  apply hne; apply Homeo01.ext; intro x; apply I01.ext
  have habs : R.abs ((f.toFun x).val - (g.toFun x).val) = 0 :=
    R.le_antisymm (h0 ▸ Homeo01.pt_le_dist f g x) (R.abs_nonneg _)
  have hsub : (f.toFun x).val - (g.toFun x).val = 0 := R.abs_eq_zero.mp habs
  have h1 := congrArg (fun z => z + (g.toFun x).val) hsub
  rwa [show (f.toFun x).val - (g.toFun x).val + (g.toFun x).val = (f.toFun x).val by
        change (f.toFun x).val + -(g.toFun x).val + (g.toFun x).val = (f.toFun x).val
        rw [R.add_assoc, R.add_left_neg, R.add_zero], R.zero_add] at h1

def Homeo01.IsOpen (U : Homeo01 → Prop) : Prop :=
  ∀ f : Homeo01, U f → ∃ e : R, (0 : R) < e ∧ ∀ g : Homeo01, Homeo01.dist g f < e → U g

private theorem Homeo01.isOpen_ball (f0 : Homeo01) {r : R} :
    Homeo01.IsOpen (fun g => Homeo01.dist g f0 < r) := by
  intro f hf
  refine ⟨r - Homeo01.dist f f0, R.sub_pos.mpr hf, fun g hgf => ?_⟩
  have h1 := R.le_trans (Homeo01.dist_triangle g f f0) (R.le_refl _)
  have h2 := R.add_lt_add_right hgf (Homeo01.dist f f0)
  rw [show r - Homeo01.dist f f0 + Homeo01.dist f f0 = r by
        change r + -Homeo01.dist f f0 + Homeo01.dist f f0 = r
        rw [R.add_assoc, R.add_left_neg, R.add_zero]] at h2
  exact R.lt_of_le_of_lt h1 h2

/-- Homeo_+([0, 1]) is a Hausdorff topological lattice-ordered group. -/
def Homeo01.toTLGroup : TLGroup Homeo01 where
  one := Homeo01.one
  mul := Homeo01.mul
  inv := Homeo01.inv
  le := Homeo01.le
  sup := Homeo01.sup
  inf := Homeo01.inf
  mul_assoc := fun _ _ _ => Homeo01.ext fun _ => rfl
  one_mul := fun _ => Homeo01.ext fun _ => rfl
  mul_one := fun _ => Homeo01.ext fun _ => rfl
  mul_left_inv := fun f => Homeo01.ext fun x => f.left_inv x
  mul_right_inv := fun f => Homeo01.ext fun x => f.right_inv x
  le_refl := fun _ _ => R.le_refl _
  le_antisymm := fun _ _ h1 h2 => Homeo01.ext fun x => I01.ext (R.le_antisymm (h1 x) (h2 x))
  le_trans := fun _ _ _ h1 h2 x => R.le_trans (h1 x) (h2 x)
  le_sup_left := fun _ _ _ => R.le_max_left _ _
  le_sup_right := fun _ _ _ => R.le_max_right _ _
  sup_le := fun _ _ _ h1 h2 x => R.max_le (h1 x) (h2 x)
  inf_le_left := fun _ _ _ => R.min_le_left _ _
  inf_le_right := fun _ _ _ => R.min_le_right _ _
  le_inf := fun _ _ _ h1 h2 x => R.le_min (h1 x) (h2 x)
  mul_le_mul_left := fun _ _ z h x => z.mono (h x)
  mul_le_mul_right := fun _ _ z h x => h (z.toFun x)
  IsOpen := Homeo01.IsOpen
  isOpen_univ := fun _ _ => ⟨1, R.zero_lt_one, fun _ _ => trivial⟩
  isOpen_empty := fun _ h => False.elim h
  isOpen_inter := fun U V hU hV f ⟨hfU, hfV⟩ => by
    obtain ⟨e1, he1, hb1⟩ := hU f hfU
    obtain ⟨e2, he2, hb2⟩ := hV f hfV
    let e : R := R.min e1 e2
    have he : (0 : R) < e := by
      dsimp only [e]; cases R.le_total e1 e2 with
      | inl hle => rw [R.min_eq_left hle]; exact he1
      | inr hle => rw [R.min_eq_right hle]; exact he2
    exact ⟨e, he, fun g hg => ⟨hb1 g (R.lt_of_lt_of_le hg (R.min_le_left _ _)),
                               hb2 g (R.lt_of_lt_of_le hg (R.min_le_right _ _))⟩⟩
  isOpen_sUnion := fun F hF f ⟨U, hUF, hfU⟩ => by
    obtain ⟨e, he, hb⟩ := hF U hUF f hfU
    exact ⟨e, he, fun g hg => ⟨U, hUF, hb g hg⟩⟩
  t2 := fun f g hne => by
    have hpos := Homeo01.dist_pos_of_ne hne
    obtain ⟨r, hr0, hrr⟩ := R.half_pos hpos
    refine ⟨fun h => Homeo01.dist h f < r, fun h => Homeo01.dist h g < r,
            Homeo01.isOpen_ball f, Homeo01.isOpen_ball g,
            by dsimp only; rw [Homeo01.dist_self]; exact hr0,
            by dsimp only; rw [Homeo01.dist_self]; exact hr0,
            fun h ⟨hf, hg⟩ => ?_⟩
    have htri := Homeo01.dist_triangle f h g
    rw [Homeo01.dist_comm f h] at htri
    exact R.lt_irrefl _ (R.lt_of_le_of_lt htri (R.lt_trans (R.add_lt_add hf hg) hrr))
  continuous_mul := fun W hW f0 g0 hfg => by
    obtain ⟨e, he0, hball⟩ := hW (Homeo01.mul f0 g0) hfg
    obtain ⟨e1, he1, he11⟩ := R.half_pos he0
    obtain ⟨d, hd0, hf0uc⟩ := f0.uc_to e1 he1
    refine ⟨fun f => Homeo01.dist f f0 < e1, fun g => Homeo01.dist g g0 < d,
            Homeo01.isOpen_ball f0, Homeo01.isOpen_ball g0,
            by dsimp only; rw [Homeo01.dist_self]; exact he1,
            by dsimp only; rw [Homeo01.dist_self]; exact hd0,
            fun f g hf hg => ?_⟩
    apply hball
    have hle : Homeo01.dist (Homeo01.mul f g) (Homeo01.mul f0 g0) ≤ e1 + e1 := by
      apply Homeo01.dist_le; intro x
      have h1 : R.abs ((f.toFun (g.toFun x)).val - (f0.toFun (g.toFun x)).val) ≤ e1 :=
        R.le_of_lt (R.lt_of_le_of_lt (Homeo01.pt_le_dist f f0 (g.toFun x)) hf)
      have h2 : R.abs ((f0.toFun (g.toFun x)).val - (f0.toFun (g0.toFun x)).val) ≤ e1 :=
        R.le_of_lt (hf0uc (g.toFun x) (g0.toFun x) (R.lt_of_le_of_lt (Homeo01.pt_le_dist g g0 x) hg))
      exact R.le_trans (R.abs_sub_le _ (f0.toFun (g.toFun x)).val _) (R.add_le_add h1 h2)
    exact R.lt_of_le_of_lt hle he11
  continuous_inv := fun W hW f0 hf0 => by
    obtain ⟨e, he0, hball⟩ := hW (Homeo01.inv f0) hf0
    obtain ⟨e1, he1, he11⟩ := R.half_pos he0
    obtain ⟨d, hd0, huc⟩ := f0.uc_inv e1 he1
    refine ⟨d, hd0, fun f hf => ?_⟩
    apply hball
    have hle : Homeo01.dist (Homeo01.inv f) (Homeo01.inv f0) ≤ e1 := by
      apply Homeo01.dist_le; intro y
      let x : I01 := f.invFun y
      have hfx : f.toFun x = y := f.right_inv y
      have hclose : R.abs ((f0.toFun x).val - y.val) < d := by
        rw [← hfx, R.abs_sub_comm]
        exact R.lt_of_le_of_lt (Homeo01.pt_le_dist f f0 x) hf
      have hres := huc (f0.toFun x) y hclose
      rw [f0.left_inv] at hres
      exact R.le_of_lt hres
    have he1e : e1 < e := by
      have := R.add_lt_add_right he1 e1; rw [R.zero_add] at this; exact R.lt_trans this he11
    exact R.lt_of_le_of_lt hle he1e
  continuous_sup := fun W hW f0 g0 hfg => by
    obtain ⟨e, he0, hball⟩ := hW (Homeo01.sup f0 g0) hfg
    obtain ⟨e1, he1, he11⟩ := R.half_pos he0
    refine ⟨fun f => Homeo01.dist f f0 < e1, fun g => Homeo01.dist g g0 < e1,
            Homeo01.isOpen_ball f0, Homeo01.isOpen_ball g0,
            by dsimp only; rw [Homeo01.dist_self]; exact he1,
            by dsimp only; rw [Homeo01.dist_self]; exact he1,
            fun f g hf hg => ?_⟩
    apply hball
    have hle : Homeo01.dist (Homeo01.sup f g) (Homeo01.sup f0 g0) ≤ e1 := by
      apply Homeo01.dist_le; intro x
      exact R.le_trans (R.abs_max_sub_max_le (f.toFun x).val (g.toFun x).val (f0.toFun x).val (g0.toFun x).val)
        (R.max_le (R.le_of_lt (R.lt_of_le_of_lt (Homeo01.pt_le_dist f f0 x) hf))
                  (R.le_of_lt (R.lt_of_le_of_lt (Homeo01.pt_le_dist g g0 x) hg)))
    have he1e : e1 < e := by
      have := R.add_lt_add_right he1 e1; rw [R.zero_add] at this; exact R.lt_trans this he11
    exact R.lt_of_le_of_lt hle he1e
  continuous_inf := fun W hW f0 g0 hfg => by
    obtain ⟨e, he0, hball⟩ := hW (Homeo01.inf f0 g0) hfg
    obtain ⟨e1, he1, he11⟩ := R.half_pos he0
    refine ⟨fun f => Homeo01.dist f f0 < e1, fun g => Homeo01.dist g g0 < e1,
            Homeo01.isOpen_ball f0, Homeo01.isOpen_ball g0,
            by dsimp only; rw [Homeo01.dist_self]; exact he1,
            by dsimp only; rw [Homeo01.dist_self]; exact he1,
            fun f g hf hg => ?_⟩
    apply hball
    have hle : Homeo01.dist (Homeo01.inf f g) (Homeo01.inf f0 g0) ≤ e1 := by
      apply Homeo01.dist_le; intro x
      exact R.le_trans (R.abs_min_sub_min_le (f.toFun x).val (g.toFun x).val (f0.toFun x).val (g0.toFun x).val)
        (R.max_le (R.le_of_lt (R.lt_of_le_of_lt (Homeo01.pt_le_dist f f0 x) hf))
                  (R.le_of_lt (R.lt_of_le_of_lt (Homeo01.pt_le_dist g g0 x) hg)))
    have he1e : e1 < e := by
      have := R.add_lt_add_right he1 e1; rw [R.zero_add] at this; exact R.lt_trans this he11
    exact R.lt_of_le_of_lt hle he1e

/-! ## Section 6: Connectedness of Homeo_+([0, 1]) via Straight-Line Homotopy -/

private def convexComb (t x y : I01) : I01 where
  val := R.mulNN (1 - t.val) x.val + R.mulNN t.val y.val
  ge0 := by
    have h := R.add_le_add (R.mulNN_nonneg (1 - t.val) x.val) (R.mulNN_nonneg t.val y.val)
    rwa [R.add_zero] at h
  le1 := by
    have h1 : R.mulNN (1 - t.val) x.val ≤ 1 - t.val := by
      have h := R.mulNN_le_mulNN (R.le_refl (1 - t.val)) x.le1
      rwa [R.mulNN_one_right (R.sub_nonneg.mpr t.le1)] at h
    have h2 : R.mulNN t.val y.val ≤ t.val := by
      have h := R.mulNN_le_mulNN (R.le_refl t.val) y.le1
      rwa [R.mulNN_one_right t.ge0] at h
    have h3 := R.add_le_add h1 h2
    rwa [show 1 - t.val + t.val = 1 by
          change 1 + -t.val + t.val = 1; rw [R.add_assoc, R.add_left_neg, R.add_zero]] at h3

private theorem convexComb_zero (x y : I01) : convexComb I01.zero x y = x := by
  apply I01.ext; change R.mulNN (1 - 0) x.val + R.mulNN 0 y.val = x.val
  have h10 : (1 : R) - 0 = 1 := by change (1 : R) + -0 = 1; rw [R.neg_zero, R.add_zero]
  rw [h10, R.mulNN_one_left x.ge0, R.mulNN_zero_left, R.add_zero]

private theorem convexComb_one (x y : I01) : convexComb I01.one x y = y := by
  apply I01.ext; change R.mulNN (1 - 1) x.val + R.mulNN 1 y.val = y.val
  rw [R.sub_self, R.mulNN_zero_left, R.mulNN_one_left y.ge0, R.zero_add]

private theorem convexComb_lipschitz_t (s t x y : I01) :
    R.abs ((convexComb t x y).val - (convexComb s x y).val) ≤ R.abs (t.val - s.val) := by
  -- Helper for s ≤ t
  have hle_case : ∀ (a b : I01), a.val ≤ b.val →
      R.abs ((convexComb b x y).val - (convexComb a x y).val) ≤ b.val - a.val := by
    intro a b hab
    have hba0 : (0 : R) ≤ b.val - a.val := R.sub_nonneg.mpr hab
    have h1b0 : (0 : R) ≤ 1 - b.val := R.sub_nonneg.mpr b.le1
    have hsplit1 : 1 - a.val = (1 - b.val) + (b.val - a.val) := by
      change 1 + -a.val = (1 + -b.val) + (b.val + -a.val)
      rw [R.add_assoc, ← R.add_assoc (-b.val) b.val (-a.val), R.add_left_neg, R.zero_add]
    have hsplit2 : b.val = a.val + (b.val - a.val) := by
      change b.val = a.val + (b.val + -a.val)
      rw [R.add_comm b.val (-a.val), ← R.add_assoc, R.add_right_neg, R.zero_add]
    have hdiff : (convexComb b x y).val - (convexComb a x y).val =
        R.mulNN (b.val - a.val) y.val - R.mulNN (b.val - a.val) x.val := by
      have hx_eq : R.mulNN (1 - a.val) x.val = R.mulNN (1 - b.val) x.val + R.mulNN (b.val - a.val) x.val := by
        rw [hsplit1, R.mulNN_right_distrib h1b0 hba0 x.ge0]
      have hy_eq : R.mulNN b.val y.val = R.mulNN a.val y.val + R.mulNN (b.val - a.val) y.val := by
        calc R.mulNN b.val y.val = R.mulNN (a.val + (b.val - a.val)) y.val := congrArg (fun z => R.mulNN z y.val) hsplit2
          _ = R.mulNN a.val y.val + R.mulNN (b.val - a.val) y.val := R.mulNN_right_distrib a.ge0 hba0 y.ge0
      change (R.mulNN (1 - b.val) x.val + R.mulNN b.val y.val) -
             (R.mulNN (1 - a.val) x.val + R.mulNN a.val y.val) = _
      rw [hx_eq, hy_eq]
      let u1 := R.mulNN (1 - b.val) x.val
      let u2 := R.mulNN (b.val - a.val) x.val
      let v1 := R.mulNN a.val y.val
      let v2 := R.mulNN (b.val - a.val) y.val
      change (u1 + (v1 + v2)) + -((u1 + u2) + v1) = v2 + -u2
      have hsum_eq : (v2 + -u2) + ((u1 + u2) + v1) = u1 + (v1 + v2) := by
        calc (v2 + -u2) + ((u1 + u2) + v1)
            = (v2 + -u2) + (u2 + (u1 + v1)) := by
              congr 1; rw [R.add_comm u1 u2, R.add_assoc]
          _ = v2 + (-u2 + u2) + (u1 + v1) := by
              rw [← R.add_assoc, R.add_assoc v2 (-u2) u2]
          _ = v2 + (u1 + v1) := by rw [R.add_left_neg, R.add_zero]
          _ = u1 + (v1 + v2) := by rw [R.add_comm v2 (u1 + v1), R.add_assoc]
      calc (u1 + (v1 + v2)) + -((u1 + u2) + v1)
          = ((v2 + -u2) + ((u1 + u2) + v1)) + -((u1 + u2) + v1) := by rw [hsum_eq]
        _ = v2 + -u2 := by rw [R.add_assoc, R.add_right_neg, R.add_zero]
    rw [hdiff, R.abs_le]
    have hmx : R.mulNN (b.val - a.val) x.val ≤ b.val - a.val := by
      have h := R.mulNN_le_mulNN (R.le_refl (b.val - a.val)) x.le1
      rwa [R.mulNN_one_right hba0] at h
    have hmy : R.mulNN (b.val - a.val) y.val ≤ b.val - a.val := by
      have h := R.mulNN_le_mulNN (R.le_refl (b.val - a.val)) y.le1
      rwa [R.mulNN_one_right hba0] at h
    constructor
    · have h1 := R.add_le_add (R.mulNN_nonneg (b.val - a.val) y.val) (R.neg_le_neg hmx)
      rwa [R.zero_add] at h1
    · have h1 := R.add_le_add hmy (by have := R.neg_le_neg (R.mulNN_nonneg (b.val - a.val) x.val); rwa [R.neg_zero] at this)
      rwa [R.add_zero] at h1
  cases R.le_total s.val t.val with
  | inl hst =>
    exact R.le_trans (hle_case s t hst) (R.le_max_left _ _)
  | inr hts =>
    rw [R.abs_sub_comm (convexComb t x y).val, R.abs_sub_comm t.val s.val]
    exact R.le_trans (hle_case t s hts) (R.le_max_left _ _)

/-- Straight-line homotopy path γ_f(t)(x) = (1 - t) x + t f(x) in Homeo_+([0, 1]). -/
noncomputable def Homeo01.homotopy (f : Homeo01) (t : I01) : Homeo01 :=
  if h0 : t = I01.zero then Homeo01.one
  else if h1 : t = I01.one then f
  else
    let gFun : I01 → I01 := fun x => convexComb t x (f.toFun x)
    have ht_pos : (0 : R) < t.val := by
      rw [R.lt_iff_le_not_le]; exact ⟨t.ge0, fun hle => h0 (I01.ext (R.le_antisymm hle t.ge0))⟩
    have h1t_pos : (0 : R) < 1 - t.val := by
      apply R.sub_pos.mpr
      rw [R.lt_iff_le_not_le]; exact ⟨t.le1, fun hle => h1 (I01.ext (R.le_antisymm t.le1 hle))⟩
    have hg_mono : ∀ x y : I01, x.val < y.val → (gFun x).val < (gFun y).val := by
      intro x y hxy
      exact R.add_lt_add (R.mulNN_lt_mulNN_of_pos_left h1t_pos x.ge0 hxy)
                         (R.mulNN_lt_mulNN_of_pos_left ht_pos (f.toFun x).ge0 (f.strict_mono x y hxy))
    have hg_uc : UnifCont gFun := by
      intro e he
      obtain ⟨e1, he1, he11⟩ := R.half_pos he
      obtain ⟨df, hdf, hfuc⟩ := f.uc_to e1 he1
      let d : R := R.min e1 df
      have hd : (0 : R) < d := by
        dsimp only [d]; cases R.le_total e1 df with
        | inl hle => rw [R.min_eq_left hle]; exact he1
        | inr hle => rw [R.min_eq_right hle]; exact hdf
      refine ⟨d, hd, fun x y hxy => ?_⟩
      -- Bound |(1-t)x + t f(x) - ((1-t)y + t f(y))| ≤ |x - y| + |f(x) - f(y)| < e1 + e1 < e
      have hterm : ∀ (c : R) (u v : I01), (0 : R) ≤ c → c ≤ 1 →
          R.abs (R.mulNN c u.val - R.mulNN c v.val) ≤ R.abs (u.val - v.val) := by
        intro c u v hc0 hc1
        cases R.le_total v.val u.val with
        | inl hvu =>
          rw [← R.mulNN_sub hc0 v.ge0 hvu]
          have hnn : (0 : R) ≤ R.mulNN c (u.val - v.val) := R.mulNN_nonneg _ _
          have habs : R.abs (R.mulNN c (u.val - v.val)) = R.mulNN c (u.val - v.val) := by
            unfold R.abs; exact R.max_eq_left (R.le_trans (by have := R.neg_le_neg hnn; rwa [R.neg_zero] at this) hnn)
          rw [habs]
          have hle1 : R.mulNN c (u.val - v.val) ≤ u.val - v.val := by
            have h := R.mulNN_le_mulNN hc1 (R.le_refl (u.val - v.val))
            rwa [R.mulNN_one_left (R.sub_nonneg.mpr hvu)] at h
          exact R.le_trans hle1 (R.le_max_left _ _)
        | inr huv =>
          rw [R.abs_sub_comm (R.mulNN c u.val), R.abs_sub_comm u.val v.val]
          rw [← R.mulNN_sub hc0 u.ge0 huv]
          have hnn : (0 : R) ≤ R.mulNN c (v.val - u.val) := R.mulNN_nonneg _ _
          have habs : R.abs (R.mulNN c (v.val - u.val)) = R.mulNN c (v.val - u.val) := by
            unfold R.abs; exact R.max_eq_left (R.le_trans (by have := R.neg_le_neg hnn; rwa [R.neg_zero] at this) hnn)
          rw [habs]
          have hle1 : R.mulNN c (v.val - u.val) ≤ v.val - u.val := by
            have h := R.mulNN_le_mulNN hc1 (R.le_refl (v.val - u.val))
            rwa [R.mulNN_one_left (R.sub_nonneg.mpr huv)] at h
          exact R.le_trans hle1 (R.le_max_left _ _)
      have hsplit : (gFun x).val - (gFun y).val =
          (R.mulNN (1 - t.val) x.val - R.mulNN (1 - t.val) y.val) +
          (R.mulNN t.val (f.toFun x).val - R.mulNN t.val (f.toFun y).val) := by
        change (R.mulNN (1 - t.val) x.val + R.mulNN t.val (f.toFun x).val) +
               -(R.mulNN (1 - t.val) y.val + R.mulNN t.val (f.toFun y).val) = _
        rw [R.neg_add]
        change (R.mulNN (1 - t.val) x.val + R.mulNN t.val (f.toFun x).val) +
               (-R.mulNN (1 - t.val) y.val + -R.mulNN t.val (f.toFun y).val) =
               (R.mulNN (1 - t.val) x.val + -R.mulNN (1 - t.val) y.val) +
               (R.mulNN t.val (f.toFun x).val + -R.mulNN t.val (f.toFun y).val)
        rw [R.add_assoc, ← R.add_assoc (R.mulNN t.val (f.toFun x).val),
            R.add_comm (R.mulNN t.val (f.toFun x).val) (-R.mulNN (1 - t.val) y.val),
            R.add_assoc (-R.mulNN (1 - t.val) y.val), ← R.add_assoc]
      rw [hsplit]
      have h1t_le1 : 1 - t.val ≤ 1 := by
        have := R.add_le_add_left (by have := R.neg_le_neg t.ge0; rwa [R.neg_zero] at this) 1
        rwa [R.add_zero] at this
      have hb1 := R.lt_of_le_of_lt (hterm (1 - t.val) x y (R.le_of_lt h1t_pos) h1t_le1)
                    (R.lt_of_lt_of_le hxy (R.min_le_left _ _))
      have hb2 := R.lt_of_le_of_lt (hterm t.val (f.toFun x) (f.toFun y) t.ge0 t.le1)
                    (hfuc x y (R.lt_of_lt_of_le hxy (R.min_le_right _ _)))
      exact R.lt_of_le_of_lt (R.abs_add_le _ _) (R.lt_trans (R.add_lt_add hb1 hb2) he11)
    have hg0 : gFun I01.zero = I01.zero := by
      apply I01.ext; change R.mulNN (1 - t.val) 0 + R.mulNN t.val (f.toFun I01.zero).val = 0
      rw [f.map_zero]; change R.mulNN (1 - t.val) 0 + R.mulNN t.val 0 = 0
      rw [R.mulNN_zero_right, R.mulNN_zero_right, R.add_zero]
    have hg1 : gFun I01.one = I01.one := by
      apply I01.ext; change R.mulNN (1 - t.val) 1 + R.mulNN t.val (f.toFun I01.one).val = 1
      rw [f.map_one]; change R.mulNN (1 - t.val) 1 + R.mulNN t.val 1 = 1
      rw [R.mulNN_one_right (R.le_of_lt h1t_pos), R.mulNN_one_right t.ge0]
      change 1 + -t.val + t.val = 1; rw [R.add_assoc, R.add_left_neg, R.add_zero]
    have hsurj : ∀ y : I01, ∃ x : I01, gFun x = y :=
      I01.ivt_surj gFun hg_mono (fun x e he => by obtain ⟨d, hd, huc⟩ := hg_uc e he; exact ⟨d, hd, fun y hy => huc y x hy⟩) hg0 hg1
    let gInv : I01 → I01 := fun y => Classical.choose (hsurj y)
    have hright : ∀ y : I01, gFun (gInv y) = y := fun y => Classical.choose_spec (hsurj y)
    have hleft : ∀ x : I01, gInv (gFun x) = x := by
      intro x
      have heq := hright (gFun x)
      apply I01.ext
      apply Classical.byContradiction; intro hne
      cases R.le_total (gInv (gFun x)).val x.val with
      | inl hle =>
        have hlt : (gInv (gFun x)).val < x.val :=
          (R.lt_iff_le_not_le _ _).mpr ⟨hle, fun h2 => hne (R.le_antisymm hle h2)⟩
        have := hg_mono _ _ hlt; rw [heq] at this; exact R.lt_irrefl _ this
      | inr hle =>
        have hlt : x.val < (gInv (gFun x)).val :=
          (R.lt_iff_le_not_le _ _).mpr ⟨hle, fun h2 => hne (R.le_antisymm h2 hle)⟩
        have := hg_mono _ _ hlt; rw [heq] at this; exact R.lt_irrefl _ this
    have hinv_uc : UnifCont gInv := by
      intro e he
      -- Lower bound: for u ≤ v, gFun v - gFun u ≥ (1 - t) * (v - u)
      -- So choose d = mulNN (1 - t) e > 0!
      have hd : (0 : R) < R.mulNN (1 - t.val) e := by
        have := R.mulNN_lt_mulNN_of_pos_left h1t_pos (R.le_refl 0) he
        rwa [R.mulNN_zero_right] at this
      refine ⟨R.mulNN (1 - t.val) e, hd, fun y1 y2 hy => ?_⟩
      let x1 := gInv y1
      let x2 := gInv y2
      have hlow : ∀ u v : I01, u.val ≤ v.val →
          R.mulNN (1 - t.val) (v.val - u.val) ≤ (gFun v).val - (gFun u).val := by
        intro u v huv
        have hfu : (f.toFun u).val ≤ (f.toFun v).val := f.mono huv
        have h1 : R.mulNN (1 - t.val) (v.val - u.val) = R.mulNN (1 - t.val) v.val - R.mulNN (1 - t.val) u.val :=
          R.mulNN_sub (R.le_of_lt h1t_pos) u.ge0 huv
        have h2 : (0 : R) ≤ R.mulNN t.val (f.toFun v).val - R.mulNN t.val (f.toFun u).val := by
          rw [← R.mulNN_sub t.ge0 (f.toFun u).ge0 hfu]; exact R.mulNN_nonneg _ _
        have h3 := R.add_le_add (R.le_refl (R.mulNN (1 - t.val) v.val - R.mulNN (1 - t.val) u.val)) h2
        rw [R.add_zero] at h3
        have hsum : (R.mulNN (1 - t.val) v.val - R.mulNN (1 - t.val) u.val) +
                    (R.mulNN t.val (f.toFun v).val - R.mulNN t.val (f.toFun u).val) =
                    (gFun v).val - (gFun u).val := by
          change (R.mulNN (1 - t.val) v.val + -R.mulNN (1 - t.val) u.val) +
                 (R.mulNN t.val (f.toFun v).val + -R.mulNN t.val (f.toFun u).val) =
                 (R.mulNN (1 - t.val) v.val + R.mulNN t.val (f.toFun v).val) +
                 -(R.mulNN (1 - t.val) u.val + R.mulNN t.val (f.toFun u).val)
          rw [R.neg_add, R.add_assoc, ← R.add_assoc (-R.mulNN (1 - t.val) u.val),
              R.add_comm (-R.mulNN (1 - t.val) u.val) (R.mulNN t.val (f.toFun v).val),
              R.add_assoc (R.mulNN t.val (f.toFun v).val), ← R.add_assoc]
        rw [← hsum, h1]; exact h3
      apply Classical.byContradiction; intro hnot
      have hge : e ≤ R.abs (x1.val - x2.val) := R.not_lt.mp hnot
      cases R.le_total x2.val x1.val with
      | inl hle =>
        have hdiff_nn : (0 : R) ≤ x1.val - x2.val := R.sub_nonneg.mpr hle
        have habs : R.abs (x1.val - x2.val) = x1.val - x2.val := by
          unfold R.abs; exact R.max_eq_left (R.le_trans (by have := R.neg_le_neg hdiff_nn; rwa [R.neg_zero] at this) hdiff_nn)
        rw [habs] at hge
        have hstep := R.le_trans (R.mulNN_le_mulNN (R.le_refl (1 - t.val)) hge) (hlow x2 x1 hle)
        rw [show gFun x1 = y1 from hright y1, show gFun x2 = y2 from hright y2] at hstep
        exact R.lt_irrefl _ (R.lt_of_le_of_lt (R.le_trans hstep (R.le_max_left _ _)) hy)
      | inr hle =>
        have hdiff_nn : (0 : R) ≤ x2.val - x1.val := R.sub_nonneg.mpr hle
        have habs : R.abs (x1.val - x2.val) = x2.val - x1.val := by
          rw [R.abs_sub_comm]
          unfold R.abs; exact R.max_eq_left (R.le_trans (by have := R.neg_le_neg hdiff_nn; rwa [R.neg_zero] at this) hdiff_nn)
        rw [habs] at hge
        have hstep := R.le_trans (R.mulNN_le_mulNN (R.le_refl (1 - t.val)) hge) (hlow x1 x2 hle)
        rw [show gFun x1 = y1 from hright y1, show gFun x2 = y2 from hright y2] at hstep
        rw [R.abs_sub_comm] at hy
        exact R.lt_irrefl _ (R.lt_of_le_of_lt (R.le_trans hstep (R.le_max_left _ _)) hy)
    ⟨gFun, gInv, hleft, hright, hg_mono, hg0, hg1, hg_uc, hinv_uc⟩

private theorem Homeo01.homotopy_toFun (f : Homeo01) (t x : I01) :
    (Homeo01.homotopy f t).toFun x = convexComb t x (f.toFun x) := by
  unfold Homeo01.homotopy
  split
  · rename_i h0; rw [h0, convexComb_zero]; rfl
  · split
    · rename_i h1; rw [h1, convexComb_one]
    · rfl

theorem Homeo01.homotopy_zero (f : Homeo01) : Homeo01.homotopy f I01.zero = Homeo01.one := by
  apply Homeo01.ext; intro x; rw [Homeo01.homotopy_toFun, convexComb_zero]; rfl

theorem Homeo01.homotopy_one (f : Homeo01) : Homeo01.homotopy f I01.one = f := by
  apply Homeo01.ext; intro x; rw [Homeo01.homotopy_toFun, convexComb_one]

theorem Homeo01.homotopy_lipschitz (f : Homeo01) (s t : I01) :
    Homeo01.dist (Homeo01.homotopy f t) (Homeo01.homotopy f s) ≤ R.abs (t.val - s.val) := by
  apply Homeo01.dist_le; intro x
  rw [Homeo01.homotopy_toFun, Homeo01.homotopy_toFun]
  exact convexComb_lipschitz_t s t x (f.toFun x)

/-- Homeo_+([0, 1]) is connected. -/
theorem Homeo01.connected : Homeo01.toTLGroup.IsConnected := by
  intro U V hU hV hcov hdisj ⟨fU, hfU⟩ ⟨fV, hfV⟩
  -- Either one ∈ U (connect one to fV) or one ∈ V (connect one to fU)
  cases hcov Homeo01.one with
  | inl h1U =>
    let U' : I01 → Prop := fun t => U (Homeo01.homotopy fV t)
    let V' : I01 → Prop := fun t => V (Homeo01.homotopy fV t)
    have hU' : I01.IsOpen U' := fun t ht => by
      obtain ⟨e, he0, hball⟩ := hU (Homeo01.homotopy fV t) ht
      exact ⟨e, he0, fun s hs => hball _ (R.lt_of_le_of_lt (Homeo01.homotopy_lipschitz fV t s) hs)⟩
    have hV' : I01.IsOpen V' := fun t ht => by
      obtain ⟨e, he0, hball⟩ := hV (Homeo01.homotopy fV t) ht
      exact ⟨e, he0, fun s hs => hball _ (R.lt_of_le_of_lt (Homeo01.homotopy_lipschitz fV t s) hs)⟩
    exact I01.connected U' V' hU' hV'
      (fun t => hcov (Homeo01.homotopy fV t))
      (fun t => hdisj (Homeo01.homotopy fV t))
      (by dsimp only [U']; rw [Homeo01.homotopy_zero]; exact h1U)
      (by dsimp only [V']; rw [Homeo01.homotopy_one]; exact hfV)
  | inr h1V =>
    let U' : I01 → Prop := fun t => V (Homeo01.homotopy fU t)
    let V' : I01 → Prop := fun t => U (Homeo01.homotopy fU t)
    have hU' : I01.IsOpen U' := fun t ht => by
      obtain ⟨e, he0, hball⟩ := hV (Homeo01.homotopy fU t) ht
      exact ⟨e, he0, fun s hs => hball _ (R.lt_of_le_of_lt (Homeo01.homotopy_lipschitz fU t s) hs)⟩
    have hV' : I01.IsOpen V' := fun t ht => by
      obtain ⟨e, he0, hball⟩ := hU (Homeo01.homotopy fU t) ht
      exact ⟨e, he0, fun s hs => hball _ (R.lt_of_le_of_lt (Homeo01.homotopy_lipschitz fU t s) hs)⟩
    exact I01.connected U' V' hU' hV'
      (fun t => (hcov (Homeo01.homotopy fU t)).symm)
      (fun t ⟨h1, h2⟩ => hdisj (Homeo01.homotopy fU t) ⟨h2, h1⟩)
      (by dsimp only [U']; rw [Homeo01.homotopy_zero]; exact h1V)
      (by dsimp only [V']; rw [Homeo01.homotopy_one]; exact hfU)

/-! ## Section 7: Non-Archimedean Witnesses and Disproof of Problem 1.45 -/

private theorem R.mulNN_two_eq {x : R} (hx : (0 : R) ≤ x) :
    R.mulNN (R.ofQ (Q.ofInt 2)) x = x + x := by
  have h2 : R.ofQ (Q.ofInt 2) = (1 : R) + 1 := by
    rw [show (1 : R) = R.ofQ 1 from rfl, R.ofQ_add]
    exact congrArg R.ofQ (by apply Quotient.sound; change QRaw.equiv _ _; unfold QRaw.equiv QRaw.add; decide)
  rw [h2, R.mulNN_right_distrib (R.le_of_lt R.zero_lt_one) (R.le_of_lt R.zero_lt_one) hx,
      R.mulNN_one_left hx]

private theorem R.sub_le_sub_right {a b : R} (h : a ≤ b) (c : R) : a - c ≤ b - c :=
  R.add_le_add_right h (-c)

private theorem unifCont_of_lipschitz2 (f : I01 → I01)
    (hmono : ∀ x y : I01, x.val ≤ y.val → (f x).val ≤ (f y).val)
    (hlip : ∀ x y : I01, x.val ≤ y.val → (f y).val - (f x).val ≤ (y.val - x.val) + (y.val - x.val)) :
    UnifCont f := by
  intro e he
  obtain ⟨d, hd0, hdd⟩ := R.half_pos he
  refine ⟨d, hd0, fun x y hxy => ?_⟩
  cases R.le_total x.val y.val with
  | inl hle =>
    have hnn : (0 : R) ≤ (f y).val - (f x).val := R.sub_nonneg.mpr (hmono x y hle)
    have habs_f : R.abs ((f x).val - (f y).val) = (f y).val - (f x).val := by
      rw [R.abs_sub_comm]; unfold R.abs
      exact R.max_eq_left (R.le_trans (by have := R.neg_le_neg hnn; rwa [R.neg_zero] at this) hnn)
    have hlt_d : y.val - x.val < d := by
      rw [R.abs_sub_comm] at hxy; exact (R.abs_lt.mp hxy).2
    rw [habs_f]
    exact R.lt_of_le_of_lt (hlip x y hle) (R.lt_trans (R.add_lt_add hlt_d hlt_d) hdd)
  | inr hle =>
    have hnn : (0 : R) ≤ (f x).val - (f y).val := R.sub_nonneg.mpr (hmono y x hle)
    have habs_f : R.abs ((f x).val - (f y).val) = (f x).val - (f y).val := by
      unfold R.abs
      exact R.max_eq_left (R.le_trans (by have := R.neg_le_neg hnn; rwa [R.neg_zero] at this) hnn)
    have hlt_d : x.val - y.val < d := (R.abs_lt.mp hxy).2
    rw [habs_f]
    exact R.lt_of_le_of_lt (hlip y x hle) (R.lt_trans (R.add_lt_add hlt_d hlt_d) hdd)

private theorem R.sub_add_sub (a b c : R) : (c - b) + (b - a) = c - a := by
  change (c + -b) + (b + -a) = c + -a
  rw [R.add_assoc, ← R.add_assoc (-b) b (-a), R.add_left_neg, R.zero_add]

private theorem R.double_sub_add (a b c : R) :
    ((c - b) + (c - b)) + ((b - a) + (b - a)) = (c - a) + (c - a) := by
  have h1 : ∀ p q : R, (p + p) + (q + q) = (p + q) + (p + q) := by
    intro p q
    calc (p + p) + (q + q) = p + (p + (q + q)) := R.add_assoc p p (q + q)
      _ = p + ((p + q) + q) := by rw [← R.add_assoc p q q]
      _ = p + (q + (p + q)) := by rw [R.add_comm (p + q) q]
      _ = (p + q) + (p + q) := (R.add_assoc p q (p + q)).symm
  rw [h1 (c - b) (b - a), R.sub_add_sub]


private theorem R.add_sub_cancel (a b : R) : (a + b) - b = a := by
  change a + b + -b = a; rw [R.add_assoc, R.add_right_neg, R.add_zero]

private theorem R.sub_add_cancel (a b : R) : (a - b) + b = a := by
  change a + -b + b = a; rw [R.add_assoc, R.add_left_neg, R.add_zero]

private theorem R.add_sub_add_right (a b c : R) : (a + c) - (b + c) = a - b := by
  change (a + c) + -(b + c) = a + -b
  rw [R.neg_add, R.add_assoc, ← R.add_assoc c (-b) (-c), R.add_comm c (-b),
      R.add_assoc (-b) c (-c), R.add_right_neg, R.add_zero]

-- Rational constants for piecewise linear witnesses
private def q1_4 : Q := Q.mk 1 4 (by omega)
private def q3_8 : Q := Q.mk 3 8 (by omega)
private def q7_16 : Q := Q.mk 7 16 (by omega)
private def q1_2 : Q := Q.mk 1 2 (by omega)
private def q3_2 : Q := Q.mk 3 2 (by omega)
private def q2_3 : Q := Q.mk 2 3 (by omega)
private def q2 : Q := Q.ofInt 2

private def r1_4 : R := R.ofQ q1_4
private def r3_8 : R := R.ofQ q3_8
private def r7_16 : R := R.ofQ q7_16
private def r1_2 : R := R.ofQ q1_2
private def r3_2 : R := R.ofQ q3_2
private def r2_3 : R := R.ofQ q2_3
private def r2 : R := R.ofQ q2

private theorem R.mulNN_r2_eq {x : R} (hx : (0 : R) ≤ x) : R.mulNN r2 x = x + x := R.mulNN_two_eq hx

private theorem q_le_decide (a b : QRaw) (h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)) :
    Quotient.mk qSetoid a ≤ Quotient.mk qSetoid b := h

private theorem q_lt_decide (a b : QRaw) (h : a.num * (b.den : Int) < b.num * (a.den : Int)) :
    Quotient.mk qSetoid a < Quotient.mk qSetoid b := h

private theorem q_eq_decide (a b : QRaw) (h : a.num * (b.den : Int) = b.num * (a.den : Int)) :
    Quotient.mk qSetoid a = Quotient.mk qSetoid b := Quotient.sound h

private theorem r_mul_q (a b : QRaw) (ha : 0 ≤ a.num) (hb : 0 ≤ b.num) :
    R.mulNN (R.ofQ (Quotient.mk qSetoid a)) (R.ofQ (Quotient.mk qSetoid b)) =
    R.ofQ (Quotient.mk qSetoid (QRaw.mul a b)) :=
  R.mulNN_ofQ (q_le_decide ⟨0, 1, by omega⟩ a (by dsimp only; omega))
              (q_le_decide ⟨0, 1, by omega⟩ b (by dsimp only; omega))

-- Key rational inequalities and identities
private theorem r0_lt_1_4 : (0 : R) < r1_4 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r1_4_lt_3_8 : r1_4 < r3_8 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r3_8_lt_7_16 : r3_8 < r7_16 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r7_16_lt_1_2 : r7_16 < r1_2 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r1_2_lt_1 : r1_2 < 1 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r1_4_lt_7_16 : r1_4 < r7_16 := R.lt_trans r1_4_lt_3_8 r3_8_lt_7_16
private theorem r3_8_lt_1_2 : r3_8 < r1_2 := R.lt_trans r3_8_lt_7_16 r7_16_lt_1_2
private theorem r1_4_lt_1_2 : r1_4 < r1_2 := R.lt_trans r1_4_lt_3_8 r3_8_lt_1_2
private theorem r0_lt_1_2 : (0 : R) < r1_2 := R.lt_trans r0_lt_1_4 r1_4_lt_1_2
private theorem r0_lt_2_3 : (0 : R) < r2_3 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r0_lt_3_2 : (0 : R) < r3_2 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r0_lt_2 : (0 : R) < r2 := R.ofQ_lt_ofQ.mpr (q_lt_decide _ _ (by decide))
private theorem r1_2_le_2 : r1_2 ≤ r2 := R.ofQ_le_ofQ.mpr (q_le_decide _ _ (by decide))
private theorem r2_3_le_2 : r2_3 ≤ r2 := R.ofQ_le_ofQ.mpr (q_le_decide _ _ (by decide))
private theorem r3_2_le_2 : r3_2 ≤ r2 := R.ofQ_le_ofQ.mpr (q_le_decide _ _ (by decide))
private theorem r1_le_3_2 : (1 : R) ≤ r3_2 := R.ofQ_le_ofQ.mpr (q_le_decide _ _ (by decide))
private theorem r1_le_2 : (1 : R) ≤ r2 := R.ofQ_le_ofQ.mpr (q_le_decide _ _ (by decide))

private theorem r_mul_3_2_2_3 : R.mulNN r3_2 r2_3 = 1 := by
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) = R.ofQ (Quotient.mk qSetoid _)
  rw [r_mul_q _ _ (by decide) (by decide)]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_mul_2_3_3_2 : R.mulNN r2_3 r3_2 = 1 := by
  rw [R.mulNN_comm]; exact r_mul_3_2_2_3

private theorem r_mul_2_1_2 : R.mulNN r2 r1_2 = 1 := by
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) = R.ofQ (Quotient.mk qSetoid _)
  rw [r_mul_q _ _ (by decide) (by decide)]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_mul_1_2_2 : R.mulNN r1_2 r2 = 1 := by
  rw [R.mulNN_comm]; exact r_mul_2_1_2

private theorem r_a_mid1 : R.mulNN r3_2 (r3_8 - r1_4) + r1_4 = r7_16 := by
  have hsub : r3_8 - r1_4 = R.ofQ (Q.mk 1 8 (by omega)) := by
    change R.ofQ q3_8 + -R.ofQ q1_4 = _; rw [R.ofQ_neg, R.ofQ_add]
    exact congrArg R.ofQ (q_eq_decide _ _ (by decide))
  rw [hsub]
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) + R.ofQ _ = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide), R.ofQ_add]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_a_mid2 : R.mulNN r1_2 (r1_2 - r3_8) + r7_16 = r1_2 := by
  have hsub : r1_2 - r3_8 = R.ofQ (Q.mk 1 8 (by omega)) := by
    change R.ofQ q1_2 + -R.ofQ q3_8 = _; rw [R.ofQ_neg, R.ofQ_add]
    exact congrArg R.ofQ (q_eq_decide _ _ (by decide))
  rw [hsub]
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) + R.ofQ _ = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide), R.ofQ_add]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_ainv_mid1 : R.mulNN r2_3 (r7_16 - r1_4) + r1_4 = r3_8 := by
  have hsub : r7_16 - r1_4 = R.ofQ (Q.mk 3 16 (by omega)) := by
    change R.ofQ q7_16 + -R.ofQ q1_4 = _; rw [R.ofQ_neg, R.ofQ_add]
    exact congrArg R.ofQ (q_eq_decide _ _ (by decide))
  rw [hsub]
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) + R.ofQ _ = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide), R.ofQ_add]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_ainv_mid2 : R.mulNN r2 (r1_2 - r7_16) + r3_8 = r1_2 := by
  have hsub : r1_2 - r7_16 = R.ofQ (Q.mk 1 16 (by omega)) := by
    change R.ofQ q1_2 + -R.ofQ q7_16 = _; rw [R.ofQ_neg, R.ofQ_add]
    exact congrArg R.ofQ (q_eq_decide _ _ (by decide))
  rw [hsub]
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) + R.ofQ _ = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide), R.ofQ_add]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_b_mid : R.mulNN r2 r1_4 = r1_2 := by
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide)]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_b_one : R.mulNN r2_3 (1 - r1_4) + r1_2 = 1 := by
  have hsub : (1 : R) - r1_4 = R.ofQ (Q.mk 3 4 (by omega)) := by
    change R.ofQ 1 + -R.ofQ q1_4 = _; rw [R.ofQ_neg, R.ofQ_add]
    exact congrArg R.ofQ (q_eq_decide _ _ (by decide))
  rw [hsub]
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) + R.ofQ _ = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide), R.ofQ_add]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_binv_mid : R.mulNN r1_2 r1_2 = r1_4 := by
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide)]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

private theorem r_binv_one : R.mulNN r3_2 (1 - r1_2) + r1_4 = 1 := by
  have hsub : (1 : R) - r1_2 = R.ofQ (Q.mk 1 2 (by omega)) := by
    change R.ofQ 1 + -R.ofQ q1_2 = _; rw [R.ofQ_neg, R.ofQ_add]
    exact congrArg R.ofQ (q_eq_decide _ _ (by decide))
  rw [hsub]
  change R.mulNN (R.ofQ (Quotient.mk qSetoid _)) (R.ofQ (Quotient.mk qSetoid _)) + R.ofQ _ = R.ofQ _
  rw [r_mul_q _ _ (by decide) (by decide), R.ofQ_add]
  exact congrArg R.ofQ (q_eq_decide _ _ (by decide))

/-! ### Witness B: piecewise linear mapping 0 -> 0, 1/4 -> 1/2, 1 -> 1 -/

private noncomputable def bVal (x : R) : R :=
  if x ≤ r1_4 then R.mulNN r2 x
  else R.mulNN r2_3 (x - r1_4) + r1_2

private noncomputable def bInvVal (y : R) : R :=
  if y ≤ r1_2 then R.mulNN r1_2 y
  else R.mulNN r3_2 (y - r1_2) + r1_4

private theorem bVal_bounds {x : R} (_hx0 : (0 : R) ≤ x) (hx1 : x ≤ 1) :
    (0 : R) ≤ bVal x ∧ bVal x ≤ 1 := by
  unfold bVal; split
  · rename_i h
    exact ⟨R.mulNN_nonneg _ _,
      R.le_trans (R.mulNN_le_mulNN (R.le_refl r2) h) (by rw [r_b_mid]; exact R.le_of_lt r1_2_lt_1)⟩
  · refine ⟨?_, ?_⟩
    · have h1 := R.add_le_add (R.mulNN_nonneg r2_3 (x - r1_4)) (R.le_of_lt r0_lt_1_2)
      rwa [R.add_zero] at h1
    · have hsub : x - r1_4 ≤ 1 - r1_4 := R.sub_le_sub_right hx1 r1_4
      have h1 := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r2_3) hsub) r1_2
      rwa [r_b_one] at h1

private theorem bInvVal_bounds {y : R} (_hy0 : (0 : R) ≤ y) (hy1 : y ≤ 1) :
    (0 : R) ≤ bInvVal y ∧ bInvVal y ≤ 1 := by
  unfold bInvVal; split
  · rename_i h
    exact ⟨R.mulNN_nonneg _ _,
      R.le_trans (R.mulNN_le_mulNN (R.le_refl r1_2) h)
        (by rw [r_binv_mid]; exact R.le_of_lt (R.lt_trans r1_4_lt_1_2 r1_2_lt_1))⟩
  · refine ⟨?_, ?_⟩
    · have h1 := R.add_le_add (R.mulNN_nonneg r3_2 (y - r1_2)) (R.le_of_lt r0_lt_1_4)
      rwa [R.add_zero] at h1
    · have hsub : y - r1_2 ≤ 1 - r1_2 := R.sub_le_sub_right hy1 r1_2
      have h1 := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r3_2) hsub) r1_4
      rwa [r_binv_one] at h1

private theorem bVal_strict_mono {x y : R} (hx0 : (0 : R) ≤ x) (hxy : x < y) :
    bVal x < bVal y := by
  unfold bVal
  by_cases hx : x ≤ r1_4
  · by_cases hy : y ≤ r1_4
    · simp only [hx, hy, ↓reduceIte]; exact R.mulNN_lt_mulNN_of_pos_left r0_lt_2 hx0 hxy
    · simp only [hx, hy, ↓reduceIte]
      have hygt : r1_4 < y := R.not_le.mp hy
      have h1 : R.mulNN r2 x ≤ r1_2 := by
        have := R.mulNN_le_mulNN (R.le_refl r2) hx; rwa [r_b_mid] at this
      have h2 : r1_2 < R.mulNN r2_3 (y - r1_4) + r1_2 := by
        have hpos : (0 : R) < R.mulNN r2_3 (y - r1_4) := by
          have := R.mulNN_lt_mulNN_of_pos_left r0_lt_2_3 (R.le_refl 0) (R.sub_pos.mpr hygt)
          rwa [R.mulNN_zero_right] at this
        have := R.add_lt_add_right hpos r1_2; rwa [R.zero_add] at this
      exact R.lt_of_le_of_lt h1 h2
  · have hy : ¬(y ≤ r1_4) := fun h => hx (R.le_trans (R.le_of_lt hxy) h)
    simp only [hx, hy, ↓reduceIte]
    have hxgt : r1_4 < x := R.not_le.mp hx
    exact R.add_lt_add_right
      (R.mulNN_lt_mulNN_of_pos_left r0_lt_2_3 (R.le_of_lt (R.sub_pos.mpr hxgt)) (R.add_lt_add_right hxy (-r1_4)))
      r1_2

private theorem bVal_lip2 {x y : R} (hx0 : (0 : R) ≤ x) (hxy : x ≤ y) :
    bVal y - bVal x ≤ (y - x) + (y - x) := by
  have hseg1 : ∀ u v : R, (0 : R) ≤ u → u ≤ v → v ≤ r1_4 →
      bVal v - bVal u ≤ (v - u) + (v - u) := by
    intro u v hu0 huv hv
    have hu : u ≤ r1_4 := R.le_trans huv hv
    unfold bVal; simp only [hu, hv, ↓reduceIte]
    rw [← R.mulNN_sub (R.le_of_lt r0_lt_2) hu0 huv, R.mulNN_r2_eq (R.sub_nonneg.mpr huv)]
    exact R.le_refl _
  have hseg2 : ∀ u v : R, r1_4 ≤ u → u ≤ v →
      bVal v - bVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv
    have hb_at : ∀ z : R, r1_4 ≤ z → bVal z = R.mulNN r2_3 (z - r1_4) + r1_2 := by
      intro z hz; unfold bVal; split
      · rename_i hzle
        have heq : z = r1_4 := R.le_antisymm hzle hz
        rw [heq, r_b_mid, R.sub_self, R.mulNN_zero_right, R.zero_add]
      · rfl
    rw [hb_at v (R.le_trans hu huv), hb_at u hu, R.add_sub_add_right,
        ← R.mulNN_sub (R.le_of_lt r0_lt_2_3) (R.sub_nonneg.mpr hu) (R.sub_le_sub_right huv r1_4)]
    have hdiff : (v - r1_4) - (u - r1_4) = v - u := by
      change (v + -r1_4) + -(u + -r1_4) = v + -u
      rw [R.neg_add, R.neg_neg, R.add_assoc, ← R.add_assoc (-r1_4) (-u) r1_4,
          R.add_comm (-r1_4) (-u), R.add_assoc (-u) (-r1_4) r1_4, R.add_left_neg, R.add_zero]
    rw [hdiff]
    exact R.le_trans (R.mulNN_le_mulNN r2_3_le_2 (R.le_refl _))
      (by rw [R.mulNN_r2_eq (R.sub_nonneg.mpr huv)]; exact R.le_refl _)
  by_cases hy : y ≤ r1_4
  · exact hseg1 x y hx0 hxy hy
  · by_cases hx : x ≤ r1_4
    · have h1 := hseg1 x r1_4 hx0 hx (R.le_refl r1_4)
      have h2 := hseg2 r1_4 y (R.le_refl r1_4) (R.le_of_lt (R.not_le.mp hy))
      have h3 := R.add_le_add h2 h1
      rw [R.sub_add_sub] at h3
      rwa [R.double_sub_add x r1_4 y] at h3
    · exact hseg2 x y (R.le_of_lt (R.not_le.mp hx)) hxy

private theorem bInvVal_lip2 {x y : R} (hx0 : (0 : R) ≤ x) (hxy : x ≤ y) :
    bInvVal y - bInvVal x ≤ (y - x) + (y - x) := by
  have hseg1 : ∀ u v : R, (0 : R) ≤ u → u ≤ v → v ≤ r1_2 →
      bInvVal v - bInvVal u ≤ (v - u) + (v - u) := by
    intro u v hu0 huv hv
    have hu : u ≤ r1_2 := R.le_trans huv hv
    unfold bInvVal; simp only [hu, hv, ↓reduceIte]
    rw [← R.mulNN_sub (R.le_of_lt r0_lt_1_2) hu0 huv]
    exact R.le_trans (R.mulNN_le_mulNN r1_2_le_2 (R.le_refl _))
      (by rw [R.mulNN_r2_eq (R.sub_nonneg.mpr huv)]; exact R.le_refl _)
  have hseg2 : ∀ u v : R, r1_2 ≤ u → u ≤ v →
      bInvVal v - bInvVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv
    have hb_at : ∀ z : R, r1_2 ≤ z → bInvVal z = R.mulNN r3_2 (z - r1_2) + r1_4 := by
      intro z hz; unfold bInvVal; split
      · rename_i hzle
        have heq : z = r1_2 := R.le_antisymm hzle hz
        rw [heq, r_binv_mid, R.sub_self, R.mulNN_zero_right, R.zero_add]
      · rfl
    rw [hb_at v (R.le_trans hu huv), hb_at u hu, R.add_sub_add_right,
        ← R.mulNN_sub (R.le_of_lt r0_lt_3_2) (R.sub_nonneg.mpr hu) (R.sub_le_sub_right huv r1_2)]
    have hdiff : (v - r1_2) - (u - r1_2) = v - u := by
      change (v + -r1_2) + -(u + -r1_2) = v + -u
      rw [R.neg_add, R.neg_neg, R.add_assoc, ← R.add_assoc (-r1_2) (-u) r1_2,
          R.add_comm (-r1_2) (-u), R.add_assoc (-u) (-r1_2) r1_2, R.add_left_neg, R.add_zero]
    rw [hdiff]
    exact R.le_trans (R.mulNN_le_mulNN r3_2_le_2 (R.le_refl _))
      (by rw [R.mulNN_r2_eq (R.sub_nonneg.mpr huv)]; exact R.le_refl _)
  by_cases hy : y ≤ r1_2
  · exact hseg1 x y hx0 hxy hy
  · by_cases hx : x ≤ r1_2
    · have h1 := hseg1 x r1_2 hx0 hx (R.le_refl r1_2)
      have h2 := hseg2 r1_2 y (R.le_refl r1_2) (R.le_of_lt (R.not_le.mp hy))
      have h3 := R.add_le_add h2 h1
      rw [R.sub_add_sub] at h3
      rwa [R.double_sub_add x r1_2 y] at h3
    · exact hseg2 x y (R.le_of_lt (R.not_le.mp hx)) hxy

private noncomputable def witnessB : Homeo01 where
  toFun := fun x => ⟨bVal x.val, (bVal_bounds x.ge0 x.le1).1, (bVal_bounds x.ge0 x.le1).2⟩
  invFun := fun y => ⟨bInvVal y.val, (bInvVal_bounds y.ge0 y.le1).1, (bInvVal_bounds y.ge0 y.le1).2⟩
  left_inv := fun x => by
    apply I01.ext; change bInvVal (bVal x.val) = x.val
    unfold bVal bInvVal
    by_cases hx : x.val ≤ r1_4
    · have hle : R.mulNN r2 x.val ≤ r1_2 := by
        have := R.mulNN_le_mulNN (R.le_refl r2) hx; rwa [r_b_mid] at this
      simp only [hx, hle, ↓reduceIte]
      rw [← R.mulNN_assoc, r_mul_1_2_2, R.mulNN_one_left x.ge0]
    · have hgt : r1_4 < x.val := R.not_le.mp hx
      have hpos : (0 : R) < R.mulNN r2_3 (x.val - r1_4) := by
        have := R.mulNN_lt_mulNN_of_pos_left r0_lt_2_3 (R.le_refl 0) (R.sub_pos.mpr hgt)
        rwa [R.mulNN_zero_right] at this
      have hnotle : ¬(R.mulNN r2_3 (x.val - r1_4) + r1_2 ≤ r1_2) := by
        rw [R.not_le]; have := R.add_lt_add_right hpos r1_2; rwa [R.zero_add] at this
      simp only [hx, hnotle, ↓reduceIte]
      rw [R.add_sub_cancel, ← R.mulNN_assoc, r_mul_3_2_2_3,
          R.mulNN_one_left (R.le_of_lt (R.sub_pos.mpr hgt)), R.sub_add_cancel]
  right_inv := fun y => by
    apply I01.ext; change bVal (bInvVal y.val) = y.val
    unfold bVal bInvVal
    by_cases hy : y.val ≤ r1_2
    · have hle : R.mulNN r1_2 y.val ≤ r1_4 := by
        have := R.mulNN_le_mulNN (R.le_refl r1_2) hy; rwa [r_binv_mid] at this
      simp only [hy, hle, ↓reduceIte]
      rw [← R.mulNN_assoc, r_mul_2_1_2, R.mulNN_one_left y.ge0]
    · have hgt : r1_2 < y.val := R.not_le.mp hy
      have hpos : (0 : R) < R.mulNN r3_2 (y.val - r1_2) := by
        have := R.mulNN_lt_mulNN_of_pos_left r0_lt_3_2 (R.le_refl 0) (R.sub_pos.mpr hgt)
        rwa [R.mulNN_zero_right] at this
      have hnotle : ¬(R.mulNN r3_2 (y.val - r1_2) + r1_4 ≤ r1_4) := by
        rw [R.not_le]; have := R.add_lt_add_right hpos r1_4; rwa [R.zero_add] at this
      simp only [hy, hnotle, ↓reduceIte]
      rw [R.add_sub_cancel, ← R.mulNN_assoc, r_mul_2_3_3_2,
          R.mulNN_one_left (R.le_of_lt (R.sub_pos.mpr hgt)), R.sub_add_cancel]
  strict_mono := fun x y hxy => bVal_strict_mono x.ge0 hxy
  map_zero := by
    apply I01.ext; change bVal 0 = 0
    unfold bVal; simp only [R.le_of_lt r0_lt_1_4, ↓reduceIte, R.mulNN_zero_right]
  map_one := by
    apply I01.ext; change bVal 1 = 1
    have hnot : ¬((1 : R) ≤ r1_4) := R.not_le.mpr (R.lt_trans r1_4_lt_1_2 r1_2_lt_1)
    unfold bVal; simp only [hnot, ↓reduceIte]; exact r_b_one
  uc_to := unifCont_of_lipschitz2 _
    (fun x y hxy => by
      by_cases heq : x.val = y.val
      · rw [I01.ext heq]; exact R.le_refl _
      · exact R.le_of_lt (bVal_strict_mono x.ge0 ((R.lt_iff_le_not_le _ _).mpr ⟨hxy, fun h => heq (R.le_antisymm hxy h)⟩)))
    (fun x y hxy => bVal_lip2 x.ge0 hxy)
  uc_inv := unifCont_of_lipschitz2 _
    (fun x y hxy => by
      unfold bInvVal
      by_cases hx : x.val ≤ r1_2
      · by_cases hy : y.val ≤ r1_2
        · simp only [hx, hy, ↓reduceIte]; exact R.mulNN_le_mulNN (R.le_refl r1_2) hxy
        · simp only [hx, hy, ↓reduceIte]
          have h1 : R.mulNN r1_2 x.val ≤ r1_4 := by
            have := R.mulNN_le_mulNN (R.le_refl r1_2) hx; rwa [r_binv_mid] at this
          have h2 : r1_4 ≤ R.mulNN r3_2 (y.val - r1_2) + r1_4 := by
            have := R.add_le_add_right (R.mulNN_nonneg r3_2 (y.val - r1_2)) r1_4; rwa [R.zero_add] at this
          exact R.le_trans h1 h2
      · have hy : ¬(y.val ≤ r1_2) := fun h => hx (R.le_trans hxy h)
        simp only [hx, hy, ↓reduceIte]
        exact R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r3_2) (R.sub_le_sub_right hxy r1_2)) r1_4)
    (fun x y hxy => bInvVal_lip2 x.ge0 hxy)

private theorem witnessB_ge_id (x : I01) : x.val ≤ (witnessB.toFun x).val := by
  change x.val ≤ bVal x.val; unfold bVal
  by_cases hx : x.val ≤ r1_4
  · simp only [hx, ↓reduceIte]
    have h := R.mulNN_le_mulNN r1_le_2 (R.le_refl x.val)
    rwa [R.mulNN_one_left x.ge0] at h
  · simp only [hx, ↓reduceIte]
    -- x ≤ (2/3)(x - 1/4) + 1/2  <=>  (1/3)(1 - x) ≥ 0, i.e., x ≤ 1!
    -- Direct proof: 1 - bVal x = (2/3)(1 - x) ≤ 1 - x => x ≤ bVal x!
    have hxgt : r1_4 < x.val := R.not_le.mp hx
    have hsum : (1 - x.val) + (x.val - r1_4) = 1 - r1_4 := R.sub_add_sub r1_4 x.val 1
    have h1 : R.mulNN r2_3 (1 - x.val) + R.mulNN r2_3 (x.val - r1_4) = R.mulNN r2_3 (1 - r1_4) := by
      rw [← R.mulNN_left_distrib (R.le_of_lt r0_lt_2_3) (R.sub_nonneg.mpr x.le1) (R.le_of_lt (R.sub_pos.mpr hxgt)), hsum]
    have h2 : R.mulNN r2_3 (1 - x.val) + (R.mulNN r2_3 (x.val - r1_4) + r1_2) = 1 := by
      rw [← R.add_assoc, h1, r_b_one]
    have h23_le1 : r2_3 ≤ 1 := R.ofQ_le_ofQ.mpr (q_le_decide _ _ (by decide))
    have h3 : R.mulNN r2_3 (1 - x.val) ≤ 1 - x.val := by
      have h := R.mulNN_le_mulNN h23_le1 (R.le_refl (1 - x.val))
      rwa [R.mulNN_one_left (R.sub_nonneg.mpr x.le1)] at h
    have h4 := R.add_le_add_right h3 (R.mulNN r2_3 (x.val - r1_4) + r1_2)
    rw [h2] at h4
    have h5 := R.add_le_add_right h4 (x.val - 1)
    have eL : (1 : R) + (x.val - 1) = x.val := by
      change 1 + (x.val + -1) = x.val; rw [R.add_comm x.val (-1), ← R.add_assoc, R.add_right_neg, R.zero_add]
    have eR : (1 - x.val) + (R.mulNN r2_3 (x.val - r1_4) + r1_2) + (x.val - 1) =
              R.mulNN r2_3 (x.val - r1_4) + r1_2 := by
      rw [R.add_comm (1 - x.val), R.add_assoc]
      have h0 : (1 - x.val) + (x.val - 1) = 0 := by rw [R.sub_add_sub, R.sub_self]
      rw [h0, R.add_zero]
    rwa [eL, eR] at h5

private theorem witnessB_at_1_4 :
    (witnessB.toFun ⟨r1_4, R.le_of_lt r0_lt_1_4, R.le_of_lt (R.lt_trans r1_4_lt_1_2 r1_2_lt_1)⟩).val = r1_2 := by
  change bVal r1_4 = r1_2; unfold bVal; simp only [R.le_refl r1_4, ↓reduceIte]; exact r_b_mid

/-! ### Witness A: piecewise linear supported on [1/4, 1/2], mapping 3/8 -> 7/16 -/

private noncomputable def aVal (x : R) : R :=
  if x ≤ r1_4 then x
  else if x ≤ r3_8 then R.mulNN r3_2 (x - r1_4) + r1_4
  else if x ≤ r1_2 then R.mulNN r1_2 (x - r3_8) + r7_16
  else x

private noncomputable def aInvVal (y : R) : R :=
  if y ≤ r1_4 then y
  else if y ≤ r7_16 then R.mulNN r2_3 (y - r1_4) + r1_4
  else if y ≤ r1_2 then R.mulNN r2 (y - r7_16) + r3_8
  else y

private theorem aVal_bounds {x : R} (hx0 : (0 : R) ≤ x) (hx1 : x ≤ 1) :
    (0 : R) ≤ aVal x ∧ aVal x ≤ 1 := by
  unfold aVal
  by_cases h1 : x ≤ r1_4
  · simp only [h1, ↓reduceIte]; exact ⟨hx0, hx1⟩
  · by_cases h2 : x ≤ r3_8
    · simp only [h1, h2, ↓reduceIte]
      have hge : r1_4 ≤ R.mulNN r3_2 (x - r1_4) + r1_4 := by
        have := R.add_le_add_right (R.mulNN_nonneg r3_2 (x - r1_4)) r1_4; rwa [R.zero_add] at this
      have hle : R.mulNN r3_2 (x - r1_4) + r1_4 ≤ r7_16 := by
        have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r3_2) (R.sub_le_sub_right h2 r1_4)) r1_4
        rwa [r_a_mid1] at this
      exact ⟨R.le_trans (R.le_of_lt r0_lt_1_4) hge, R.le_trans hle (R.le_of_lt (R.lt_trans r7_16_lt_1_2 r1_2_lt_1))⟩
    · by_cases h3 : x ≤ r1_2
      · simp only [h1, h2, h3, ↓reduceIte]
        have hge : r7_16 ≤ R.mulNN r1_2 (x - r3_8) + r7_16 := by
          have := R.add_le_add_right (R.mulNN_nonneg r1_2 (x - r3_8)) r7_16; rwa [R.zero_add] at this
        have hle : R.mulNN r1_2 (x - r3_8) + r7_16 ≤ r1_2 := by
          have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r1_2) (R.sub_le_sub_right h3 r3_8)) r7_16
          rwa [r_a_mid2] at this
        exact ⟨R.le_trans (R.le_of_lt (R.lt_trans r0_lt_1_4 r1_4_lt_7_16)) hge,
               R.le_trans hle (R.le_of_lt r1_2_lt_1)⟩
      · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨hx0, hx1⟩

private theorem aInvVal_bounds {y : R} (hy0 : (0 : R) ≤ y) (hy1 : y ≤ 1) :
    (0 : R) ≤ aInvVal y ∧ aInvVal y ≤ 1 := by
  unfold aInvVal
  by_cases h1 : y ≤ r1_4
  · simp only [h1, ↓reduceIte]; exact ⟨hy0, hy1⟩
  · by_cases h2 : y ≤ r7_16
    · simp only [h1, h2, ↓reduceIte]
      have hge : r1_4 ≤ R.mulNN r2_3 (y - r1_4) + r1_4 := by
        have := R.add_le_add_right (R.mulNN_nonneg r2_3 (y - r1_4)) r1_4; rwa [R.zero_add] at this
      have hle : R.mulNN r2_3 (y - r1_4) + r1_4 ≤ r3_8 := by
        have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r2_3) (R.sub_le_sub_right h2 r1_4)) r1_4
        rwa [r_ainv_mid1] at this
      exact ⟨R.le_trans (R.le_of_lt r0_lt_1_4) hge, R.le_trans hle (R.le_of_lt (R.lt_trans r3_8_lt_1_2 r1_2_lt_1))⟩
    · by_cases h3 : y ≤ r1_2
      · simp only [h1, h2, h3, ↓reduceIte]
        have hge : r3_8 ≤ R.mulNN r2 (y - r7_16) + r3_8 := by
          have := R.add_le_add_right (R.mulNN_nonneg r2 (y - r7_16)) r3_8; rwa [R.zero_add] at this
        have hle : R.mulNN r2 (y - r7_16) + r3_8 ≤ r1_2 := by
          have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r2) (R.sub_le_sub_right h3 r7_16)) r3_8
          rwa [r_ainv_mid2] at this
        exact ⟨R.le_trans (R.le_of_lt (R.lt_trans r0_lt_1_4 r1_4_lt_3_8)) hge,
               R.le_trans hle (R.le_of_lt r1_2_lt_1)⟩
      · simp only [h1, h2, h3, ↓reduceIte]; exact ⟨hy0, hy1⟩

private theorem aVal_ge_id (x : R) : x ≤ aVal x := by
  unfold aVal
  by_cases h1 : x ≤ r1_4
  · simp only [h1, ↓reduceIte]; exact R.le_refl x
  · by_cases h2 : x ≤ r3_8
    · simp only [h1, h2, ↓reduceIte]
      have hgt : r1_4 < x := R.not_le.mp h1
      have h3 := R.mulNN_le_mulNN r1_le_3_2 (R.le_refl (x - r1_4))
      rw [R.mulNN_one_left (R.le_of_lt (R.sub_pos.mpr hgt))] at h3
      have h4 := R.add_le_add_right h3 r1_4
      rwa [R.sub_add_cancel] at h4
    · by_cases h3 : x ≤ r1_2
      · simp only [h1, h2, h3, ↓reduceIte]
        -- 1/2 - aVal x = (1/2)(1/2 - x) ≤ 1/2 - x => x ≤ aVal x
        have hxgt : r3_8 < x := R.not_le.mp h2
        have hsum : (r1_2 - x) + (x - r3_8) = r1_2 - r3_8 := R.sub_add_sub r3_8 x r1_2
        have h4 : R.mulNN r1_2 (r1_2 - x) + R.mulNN r1_2 (x - r3_8) = R.mulNN r1_2 (r1_2 - r3_8) := by
          rw [← R.mulNN_left_distrib (R.le_of_lt r0_lt_1_2) (R.sub_nonneg.mpr h3) (R.le_of_lt (R.sub_pos.mpr hxgt)), hsum]
        have h5 : R.mulNN r1_2 (r1_2 - x) + (R.mulNN r1_2 (x - r3_8) + r7_16) = r1_2 := by
          rw [← R.add_assoc, h4, r_a_mid2]
        have h6 : R.mulNN r1_2 (r1_2 - x) ≤ r1_2 - x := by
          have h := R.mulNN_le_mulNN (R.le_of_lt r1_2_lt_1) (R.le_refl (r1_2 - x))
          rwa [R.mulNN_one_left (R.sub_nonneg.mpr h3)] at h
        have h7 := R.add_le_add_right h6 (R.mulNN r1_2 (x - r3_8) + r7_16)
        rw [h5] at h7
        have h8 := R.add_le_add_right h7 (x - r1_2)
        have eL : r1_2 + (x - r1_2) = x := by
          change r1_2 + (x + -r1_2) = x; rw [R.add_comm x (-r1_2), ← R.add_assoc, R.add_right_neg, R.zero_add]
        have eR : (r1_2 - x) + (R.mulNN r1_2 (x - r3_8) + r7_16) + (x - r1_2) =
                  R.mulNN r1_2 (x - r3_8) + r7_16 := by
          rw [R.add_comm (r1_2 - x), R.add_assoc]
          have h0 : (r1_2 - x) + (x - r1_2) = 0 := by rw [R.sub_add_sub, R.sub_self]
          rw [h0, R.add_zero]
        rwa [eL, eR] at h8
      · simp only [h1, h2, h3, ↓reduceIte]; exact R.le_refl x

private theorem aVal_strict_mono {x y : R} (hxy : x < y) : aVal x < aVal y := by
  have hlt1 : ∀ z, r1_4 < z → z ≤ r3_8 → r1_4 < aVal z ∧ aVal z ≤ r7_16 := by
    intro z hz1 hz2
    have h1 : ¬(z ≤ r1_4) := R.not_le.mpr hz1
    unfold aVal; simp only [h1, hz2, ↓reduceIte]
    constructor
    · have hpos : (0 : R) < R.mulNN r3_2 (z - r1_4) := by
        have := R.mulNN_lt_mulNN_of_pos_left r0_lt_3_2 (R.le_refl 0) (R.sub_pos.mpr hz1)
        rwa [R.mulNN_zero_right] at this
      have := R.add_lt_add_right hpos r1_4; rwa [R.zero_add] at this
    · have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r3_2) (R.sub_le_sub_right hz2 r1_4)) r1_4
      rwa [r_a_mid1] at this
  have hlt2 : ∀ z, r3_8 < z → z ≤ r1_2 → r7_16 < aVal z ∧ aVal z ≤ r1_2 := by
    intro z hz1 hz2
    have h1 : ¬(z ≤ r1_4) := R.not_le.mpr (R.lt_trans r1_4_lt_3_8 hz1)
    have h2 : ¬(z ≤ r3_8) := R.not_le.mpr hz1
    unfold aVal; simp only [h1, h2, hz2, ↓reduceIte]
    constructor
    · have hpos : (0 : R) < R.mulNN r1_2 (z - r3_8) := by
        have := R.mulNN_lt_mulNN_of_pos_left r0_lt_1_2 (R.le_refl 0) (R.sub_pos.mpr hz1)
        rwa [R.mulNN_zero_right] at this
      have := R.add_lt_add_right hpos r7_16; rwa [R.zero_add] at this
    · have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r1_2) (R.sub_le_sub_right hz2 r3_8)) r7_16
      rwa [r_a_mid2] at this
  by_cases hx1 : x ≤ r1_4
  · have hax : aVal x = x := by unfold aVal; simp only [hx1, ↓reduceIte]
    rw [hax]
    by_cases hy1 : y ≤ r1_4
    · unfold aVal; simp only [hy1, ↓reduceIte]; exact hxy
    · by_cases hy2 : y ≤ r3_8
      · exact R.lt_of_le_of_lt hx1 (hlt1 y (R.not_le.mp hy1) hy2).1
      · by_cases hy3 : y ≤ r1_2
        · exact R.lt_of_le_of_lt hx1 (R.lt_trans r1_4_lt_7_16 (hlt2 y (R.not_le.mp hy2) hy3).1)
        · have hay : aVal y = y := by unfold aVal; simp only [hy1, hy2, hy3, ↓reduceIte]
          rw [hay]; exact hxy
  · by_cases hx2 : x ≤ r3_8
    · by_cases hy2 : y ≤ r3_8
      · have hy1 : ¬(y ≤ r1_4) := fun h => hx1 (R.le_trans (R.le_of_lt hxy) h)
        unfold aVal; simp only [hx1, hx2, hy1, hy2, ↓reduceIte]
        exact R.add_lt_add_right
          (R.mulNN_lt_mulNN_of_pos_left r0_lt_3_2 (R.le_of_lt (R.sub_pos.mpr (R.not_le.mp hx1)))
            (R.add_lt_add_right hxy (-r1_4))) r1_4
      · by_cases hy3 : y ≤ r1_2
        · exact R.lt_of_le_of_lt (hlt1 x (R.not_le.mp hx1) hx2).2 (hlt2 y (R.not_le.mp hy2) hy3).1
        · have hy1 : ¬(y ≤ r1_4) := fun h => hx1 (R.le_trans (R.le_of_lt hxy) h)
          have hay : aVal y = y := by unfold aVal; simp only [hy1, hy2, hy3, ↓reduceIte]
          rw [hay]
          exact R.lt_of_le_of_lt (hlt1 x (R.not_le.mp hx1) hx2).2 (R.lt_trans r7_16_lt_1_2 (R.not_le.mp hy3))
    · by_cases hx3 : x ≤ r1_2
      · by_cases hy3 : y ≤ r1_2
        · have hy1 : ¬(y ≤ r1_4) := fun h => hx1 (R.le_trans (R.le_of_lt hxy) h)
          have hy2 : ¬(y ≤ r3_8) := fun h => hx2 (R.le_trans (R.le_of_lt hxy) h)
          unfold aVal; simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte]
          exact R.add_lt_add_right
            (R.mulNN_lt_mulNN_of_pos_left r0_lt_1_2 (R.le_of_lt (R.sub_pos.mpr (R.not_le.mp hx2)))
              (R.add_lt_add_right hxy (-r3_8))) r7_16
        · have hy1 : ¬(y ≤ r1_4) := fun h => hx1 (R.le_trans (R.le_of_lt hxy) h)
          have hy2 : ¬(y ≤ r3_8) := fun h => hx2 (R.le_trans (R.le_of_lt hxy) h)
          have hay : aVal y = y := by unfold aVal; simp only [hy1, hy2, hy3, ↓reduceIte]
          rw [hay]; exact R.lt_of_le_of_lt (hlt2 x (R.not_le.mp hx2) hx3).2 (R.not_le.mp hy3)
      · have hy1 : ¬(y ≤ r1_4) := fun h => hx1 (R.le_trans (R.le_of_lt hxy) h)
        have hy2 : ¬(y ≤ r3_8) := fun h => hx2 (R.le_trans (R.le_of_lt hxy) h)
        have hy3 : ¬(y ≤ r1_2) := fun h => hx3 (R.le_trans (R.le_of_lt hxy) h)
        unfold aVal; simp only [hx1, hx2, hx3, hy1, hy2, hy3, ↓reduceIte]; exact hxy

private theorem aVal_left_inv (x : R) : aInvVal (aVal x) = x := by
  by_cases h1 : x ≤ r1_4
  · unfold aVal aInvVal; simp only [h1, ↓reduceIte]
  · by_cases h2 : x ≤ r3_8
    · have hxgt : r1_4 < x := R.not_le.mp h1
      have hpos : (0 : R) < R.mulNN r3_2 (x - r1_4) := by
        have := R.mulNN_lt_mulNN_of_pos_left r0_lt_3_2 (R.le_refl 0) (R.sub_pos.mpr hxgt)
        rwa [R.mulNN_zero_right] at this
      have hnot1 : ¬(R.mulNN r3_2 (x - r1_4) + r1_4 ≤ r1_4) := by
        rw [R.not_le]; have := R.add_lt_add_right hpos r1_4; rwa [R.zero_add] at this
      have hle2 : R.mulNN r3_2 (x - r1_4) + r1_4 ≤ r7_16 := by
        have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r3_2) (R.sub_le_sub_right h2 r1_4)) r1_4
        rwa [r_a_mid1] at this
      unfold aVal aInvVal; simp only [h1, h2, hnot1, hle2, ↓reduceIte]
      rw [R.add_sub_cancel, ← R.mulNN_assoc, r_mul_2_3_3_2,
          R.mulNN_one_left (R.le_of_lt (R.sub_pos.mpr hxgt)), R.sub_add_cancel]
    · by_cases h3 : x ≤ r1_2
      · have hxgt : r3_8 < x := R.not_le.mp h2
        have hpos : (0 : R) < R.mulNN r1_2 (x - r3_8) := by
          have := R.mulNN_lt_mulNN_of_pos_left r0_lt_1_2 (R.le_refl 0) (R.sub_pos.mpr hxgt)
          rwa [R.mulNN_zero_right] at this
        have hgt7 : r7_16 < R.mulNN r1_2 (x - r3_8) + r7_16 := by
          have := R.add_lt_add_right hpos r7_16; rwa [R.zero_add] at this
        have hnot1 : ¬(R.mulNN r1_2 (x - r3_8) + r7_16 ≤ r1_4) := R.not_le.mpr (R.lt_trans r1_4_lt_7_16 hgt7)
        have hnot2 : ¬(R.mulNN r1_2 (x - r3_8) + r7_16 ≤ r7_16) := R.not_le.mpr hgt7
        have hle3 : R.mulNN r1_2 (x - r3_8) + r7_16 ≤ r1_2 := by
          have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r1_2) (R.sub_le_sub_right h3 r3_8)) r7_16
          rwa [r_a_mid2] at this
        unfold aVal aInvVal; simp only [h1, h2, h3, hnot1, hnot2, hle3, ↓reduceIte]
        rw [R.add_sub_cancel, ← R.mulNN_assoc, r_mul_2_1_2,
            R.mulNN_one_left (R.le_of_lt (R.sub_pos.mpr hxgt)), R.sub_add_cancel]
      · have hnot7 : ¬(x ≤ r7_16) := fun h => h3 (R.le_trans h (R.le_of_lt r7_16_lt_1_2))
        unfold aVal aInvVal; simp only [h1, h2, h3, hnot7, ↓reduceIte]

private theorem aVal_right_inv (y : R) : aVal (aInvVal y) = y := by
  by_cases h1 : y ≤ r1_4
  · unfold aVal aInvVal; simp only [h1, ↓reduceIte]
  · by_cases h2 : y ≤ r7_16
    · have hygt : r1_4 < y := R.not_le.mp h1
      have hpos : (0 : R) < R.mulNN r2_3 (y - r1_4) := by
        have := R.mulNN_lt_mulNN_of_pos_left r0_lt_2_3 (R.le_refl 0) (R.sub_pos.mpr hygt)
        rwa [R.mulNN_zero_right] at this
      have hnot1 : ¬(R.mulNN r2_3 (y - r1_4) + r1_4 ≤ r1_4) := by
        rw [R.not_le]; have := R.add_lt_add_right hpos r1_4; rwa [R.zero_add] at this
      have hle2 : R.mulNN r2_3 (y - r1_4) + r1_4 ≤ r3_8 := by
        have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r2_3) (R.sub_le_sub_right h2 r1_4)) r1_4
        rwa [r_ainv_mid1] at this
      unfold aVal aInvVal; simp only [h1, h2, hnot1, hle2, ↓reduceIte]
      rw [R.add_sub_cancel, ← R.mulNN_assoc, r_mul_3_2_2_3,
          R.mulNN_one_left (R.le_of_lt (R.sub_pos.mpr hygt)), R.sub_add_cancel]
    · by_cases h3 : y ≤ r1_2
      · have hygt : r7_16 < y := R.not_le.mp h2
        have hpos : (0 : R) < R.mulNN r2 (y - r7_16) := by
          have := R.mulNN_lt_mulNN_of_pos_left r0_lt_2 (R.le_refl 0) (R.sub_pos.mpr hygt)
          rwa [R.mulNN_zero_right] at this
        have hgt3 : r3_8 < R.mulNN r2 (y - r7_16) + r3_8 := by
          have := R.add_lt_add_right hpos r3_8; rwa [R.zero_add] at this
        have hnot1 : ¬(R.mulNN r2 (y - r7_16) + r3_8 ≤ r1_4) := R.not_le.mpr (R.lt_trans r1_4_lt_3_8 hgt3)
        have hnot2 : ¬(R.mulNN r2 (y - r7_16) + r3_8 ≤ r3_8) := R.not_le.mpr hgt3
        have hle3 : R.mulNN r2 (y - r7_16) + r3_8 ≤ r1_2 := by
          have := R.add_le_add_right (R.mulNN_le_mulNN (R.le_refl r2) (R.sub_le_sub_right h3 r7_16)) r3_8
          rwa [r_ainv_mid2] at this
        unfold aVal aInvVal; simp only [h1, h2, h3, hnot1, hnot2, hle3, ↓reduceIte]
        rw [R.add_sub_cancel, ← R.mulNN_assoc, r_mul_1_2_2,
            R.mulNN_one_left (R.le_of_lt (R.sub_pos.mpr hygt)), R.sub_add_cancel]
      · have hnot3 : ¬(y ≤ r3_8) := fun h => h3 (R.le_trans h (R.le_of_lt r3_8_lt_1_2))
        unfold aVal aInvVal; simp only [h1, h2, h3, hnot3, ↓reduceIte]

-- Helper: glue Lipschitz-2 across a breakpoint c
private theorem lip2_glue (f : R → R) (c : R)
    (hL : ∀ u v, u ≤ v → v ≤ c → f v - f u ≤ (v - u) + (v - u))
    (hR : ∀ u v, c ≤ u → u ≤ v → f v - f u ≤ (v - u) + (v - u)) :
    ∀ u v, u ≤ v → f v - f u ≤ (v - u) + (v - u) := by
  intro u v huv
  by_cases hv : v ≤ c
  · exact hL u v huv hv
  · by_cases hu : u ≤ c
    · have h1 := hL u c hu (R.le_refl c)
      have h2 := hR c v (R.le_refl c) (R.le_of_lt (R.not_le.mp hv))
      have h3 := R.add_le_add h2 h1
      rw [R.sub_add_sub] at h3
      rwa [R.double_sub_add u c v] at h3
    · exact hR u v (R.le_of_lt (R.not_le.mp hu)) huv

private theorem lip2_linear {m c d u v : R} (hm0 : (0 : R) ≤ m) (hm2 : m ≤ r2)
    (hc : c ≤ u) (huv : u ≤ v) :
    (R.mulNN m (v - c) + d) - (R.mulNN m (u - c) + d) ≤ (v - u) + (v - u) := by
  rw [R.add_sub_add_right, ← R.mulNN_sub hm0 (R.sub_nonneg.mpr hc) (R.sub_le_sub_right huv c)]
  have hdiff : (v - c) - (u - c) = v - u := by
    change (v + -c) + -(u + -c) = v + -u
    rw [R.neg_add, R.neg_neg, R.add_assoc, ← R.add_assoc (-c) (-u) c,
        R.add_comm (-c) (-u), R.add_assoc (-u) (-c) c, R.add_left_neg, R.add_zero]
  rw [hdiff]
  exact R.le_trans (R.mulNN_le_mulNN hm2 (R.le_refl _))
    (by rw [R.mulNN_r2_eq (R.sub_nonneg.mpr huv)]; exact R.le_refl _)

private theorem aVal_lip2 : ∀ u v : R, u ≤ v → aVal v - aVal u ≤ (v - u) + (v - u) := by
  have h1 : ∀ u v, u ≤ v → v ≤ r1_4 → aVal v - aVal u ≤ (v - u) + (v - u) := by
    intro u v huv hv
    have hu : u ≤ r1_4 := R.le_trans huv hv
    unfold aVal; simp only [hu, hv, ↓reduceIte]
    have hnn := R.sub_nonneg.mpr huv
    have := R.add_le_add_left hnn (v - u); rwa [R.add_zero] at this
  have h2 : ∀ u v, r1_4 ≤ u → u ≤ v → v ≤ r3_8 → aVal v - aVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv hv
    have ha : ∀ z, r1_4 ≤ z → z ≤ r3_8 → aVal z = R.mulNN r3_2 (z - r1_4) + r1_4 := by
      intro z hz1 hz2; unfold aVal; split
      · rename_i hle; have heq := R.le_antisymm hle hz1
        rw [heq, R.sub_self, R.mulNN_zero_right, R.zero_add]
      · rfl
    rw [ha v (R.le_trans hu huv) hv, ha u hu (R.le_trans huv hv)]
    exact lip2_linear (R.le_of_lt r0_lt_3_2) r3_2_le_2 hu huv
  have h3 : ∀ u v, r3_8 ≤ u → u ≤ v → v ≤ r1_2 → aVal v - aVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv hv
    have ha : ∀ z, r3_8 ≤ z → z ≤ r1_2 → aVal z = R.mulNN r1_2 (z - r3_8) + r7_16 := by
      intro z hz1 hz2; unfold aVal
      have hn1 : ¬(z ≤ r1_4) := R.not_le.mpr (R.lt_of_lt_of_le r1_4_lt_3_8 hz1)
      simp only [hn1, ↓reduceIte]; split
      · rename_i hle; have heq := R.le_antisymm hle hz1
        rw [heq, r_a_mid1, R.sub_self, R.mulNN_zero_right, R.zero_add]
      · rfl
    rw [ha v (R.le_trans hu huv) hv, ha u hu (R.le_trans huv hv)]
    exact lip2_linear (R.le_of_lt r0_lt_1_2) r1_2_le_2 hu huv
  have h4 : ∀ u v, r1_2 ≤ u → u ≤ v → aVal v - aVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv
    have ha : ∀ z, r1_2 ≤ z → aVal z = z := by
      intro z hz; unfold aVal
      have hn1 : ¬(z ≤ r1_4) := R.not_le.mpr (R.lt_of_lt_of_le r1_4_lt_1_2 hz)
      have hn2 : ¬(z ≤ r3_8) := R.not_le.mpr (R.lt_of_lt_of_le r3_8_lt_1_2 hz)
      simp only [hn1, hn2, ↓reduceIte]; split
      · rename_i hle; have heq := R.le_antisymm hle hz; rw [heq, r_a_mid2]
      · rfl
    rw [ha v (R.le_trans hu huv), ha u hu]
    have hnn := R.sub_nonneg.mpr huv
    have := R.add_le_add_left hnn (v - u); rwa [R.add_zero] at this
  -- Clean 3-step glue at r1_4, r3_8, r1_2:
  have h12 : ∀ u v, u ≤ v → v ≤ r3_8 → aVal v - aVal u ≤ (v - u) + (v - u) := by
    intro u v huv hv
    by_cases hv1 : v ≤ r1_4
    · exact h1 u v huv hv1
    · by_cases hu1 : u ≤ r1_4
      · have ha1 := h1 u r1_4 hu1 (R.le_refl r1_4)
        have ha2 := h2 r1_4 v (R.le_refl r1_4) (R.le_of_lt (R.not_le.mp hv1)) hv
        have ha3 := R.add_le_add ha2 ha1; rw [R.sub_add_sub] at ha3
        rwa [R.double_sub_add u r1_4 v] at ha3
      · exact h2 u v (R.le_of_lt (R.not_le.mp hu1)) huv hv
  have h123 : ∀ u v, u ≤ v → v ≤ r1_2 → aVal v - aVal u ≤ (v - u) + (v - u) := by
    intro u v huv hv
    by_cases hv2 : v ≤ r3_8
    · exact h12 u v huv hv2
    · by_cases hu2 : u ≤ r3_8
      · have ha1 := h12 u r3_8 hu2 (R.le_refl r3_8)
        have ha2 := h3 r3_8 v (R.le_refl r3_8) (R.le_of_lt (R.not_le.mp hv2)) hv
        have ha3 := R.add_le_add ha2 ha1; rw [R.sub_add_sub] at ha3
        rwa [R.double_sub_add u r3_8 v] at ha3
      · exact h3 u v (R.le_of_lt (R.not_le.mp hu2)) huv hv
  exact lip2_glue aVal r1_2 h123 h4

private theorem aInvVal_lip2 : ∀ u v : R, u ≤ v → aInvVal v - aInvVal u ≤ (v - u) + (v - u) := by
  have h1 : ∀ u v, u ≤ v → v ≤ r1_4 → aInvVal v - aInvVal u ≤ (v - u) + (v - u) := by
    intro u v huv hv
    have hu : u ≤ r1_4 := R.le_trans huv hv
    unfold aInvVal; simp only [hu, hv, ↓reduceIte]
    have hnn := R.sub_nonneg.mpr huv
    have := R.add_le_add_left hnn (v - u); rwa [R.add_zero] at this
  have h2 : ∀ u v, r1_4 ≤ u → u ≤ v → v ≤ r7_16 → aInvVal v - aInvVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv hv
    have ha : ∀ z, r1_4 ≤ z → z ≤ r7_16 → aInvVal z = R.mulNN r2_3 (z - r1_4) + r1_4 := by
      intro z hz1 hz2; unfold aInvVal; split
      · rename_i hle; have heq := R.le_antisymm hle hz1
        rw [heq, R.sub_self, R.mulNN_zero_right, R.zero_add]
      · rfl
    rw [ha v (R.le_trans hu huv) hv, ha u hu (R.le_trans huv hv)]
    exact lip2_linear (R.le_of_lt r0_lt_2_3) r2_3_le_2 hu huv
  have h3 : ∀ u v, r7_16 ≤ u → u ≤ v → v ≤ r1_2 → aInvVal v - aInvVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv hv
    have ha : ∀ z, r7_16 ≤ z → z ≤ r1_2 → aInvVal z = R.mulNN r2 (z - r7_16) + r3_8 := by
      intro z hz1 hz2; unfold aInvVal
      have hn1 : ¬(z ≤ r1_4) := R.not_le.mpr (R.lt_of_lt_of_le r1_4_lt_7_16 hz1)
      simp only [hn1, ↓reduceIte]; split
      · rename_i hle; have heq := R.le_antisymm hle hz1
        rw [heq, r_ainv_mid1, R.sub_self, R.mulNN_zero_right, R.zero_add]
      · rfl
    rw [ha v (R.le_trans hu huv) hv, ha u hu (R.le_trans huv hv)]
    exact lip2_linear (R.le_of_lt r0_lt_2) (R.le_refl r2) hu huv
  have h4 : ∀ u v, r1_2 ≤ u → u ≤ v → aInvVal v - aInvVal u ≤ (v - u) + (v - u) := by
    intro u v hu huv
    have ha : ∀ z, r1_2 ≤ z → aInvVal z = z := by
      intro z hz; unfold aInvVal
      have hn1 : ¬(z ≤ r1_4) := R.not_le.mpr (R.lt_of_lt_of_le r1_4_lt_1_2 hz)
      have hn2 : ¬(z ≤ r7_16) := R.not_le.mpr (R.lt_of_lt_of_le r7_16_lt_1_2 hz)
      simp only [hn1, hn2, ↓reduceIte]; split
      · rename_i hle; have heq := R.le_antisymm hle hz; rw [heq, r_ainv_mid2]
      · rfl
    rw [ha v (R.le_trans hu huv), ha u hu]
    have hnn := R.sub_nonneg.mpr huv
    have := R.add_le_add_left hnn (v - u); rwa [R.add_zero] at this
  have h12 : ∀ u v, u ≤ v → v ≤ r7_16 → aInvVal v - aInvVal u ≤ (v - u) + (v - u) := by
    intro u v huv hv
    by_cases hv1 : v ≤ r1_4
    · exact h1 u v huv hv1
    · by_cases hu1 : u ≤ r1_4
      · have ha1 := h1 u r1_4 hu1 (R.le_refl r1_4)
        have ha2 := h2 r1_4 v (R.le_refl r1_4) (R.le_of_lt (R.not_le.mp hv1)) hv
        have ha3 := R.add_le_add ha2 ha1; rw [R.sub_add_sub] at ha3
        rwa [R.double_sub_add u r1_4 v] at ha3
      · exact h2 u v (R.le_of_lt (R.not_le.mp hu1)) huv hv
  have h123 : ∀ u v, u ≤ v → v ≤ r1_2 → aInvVal v - aInvVal u ≤ (v - u) + (v - u) := by
    intro u v huv hv
    by_cases hv2 : v ≤ r7_16
    · exact h12 u v huv hv2
    · by_cases hu2 : u ≤ r7_16
      · have ha1 := h12 u r7_16 hu2 (R.le_refl r7_16)
        have ha2 := h3 r7_16 v (R.le_refl r7_16) (R.le_of_lt (R.not_le.mp hv2)) hv
        have ha3 := R.add_le_add ha2 ha1; rw [R.sub_add_sub] at ha3
        rwa [R.double_sub_add u r7_16 v] at ha3
      · exact h3 u v (R.le_of_lt (R.not_le.mp hu2)) huv hv
  exact lip2_glue aInvVal r1_2 h123 h4

private noncomputable def witnessA : Homeo01 where
  toFun := fun x => ⟨aVal x.val, (aVal_bounds x.ge0 x.le1).1, (aVal_bounds x.ge0 x.le1).2⟩
  invFun := fun y => ⟨aInvVal y.val, (aInvVal_bounds y.ge0 y.le1).1, (aInvVal_bounds y.ge0 y.le1).2⟩
  left_inv := fun x => I01.ext (aVal_left_inv x.val)
  right_inv := fun y => I01.ext (aVal_right_inv y.val)
  strict_mono := fun _ _ hxy => aVal_strict_mono hxy
  map_zero := by
    apply I01.ext; change aVal 0 = 0
    unfold aVal; simp only [R.le_of_lt r0_lt_1_4, ↓reduceIte]
  map_one := by
    apply I01.ext; change aVal 1 = 1
    have h1 : ¬((1 : R) ≤ r1_4) := R.not_le.mpr (R.lt_trans r1_4_lt_1_2 r1_2_lt_1)
    have h2 : ¬((1 : R) ≤ r3_8) := R.not_le.mpr (R.lt_trans r3_8_lt_1_2 r1_2_lt_1)
    have h3 : ¬((1 : R) ≤ r1_2) := R.not_le.mpr r1_2_lt_1
    unfold aVal; simp only [h1, h2, h3, ↓reduceIte]
  uc_to := unifCont_of_lipschitz2 _
    (fun x y hxy => by
      by_cases heq : x.val = y.val
      · rw [I01.ext heq]; exact R.le_refl _
      · exact R.le_of_lt (aVal_strict_mono ((R.lt_iff_le_not_le _ _).mpr ⟨hxy, fun h => heq (R.le_antisymm hxy h)⟩)))
    (fun x y hxy => aVal_lip2 x.val y.val hxy)
  uc_inv := unifCont_of_lipschitz2 _
    (fun x y hxy => by
      apply Classical.byContradiction; intro hnot
      have hlt : aInvVal y.val < aInvVal x.val := R.not_le.mp hnot
      have h2 := aVal_strict_mono hlt
      rw [aVal_right_inv y.val, aVal_right_inv x.val] at h2
      exact R.lt_irrefl _ (R.lt_of_lt_of_le h2 hxy))
    (fun x y hxy => aInvVal_lip2 x.val y.val hxy)

private theorem witnessA_fix_le_1_4 {x : I01} (hx : x.val ≤ r1_4) :
    (witnessA.toFun x).val = x.val := by
  change aVal x.val = x.val; unfold aVal; simp only [hx, ↓reduceIte]

private theorem witnessA_fix_ge_1_2 {x : I01} (hx : r1_2 ≤ x.val) :
    (witnessA.toFun x).val = x.val := by
  change aVal x.val = x.val; unfold aVal
  have h1 : ¬(x.val ≤ r1_4) := R.not_le.mpr (R.lt_of_lt_of_le r1_4_lt_1_2 hx)
  have h2 : ¬(x.val ≤ r3_8) := R.not_le.mpr (R.lt_of_lt_of_le r3_8_lt_1_2 hx)
  simp only [h1, h2, ↓reduceIte]; split
  · rename_i hle; have heq := R.le_antisymm hle hx; rw [heq, r_a_mid2]
  · rfl

private theorem witnessA_le_1_2 {x : I01} (hx : x.val ≤ r1_2) :
    (witnessA.toFun x).val ≤ r1_2 := by
  let half : I01 := ⟨r1_2, R.le_of_lt r0_lt_1_2, R.le_of_lt r1_2_lt_1⟩
  have h1 := witnessA.mono (x := x) (y := half) hx
  rwa [witnessA_fix_ge_1_2 (x := half) (R.le_refl r1_2)] at h1

private theorem witnessA_npow_le_witnessB (n : Nat) :
    Homeo01.toTLGroup.le (Homeo01.toTLGroup.npow witnessA n) witnessB := by
  -- Prove invariant: for all n, a^n fixes x ≤ 1/4, fixes x ≥ 1/2, and maps x ≤ 1/2 to ≤ 1/2
  have hinv : ∀ (k : Nat) (x : I01),
      (x.val ≤ r1_4 → ((Homeo01.toTLGroup.npow witnessA k).toFun x).val = x.val) ∧
      (x.val ≤ r1_2 → ((Homeo01.toTLGroup.npow witnessA k).toFun x).val ≤ r1_2) ∧
      (r1_2 ≤ x.val → ((Homeo01.toTLGroup.npow witnessA k).toFun x).val = x.val) := by
    intro k
    induction k with
    | zero => intro x; exact ⟨fun _ => rfl, fun h => h, fun _ => rfl⟩
    | succ k ih =>
      intro x
      refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
      · change (witnessA.toFun ((Homeo01.toTLGroup.npow witnessA k).toFun x)).val = x.val
        have hstep : (Homeo01.toTLGroup.npow witnessA k).toFun x = x := I01.ext ((ih x).1 hx)
        rw [hstep]; exact witnessA_fix_le_1_4 hx
      · change (witnessA.toFun ((Homeo01.toTLGroup.npow witnessA k).toFun x)).val ≤ r1_2
        exact witnessA_le_1_2 ((ih x).2.1 hx)
      · change (witnessA.toFun ((Homeo01.toTLGroup.npow witnessA k).toFun x)).val = x.val
        have hstep : (Homeo01.toTLGroup.npow witnessA k).toFun x = x := I01.ext ((ih x).2.2 hx)
        rw [hstep]; exact witnessA_fix_ge_1_2 hx
  intro x
  by_cases h1 : x.val ≤ r1_4
  · rw [(hinv n x).1 h1]; exact witnessB_ge_id x
  · by_cases h2 : x.val ≤ r1_2
    · have hle12 : ((Homeo01.toTLGroup.npow witnessA n).toFun x).val ≤ r1_2 := (hinv n x).2.1 h2
      let q : I01 := ⟨r1_4, R.le_of_lt r0_lt_1_4, R.le_of_lt (R.lt_trans r1_4_lt_1_2 r1_2_lt_1)⟩
      have hbx : r1_2 ≤ (witnessB.toFun x).val := by
        rw [← witnessB_at_1_4]; exact witnessB.mono (x := q) (y := x) (R.le_of_lt (R.not_le.mp h1))
      exact R.le_trans hle12 hbx
    · rw [(hinv n x).2.2 (R.le_of_lt (R.not_le.mp h2))]; exact witnessB_ge_id x

private theorem witnessA_zpow_le_witnessB (k : Int) :
    Homeo01.toTLGroup.le (Homeo01.toTLGroup.zpow witnessA k) witnessB := by
  cases k with
  | ofNat n => exact witnessA_npow_le_witnessB n
  | negSucc n =>
    -- Since 1 ≤ a, we have 1 ≤ a^(n+1), so a^(-(n+1)) ≤ 1 ≤ b
    have hone_le_a : Homeo01.toTLGroup.le Homeo01.toTLGroup.one witnessA :=
      fun x => aVal_ge_id x.val
    have hone_le_pow : ∀ m : Nat, Homeo01.toTLGroup.le Homeo01.toTLGroup.one (Homeo01.toTLGroup.npow witnessA m) := by
      intro m; induction m with
      | zero => exact Homeo01.toTLGroup.le_refl _
      | succ m ih =>
        have h1 := Homeo01.toTLGroup.mul_le_mul_left _ _ witnessA ih
        rw [Homeo01.toTLGroup.mul_one] at h1
        exact Homeo01.toTLGroup.le_trans _ _ _ hone_le_a h1
    have hinv_le_one : Homeo01.toTLGroup.le
        (Homeo01.toTLGroup.inv (Homeo01.toTLGroup.npow witnessA (n + 1))) Homeo01.toTLGroup.one := by
      have h1 := Homeo01.toTLGroup.mul_le_mul_left _ _
        (Homeo01.toTLGroup.inv (Homeo01.toTLGroup.npow witnessA (n + 1))) (hone_le_pow (n + 1))
      rwa [Homeo01.toTLGroup.mul_one, Homeo01.toTLGroup.mul_left_inv] at h1
    exact Homeo01.toTLGroup.le_trans _ _ _ hinv_le_one (fun x => witnessB_ge_id x)

private theorem one_lt_witnessA : Homeo01.toTLGroup.lt Homeo01.toTLGroup.one witnessA := by
  refine ⟨fun x => aVal_ge_id x.val, fun heq => ?_⟩
  let pt : I01 := ⟨r3_8, R.le_of_lt (R.lt_trans r0_lt_1_4 r1_4_lt_3_8), R.le_of_lt (R.lt_trans r3_8_lt_1_2 r1_2_lt_1)⟩
  have hval := congrArg (fun f : Homeo01 => (f.toFun pt).val) heq
  change r3_8 = aVal r3_8 at hval
  have ha38 : aVal r3_8 = r7_16 := by
    have hn1 : ¬(r3_8 ≤ r1_4) := R.not_le.mpr r1_4_lt_3_8
    unfold aVal; simp only [hn1, R.le_refl r3_8, ↓reduceIte]; exact r_a_mid1
  rw [ha38] at hval
  exact R.lt_irrefl r3_8 (hval ▸ r3_8_lt_7_16)

private theorem one_lt_witnessB : Homeo01.toTLGroup.lt Homeo01.toTLGroup.one witnessB := by
  refine ⟨fun x => witnessB_ge_id x, fun heq => ?_⟩
  let pt : I01 := ⟨r1_4, R.le_of_lt r0_lt_1_4, R.le_of_lt (R.lt_trans r1_4_lt_1_2 r1_2_lt_1)⟩
  have hval := congrArg (fun f : Homeo01 => (f.toFun pt).val) heq
  change r1_4 = (witnessB.toFun pt).val at hval
  rw [witnessB_at_1_4] at hval
  exact R.lt_irrefl r1_4 (hval ▸ r1_4_lt_1_2)

/-- Homeo_+([0, 1]) is NOT archimedean (two-sided definition). -/
theorem Homeo01.not_archimedean : ¬ Homeo01.toTLGroup.IsArchimedean := by
  intro harch
  have heq : witnessA = Homeo01.toTLGroup.one := harch witnessA witnessB witnessA_zpow_le_witnessB
  exact one_lt_witnessA.2 heq.symm

/-- Homeo_+([0, 1]) is NOT archimedean (positive-cone definition). -/
theorem Homeo01.not_archimedean_pos : ¬ Homeo01.toTLGroup.IsArchimedeanPos := by
  intro harch
  obtain ⟨n, hn⟩ := harch witnessA witnessB one_lt_witnessA one_lt_witnessB
  exact hn (witnessA_npow_le_witnessB n)

/-- **Main Theorem (Disproof of Problem 1.45 from arXiv:0906.2621):**
There exists a connected Hausdorff topological lattice-ordered group
(namely Homeo_+([0, 1]) with the uniform metric) that is not archimedean
(under both the two-sided and positive-cone definitions). -/
theorem problem_1_45_disproved :
    ∃ (G : Type) (S : TLGroup G),
      S.IsConnected ∧ ¬ S.IsArchimedean ∧ ¬ S.IsArchimedeanPos :=
  ⟨Homeo01, Homeo01.toTLGroup,
   Homeo01.connected, Homeo01.not_archimedean, Homeo01.not_archimedean_pos⟩

end Problem145

#print axioms Problem145.problem_1_45_disproved

