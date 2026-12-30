/-!
# Challenge Statements for 3D Massive Nodal-Line Semimetal Circle Law & Shell Switching

Compact, human-auditable statement-only boundary (`sorry` placeholders, zero hidden axioms,
zero Mathlib) checked against the compiled `NodalLine` library via `lean-challenge-check`.
-/

namespace NodalLine

class OrderedField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LE R, LT R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : R) ≠ 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ (b ≤ a)
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b

section Helpers

variable {R : Type} [OrderedField R]

instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Div R := ⟨fun a b => a * OrderedField.inv b⟩

def ofNatF : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 1 => ofNatF n + 1

def powNat (x : R) : Nat → R
  | 0 => 1
  | n + 1 => powNat x n * x

def absLe (x b : R) : Prop := -b ≤ x ∧ x ≤ b
def absLt (x b : R) : Prop := -b < x ∧ x < b

end Helpers

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def yVal {R : Type} [OrderedField R] : R :=
  ofNatF 9 / ofNatF 16

def aTerm {R : Type} [OrderedField R] (k : Nat) : R :=
  powNat (yVal (R := R)) (2 * k) / ofNatF (factNat k * factNat k)

def shellTerm {R : Type} [OrderedField R] (k : Nat) : R :=
  (ofNatF 5 - (ofNatF 9 * yVal (R := R)) / ofNatF (k + 1)) * aTerm k

def shellPartialSum {R : Type} [OrderedField R] : Nat → R
  | 0 => shellTerm 0
  | n + 1 => shellPartialSum n + shellTerm (n + 1)

structure InnerSpace (R : Type) (V : Type) [OrderedField R] where
  vzero : V
  vadd : V → V → V
  vneg : V → V
  vsmul : R → V → V
  inner : V → V → R
  vadd_assoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z)
  vadd_comm : ∀ x y, vadd x y = vadd y x
  vzero_add : ∀ x, vadd vzero x = x
  vadd_left_neg : ∀ x, vadd (vneg x) x = vzero
  vsmul_add : ∀ a x y, vsmul a (vadd x y) = vadd (vsmul a x) (vsmul a y)
  add_vsmul : ∀ a b x, vsmul (a + b) x = vadd (vsmul a x) (vsmul b x)
  mul_vsmul : ∀ a b x, vsmul (a * b) x = vsmul a (vsmul b x)
  one_vsmul : ∀ x, vsmul 1 x = x
  inner_add_right : ∀ x y z, inner x (vadd y z) = inner x y + inner x z
  inner_smul_right : ∀ a x y, inner x (vsmul a y) = a * inner x y
  inner_symm : ∀ x y, inner x y = inner y x
  inner_self_nonneg : ∀ x, (0 : R) ≤ inner x x
  inner_self_eq_zero : ∀ x, inner x x = 0 → x = vzero

def sumR {R : Type} [OrderedField R] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

def sumVec {R V : Type} [OrderedField R] (S : InnerSpace R V) : Nat → (Nat → V) → V
  | 0, _ => S.vzero
  | n + 1, f => S.vadd (sumVec S n f) (f n)

theorem bessel_shell_switch_partial {R : Type} [OrderedField R] (N : Nat) (hN : 1 ≤ N) :
    (ofNatF (R := R) 1 / ofNatF 2) < shellPartialSum N := by
  sorry

theorem bessel_shell_switch {R : Type} [OrderedField R] (S : R)
    (hLim : ∀ eps : R, (0 : R) < eps → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      absLt (S - shellPartialSum (R := R) N) eps) :
    (ofNatF (R := R) 1 / ofNatF 2) < S := by
  sorry

theorem codim_one_obstruction {R V : Type} [OrderedField R]
    (S : InnerSpace R V) (g : V) (hg : S.inner g g = 1)
    (B : V → V) (a C : R) (hB : ∀ z, absLe (S.inner z (B z)) (C * S.inner z z))
    (u1 u2 : V) (hlin : ∀ c1 c2 : R, S.vadd (S.vsmul c1 u1) (S.vsmul c2 u2) = S.vzero → c1 = 0 ∧ c2 = 0) :
    ∃ c1 c2 : R,
      (let z := S.vadd (S.vsmul c1 u1) (S.vsmul c2 u2)
      z ≠ S.vzero ∧ S.inner g z = 0 ∧
      a * S.inner g z * S.inner g z + S.inner z (B z) ≤ C * S.inner z z) := by
  sorry

theorem uniform_rank_rayleigh {R V : Type} [OrderedField R]
    (S : InnerSpace R V) (r j : Nat) (hj : j < r)
    (e : Nat → V)
    (he : ∀ i k, i < r → k < r → S.inner (e i) (e k) = if i = k then 1 else 0)
    (a : Nat → R)
    (ha_nonneg : ∀ k, k < r → (0 : R) ≤ a k)
    (ha_ge : ∀ k, k ≤ j → a j ≤ a k)
    (ha_le : ∀ k, j ≤ k → k < r → a k ≤ a j)
    (B : V → V) (C L : R) (hL : (0 : R) ≤ L)
    (hB : ∀ z, absLe (S.inner z (B z)) (C * S.inner z z)) :
    (∀ c : Nat → R,
      let z := sumVec S (j + 1) (fun k => S.vsmul (c k) (e k))
      (a j * L - C) * S.inner z z ≤
        L * sumR r (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) + S.inner z (B z)) ∧
    (∀ z : V, (∀ k, k < j → S.inner (e k) z = 0) →
      L * sumR r (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) + S.inner z (B z) ≤
        (a j * L + C) * S.inner z z) ∧
    (∀ v : R, (0 : R) < v →
      a j * L - C ≤ OrderedField.inv v → OrderedField.inv v ≤ a j * L + C →
      absLe (v * a j * L - 1) (v * C)) := by
  sorry

end NodalLine
