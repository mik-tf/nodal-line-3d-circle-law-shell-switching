/-
  NodalLine/BesselShellSwitch.lean
  Formal proof of the Bessel shell channel switching inequality:
    5 * I_0(9/8) - 9 * I_1(9/8) > 1/2 > 0,
  via partial sums of sum_{k=0}^N (5 - 9*y/(k+1)) * y^(2k)/(k!)^2 for y = 9/16,
  isolating k = 0, 1 (5887/8192 > 1/2), proving positivity for all k >= 1,
  and passing to any OrderedField limit S.
-/
import NodalLine.OrderedField

namespace NodalLine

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

theorem factNat_pos (n : Nat) : 0 < factNat n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem yVal_pos {R : Type} [OrderedField R] : (0 : R) < yVal :=
  div_pos (ofNatF_pos (by decide)) (ofNatF_pos (by decide))

theorem aTerm_pos {R : Type} [OrderedField R] (k : Nat) : (0 : R) < aTerm k :=
  div_pos (powNat_pos yVal_pos (2 * k))
    (ofNatF_pos (Nat.mul_pos (factNat_pos k) (factNat_pos k)))

private theorem mul_ne_zero {R : Type} [OrderedField R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := by
  intro h
  have := congrArg (fun x => OrderedField.inv a * x) h
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv a) a,
      OrderedField.mul_inv_cancel a ha, OrderedField.one_mul, mul_zero] at this
  exact hb this

private theorem div_eq_iff_mul_eq {R : Type} [OrderedField R] {a b c : R} (hb : b ≠ 0) :
    a / b = c ↔ a = c * b := by
  constructor
  · intro h
    rw [← h, div_mul_cancel hb]
  · intro h
    rw [h, div_eq_mul_inv, OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one]

private theorem inv_one_eq {R : Type} [OrderedField R] : OrderedField.inv (1 : R) = 1 := by
  have h := OrderedField.mul_inv_cancel (1 : R) (ne_of_gt zero_lt_one)
  rwa [OrderedField.one_mul] at h

private theorem div_one_eq {R : Type} [OrderedField R] (a : R) : a / (1 : R) = a := by
  rw [div_eq_mul_inv, inv_one_eq, mul_one]

private theorem inv_mul_eq {R : Type} [OrderedField R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderedField.inv a * OrderedField.inv b = OrderedField.inv (a * b) := by
  have hab := mul_ne_zero ha hb
  symm
  rw [← OrderedField.one_mul (OrderedField.inv (a * b)), ← div_eq_mul_inv, div_eq_iff_mul_eq hab]
  have h1 : (1 : R) = (a * OrderedField.inv a) * (b * OrderedField.inv b) := by
    rw [OrderedField.mul_inv_cancel a ha, OrderedField.mul_inv_cancel b hb, OrderedField.one_mul]
  rw [h1]
  simp only [OrderedField.mul_assoc, OrderedField.mul_comm, mul_left_comm]

private theorem div_eq_div_of_mul {R : Type} [OrderedField R] {a b c d : R}
    (hb : b ≠ 0) (hd : d ≠ 0) (h : a * d = c * b) :
    a / b = c / d := by
  rw [div_eq_iff_mul_eq hb, div_eq_mul_inv, OrderedField.mul_comm c, OrderedField.mul_assoc,
      ← h, ← OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv d) a,
      OrderedField.mul_assoc, OrderedField.mul_comm (OrderedField.inv d) d,
      OrderedField.mul_inv_cancel d hd, mul_one]

private theorem div_mul_div_of_ne {R : Type} [OrderedField R] {a b c d : R}
    (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  symm
  rw [div_eq_iff_mul_eq (mul_ne_zero hb hd)]
  calc a * c = ((a / b) * b) * ((c / d) * d) := by rw [div_mul_cancel hb, div_mul_cancel hd]
    _ = (a / b) * (c / d) * (b * d) := by
      simp only [OrderedField.mul_comm, mul_left_comm]

private theorem ofNatF_ne_zero {R : Type} [OrderedField R] {n : Nat} (hn : 0 < n) :
    ofNatF (R := R) n ≠ 0 :=
  ne_of_gt (ofNatF_pos hn)

theorem shell_term_zero_add_one {R : Type} [OrderedField R] :
    shellTerm (R := R) 0 + shellTerm (R := R) 1 = ofNatF 5887 / ofNatF 8192 := by
  have h16 : ofNatF (R := R) 16 ≠ 0 := ofNatF_ne_zero (by decide)
  have h2 : ofNatF (R := R) 2 ≠ 0 := ofNatF_ne_zero (by decide)
  have h256 : ofNatF (R := R) 256 ≠ 0 := ofNatF_ne_zero (by decide)
  have h32 : ofNatF (R := R) 32 ≠ 0 := ofNatF_ne_zero (by decide)
  have h8192 : ofNatF (R := R) 8192 ≠ 0 := ofNatF_ne_zero (by decide)
  have hy : yVal (R := R) = ofNatF 9 / ofNatF 16 := rfl
  have ha0 : aTerm (R := R) 0 = 1 := by
    unfold aTerm
    simp only [powNat, factNat, Nat.mul_one, ofNatF_one]
    exact div_one_eq 1
  have ha1 : aTerm (R := R) 1 = ofNatF 81 / ofNatF 256 := by
    unfold aTerm
    simp only [Nat.mul_one, powNat, factNat]
    rw [hy, OrderedField.one_mul, div_mul_div_of_ne h16 h16, ← ofNatF_mul, ← ofNatF_mul,
        show (0 + 1) * (0 + 1) = 1 from rfl, ofNatF_one, div_one_eq (ofNatF (9 * 9) / ofNatF (16 * 16))]
  have ht0 : shellTerm (R := R) 0 = -(ofNatF 1 / ofNatF 16) := by
    unfold shellTerm
    rw [ha0, mul_one, hy]
    have h9y : (ofNatF (R := R) 9 * (ofNatF 9 / ofNatF 16)) / ofNatF (0 + 1) = ofNatF 81 / ofNatF 16 := by
      rw [ofNatF_one, div_one_eq, div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h9y, sub_eq_add_neg, div_eq_mul_inv, ← neg_mul]
    have h5 : ofNatF (R := R) 5 = (ofNatF 80) * OrderedField.inv (ofNatF 16) := by
      rw [← div_eq_mul_inv]
      symm
      rw [div_eq_iff_mul_eq h16, ← ofNatF_mul]
    rw [h5, ← right_distrib]
    have h80 : ofNatF (R := R) 80 + (-ofNatF 81) = -ofNatF 1 := by
      have h81 : ofNatF (R := R) 81 = ofNatF 80 + ofNatF 1 := by rw [← ofNatF_add]
      rw [h81, neg_add, ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
    rw [h80, neg_mul, div_eq_mul_inv]
  have ht1 : shellTerm (R := R) 1 = ofNatF 6399 / ofNatF 8192 := by
    unfold shellTerm
    rw [ha1, hy]
    have h9y2 : (ofNatF (R := R) 9 * (ofNatF 9 / ofNatF 16)) / ofNatF (1 + 1) = ofNatF 81 / ofNatF 32 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul]
      rw [OrderedField.mul_assoc, inv_mul_eq h16 h2, ← ofNatF_mul, ← div_eq_mul_inv]
    rw [h9y2]
    have hsub : ofNatF (R := R) 5 - ofNatF 81 / ofNatF 32 = ofNatF 79 / ofNatF 32 := by
      symm
      rw [div_eq_iff_mul_eq h32, sub_eq_add_neg, right_distrib, neg_mul, div_mul_cancel h32]
      have h5_32 : ofNatF (R := R) 5 * ofNatF 32 = ofNatF 160 := by rw [← ofNatF_mul]
      have h160 : ofNatF (R := R) 160 = ofNatF 79 + ofNatF 81 := by rw [← ofNatF_add]
      rw [h5_32, h160, OrderedField.add_assoc, add_right_neg, add_zero]
    rw [hsub, div_mul_div_of_ne h32 h256, ← ofNatF_mul, ← ofNatF_mul]
  rw [ht0, ht1]
  have h1_16 : -(ofNatF (R := R) 1 / ofNatF 16) = -(ofNatF 512 / ofNatF 8192) := by
    congr 1
    apply div_eq_div_of_mul h16 h8192
    rw [← ofNatF_mul, ← ofNatF_mul]
  rw [h1_16]
  symm
  rw [div_eq_iff_mul_eq h8192, right_distrib, neg_mul,
      div_mul_cancel h8192, div_mul_cancel h8192]
  have h6399 : ofNatF (R := R) 6399 = ofNatF 512 + ofNatF 5887 := by rw [← ofNatF_add]
  rw [h6399, ← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add]

theorem shell_term_pos {R : Type} [OrderedField R] (k : Nat) (hk : 1 ≤ k) :
    (0 : R) < shellTerm k := by
  unfold shellTerm
  refine mul_pos ?_ (aTerm_pos k)
  have h2le : ofNatF (R := R) 2 ≤ ofNatF (k + 1) := ofNatF_le_of_le (by omega)
  have h16 : (0 : R) < ofNatF 16 := ofNatF_pos (by decide)
  have h2 : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have h32 : (0 : R) < ofNatF 32 := ofNatF_pos (by decide)
  have h9y : (0 : R) ≤ ofNatF 9 * yVal :=
    le_of_lt (mul_pos (ofNatF_pos (by decide)) yVal_pos)
  have hle1 : (ofNatF (R := R) 9 * yVal) / ofNatF (k + 1) ≤ (ofNatF 9 * yVal) / ofNatF 2 :=
    div_le_div_of_nonneg_left h9y h2 h2le
  have h81_32 : (ofNatF (R := R) 9 * yVal) / ofNatF 2 = ofNatF 81 / ofNatF 32 := by
    rw [yVal, div_eq_mul_inv, div_eq_mul_inv, ← OrderedField.mul_assoc, ← ofNatF_mul,
        OrderedField.mul_assoc, inv_mul_eq (ne_of_gt h16) (ne_of_gt h2), ← ofNatF_mul, ← div_eq_mul_inv]
  have hlt : (ofNatF (R := R) 81) / ofNatF 32 < ofNatF 5 := by
    apply lt_of_sub_pos
    have hsub : ofNatF (R := R) 5 - ofNatF 81 / ofNatF 32 = ofNatF 79 / ofNatF 32 := by
      symm
      rw [div_eq_iff_mul_eq (ne_of_gt h32), sub_eq_add_neg, right_distrib, neg_mul,
          div_mul_cancel (ne_of_gt h32)]
      have h5_32 : ofNatF (R := R) 5 * ofNatF 32 = ofNatF 160 := by rw [← ofNatF_mul]
      have h160 : ofNatF (R := R) 160 = ofNatF 79 + ofNatF 81 := by rw [← ofNatF_add]
      rw [h5_32, h160, OrderedField.add_assoc, add_right_neg, add_zero]
    rw [hsub]
    exact div_pos (ofNatF_pos (by decide)) h32
  exact sub_pos_of_lt (lt_of_le_of_lt (by rw [← h81_32]; exact hle1) hlt)

theorem shell_partial_sum_ge {R : Type} [OrderedField R] (N : Nat) (hN : 1 ≤ N) :
    ofNatF (R := R) 5887 / ofNatF 8192 ≤ shellPartialSum N := by
  induction N with
  | zero => cases hN
  | succ k ih =>
    cases k with
    | zero =>
      change ofNatF (R := R) 5887 / ofNatF 8192 ≤ shellTerm 0 + shellTerm 1
      rw [shell_term_zero_add_one]
      exact OrderedField.le_refl _
    | succ m =>
      have ih' := ih (Nat.succ_pos m)
      have hpos : (0 : R) ≤ shellTerm (m + 2) := le_of_lt (shell_term_pos (m + 2) (by omega))
      change ofNatF (R := R) 5887 / ofNatF 8192 ≤ shellPartialSum (m + 1) + shellTerm (m + 2)
      have hstep : shellPartialSum (R := R) (m + 1) + 0 ≤ shellPartialSum (R := R) (m + 1) + shellTerm (m + 2) :=
        OrderedField.add_le_add_left 0 _ _ hpos
      rw [add_zero] at hstep
      exact OrderedField.le_trans ih' hstep

theorem half_lt_5887_8192 {R : Type} [OrderedField R] :
    ofNatF (R := R) 1 / ofNatF 2 < ofNatF 5887 / ofNatF 8192 := by
  have h8192 : (0 : R) < ofNatF 8192 := ofNatF_pos (by decide)
  have h2 : (0 : R) < ofNatF 2 := ofNatF_pos (by decide)
  have hhalf : ofNatF (R := R) 1 / ofNatF 2 = ofNatF 4096 / ofNatF 8192 := by
    apply div_eq_div_of_mul (ne_of_gt h2) (ne_of_gt h8192)
    rw [← ofNatF_mul, ← ofNatF_mul]
  rw [hhalf]
  exact div_lt_div_of_pos_right (ofNatF_lt_of_lt (by decide)) h8192

theorem bessel_shell_switch_partial {R : Type} [OrderedField R] (N : Nat) (hN : 1 ≤ N) :
    (ofNatF (R := R) 1 / ofNatF 2) < shellPartialSum N :=
  lt_of_lt_of_le half_lt_5887_8192 (shell_partial_sum_ge N hN)

theorem bessel_shell_switch {R : Type} [OrderedField R] (S : R)
    (hLim : ∀ eps : R, (0 : R) < eps → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      absLt (S - shellPartialSum (R := R) N) eps) :
    (ofNatF (R := R) 1 / ofNatF 2) < S := by
  let half : R := ofNatF 1 / ofNatF 2
  let c : R := ofNatF 5887 / ofNatF 8192
  let eps : R := c - half
  have heps : 0 < eps := sub_pos_of_lt half_lt_5887_8192
  obtain ⟨N0, hN0⟩ := hLim eps heps
  let N := Nat.max N0 1
  have h1 : N0 ≤ N := Nat.le_max_left N0 1
  have h2 : 1 ≤ N := Nat.le_max_right N0 1
  have hclose := (hN0 N h1).1
  have hge := shell_partial_sum_ge (R := R) N h2
  have hlt1 : shellPartialSum (R := R) N - eps < S := by
    have ha := add_lt_add_left hclose (shellPartialSum (R := R) N)
    have hsimp : shellPartialSum (R := R) N + (S - shellPartialSum (R := R) N) = S := by
      rw [sub_eq_add_neg, OrderedField.add_comm S, ← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add]
    rw [hsimp] at ha
    rwa [← sub_eq_add_neg] at ha
  have hhalf_eq : c - eps = half := by
    change c - (c - half) = half
    rw [sub_eq_add_neg, neg_sub, OrderedField.add_comm, sub_eq_add_neg, OrderedField.add_assoc,
        OrderedField.add_left_neg, add_zero]
  have hle2 : half ≤ shellPartialSum (R := R) N - eps := by
    rw [← hhalf_eq]
    exact add_le_add_right hge (-eps)
  exact lt_of_le_of_lt hle2 hlt1

end NodalLine
