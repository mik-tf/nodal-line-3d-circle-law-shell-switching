/-
  NodalLine/UniformRankRayleigh.lean
  Formal proof of:
    1. Codimension-one subspace obstruction for a unit vector g + bounded remainder B.
    2. Bessel inequality, two-sided rank-j Rayleigh bounds, and the uniform
       all-j Birman-Schwinger crossing inequality |v * a_j * L - 1| <= v * C.
-/
import NodalLine.OrderedField

namespace NodalLine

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

section InnerLemmas

variable {R V : Type} [OrderedField R] (S : InnerSpace R V)

theorem vadd_zero (x : V) : S.vadd x S.vzero = x := by
  rw [S.vadd_comm, S.vzero_add]

theorem vadd_right_neg (x : V) : S.vadd x (S.vneg x) = S.vzero := by
  rw [S.vadd_comm, S.vadd_left_neg]

theorem zero_vsmul (x : V) : S.vsmul 0 x = S.vzero := by
  have h : S.vsmul 0 x = S.vadd (S.vsmul 0 x) (S.vsmul 0 x) := by
    rw [← S.add_vsmul, add_zero]
  have h2 := congrArg (fun u => S.vadd (S.vneg (S.vsmul 0 x)) u) h
  rw [S.vadd_left_neg, ← S.vadd_assoc, S.vadd_left_neg, S.vzero_add] at h2
  exact h2.symm

theorem vsmul_zero (a : R) : S.vsmul a S.vzero = S.vzero := by
  have h : S.vsmul a S.vzero = S.vadd (S.vsmul a S.vzero) (S.vsmul a S.vzero) := by
    rw [← S.vsmul_add, S.vzero_add]
  have h2 := congrArg (fun u => S.vadd (S.vneg (S.vsmul a S.vzero)) u) h
  rw [S.vadd_left_neg, ← S.vadd_assoc, S.vadd_left_neg, S.vzero_add] at h2
  exact h2.symm

theorem inner_add_left (x y z : V) : S.inner (S.vadd x y) z = S.inner x z + S.inner y z := by
  rw [S.inner_symm, S.inner_add_right, S.inner_symm z x, S.inner_symm z y]

theorem inner_smul_left (a : R) (x y : V) : S.inner (S.vsmul a x) y = a * S.inner x y := by
  rw [S.inner_symm, S.inner_smul_right, S.inner_symm y x]

theorem inner_zero_right (x : V) : S.inner x S.vzero = 0 := by
  have h : S.inner x S.vzero = S.inner x (S.vsmul 0 S.vzero) := by rw [zero_vsmul]
  rw [S.inner_smul_right, zero_mul] at h
  exact h

theorem inner_zero_left (x : V) : S.inner S.vzero x = 0 := by
  rw [S.inner_symm, inner_zero_right]

theorem inner_neg_right (x y : V) : S.inner x (S.vneg y) = -S.inner x y := by
  have h : S.inner x y + S.inner x (S.vneg y) = 0 := by
    rw [← S.inner_add_right, vadd_right_neg, inner_zero_right]
  have h2 := congrArg (fun t => -S.inner x y + t) h
  rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add, add_zero] at h2
  exact h2

theorem inner_neg_left (x y : V) : S.inner (S.vneg x) y = -S.inner x y := by
  rw [S.inner_symm, inner_neg_right, S.inner_symm]

theorem inner_sumVec_right (n : Nat) (x : V) (f : Nat → V) :
    S.inner x (sumVec S n f) = sumR n (fun k => S.inner x (f k)) := by
  induction n with
  | zero => exact inner_zero_right S x
  | succ k ih =>
    simp only [sumVec, sumR, S.inner_add_right, ih]

theorem inner_sumVec_left (n : Nat) (f : Nat → V) (y : V) :
    S.inner (sumVec S n f) y = sumR n (fun k => S.inner (f k) y) := by
  rw [S.inner_symm, inner_sumVec_right]
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumR, ih, S.inner_symm]

theorem sumR_congr {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → f k = g k) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumR_add (n : Nat) (f g : Nat → R) :
    sumR n (fun k => f k + g k) = sumR n f + sumR n g := by
  induction n with
  | zero => simp [sumR, add_zero]
  | succ k ih =>
    simp only [sumR, ih]
    rw [OrderedField.add_assoc, OrderedField.add_assoc]
    congr 1
    rw [← OrderedField.add_assoc, OrderedField.add_comm (sumR k g), OrderedField.add_assoc]

theorem sumR_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumR n (fun k => c * f k) = c * sumR n f := by
  induction n with
  | zero => simp [sumR, mul_zero]
  | succ k ih => simp only [sumR, ih, OrderedField.left_distrib]

theorem sumR_le_sumR {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → f k ≤ g k) :
    sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumR_nonneg {n : Nat} {f : Nat → R} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumR n f := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih => exact add_nonneg (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumR_zero (n : Nat) : sumR (R := R) n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumR, ih, add_zero]

theorem sumR_single (n i : Nat) (hi : i < n) (v : R) :
    sumR n (fun k => if k = i then v else 0) = v := by
  induction n with
  | zero => cases hi
  | succ m ih =>
    simp only [sumR]
    by_cases him : i = m
    · subst him
      have hz : sumR i (fun k => if k = i then v else 0) = 0 := by
        have hc := sumR_congr (R := R) (n := i) (f := fun k => if k = i then v else 0) (g := fun _ => 0)
          (fun k hk => by simp [Nat.ne_of_lt hk])
        rw [hc, sumR_zero]
      rw [hz, OrderedField.zero_add]
      simp
    · have him' : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him
      have hne : m ≠ i := fun h => him h.symm
      rw [ih him']
      simp [hne, add_zero]

theorem sumR_split_add (a b : Nat) (f : Nat → R) :
    sumR (a + b) f = sumR a f + sumR b (fun k => f (a + k)) := by
  induction b with
  | zero => simp [sumR, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, sumR, sumR, ih, OrderedField.add_assoc]

theorem bessel_ineq (r : Nat) (e : Nat → V)
    (he : ∀ i k, i < r → k < r → S.inner (e i) (e k) = if i = k then 1 else 0)
    (z : V) :
    sumR r (fun k => S.inner (e k) z * S.inner (e k) z) ≤ S.inner z z := by
  let p : V := sumVec S r (fun k => S.vsmul (S.inner (e k) z) (e k))
  let w : V := S.vadd z (S.vneg p)
  have hnonneg : (0 : R) ≤ S.inner w w := S.inner_self_nonneg w
  have hpz : S.inner z p = sumR r (fun k => S.inner (e k) z * S.inner (e k) z) := by
    rw [inner_sumVec_right]
    apply sumR_congr
    intro k _
    rw [S.inner_smul_right, S.inner_symm z (e k)]
  have hpp : S.inner p p = sumR r (fun k => S.inner (e k) z * S.inner (e k) z) := by
    rw [inner_sumVec_left]
    apply sumR_congr
    intro i hi
    rw [inner_smul_left, inner_sumVec_right]
    have hcongr : sumR r (fun k => S.inner (e i) (S.vsmul (S.inner (e k) z) (e k))) =
        sumR r (fun k => if k = i then S.inner (e i) z else 0) := by
      apply sumR_congr
      intro k hk
      rw [S.inner_smul_right, he i k hi hk]
      by_cases hik : i = k
      · subst hik; simp [mul_one]
      · have hki : k ≠ i := fun h => hik h.symm
        simp [hik, hki, mul_zero]
    rw [hcongr, sumR_single r i hi]
  have hww : S.inner w w = S.inner z z - sumR r (fun k => S.inner (e k) z * S.inner (e k) z) := by
    change S.inner (S.vadd z (S.vneg p)) (S.vadd z (S.vneg p)) = _
    rw [inner_add_left, S.inner_add_right, S.inner_add_right,
        inner_neg_right, inner_neg_left, inner_neg_left, inner_neg_right, neg_neg,
        S.inner_symm p z, hpz, hpp]
    rw [sub_eq_add_neg, OrderedField.add_assoc]
    congr 1
    rw [OrderedField.add_left_neg, add_zero]
  rw [hww] at hnonneg
  exact le_of_sub_nonneg hnonneg

end InnerLemmas

/-- Codimension-one subspace obstruction: for any unit vector `g`, any two linearly independent
vectors `u1, u2` span a nonzero vector `z` orthogonal to `g`, on which the rank-one plus bounded
remainder quadratic form `a * <g,z>^2 + <z, B z>` is at most `C * <z, z>`. -/
theorem codim_one_obstruction {R V : Type} [OrderedField R]
    (S : InnerSpace R V) (g : V) (hg : S.inner g g = 1)
    (B : V → V) (a C : R) (hB : ∀ z, absLe (S.inner z (B z)) (C * S.inner z z))
    (u1 u2 : V) (hlin : ∀ c1 c2 : R, S.vadd (S.vsmul c1 u1) (S.vsmul c2 u2) = S.vzero → c1 = 0 ∧ c2 = 0) :
    ∃ c1 c2 : R,
      let z := S.vadd (S.vsmul c1 u1) (S.vsmul c2 u2)
      z ≠ S.vzero ∧ S.inner g z = 0 ∧
      a * S.inner g z * S.inner g z + S.inner z (B z) ≤ C * S.inner z z := by
  let _ := hg
  by_cases hzero : S.inner g u1 = 0
  · refine ⟨1, 0, ?_, ?_, ?_⟩
    · intro hz
      have h0 := hlin 1 0 hz
      exact OrderedField.zero_ne_one h0.1.symm
    · rw [S.inner_add_right, S.inner_smul_right, S.inner_smul_right, hzero, mul_zero, zero_mul, add_zero]
    · rw [S.inner_add_right, S.inner_smul_right, S.inner_smul_right, hzero, mul_zero, zero_mul, add_zero,
          mul_zero]
      rw [OrderedField.zero_add]
      exact (hB _).2
  · refine ⟨-(S.inner g u2), S.inner g u1, ?_, ?_, ?_⟩
    · intro hz
      have h0 := hlin (-(S.inner g u2)) (S.inner g u1) hz
      exact hzero h0.2
    · rw [S.inner_add_right, S.inner_smul_right, S.inner_smul_right, neg_mul,
          OrderedField.mul_comm (S.inner g u1) (S.inner g u2), OrderedField.add_left_neg]
    · have hgz : S.inner g (S.vadd (S.vsmul (-(S.inner g u2)) u1) (S.vsmul (S.inner g u1) u2)) = 0 := by
        rw [S.inner_add_right, S.inner_smul_right, S.inner_smul_right, neg_mul,
            OrderedField.mul_comm (S.inner g u1) (S.inner g u2), OrderedField.add_left_neg]
      rw [hgz, mul_zero]
      rw [OrderedField.zero_add]
      exact (hB _).2

/-- Two-sided rank-j Rayleigh bound and uniform Birman-Schwinger crossing inequality:
for an orthonormal eigenbasis `e` of `S` on `0 .. r-1` with descending eigenvalues
`a 0 >= ... >= a j >= ... >= a (r-1) >= 0`, bounded remainder `B` (`|<z, B z>| <= C <z, z>`),
and parameter `L >= 0`:
(1) on `span{e 0, ..., e j}`, the quadratic form is at least `(a j * L - C) * <z, z>`;
(2) orthogonal to `e 0, ..., e (j-1)`, the quadratic form is at most `(a j * L + C) * <z, z>`;
(3) any crossing `1/v` sandwiched between `a j * L - C` and `a j * L + C` obeys
    `|v * a j * L - 1| <= v * C`. -/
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
  refine ⟨?_, ?_, ?_⟩
  · intro c
    let z : V := sumVec S (j + 1) (fun k => S.vsmul (c k) (e k))
    have hcoeff : ∀ k, k < r → S.inner (e k) z = if k ≤ j then c k else 0 := by
      intro k hk
      change S.inner (e k) (sumVec S (j + 1) (fun i => S.vsmul (c i) (e i))) = _
      rw [inner_sumVec_right]
      by_cases hkj : k ≤ j
      · simp only [hkj, ite_true]
        have hcongr : sumR (j + 1) (fun i => S.inner (e k) (S.vsmul (c i) (e i))) =
            sumR (j + 1) (fun i => if i = k then c k else 0) := by
          apply sumR_congr
          intro i hi
          rw [S.inner_smul_right, he k i hk (Nat.lt_of_lt_of_le hi hj)]
          by_cases hki : k = i
          · subst hki; simp [mul_one]
          · have hik : i ≠ k := fun h => hki h.symm
            simp [hki, hik, mul_zero]
        rw [hcongr, sumR_single (j + 1) k (Nat.lt_succ_of_le hkj)]
      · simp only [hkj, ite_false]
        have hcongr : sumR (j + 1) (fun i => S.inner (e k) (S.vsmul (c i) (e i))) =
            sumR (j + 1) (fun _ => 0) := by
          apply sumR_congr
          intro i hi
          rw [S.inner_smul_right, he k i hk (Nat.lt_of_lt_of_le hi hj)]
          have hki : k ≠ i := fun h => hkj (h ▸ Nat.lt_succ_iff.mp hi)
          simp [hki, mul_zero]
        rw [hcongr, sumR_zero]
    have hzz : S.inner z z = sumR (j + 1) (fun k => c k * c k) := by
      change S.inner (sumVec S (j + 1) (fun i => S.vsmul (c i) (e i))) z = _
      rw [inner_sumVec_left]
      apply sumR_congr
      intro k hk
      rw [inner_smul_left, hcoeff k (Nat.lt_of_lt_of_le hk hj)]
      simp [Nat.lt_succ_iff.mp hk]
    have hsum_split : sumR r (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) =
        sumR (j + 1) (fun k => a k * (c k * c k)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      have hr : r = (j + 1) + d := by omega
      rw [hr, sumR_split_add]
      have hleft : sumR (j + 1) (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) =
          sumR (j + 1) (fun k => a k * (c k * c k)) := by
        apply sumR_congr
        intro k hk
        rw [hcoeff k (Nat.lt_of_lt_of_le hk hj)]
        simp [Nat.lt_succ_iff.mp hk]
      have hright : sumR d (fun k => a (j + 1 + k) * (S.inner (e (j + 1 + k)) z * S.inner (e (j + 1 + k)) z)) = 0 := by
        have hcongr : sumR d (fun k => a (j + 1 + k) * (S.inner (e (j + 1 + k)) z * S.inner (e (j + 1 + k)) z)) =
            sumR d (fun _ => 0) := by
          apply sumR_congr
          intro k hk
          have hkr : j + 1 + k < r := by omega
          rw [hcoeff (j + 1 + k) hkr]
          have hnot : ¬ (j + 1 + k ≤ j) := by omega
          simp [hnot, mul_zero]
        rw [hcongr, sumR_zero]
      rw [hleft, hright, add_zero]
    have hlow : a j * S.inner z z ≤ sumR (j + 1) (fun k => a k * (c k * c k)) := by
      rw [hzz, ← sumR_mul_left]
      apply sumR_le_sumR
      intro k hk
      exact mul_le_mul_of_nonneg_right (ha_ge k (Nat.lt_succ_iff.mp hk)) (sq_nonneg (c k))
    have hLlow : a j * L * S.inner z z ≤ L * sumR r (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) := by
      rw [hsum_split, OrderedField.mul_comm (a j) L, OrderedField.mul_assoc L]
      exact mul_le_mul_of_nonneg_left hlow hL
    have hBlow : -(C * S.inner z z) ≤ S.inner z (B z) := (hB z).1
    have hcomb := add_le_add hLlow hBlow
    have hrewrite : a j * L * S.inner z z + -(C * S.inner z z) = (a j * L - C) * S.inner z z := by
      rw [sub_eq_add_neg, right_distrib, neg_mul]
    rwa [hrewrite] at hcomb
  · intro z hzperp
    have hsum_le : sumR r (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) ≤
        a j * sumR r (fun k => S.inner (e k) z * S.inner (e k) z) := by
      rw [← sumR_mul_left]
      apply sumR_le_sumR
      intro k hk
      by_cases hkj : k < j
      · rw [hzperp k hkj, mul_zero, mul_zero, mul_zero]
        exact OrderedField.le_refl 0
      · have hjk : j ≤ k := by omega
        exact mul_le_mul_of_nonneg_right (ha_le k hjk hk) (sq_nonneg (S.inner (e k) z))
    have hbessel := bessel_ineq S r e he z
    have hS_le : sumR r (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) ≤ a j * S.inner z z := by
      have haj_nonneg : (0 : R) ≤ a j := ha_nonneg j hj
      exact OrderedField.le_trans hsum_le (mul_le_mul_of_nonneg_left hbessel haj_nonneg)
    have hL_le : L * sumR r (fun k => a k * (S.inner (e k) z * S.inner (e k) z)) ≤ a j * L * S.inner z z := by
      rw [OrderedField.mul_comm (a j) L, OrderedField.mul_assoc L]
      exact mul_le_mul_of_nonneg_left hS_le hL
    have hB_le : S.inner z (B z) ≤ C * S.inner z z := (hB z).2
    have hcomb := add_le_add hL_le hB_le
    have hrewrite : a j * L * S.inner z z + C * S.inner z z = (a j * L + C) * S.inner z z := by
      rw [right_distrib]
    rwa [hrewrite] at hcomb
  · intro v hv hlo hhi
    have hv_nonneg : (0 : R) ≤ v := le_of_lt hv
    have hvne : v ≠ 0 := ne_of_gt hv
    have h1 := mul_le_mul_of_nonneg_left hlo hv_nonneg
    have h2 := mul_le_mul_of_nonneg_left hhi hv_nonneg
    rw [OrderedField.mul_inv_cancel v hvne] at h1 h2
    have h1' : v * a j * L - v * C ≤ 1 := by
      rwa [sub_eq_add_neg, OrderedField.left_distrib, mul_neg, ← OrderedField.mul_assoc] at h1
    have h2' : 1 ≤ v * a j * L + v * C := by
      rwa [OrderedField.left_distrib, ← OrderedField.mul_assoc] at h2
    refine ⟨?_, ?_⟩
    · apply le_of_sub_nonneg
      have := sub_nonneg_of_le h2'
      have hre : v * a j * L - 1 - -(v * C) = v * a j * L + v * C - 1 := by
        rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, sub_eq_add_neg,
            OrderedField.add_assoc, OrderedField.add_comm (-1) (v * C), ← OrderedField.add_assoc]
      rwa [hre]
    · apply le_of_sub_nonneg
      have hpos := sub_nonneg_of_le h1'
      have hre : v * C - (v * a j * L - 1) = 1 - (v * a j * L - v * C) := by
        rw [sub_eq_add_neg (v * C), sub_eq_add_neg (v * a j * L), neg_add, neg_neg,
            sub_eq_add_neg (1 : R), sub_eq_add_neg (v * a j * L), neg_add, neg_neg,
            OrderedField.add_comm 1, OrderedField.add_assoc]
        exact add_left_comm (v * C) (-(v * a j * L)) 1
      rwa [hre]

end NodalLine
