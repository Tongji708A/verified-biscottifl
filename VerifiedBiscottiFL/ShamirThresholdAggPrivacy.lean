import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace VerifiedBiscottiFL.ShamirThresholdAggPrivacy

variable {R : Type*} [CommRing R] {N : Nat}

/-- Committee sum of degree-`1` Shamir shares `f_i(x) = u_i + slope_i * x`. -/
def F_sum (u slope : Fin N → R) (x : R) : R :=
  Finset.univ.sum (fun i : Fin N => u i + slope i * x)

/-- The committee sum of degree-`1` shares is the degree-`1` share of the summed update. -/
theorem F_sum_eq_sum_update_add_sum_slope_mul
    (u slope : Fin N → R) (x : R) :
    F_sum u slope x = Finset.univ.sum u + Finset.univ.sum slope * x := by
  unfold F_sum
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]

/-- Evaluating the aggregated Shamir polynomial at `0` recovers the global update sum. -/
theorem F_sum_zero_eq_sum_update (u slope : Fin N → R) :
    F_sum u slope 0 = Finset.univ.sum u := by
  unfold F_sum
  simp

/-- Summing Shamir shares at an evaluation point is the Shamir share of the summed update.

The constant term (`x = 0`, the Lagrange reconstruction of the secret) is the global sum of updates.
-/
theorem summing_shamir_shares_at_evaluation_points_reconstructs_global_update_sum
    (u slope : Fin N → R) (x : R) :
    F_sum u slope x = Finset.univ.sum u + Finset.univ.sum slope * x ∧
      F_sum u slope 0 = Finset.univ.sum u := by
  exact ⟨F_sum_eq_sum_update_add_sum_slope_mul u slope x, F_sum_zero_eq_sum_update u slope⟩

end VerifiedBiscottiFL.ShamirThresholdAggPrivacy
