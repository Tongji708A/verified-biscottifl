import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace VerifiedBiscottiFL.VerifiableAdditiveDPNoiseCommit

variable {R : Type*} [CommRing R]

/-- Additive (exponent-group) Pedersen commitment: `g^msg · h^blind` written additively. -/
def pedCom (g h msg blind : R) : R :=
  g * msg + h * blind

/-- Homomorphic verification of exact multi-noiser DP injection.

A client update commitment and the sum of `K` VRF noiser-share commitments open to the
commitment of the masked aggregate and the summed blinding factors. -/
theorem pedersen_homomorphism_verifies_exact_multi_noiser_dp_injection
    {K : Nat} (g h u b_u : R) (r b : Fin K → R) :
    pedCom g h u b_u + Finset.univ.sum (fun k => pedCom g h (r k) (b k)) =
      pedCom g h (u + Finset.univ.sum r) (b_u + Finset.univ.sum b) := by
  unfold pedCom
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Two Pedersen commitments add to the commitment of the summed message and blind. -/
lemma pedCom_add (g h m₁ b₁ m₂ b₂ : R) :
    pedCom g h m₁ b₁ + pedCom g h m₂ b₂ = pedCom g h (m₁ + m₂) (b₁ + b₂) := by
  unfold pedCom
  ring

/-- One honest noiser keeps the client update masked.

If the injected noise splits as `η = r_honest + r_collude` and the `K - 1` colluding
noisers subtract only `r_collude` from `u + η`, the residual equals `u + r_honest`. -/
theorem one_honest_noiser_prevents_colluding_noisers_from_subtracting_noise
    (u r_honest r_collude : R) :
    (u + (r_honest + r_collude)) - r_collude = u + r_honest := by
  ring

/-- Colluders who open and subtract only their share leave a commitment to `u + r_honest`. -/
theorem colluding_share_subtraction_leaves_honest_mask_commitment
    (g h u b_u r_honest b_honest r_collude b_collude : R) :
    pedCom g h (u + (r_honest + r_collude)) (b_u + (b_honest + b_collude))
      - pedCom g h r_collude b_collude
      = pedCom g h (u + r_honest) (b_u + b_honest) := by
  unfold pedCom
  ring

end VerifiedBiscottiFL.VerifiableAdditiveDPNoiseCommit
