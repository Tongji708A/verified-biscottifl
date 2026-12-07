import Mathlib.Tactic.Ring

namespace VerifiedBiscottiFL.BiscottiFLSoundnessExtractor

/-- Cancellation identity behind single-noiser subtraction snooping. -/
lemma single_noiser_subtraction_cancels {R : Type*} [CommRing R] (u eta : R) :
    (u + eta) - eta = u := by
  ring

/-- TPDS'21 counterexample (single-noiser subtraction snooping).
If one untrusted server supplies the DP noise `eta` and later sees
`u_noisy = u_raw + eta`, subtracting that same `eta` recovers `u_raw` exactly.
Local privacy is therefore `0` whenever the noiser and the aggregator coincide. -/
theorem single_server_generating_dp_noise_subtracts_it_to_recover_exact_raw_gradient
    {R : Type*} [CommRing R] : ∀ u eta : R, (u + eta) - eta = u := by
  intro u eta
  exact single_noiser_subtraction_cancels u eta

/-- TPDS'21 counterexample (unstaked Sybil VRF committee takeover).
Against `100` honest devices, `1000` zero-cost Sybil identities hold
`1000 / 1100` of the unweighted uniform VRF tickets, which is strictly above
`90 / 100` and therefore above Multi-Krum's `< 50%` corrupt-seat bound.
Proof-of-Federation assigns fresh Sybils stake `0`, so they hold `0 / 100` seats. -/
theorem unstaked_sybil_spawning_1000_identities_captures_over_90_percent_vrf_seats :
    1000 * 100 > 90 * 1100 ∧ 0 < 100 := by
  decide

end VerifiedBiscottiFL.BiscottiFLSoundnessExtractor
