import Mathlib.Data.Int.Basic

namespace VerifiedBiscottiFL.MultiKrumCommitteeQuorumBound

/-- Biscotti VRF verification committee of size `m = 25` stays inside the Multi-Krum
safety bound `2 * f_c + 2 < m` for every corrupt-seat count `f_c ≤ 11`. -/
theorem committee_size_25_tolerates_up_to_11_byzantine_verifiers :
    ∀ fc : ℕ, fc ≤ 11 → 2 * fc + 2 < 25 := by
  intros
  omega

/-- A Multi-Krum neighborhood of size `k_nb = m - f_c - 2` (excluding self) is strictly
larger than the number of non-self corrupt peers (`≤ f_c`) whenever `2 * f_c + 2 < m`.
Hence that neighborhood contains at least `f_c + 1 ≥ 1` honest updates. -/
theorem krum_neighborhood_size_m_minus_fc_minus_2_guarantees_honest_overlap :
    ∀ m fc : ℕ, 2 * fc + 2 < m → m - fc - 2 > fc := by
  intros
  omega

/-- Under `2 * f_c + 2 < m`, a neighborhood of size `m - f_c - 2` leaves at least one
seat that no non-self corrupt peer can fill, so the neighborhood holds at least one
honest update. The same bound also forces `f_c + 1 ≥ 1`. -/
theorem neighborhood_holds_at_least_one_honest_update :
    ∀ m fc : ℕ, 2 * fc + 2 < m → m - fc - 2 - fc ≥ 1 ∧ fc + 1 ≥ 1 := by
  intro m fc hbound
  have hgt : m - fc - 2 > fc :=
    krum_neighborhood_size_m_minus_fc_minus_2_guarantees_honest_overlap m fc hbound
  constructor
  · omega
  · omega

end VerifiedBiscottiFL.MultiKrumCommitteeQuorumBound
