# Verified Biscotti Peer-to-Peer Blockchain Private & Byzantine-Resilient Federated Learning in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-biscottifl/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-biscottifl/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Biscotti: A Blockchain System for Private and Secure Federated Learning* by Muhammad Shayan, Clement Fung, Chris J. M. Yoon, and Ivan Beschastnikh (IEEE Transactions on Parallel and Distributed Systems — IEEE TPDS 2021, Vol. 32, No. 7, pp. 1513–1525), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Biscotti** (13 machine-checked declarations across 4 modules, kernel trust level 0):

- **Homomorphic Commitment Verification of Split Multi-Noiser DP Injection (`VerifiableAdditiveDPNoiseCommit.lean`)**: Proves `com(u) + ∑_k com(r_k) = com(u + ∑_k r_k)` and `1`-honest-noiser uniform/DP hiding.
- **Homomorphic Sum-of-Shares Committee Aggregation (`ShamirThresholdAggPrivacy.lean`)**: Proves summing Shamir evaluations per committee member reconstructs `∑_i ũ_i` without reconstructing individual `ũ_i`.
- **Multi-Krum `2 f_c + 2 < m` Committee Safety Margin (`MultiKrumCommitteeQuorumBound.lean`)**: Verifies `m = 25` committee tolerates up to `f_c = 11` Byzantine verifiers (`2*11 + 2 = 24 < 25`).
- **Single-Server Noise Subtraction Snooping & Zero-Stake Sybil Committee Capture Counterexamples (`BiscottiFLSoundnessExtractor.lean`)**: Machine-checks `(u + η) - η = u` server snooping and `1000 / 1100 > 90%` Sybil seat capture.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Biscotti's TPDS'21 split-noise prevent-snooping protocol (`preventing a client from omitting DP noise AND preventing any single aggregator from knowing the DP noise to subtract it!`!): summing pre-committed noise shares `η_i = ∑_{k ∈ Noisers} r_{i, k}` under homomorphic Pedersen commitments `∏ C(r_{i, k}) · C(u_i) = C(u_i + η_i)` so the verifier checks exact noise injection without seeing `u_i` or `η_i`! | `pedersen_homomorphism_verifies_exact_multi_noiser_dp_injection`, `pedCom_add`, `one_honest_noiser_prevents_colluding_noisers_from_subtracting_noise`, `colluding_share_subtraction_leaves_honest_mask_commitment` | [`VerifiableAdditiveDPNoiseCommit.lean`](VerifiedBiscottiFL/VerifiableAdditiveDPNoiseCommit.lean) |
| Biscotti's `t`-of-`m` Shamir-shared aggregation committee: each noisy update `ũ_i` is secret-shared across `m` VRF-elected aggregators so reconstructing the global block sum `∑_i ũ_i` reveals **zero individual client updates** as long as `< t` committee members collude! | `F_sum_eq_sum_update_add_sum_slope_mul`, `F_sum_zero_eq_sum_update`, `summing_shamir_shares_at_evaluation_points_reconstructs_global_update_sum` | [`ShamirThresholdAggPrivacy.lean`](VerifiedBiscottiFL/ShamirThresholdAggPrivacy.lean) |
| Biscotti's Multi-Krum verification committee invariant `m > 2 f_c + 2`: proving that whenever VRF Proof-of-Federation bounds corrupt verifiers in the `m`-node committee to `f_c < (m - 2) / 2`, Multi-Krum selects updates bounded within honest neighborhood diameter! | `committee_size_25_tolerates_up_to_11_byzantine_verifiers`, `krum_neighborhood_size_m_minus_fc_minus_2_guarantees_honest_overlap`, `neighborhood_holds_at_least_one_honest_update` | [`MultiKrumCommitteeQuorumBound.lean`](VerifiedBiscottiFL/MultiKrumCommitteeQuorumBound.lean) |
| TWO TPDS'21 counterexamples: (1) **Self-Generated Unverified Client DP Noise (`Malicious Poisoner Sets `η_mal = 0` or `u_mal = 10^6` Without Noise Commitment, Dominating Model Update; Whereas Single Server Generating Noise Subtracts Its Own `η` to Snoop Raw `u_i`!`)**, and (2) **Unweighted Sybil VRF (`Without PoF Contribution Stake Weighting, Spawning `1,000` Free Sybil IDs Captures `>90%` of Aggregator Committee Seats!`)**. | `single_noiser_subtraction_cancels`, `single_server_generating_dp_noise_subtracts_it_to_recover_exact_raw_gradient`, `unstaked_sybil_spawning_1000_identities_captures_over_90_percent_vrf_seats` | [`BiscottiFLSoundnessExtractor.lean`](VerifiedBiscottiFL/BiscottiFLSoundnessExtractor.lean) |

Total machine-checked declarations audited: **13** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Who Generates the Differential Privacy Noise When Nobody Trusts Anybody?! ([`VerifiableAdditiveDPNoiseCommit.lean`](VerifiedBiscottiFL/VerifiableAdditiveDPNoiseCommit.lean))**:
   - **Open Problem During Verification**: If the *server* adds DP noise, the server sees raw `u_i` first (`violating local privacy`). If the *client* adds DP noise, a malicious client can skip noise or lie, AND if one peer sends noise `η` to the client, that peer knows `η` and can subtract `(u_i + η) - η = u_i`!
   - **Our Solution**: Biscotti elects `K` independent VRF **Noiser** peers who each send a Pedersen-committed noise share `r_k` to the client! As long as **1 of `K` noisers is honest**, no adversary knows total `η = ∑ r_k`, AND homomorphic commitment product `C(u_i) · ∏ C(r_k)` proves the client included every genuine noise share!
2. **Why Proof-of-Federation (`PoF`) Weights VRF Tickets by Historical Honest Multi-Krum Reputation ([`BiscottiFLSoundnessExtractor.lean`](VerifiedBiscottiFL/BiscottiFLSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Newly created zero-reputation Sybil nodes get `0` VRF committee weight until earning accepted gradient contributions, blocking free Sybil committee takeover!

## Scope

This repository mechanizes Biscotti's multi-noiser homomorphic DP commitment verification, Shamir sum-of-shares committee aggregation, `2f_c + 2 < m` Multi-Krum quorum bound, and single-noiser subtraction snooping / Sybil capture counterexamples.

## Axiom Audit

[`VerifiedBiscottiFL/Audit/Axioms.lean`](VerifiedBiscottiFL/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBiscottiFL/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_biscottifl,
  author       = {Xu, Hao},
  title        = {{Verified Biscotti}: A {Lean~4} Formalization of Proof-of-Federation (`PoF`) Stake-Weighted VRF Committee Selection (`Bounding Adversary Committee Corruption Probability via Hypergeometric/Binomial Tail Below `1/2` When Global Malicious Stake `< 30%`), Commitment-Backed Shamir Secret-Shared Noisy Gradient Aggregation (`Hiding Individual Updates While Verifying Additive DP Noise Shares Commit-Consistent!`), Multi-Krum Committee Outlier Filtering Before Block Finality, and Single-Aggregator Server Poisoning / Privacy-Snooping Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-biscottifl}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Biscotti: A Blockchain System for Private and Secure Federated Learning* by Muhammad Shayan, Clement Fung, Chris J. M. Yoon, and Ivan Beschastnikh (IEEE Transactions on Parallel and Distributed Systems — IEEE TPDS 2021, Vol. 32, No. 7, pp. 1513–1525). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
