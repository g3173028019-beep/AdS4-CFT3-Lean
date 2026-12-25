# A guide to the statements

Each entry names a Lean declaration or a file containing it. Open the source to see the definitions of the physical observables, the normalization and the hypotheses. The check files print the elaborated types, so assumptions hidden by notation remain inspectable.

## 1 · ABJM vacua and the large-rank limit

- [Existence](../AdS4CFT3/TwistedABJMActualSplitAllRankBetheExistence.lean), `actual_split_all_rank_active_bethe`. Positive rank and level, four angles in `(0,π)` summing to `2π`, with the prescribed paired construction at unit topological parameter. The result supplies an active solution of the original equations.
- [Energy](../AdS4CFT3/TwistedABJMActualSplitPhysicalFullEnergyLimit.lean), `actual_split_physical_chosen_original_energy_limit`. The normalized Yang–Yang energy of the chosen family tends to the expression in the theorem. The family is constructed in the development.
- [A finite-sector identity](../AdS4CFT3/TwistedFlavorDoubleCoverFixedSum.lean), `exact_fixed_sector_sum`. A bijection with admissible reduced orbits and a determinant ratio give the finite sum for a sector fixed by the order-two center action.
- [Cancellation](../AdS4CFT3/TwistedABJMActualAllRankPairedCancellation.lean), `actual_paired_physical_all_odd_rank_complete_cancellation`. The hypotheses include odd rank, even level, even genus, paired fluxes and the indicated half-turn angles.
- [A threefold-lift example](../AdS4CFT3/TwistedABJMActualComplementarySelectedGap.lean), `actual_complementary_gap_coefficient`. For the specified angle data the ratio of the two compared coefficients has square 7327578260002 / 2216215593003. This is a comparison of coefficients, independent of the later bound on the signed sum.
- [Large-rank contributions](../AdS4CFT3/TwistedABJMActualComplementarySignedObstruction.lean), `actual_complementary_gap_signed_requires_negative`. The implication uses both a base-weight limit and an upper bound for the total index. A selected saddle, its absolute handle weight and the signed sum over all vacua are different quantities. The generic genus-three asymptotic of that sum is open here.

## 2 · Finite rank and protected operators

- [Vacuum velocities](../AdS4CFT3/D4MixedEveryVacuumCone.lean), `every`. Given a vacuum, one common block frame works for every perturbation. Membership in the tangent cone of differentiable vacuum paths requires the Hessian test together with the local tests on occupied and empty blocks.
- [Protected Gram form](../AdS4CFT3/M2ActualLocalizedTraceDiagonalRadical.lean), `actual_localized_radical_iff_diagonal`. At level one and zero FI parameter, a protected trace combination has zero Gram norm exactly when the associated polynomial vanishes on all diagonal matrices. The result concerns this localized sector. It leaves nonprotected OPE data and the full interacting Hilbert-space identification open.

## 3 · Charged response

- [Electric crossing](../AdS4CFT3/HydroElectricRNSecondSignedMoment.lean), `pure_current_two_crossings`. For the fixed-temperature comparison and nonzero momentum in the statement, the spectral difference admits three ordered positive frequencies of alternating sign with a zero between each pair. See the [moment argument](../AdS4CFT3/HydroElectricRNTwoMomentCrossing.lean) for the definition of `Alternation`. The theorem does not assert an exact count of all zeros.
- [Horizon regularity](../AdS4CFT3/HydroElectricRNFiniteKHotFrobeniusSpecialTipFourth.lean), `normalized_global_fourth`. The fourth-order regularity result is restricted to the indicated hot parameter range, root condition and incoming half-strip.

## 4 · Einstein–scalar perturbations

[Threshold exclusion](../AdS4CFT3/ThermalHairSchwarzBFThresholdStability.lean), `full_threshold_exclusion`, states vanishing of the specified growing perturbation with the given horizon and boundary traces, positive temperature condition and spectral inequality. This is a sector result, not a nonlinear stability theorem for arbitrary hairy backgrounds.

## 5 · Geometry and entropy

[Radial Jacobi response](../AdS4CFT3/DiskQESCovariantRadialJacobiFeedbackClassical.lean), `SmallActualCovariantRadialSolution.feedback_actual_mode_strong_uv`, connects a weak response to regular radial modes and their UV readout. There is an explicit measured state Hessian and a continuity hypothesis on the effective moments. The construction does not define a microscopic QFT entropy functional for general time-dependent surfaces.

## 6 · Mellin amplitudes

[Third radial readout](../AdS4CFT3/MellinOddKKThirdRadialActualFormula.lean), `absolute`, and [finite calibration](../AdS4CFT3/MellinOddKKSixthPhysicalWindows.lean), `calibrated`, use their own normalizations and charge conditions. Read the input structures before applying these results to a new physical multiplet. Finite windows and individual recurrences do not establish matching to all loop orders.
