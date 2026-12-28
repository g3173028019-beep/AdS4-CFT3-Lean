![AdS₄/CFT₃ in Lean](docs/cover.png)

[中文](README.zh-CN.md)　·　[AdS/CFT hub](https://github.com/g3173028019-beep/AdS-CFT-Lean)　·　[Theorem guide](docs/Reading-guide.md)　·　[Shared mathematics](https://github.com/g3173028019-beep/AdS-CFT-Lean/blob/main/docs/Shared.md)　·　[AdS₅/CFT₄ ↗](https://github.com/g3173028019-beep/AdS5-CFT4-Lean)

An AI-assisted Lean 4 library for mathematical results in the AdS₄/CFT₃ correspondence. It connects selected questions about ABJM vacua and protected operators with calculations in gravitational perturbation theory, charged response, entanglement and Mellin amplitudes. Each result has a precise domain. **The library does not prove the full nonperturbative duality.**

**12,893 Lean modules · 1,020,942 source lines · Lean and Mathlib 4.37.1**

[Project entry](AdS4CFT3.lean) · [Source tree](AdS4CFT3) · [Selected theorem checks](Checks)

## Begin with a theorem

For two charged states compared at the same temperature and nonzero momentum, where can their electric absorption spectra coincide? In the response problem defined here, two vanishing moments and a positive high-frequency tail force two distinct crossings. The [analytic criterion](AdS4CFT3/HydroElectricRNTwoMomentCrossing.lean) separates the sign argument from the [physical application](AdS4CFT3/HydroElectricRNSecondSignedMoment.lean).

With the pinned toolchain, run the following commands from the repository root.

```sh
lake exe cache get
lake build +AdS4CFT3.HydroElectricRNSecondSignedMoment
lake env lean Checks/Response.lean
```

The last command prints the declaration type and the axioms Lean reports. To verify the file manifest from the repository root with GNU coreutils, run `sha256sum -c SHA256SUMS`.

## Explore six directions

| Direction | Question | Lean example |
|---|---|---|
| ABJM at large rank | Does a physical paired saddle exist at every positive rank? | [Existence](AdS4CFT3/TwistedABJMActualSplitAllRankBetheExistence.lean) · [Energy](AdS4CFT3/TwistedABJMActualSplitPhysicalFullEnergyLimit.lean) |
| Finite rank | Which Hessian zero directions extend to differentiable vacuum paths? | [Tangent cone](AdS4CFT3/D4MixedEveryVacuumCone.lean) · [Protected trace form](AdS4CFT3/M2ActualLocalizedTraceDiagonalRadical.lean) |
| Thermal response | Which moment relations survive at finite momentum? | [Charged response](AdS4CFT3/HydroElectricRNSecondSignedMoment.lean) |
| Einstein–scalar dynamics | Under what boundary and spectral conditions is a growing mode excluded? | [BF threshold](AdS4CFT3/ThermalHairSchwarzBFThresholdStability.lean) |
| Quantum extremal surfaces | How does a prescribed state Hessian affect the radial Jacobi response? | [Mode regularity](AdS4CFT3/DiskQESCovariantRadialJacobiFeedbackClassical.lean) |
| Mellin and KK data | How are descendant contributions separated from a primary readout? | [Radial recurrence](AdS4CFT3/MellinOddKKThirdRadialActualFormula.lean) |

The [reading guide](docs/Reading-guide.md) states key assumptions and open questions. For example, a large-rank limit for a selected Bethe family does not fix the asymptotics of the signed sum over competing vacua.

## Using the library

The project entry follows the original module selection. Additional source files are available for study outside that entry. Checks were performed on selected dependency chains. The full tree has not been rebuilt together. To examine a specific proof, build its module and inspect its type and axioms as in the example above.

[Source credits and third-party licenses](docs/ATTRIBUTION.md)
