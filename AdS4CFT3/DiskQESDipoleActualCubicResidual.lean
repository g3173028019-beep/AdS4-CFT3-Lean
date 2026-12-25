import AdS4CFT3.DiskQESDipoleGeneratedWeights
import AdS4CFT3.DiskQESAngularWeightedCubicResidual

/-!
# Actual exceptional dipole cubic nonlinear QES residual

The first corrected radial profile uses the exceptional dipole
reduction-of-order Green function and the third profile uses the
ordinary n=3 Green function. The genuine generated profiles
satisfy their actual split-weighted conditions and therefore give
interior C² graph jets. Their full geometric Jacobi operator is
the negative of the leading cubic Euler forcing, yielding the
actual order-epsilon³ residual cancellation.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Dipole
open Harmonic Renyi.Disk
open Angular (jacobiPDE pureMode)

def cubicCorrection (j k : ℝ→ℝ) := Angular.twoMode 1 3 (fun t=> -response j t) (fun t=> -Angular.response 3 k t)

theorem dipole_correction_jets {j k : ℝ→ℝ} (J : SplitDipoleSource j) (K : Angular.SplitWeightedSource 3 k):
    InteriorGraphJets (cubicCorrection j k) :=
  Angular.two_mode_jets (Angular.radial_C2_neg (dipole_radial_C2 J))
    (Angular.radial_C2_neg (Angular.weighted_response_radial_C2 (by norm_num) K))

theorem dipole_correction_radial_d {j k : ℝ→ℝ} (J : SplitDipoleSource j) (K : Angular.SplitWeightedSource 3 k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun x=>cubicCorrection j k x φ)
      (-(responseSlope j t*cos φ)-Angular.responseSlope 3 k t*cos (3*φ)) t := by
  unfold cubicCorrection Angular.twoMode
  apply (((dipole_response_deriv J T).neg.mul_const (cos (1*φ))).fun_add
    ((Angular.weighted_response_deriv K T).neg.mul_const (cos (3*φ)))).congr_deriv
  simp only [one_mul];ring

theorem dipole_correction_flux {j k : ℝ→ℝ} (J : SplitDipoleSource j) (K : Angular.SplitWeightedSource 3 k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    radialWeight t*deriv (fun x=>cubicCorrection j k x φ) t=
      -responseFlux j t*cos φ-Angular.responseFlux 3 k t*cos (3*φ) := by
  rw [(dipole_correction_radial_d J K T φ).deriv]
  have A:=dipole_response_current J T
  have B:=Angular.weighted_response_current K T
  rw [(dipole_response_deriv J T).deriv] at A
  rw [(Angular.weighted_response_deriv K T).deriv,←(Angular.weights_agree t).1] at B
  rw [←A,←B];ring

theorem dipole_correction_angular_second (j k : ℝ→ℝ) (t φ : ℝ):
    deriv (fun x=>deriv (cubicCorrection j k t) x) φ=
      response j t*cos φ+9*Angular.response 3 k t*cos (3*φ) := by
  have E:(fun x=>deriv (cubicCorrection j k t) x)=
      fun x=>response j t*sin x+3*Angular.response 3 k t*sin (3*x):=by
    funext x
    unfold cubicCorrection
    rw [(Angular.two_mode_angular 1 3 (fun t=> -response j t) (fun t=> -Angular.response 3 k t) t x).deriv]
    simp only [one_mul];ring
  rw [E]
  rw [(((hasDerivAt_id' φ).sin.const_mul (response j t)).fun_add
    (((hasDerivAt_id' φ).const_mul 3).sin.const_mul (3*Angular.response 3 k t))).deriv]
  ring

theorem dipole_actual_correction_equation {j k : ℝ→ℝ} (J : SplitDipoleSource j)
    (K : Angular.SplitWeightedSource 3 k) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    jacobiPDE (cubicCorrection j k) t φ= -j t*cos φ-k t*cos (3*φ) := by
  have A:=((dipole_response_flux_d J T).neg).mul_const (cos φ)
  have B:=(Angular.weighted_response_flux_d (by norm_num : 1<(3:ℝ)) K T).mul_const (cos (3*φ))
  have D:HasDerivAt (fun x=>radialWeight x*deriv (fun y=>cubicCorrection j k y φ) x)
      (-(angularWeight t*response j t+j t)*cos φ-
        ((3:ℝ)^2*w t*Angular.response 3 k t+k t)*cos (3*φ)) t:=by
    apply (A.fun_sub B).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact dipole_correction_flux J K X φ
  unfold jacobiPDE
  rw [D.deriv,dipole_correction_angular_second,←(Angular.weights_agree t).2];ring

theorem dipole_generated_actual_deriv {j : ℝ→ℝ} (J : SplitDipoleSource j) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    generatedOne j t=sourceOne 1 (response j) (deriv (response j)) t ∧
      generatedThree j t=sourceThree 1 (response j) (deriv (response j)) t := by
  have A:(fun x=>radOne 1 (response j) (responseSlope j) x)=ᶠ[𝓝 t]
      radOne 1 (response j) (deriv (response j)):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold radOne modeRadialEnergy;rw [(dipole_response_deriv J X).deriv]
  have B:(fun x=>radThree 1 (response j) (responseSlope j) x)=ᶠ[𝓝 t]
      radThree 1 (response j) (deriv (response j)):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold radThree modeRadialEnergy;rw [(dipole_response_deriv J X).deriv]
  constructor
  · unfold generatedOne sourceOne;rw [A.deriv_eq]
    unfold angOne modeRadialEnergy;rw [(dipole_response_deriv J T).deriv]
  · unfold generatedThree sourceThree;rw [B.deriv_eq]
    unfold angThree modeRadialEnergy;rw [(dipole_response_deriv J T).deriv]

theorem actual_dipole_generated_QES_residual {j : ℝ→ℝ} (J : Angular.InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler
      (correctedGraph (pureMode 1 (response j)) (cubicCorrection (generatedOne j) (generatedThree j)) eps) t φ-
      eps*jacobiPDE (pureMode 1 (response j)) t φ)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have S:=compact_dipole_is_split J
  have U:=dipole_radial_C2 S
  obtain ⟨K,L⟩:=dipole_actual_generated_split J
  apply physical_corrected_QES_residual (Angular.pure_mode_jets U) (dipole_correction_jets K L) T φ _ rfl
  rw [dipole_actual_correction_equation K L T φ,Angular.actual_cubic_harmonic_divergence U T φ,
    cubic_euler_harmonics 1 (response j) (deriv (response j)) (Angular.radOne_diff U T) (Angular.radThree_diff U T) φ,
    (dipole_generated_actual_deriv S T).1,(dipole_generated_actual_deriv S T).2]
  simp only [one_mul,mul_one];ring

#print axioms actual_dipole_generated_QES_residual
end AdS4CFT3.DiskQES.Dipole
