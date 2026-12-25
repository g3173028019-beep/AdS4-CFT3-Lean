import AdS4CFT3.DiskQESNonradialCorrectedCompleteLimit
import AdS4CFT3.DiskQESNonradialTwoModeJets

/-!
# Explicit n/3n Green correction cancels the actual nonlinear QES residual

Starting with a genuine C² radial wave u(t) cos(nφ), n>1, the verified
cubic forcing coefficients have compact interior support as an
explicit premise. Their explicit normalized Green inverses cancel
the genuine nonlinear two-dimensional Euler residual at order ε³.
Both regular physical rim and axis limits of the correction hold.
For integer n the corrected graph is also periodic.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT

def pureMode (n : ℝ) (u : ℝ→ℝ) (t φ : ℝ) := u t*cos (n*φ)

theorem pure_mode_jets {n : ℝ} {u : ℝ→ℝ} (U : radialC2 u):
    InteriorGraphJets (pureMode n u) := by
  have Z:radialC2 (fun _=>0):=fun t _=>by simp
  have E:pureMode n u=twoMode n n u (fun _=>0):=by
    funext t φ;unfold pureMode twoMode;ring
  rw [E];exact two_mode_jets U Z

theorem pure_mode_radial {n : ℝ} {u : ℝ→ℝ} (U : radialC2 u) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (pureMode n u) t φ=deriv u t*cos (n*φ) :=
  ((U t T).1.hasDerivAt.mul_const _).deriv

theorem pure_mode_angular (n : ℝ) (u : ℝ→ℝ) (t φ : ℝ):
    graphAngular (pureMode n u) t φ= -n*u t*sin (n*φ) := by
  have H:=((hasDerivAt_id' φ).const_mul n).cos.const_mul (u t)
  have E:HasDerivAt (pureMode n u t) (-n*u t*sin (n*φ)) φ:=H.congr_deriv (by ring)
  exact E.deriv

theorem true_radial_harmonic_current {n : ℝ} {u : ℝ→ℝ} (U : radialC2 u)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    linearRadial (pureMode n u) t φ=modeLinearR n (deriv u) t φ := by
  unfold linearRadial modeLinearR;rw [pure_mode_radial U T φ];ring

theorem true_angular_harmonic_current (n : ℝ) (u : ℝ→ℝ) (t φ : ℝ):
    linearAngular (pureMode n u) t φ=modeLinearA n u t φ := by
  unfold linearAngular modeLinearA;rw [pure_mode_angular];ring

theorem true_harmonic_norm {n : ℝ} {u : ℝ→ℝ} (U : radialC2 u)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphNorm (pureMode n u) t φ=modeNorm n u (deriv u) t φ := by
  unfold graphNorm modeNorm K harmonicPower modeRadialEnergy modeAngularEnergy
  rw [pure_mode_radial U T φ,pure_mode_angular]
  ring

theorem actual_cubic_harmonic_divergence {n : ℝ} {u : ℝ→ℝ} (U : radialC2 u)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    cubicGraphEuler (pureMode n u) t φ=
      deriv (cubicProfile (fun t=>modeLinearR n (deriv u) t φ) (fun t=>modeNorm n u (deriv u) t φ)) t+
      deriv (cubicProfile (fun φ=>modeLinearA n u t φ) (fun φ=>modeNorm n u (deriv u) t φ)) φ := by
  unfold cubicGraphEuler
  have E : deriv (cubicProfile (fun x=>linearRadial (pureMode n u) x φ)
      (fun x=>graphNorm (pureMode n u) x φ)) t =
      deriv (cubicProfile (fun t=>modeLinearR n (deriv u) t φ)
        (fun t=>modeNorm n u (deriv u) t φ)) t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    simp only [cubicProfile,true_radial_harmonic_current U X φ,true_harmonic_norm U X φ]
  rw [E]
  have F : cubicProfile (linearAngular (pureMode n u) t) (graphNorm (pureMode n u) t)=
      cubicProfile (fun φ=>modeLinearA n u t φ) (fun φ=>modeNorm n u (deriv u) t φ):=by
    funext θ;simp only [cubicProfile,true_angular_harmonic_current,true_harmonic_norm U T θ]
  rw [F]

theorem radOne_diff {n : ℝ} {u : ℝ→ℝ} (U : radialC2 u)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ (radOne n u (deriv u)) t := by
  have A:=(U t T).1;have B:=(U t T).2
  have C : DifferentiableAt ℝ ang t:=by unfold ang;fun_prop
  have V:=radial_weight_diff T
  unfold radOne modeRadialEnergy modeAngularEnergy
  fun_prop (disch:=exact (ang_pos T).ne')

theorem radThree_diff {n : ℝ} {u : ℝ→ℝ} (U : radialC2 u)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) : DifferentiableAt ℝ (radThree n u (deriv u)) t := by
  have A:=(U t T).1;have B:=(U t T).2
  have C : DifferentiableAt ℝ ang t:=by unfold ang;fun_prop
  have V:=radial_weight_diff T
  unfold radThree modeRadialEnergy modeAngularEnergy
  fun_prop (disch:=exact (ang_pos T).ne')

theorem concrete_harmonic_QES_residual {n : ℝ} (N : 1<n) {u : ℝ→ℝ} (U : radialC2 u)
    (J : InteriorSource (sourceOne n u (deriv u))) (K : InteriorSource (sourceThree n u (deriv u)))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler
        (correctedGraph (pureMode n u) (cubicCorrection n (sourceOne n u (deriv u))
          (sourceThree n u (deriv u))) eps) t φ-
        eps*jacobiPDE (pureMode n u) t φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  apply physical_corrected_QES_residual (pure_mode_jets U) (cubic_correction_jets N J K) T φ _ rfl
  have E:=harmonic_cubic_source_cancel N u (deriv u) J K T (radOne_diff U T) (radThree_diff U T) φ
  rw [actual_cubic_harmonic_divergence U T φ]
  linarith only [E]

#print axioms concrete_harmonic_QES_residual
end AdS4CFT3.DiskQES.Angular
