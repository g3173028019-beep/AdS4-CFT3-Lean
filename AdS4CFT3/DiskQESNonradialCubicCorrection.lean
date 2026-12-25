import AdS4CFT3.DiskQESAngularHemisphere
import AdS4CFT3.DiskQESNonradialHarmonicMixing

/-!
# Regular n and 3n correction to the cubic nonlinear spatial QES equation

The actual cubic Euler source splits into the original harmonic n
and its generated third harmonic. When these two source profiles
are continuous with compact interior support, the previously
constructed normalized hemisphere Green operators invert their
negative exactly. The resulting correction has both true fixed-rim
and regular-axis limits. This supplies the displacement that cancels
the cubic source in the perturbative mean-curvature equation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic

def singleMode (n : ℝ) (j : ℝ→ℝ) (t φ : ℝ) := response n j t*cos (n*φ)
def cubicCorrection (n : ℝ) (j k : ℝ→ℝ) (t φ : ℝ) :=
  -singleMode n j t φ-singleMode (3*n) k t φ

theorem single_mode_d (n : ℝ) {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun t=>singleMode n j t φ) (responseSlope n j t*cos (n*φ)) t :=
  (response_deriv n J T).mul_const _

theorem correction_radial_d (n : ℝ) {j k : ℝ→ℝ} (J : InteriorSource j) (K : InteriorSource k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun x=>cubicCorrection n j k x φ)
      (-(responseSlope n j t*cos (n*φ))-responseSlope (3*n) k t*cos (3*n*φ)) t :=
  ((single_mode_d n J T φ).neg).sub (single_mode_d (3*n) K T φ)

theorem correction_current_formula (n : ℝ) {j k : ℝ→ℝ} (J : InteriorSource j) (K : InteriorSource k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    radialWeight t*deriv (fun x=>cubicCorrection n j k x φ) t=
      -(p t*deriv (response n j) t)*cos (n*φ)-
        (p t*deriv (response (3*n) k) t)*cos (3*n*φ) := by
  rw [(correction_radial_d n J K T φ).deriv,(weights_agree t).1,
    (response_deriv n J T).deriv,(response_deriv (3*n) K T).deriv]; ring

theorem correction_current_d {n : ℝ} (N : 1<n) {j k : ℝ→ℝ} (J : InteriorSource j) (K : InteriorSource k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    HasDerivAt (fun x=>radialWeight x*deriv (fun r=>cubicCorrection n j k r φ) x)
      (-(n^2*w t*response n j t+j t)*cos (n*φ)-
        ((3*n)^2*w t*response (3*n) k t+k t)*cos (3*n*φ)) t := by
  have N3 : 1<3*n := by linarith only [N]
  have A:=((response_equation N J T).neg).mul_const (cos (n*φ))
  have B:=(response_equation N3 K T).mul_const (cos (3*n*φ))
  apply (A.fun_sub B).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact correction_current_formula n J K X φ

theorem correction_angular_first (n : ℝ) (j k : ℝ→ℝ) (t φ : ℝ) :
    HasDerivAt (cubicCorrection n j k t)
      (n*response n j t*sin (n*φ)+(3*n)*response (3*n) k t*sin (3*n*φ)) φ := by
  have A:=((hasDerivAt_id' φ).const_mul n).cos.const_mul (response n j t)
  have B:=((hasDerivAt_id' φ).const_mul (3*n)).cos.const_mul (response (3*n) k t)
  unfold cubicCorrection singleMode
  apply (A.neg.fun_sub B).congr_deriv; ring

theorem correction_angular_second (n : ℝ) (j k : ℝ→ℝ) (t φ : ℝ) :
    deriv (fun x=>deriv (cubicCorrection n j k t) x) φ=
      n^2*response n j t*cos (n*φ)+(3*n)^2*response (3*n) k t*cos (3*n*φ) := by
  have E : deriv (cubicCorrection n j k t)=
      (fun x=>n*response n j t*sin (n*x)+(3*n)*response (3*n) k t*sin (3*n*x)) :=
    funext fun x=>(correction_angular_first n j k t x).deriv
  rw [E]
  have A:=((hasDerivAt_id' φ).const_mul n).sin.const_mul (n*response n j t)
  have B:=((hasDerivAt_id' φ).const_mul (3*n)).sin.const_mul (3*n*response (3*n) k t)
  rw [(A.fun_add B).deriv]; ring

theorem actual_cubic_correction_equation {n : ℝ} (N : 1<n)
    {j k : ℝ→ℝ} (J : InteriorSource j) (K : InteriorSource k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    jacobiPDE (cubicCorrection n j k) t φ= -j t*cos (n*φ)-k t*cos (3*n*φ) := by
  unfold jacobiPDE
  rw [(correction_current_d N J K T φ).deriv,correction_angular_second,(weights_agree t).2]; ring

theorem physical_cubic_anchors {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : InteriorSource j) (K : InteriorSource k) (φ : ℝ) :
    Tendsto (fun t=>cubicCorrection n j k t φ) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun t=>cubicCorrection n j k t φ) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have N3 : 1<3*n := by linarith only [N]
  obtain ⟨A,B⟩:=physical_anchors N J; obtain ⟨C,D⟩:=physical_anchors N3 K
  exact ⟨by simpa [cubicCorrection,singleMode] using ((A.mul_const (cos (n*φ))).neg.sub (C.mul_const (cos (3*n*φ)))),
         by simpa [cubicCorrection,singleMode] using ((B.mul_const (cos (n*φ))).neg.sub (D.mul_const (cos (3*n*φ))))⟩

theorem harmonic_cubic_source_cancel {n : ℝ} (N : 1<n) (u v : ℝ→ℝ)
    (J : InteriorSource (sourceOne n u v)) (K : InteriorSource (sourceThree n u v))
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1)
    (D1 : DifferentiableAt ℝ (radOne n u v) t) (D3 : DifferentiableAt ℝ (radThree n u v) t) (φ : ℝ) :
    jacobiPDE (cubicCorrection n (sourceOne n u v) (sourceThree n u v)) t φ+
      deriv (cubicProfile (fun t=>modeLinearR n v t φ) (fun t=>modeNorm n u v t φ)) t+
      deriv (cubicProfile (fun φ=>modeLinearA n u t φ) (fun φ=>modeNorm n u v t φ)) φ=0 := by
  rw [actual_cubic_correction_equation N J K T φ]
  have E:=cubic_euler_harmonics n u v D1 D3 φ
  linarith only [E]

#print axioms actual_cubic_correction_equation
#print axioms harmonic_cubic_source_cancel
end AdS4CFT3.DiskQES.Angular
