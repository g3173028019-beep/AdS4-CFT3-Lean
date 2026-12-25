import AdS4CFT3.HydroSpectralGlobalRNDispersion
import AdS4CFT3.HydroDensityGrandCanonicalDetector

/-!
# Realization of the complete physical RN finite-band experiment

KMS is imposed only as the standard thermal fluctuation-response
identification. The global BVP itself now supplies the positive spectral
response, absolutely convergent Kubo weight, static dispersion, and
local integrability of each unweighted finite detector band. This
instantiates the previously conditional apparatus for mixed metric and
electric sources and measures the whole grand-canonical Hessian.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem zero_momentum {a : ℝ} (ap : 0<a) (ha : a<3) (ν β : ℝ) (u v : Source) (ω : ℝ) :
    boundary ha ν u v 0 ω=0 ∧ noise ha ν β u v 0 ω=0 ∧ reverseNoise ha ν β u v 0 ω=0 := by
  have pp : 0≤traceRoot a := by unfold traceRoot; positivity
  have n : leftRoot a 0=0 := by unfold leftRoot rootGap; rw [mul_zero,add_zero,Real.sqrt_sq pp]; ring
  have z : master ha 0 0 (realAxis ω)=0 := by simp [master,numerator,Optical.B]
  have B : boundary ha ν u v 0 ω=0 := by simp [boundary,row,n,z]
  have N : noise ha ν β u v 0 ω=0 := by simp [noise,slopes,gram,strength]
  exact ⟨B,N,by simp [reverseNoise,N]⟩

theorem ordinary_measurement {a ν β : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (u v : Source) : thermalMeasurement (boundary ha ν u v) β (noise ha ν β u v) (reverseNoise ha ν β u v) := by
  apply Eventually.of_forall
  intro w _
  by_cases z:w.1=0
  · rw [z]
    obtain ⟨B,N,R⟩:=zero_momentum ap ha ν β u v w.2
    rw [B,N,R]
    exact ⟨by simp,by simp⟩
  · exact full_frequency_pair ap ha vn hb z u v w.2

theorem noise_nonnegative {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (hb : 0<β)
    (qn : q≠0) (v : Source) (ω : ℝ) : 0≤noise ha ν β v v q ω := by
  let k:=q^2; let m:=rightRoot a k; let n:=leftRoot a k
  have kp:0<k:=sq_pos_of_ne_zero qn
  have opp:=roots_opposite ap kp
  have non (r t:ℝ) (rt:r*t<0) : 0≤strength ha k r t ν ω :=
    mul_nonneg (div_nonneg (Optical.mixing_fractions rt).1.le (sq_nonneg _))
      (div_nonneg (mul_nonneg kp.le (add_nonneg (sq_nonneg _) (sq_nonneg _))) (Complex.normSq_nonneg _))
  have gr:0≤gram ha k m n ν ω v v := by
    unfold gram; rw [mul_assoc,←sq,mul_assoc,←sq]
    exact add_nonneg (mul_nonneg (non m n opp) (sq_nonneg _))
      (mul_nonneg (non n m (by rwa [mul_comm])) (sq_nonneg _))
  exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) hb.le) gr) (Kubo.kernel_positive hb ω).le

theorem finite_band_integrable {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (qn : q≠0) (u v : Source) (Ω : ℝ) : IntegrableOn (noise ha ν β u v q) (band Ω) := by
  let g:=fun y:ℝ=>(Kubo.kernel β y)⁻¹
  have C : Continuous g := (Kubo.kernel_continuous hb).inv₀ (fun y=>(Kubo.kernel_positive hb y).ne')
  obtain ⟨B,H⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (-Ω) Ω) C.continuousOn
  have I:=((physical_kubo_weight ap ha qn vn hb u v).1).integrableOn (s:=band Ω)
  have bnd : ∀ᵐ y ∂volume.restrict (band Ω), ‖g y‖≤B := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:= -Ω) (b:=Ω))] with y h
    exact H y ⟨h.1.le,h.2.le⟩
  have A:=I.bdd_mul C.aestronglyMeasurable bnd
  apply A.congr; apply ae_of_all; intro y
  change (Kubo.kernel β y)⁻¹*(Kubo.kernel β y*noise ha ν β u v q y)=_
  rw [inv_mul_cancel_left₀ (Kubo.kernel_positive hb y).ne']

/-- Fully concrete instance of the checkpoint-43 experiment. No external
dispersion, positivity, integrability or IR extension argument remains. -/
def experiment {a ν β : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (v : Source) (q : ℕ → ℝ) (qn : ∀n,q n≠0) (Ω : ℝ) : MixedExperiment ap ha ν β Ω v q where
  retarded:=boundary ha ν v v
  forward:=noise ha ν β v v
  reverse:=reverseNoise ha ν β v v
  germ_eq:=exact_germ ap ha vn v v
  kms:=ordinary_measurement ap ha vn hb v v
  positive:=fun n=>noise_nonnegative ap ha hb (qn n) v
  dispersion:=realized_dispersion ap ha vn hb v v q qn
  local_integrable:=fun n=>finite_band_integrable ap ha vn hb (qn n) v v Ω

/-- Positive Kubo mass is exhausted by an arbitrary fixed positive
measurement bandwidth in the hydrodynamic limit, for *every* diagonal
physical source. There is still infinitely much unweighted UV mass. -/
theorem global_band_covariance {a ν β c Ω : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (hb : 0<β)
    (Ωp : 0<Ω) (cp : 0<c) (cs : c^2=1/2) (v : Source) {q : ℕ → ℝ}
    (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n=>β*(irWeight Ω (noise ha ν β v v) (q n)/(2*Real.pi)))
      atTop (𝓝 (covariance a ν v v)) :=
  (experiment ap ha vn hb v q (fun n=>(qp n).ne') Ω).calibrated vn hb Ωp cp cs qp qz

/-- Full grand-canonical stress/charge Hessian, measured through a
polarized pair of true finite-band RN spectra. -/
theorem global_detector_hessian {Q r β c Ω : ℝ} (Qp : 0<Q) (rp : 0<r) (ha : Q^2<3)
    (hb : 0<β) (Ωp : 0<Ω) (cp : 0<c) (cs : c^2=1/2) (u v : Source) {q : ℕ → ℝ}
    (qp : ∀n,0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    let ν:=Grand.electricUnit Q r
    let f:=fun w:Source=>noise ha ν β (Grand.forceSource w) (Grand.forceSource w)
    Tendsto (fun n=>r*RN.horizonTemp Q r*β*
      (irWeight Ω (f (u+v)) (q n)/(2*Real.pi)-irWeight Ω (f (u-v)) (q n)/(2*Real.pi))/4)
      atTop (𝓝 (Grand.hessian Q r u v)) := by
  let P:=fun w:Source=>experiment (sq_pos_of_pos Qp) ha (Grand.unit_positive Qp rp).ne' hb
    (Grand.forceSource w) q (fun n=>(qp n).ne') Ω
  exact detector_hessian Qp rp ha hb Ωp cp cs u v qp qz (P (u+v)) (P (u-v))

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
