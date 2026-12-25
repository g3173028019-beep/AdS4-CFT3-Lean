import AdS4CFT3.HydroSpectralGlobalRNCuspRegularity

/-!
# Two ultraviolet coefficients measured in an RN time experiment

At fixed momentum the even time signal generally has a cusp. Its two
slopes measure the leading continuum tensor U, whereas the curvature
of either one-sided smooth extension measures the second coefficient V.
The stress-current channel has no cusp and its ordinary second
derivative can therefore measure the signed mixing coefficient directly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 440000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

def kernelTime {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q : ℝ) : ℝ → ℝ :=
  cosineProbe (staticSpectrum ha ν u v q)

theorem unit_line_cusp (U t : ℝ) :
    cosineProbe (line U 1) t=Real.pi*U*Real.exp (-|t|) := by
  by_cases tp:0≤t
  · simpa [abs_of_nonneg tp] using line_transform U (by norm_num : (0:ℝ)<1) tp
  have n:0≤ -t := neg_nonneg.mpr (le_of_not_ge tp)
  have e : cosineProbe (line U 1) t=cosineProbe (line U 1) (-t) := by simp [cosineProbe,neg_mul]
  rw [e,line_transform U (by norm_num) n]; simp [abs_of_nonpos (le_of_not_ge tp)]

theorem short_regular_split {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) (t : ℝ) :
    kernelTime ha ν u v q t=cosineProbe (shortSpectrum ha ν u v q) t+
      Real.pi*uvMatrix a (q^2) ν u v*Real.exp (-|t|) := by
  let D:=shortSpectrum ha ν u v q; let U:=uvMatrix a (q^2) ν u v
  have e : staticSpectrum ha ν u v q=fun ω=>D ω+line U 1 ω := funext (fun ω=>by simp [D,shortSpectrum,U])
  rw [kernelTime,e,cosine_additive (short_moments ap ha vn qn u v).1
    (line_integrable U (by norm_num)),unit_line_cusp]

/-- For σ=−1 this agrees with the physical signal on positive times;
σ=1 instead agrees on negative times. -/
def timeBranch (D : ℝ → ℝ) (U σ t : ℝ) :=
  cosineProbe D t+Real.pi*U*Real.exp (σ*t)

def branchVelocity (D : ℝ → ℝ) (U σ t : ℝ) :=
  sineSlope D t+Real.pi*U*σ*Real.exp (σ*t)

theorem branch_derivative {D : ℝ → ℝ} (I : Integrable D) (J : Integrable (fun ω:ℝ=>ω*D ω))
    (U σ t : ℝ) : HasDerivAt (timeBranch D U σ) (branchVelocity D U σ t) t := by
  have h:=((cosine_differentiation I J t).add ((((hasDerivAt_id' t).const_mul σ).exp).const_mul (Real.pi*U)))
  apply h.congr_deriv
  unfold branchVelocity; ring

theorem branch_curvature {D : ℝ → ℝ} (J : Integrable (fun ω:ℝ=>ω*D ω))
    (K : Integrable (fun ω:ℝ=>ω^2*D ω)) (U σ t : ℝ) :
    HasDerivAt (branchVelocity D U σ) (cosineCurvature D t+Real.pi*U*σ^2*Real.exp (σ*t)) t := by
  have h:=((sine_differentiation J K t).add ((((hasDerivAt_id' t).const_mul σ).exp).const_mul (Real.pi*U*σ)))
  apply h.congr_deriv
  ring

theorem measured_cusp {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) :
    let C:=kernelTime ha ν u v q; let U:=uvMatrix a (q^2) ν u v
    C 0=Real.pi*(boundary ha ν u v q 0).re ∧
      HasDerivWithinAt C (-(Real.pi*U)) (Ici 0) 0 ∧
      HasDerivWithinAt C (Real.pi*U) (Iic 0) 0 := by
  dsimp only; let D:=shortSpectrum ha ν u v q; let U:=uvMatrix a (q^2) ν u v
  obtain ⟨I,J,K,M⟩:=short_moments ap ha vn qn u v
  refine ⟨by simpa [kernelTime,cosineProbe,staticSpectrum] using (physical_dispersion ap ha qn vn u v).2,?_,?_⟩
  · have h : HasDerivAt (timeBranch D U (-1)) (-(Real.pi*U)) 0 := by
      simpa [branchVelocity,sineSlope] using branch_derivative I J U (-1) 0
    apply h.hasDerivWithinAt.congr_of_mem _ (by simp)
    intro t ht; rw [short_regular_split ap ha vn qn,abs_of_nonneg ht]; simp [timeBranch,D,U]
  · have h : HasDerivAt (timeBranch D U 1) (Real.pi*U) 0 := by
      simpa [branchVelocity,sineSlope] using branch_derivative I J U 1 0
    apply h.hasDerivWithinAt.congr_of_mem _ (by simp)
    intro t ht; rw [short_regular_split ap ha vn qn,abs_of_nonpos ht]; simp [timeBranch,D,U]

theorem differentiable_time_iff {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) : DifferentiableAt ℝ (kernelTime ha ν u v q) 0 ↔ uvMatrix a (q^2) ν u v=0 := by
  let C:=kernelTime ha ν u v q; let U:=uvMatrix a (q^2) ν u v
  obtain ⟨_,r,l⟩:=measured_cusp ap ha vn qn u v
  constructor
  · intro h
    have R:=r.derivWithin (uniqueDiffWithinAt_Ici 0)
    have L:=l.derivWithin (uniqueDiffWithinAt_Iic 0)
    rw [h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)] at R
    rw [h.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)] at L
    have z:Real.pi*U=0 := by change _= -(Real.pi*U) at R; change _=Real.pi*U at L; linarith
    exact (mul_eq_zero.mp z).resolve_left Real.pi_ne_zero
  · intro h
    have e:kernelTime ha ν u v q=cosineProbe (shortSpectrum ha ν u v q) :=
      funext (fun t=>by rw [short_regular_split ap ha vn qn,h]; ring)
    obtain ⟨I,J,_⟩:=short_moments ap ha vn qn u v
    rw [e]; exact (cosine_differentiation I J 0).differentiableAt

/-- Both smooth extensions have the same ordinary second derivative
at the origin. The true signal need not have a first derivative there. -/
theorem one_sided_curvature {a ν q σ : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) (p : σ^2=1) :
    let D:=shortSpectrum ha ν u v q; let U:=uvMatrix a (q^2) ν u v
    deriv (deriv (timeBranch D U σ)) 0= -(Real.pi*secondMatrix a (q^2) ν u v) := by
  dsimp only
  obtain ⟨I,J,K,M⟩:=short_moments ap ha vn qn u v
  let D:=shortSpectrum ha ν u v q; let U:=uvMatrix a (q^2) ν u v
  have e:deriv (timeBranch D U σ)=branchVelocity D U σ := funext (fun t=>(branch_derivative I J U σ t).deriv)
  rw [e,(branch_curvature J K U σ 0).deriv,p]
  simp [cosineCurvature,integral_neg,M]; ring


/-- A real-time finite-noise criterion: the same continuum tensor
which obstructs bare absolute integrability produces the time cusp. -/
theorem finite_noise_iff_no_cusp {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0)
    (qn : q≠0) (bp : 0<β) (u v : Source) :
    Integrable (noise ha ν β u v q) ↔ DifferentiableAt ℝ (kernelTime ha ν u v q) 0 :=
  (bare_noise_iff ap ha qn vn bp u v).trans (differentiable_time_iff ap ha vn qn u v).symm

/-- Smoothness at zero for a mixed detector with vanishing first
coefficient lets one measure its subleading UV mixing without any
one-sided prescription. -/
theorem smooth_channel_curvature {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) (z : uvMatrix a (q^2) ν u v=0) :
    HasDerivAt (deriv (kernelTime ha ν u v q)) (-(Real.pi*secondMatrix a (q^2) ν u v)) 0 := by
  let D:=shortSpectrum ha ν u v q
  obtain ⟨I,J,K,M⟩:=short_moments ap ha vn qn u v
  have e : kernelTime ha ν u v q=cosineProbe D :=
    funext (fun t=>by rw [short_regular_split ap ha vn qn,z]; simp [D])
  have e' : deriv (kernelTime ha ν u v q)=sineSlope D :=
    funext (fun t=>by rw [e]; exact (cosine_differentiation I J t).deriv)
  rw [e']; apply (sine_differentiation J K 0).congr_deriv
  simp [cosineCurvature,integral_neg,M,z]

theorem stress_charge_curvature {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0) :
    HasDerivAt (deriv (kernelTime ha ν metric electricSource q)) (Real.pi*a*q^2/(2*ν)) 0 := by
  apply (smooth_channel_curvature ap ha vn qn metric electricSource (by simp [uvMatrix,metric,electricSource])).congr_deriv
  simp [secondMatrix,metric,electricSource]; ring

/-- Every spatially modulated nonzero same-source experiment has a
strictly negative initial right slope and no differentiable even
extension through zero time. -/
theorem diagonal_cusp {a ν q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u : Source) (un : u≠0) :
    derivWithin (kernelTime ha ν u u q) (Ici 0) 0<0 ∧
    ¬DifferentiableAt ℝ (kernelTime ha ν u u q) 0 := by
  have p:=uv_positive ap (sq_pos_of_ne_zero qn) vn u un
  rw [(measured_cusp ap ha vn qn u u).2.1.derivWithin (uniqueDiffWithinAt_Ici 0),
    differentiable_time_iff ap ha vn qn u u]
  exact ⟨neg_neg_of_pos (mul_pos Real.pi_pos p),p.ne'⟩

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
