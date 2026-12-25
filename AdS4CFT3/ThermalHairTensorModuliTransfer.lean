import AdS4CFT3.ThermalHairShearAdvancedMetric
import AdS4CFT3.ThermalHairShearAnalyticReadout

/-!
# Direct radial transfer and strong retarded readout for tensor moduli

Only the *auxiliary radial operator* with q=0 is used here. No q=0
vector harmonic exists on the compact hyperbolic horizon. Instead its
dual E=(S/r²)Ψ′ satisfies the physical spin-two massless radial equation
(r²S E′)′=z² r²E/S. With H=R²E/z the advanced horizon amplitude is one.
The actual modulus source and its subtracted canonical momentum follow
from the same single globally constructed radial solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Set Filter
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ} {z : ℂ}

def momentum (S : ℝ→ℝ) (h : ℝ→ℂ) (r : ℝ) := ((r:ℂ)^2*(S r:ℂ))*deriv h r

structure Wave (R : ℝ) (S : ℝ→ℝ) (z : ℂ) (h : ℝ→ℂ) : Prop where
  smooth : ∀ r,R<r → DifferentiableAt ℝ h r
  eom : ∀ r,R<r → HasDerivAt (momentum S h) (z^2*(r:ℂ)^2/(S r:ℂ)*h r) r

def dual (R : ℝ) (z : ℂ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) (r : ℝ) :=
  (R:ℂ)^2/z*Shear.flux S ψ r

theorem dual_momentum {ψ : ℝ→ℂ} (M : Shear.Master R 0 z D S ψ) (z0 : z≠0)
    {r : ℝ} (e : R<r) (rn : r≠0) (s : S r≠0) :
    momentum S (dual R z S ψ) r=(R:ℂ)^2*z*ψ r := by
  have f:=(M.wave r e).const_mul ((R:ℂ)^2/z)
  unfold momentum dual; rw [f.deriv]; unfold Shear.waveLoad Shear.timeWeight
  push_cast; field_simp [z0,Complex.ofReal_ne_zero.mpr s,Complex.ofReal_ne_zero.mpr rn];ring

theorem dual_wave {ψ : ℝ→ℂ} (M : Shear.Master R 0 z D S ψ) (z0 : z≠0)
    (R0 : 0<R) (s : ∀ r,R<r → S r≠0) : Wave R S z (dual R z S ψ) := by
  refine ⟨fun r e=>((M.wave r e).const_mul ((R:ℂ)^2/z)).differentiableAt,?_⟩
  intro r e
  have eq:momentum S (dual R z S ψ) =ᶠ[𝓝 r] (fun t=>(R:ℂ)^2*z*ψ t):=by
    filter_upwards [Ioi_mem_nhds e] with t et using dual_momentum M z0 et (R0.trans et).ne' (s t et)
  apply (((M.field r e).hasDerivAt.const_mul ((R:ℂ)^2*z)).congr_of_eventuallyEq eq).congr_deriv
  unfold dual Shear.flux Jost.momentum Shear.shearP
  push_cast;field_simp [z0,Complex.ofReal_ne_zero.mpr (s r e),Complex.ofReal_ne_zero.mpr (R0.trans e).ne'] <;> ring

def incoming (G : Shear.ArealData R k D0 D S τ) (z : ℂ) :=
  dual R z S (Shear.staticShear G 0 1 z)
def source (G : Shear.ArealData R k D0 D S τ) (z : ℂ) :=
  (R:ℂ)^2/z*Shear.sourceCurve G 0 z
def response (G : Shear.ArealData R k D0 D S τ) (z : ℂ) :=
  (R:ℂ)^2*z*Shear.responseCurve G 0 z

theorem normalized_tip (G : Shear.ArealData R k D0 D S τ) (p : 0≤z.re) (z0 : z≠0) :
    Tendsto (fun r=>incoming G z r/Jost.clockFactor z τ r) (𝓝[>]R) (𝓝 1) := by
  have h:=((Shear.true_ingoing_metric_tip G 0 1 p).1.const_mul ((R:ℂ)^2/z))
  have e:(R:ℂ)^2/z*(z*1/(R:ℂ)^2)=1:=by field_simp [z0,Complex.ofReal_ne_zero.mpr G.optical.radius.ne']
  rw [e] at h;apply h.congr'
  filter_upwards with r
  unfold incoming dual Shear.advancedV;ring

theorem tensor_readout (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) (p : 0≤z.re) (z0 : z≠0) :
    Wave R S z (incoming G z) ∧ source G z≠0 ∧
    Tendsto (incoming G z) atTop (𝓝 (source G z)) ∧
    Tendsto (fun r=>momentum S (incoming G z) r-z^2*(Shear.height R S r:ℂ)*source G z)
      atTop (𝓝 (response G z)) := by
  let ψ:=Shear.staticShear G 0 1 z
  have M:=Shear.incoming_master G 0 1 p
  have sn (r : ℝ) (e : R<r) : S r≠0:=(G.optical.positive r e).ne'
  refine ⟨dual_wave M z0 G.optical.radius sn,
    mul_ne_zero (div_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr G.optical.radius.ne')) z0)
      (Shear.nonzero_boundary_drive G U 0 p z0 pos),
    (M.boundary_readout U).1.const_mul _,?_⟩
  have h:=(M.strong_boundary U).const_mul ((R:ℂ)^2*z)
  apply h.congr'
  filter_upwards [eventually_gt_atTop R] with r e
  unfold incoming source
  rw [dual_momentum M z0 e (G.optical.radius.trans e).ne' (sn r e)]
  unfold Shear.sourceCurve
  field_simp [z0] <;> ring

def susceptibility (G : Shear.ArealData R k D0 D S τ) (z : ℂ) := response G z/source G z

theorem response_dictionary (G : Shear.ArealData R k D0 D S τ) {z : ℂ} (z0 : z≠0) :
    susceptibility G z=z^2*Shear.incomingSusceptibility G 0 z := by
  unfold susceptibility response source Shear.incomingSusceptibility Shear.susceptibility Shear.sourceCurve Shear.responseCurve
  have R0:=Complex.ofReal_ne_zero.mpr G.optical.radius.ne'
  by_cases j : Shear.boundarySource R S (Shear.staticShear G 0 1 z)=0
  · simp [j]
  · field_simp [z0,R0,j] <;> ring

theorem tensor_holomorphic (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) {z : ℂ} (p : 0<z.re) :
    AnalyticAt ℂ (susceptibility G) z := by
  have a:AnalyticAt ℂ (fun w=>w^2*Shear.incomingSusceptibility G 0 w) z:=
    (analyticAt_id.pow 2).fun_mul (Shear.retarded_shear_analytic G U 0 pos p)
  apply a.congr
  have n:z≠0:=fun e=>by simpa [e] using p
  filter_upwards [isOpen_ne.mem_nhds n] with w wn using (response_dictionary G wn).symm

#print axioms tensor_readout
#print axioms tensor_holomorphic
end AdS4CFT3.Scalar.Thermal.TensorModuli
