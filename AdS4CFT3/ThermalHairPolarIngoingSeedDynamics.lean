import AdS4CFT3.ThermalHairPolarIngoingSeedRows
import AdS4CFT3.ThermalHairPolarIngoingChartJet

/-!
# The fixed ingoing seed really solves the same ordinary interior problem

Undivide both weighted first derivatives only at strictly exterior points.
The horizon singularity was already handled by the integral construction.
The result is equality to the geometric four-variable velocity field, not
merely to an ansatz with unspecified horizon derivatives.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter Hamilton
open scoped Topology

lemma divide_weighted_jet {w p v : ℝ→ℂ} {r : ℝ} {m f : ℂ} (wn : w r≠0) (pn : p r≠0)
    (J : HasDerivAt (fun t=>w t*p t*v t) (w r*f) r) (W : HasDerivAt (fun t=>w t*p t) (w r*m) r) :
    HasDerivAt v ((f-m*v r)/p r) r := by
  have n:=mul_ne_zero wn pn
  have j:=J.fun_div W n
  have eq:v=ᶠ[𝓝 r] (fun t=>(w t*p t*v t)/(w t*p t)):=by
    filter_upwards [W.continuousAt.eventually_ne n] with x h
    apply (eq_div_iff h).mpr;ring
  apply (j.congr_of_eventuallyEq eq).congr_deriv
  field_simp [wn,pn]

def seedQuad (h : Fin 2→ℝ→ℂ) (a : Fin 3→ℝ→ℂ) (r : ℝ) : Quad :=
  ![h 0 r,h 1 r,a 2 r,a 1 r]

theorem constructed_ode {g γ R k d p lam b : ℝ} {D S φ τ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (G : Shear.ArealData R k d D S τ) (dp : 0<d) (ph : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    (Z : ∀ x,R<x → 0<qOrbitSlope D S x) {z C V : ℂ} (hz : 0≤z.re)
    {h : Fin 2→ℝ→ℂ} {a : Fin 3→ℝ→ℂ} (F : SeedRows g γ R b lam D S φ τ z C V h a) {r : ℝ} (e : r∈Ioo R b) :
    HasDerivAt (seedQuad h a) (chartOn g γ lam D S φ z r (seedQuad h a r)) r := by
  let y:=seedQuad h a r
  let s:=S r;let q:=actualPoint g D S φ r
  let src:=sourceAmp γ lam z q (h 0 r) (h 1 r) (a 2 r) (a 1 r)
  have rn:=Complex.ofReal_ne_zero.mpr (A.radius.trans e.1).ne'
  have sn:=Complex.ofReal_ne_zero.mpr (A.speed r e.1).ne'
  have en:=Complex.ofReal_ne_zero.mpr (A.lapse r e.1).ne'
  obtain ⟨_,Kg⟩:=optical_scalar_inverse G (e.1.trans e.2) hz
  obtain ⟨_,Ksh⟩:=optical_shift_inverse A G dp ph Z (e.1.trans e.2) hz
  have w:Jost.phase z τ r≠0:=Complex.exp_ne_zero _
  have wy:shiftWeight D S τ z r≠0:=by unfold shiftWeight;exact mul_ne_zero (mul_ne_zero w en) sn
  have u:=divide_weighted_jet w (p:=fun t=>(Jost.principal S t:ℂ)) (by simpa [Jost.principal] using mul_ne_zero (pow_ne_zero 2 rn) sn)
    (F.scalarWeighted r e) (Kg.weighted r e)
  have g':=divide_weighted_jet wy sn (F.shiftWeighted r e) (Ksh.weighted r e)
  have sp:deriv S r=qOrbitSlope D S r-γ*r*(deriv φ r)^2*S r:=speed_slope A e.1
  have dd:deriv D r=D r*γ*r*(deriv φ r)^2:=by
    have j:=(div_eq_iff (A.lapse r e.1).ne').mp (A.logLapse r e.1);linear_combination j
  have st:shiftLoad D S z r=2*dSpeed r (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) γ+
      (S r:ℂ)*(γ:ℂ)*(r:ℂ)*((deriv φ r:ℝ):ℂ)^2+2*z:=by
    unfold shiftLoad dSpeed;rw [sp,dd];push_cast;field_simp [en]
  have sl:scalarLoad S z r=(r:ℂ)^2*(dSpeed r (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) γ+2*(S r:ℂ)/(r:ℂ)+2*z):=by
    unfold scalarLoad dSpeed;rw [sp];push_cast;field_simp [rn];ring
  apply hasDerivAt_pi.mpr;intro i;fin_cases i
  · exact (F.sizeJet r e).congr_deriv (F.sizeDrive r ⟨e.1,e.2.le⟩)
  · exact F.scalarJet r e
  · apply g'.congr_deriv
    rw [st];rfl
  · apply u.congr_deriv
    rw [sl]
    let K:=dSpeed r (S r) (qOrbitSlope D S r) (deriv φ r:ℝ) γ+2*(S r:ℂ)/(r:ℂ)+2*z
    change (src 1-((r:ℂ)^2*K)*(a 1 r))/((Jost.principal S r:ℝ):ℂ)=(src 1/(r:ℂ)^2-K*(a 1 r))/(S r:ℂ)
    unfold Jost.principal;push_cast;field_simp [rn,sn]

#print axioms constructed_ode
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
