import AdS4CFT3.ThermalHairPolarArealConstraints
import AdS4CFT3.ThermalHairPolarOrderedScalarEquation

/-!
# Eliminating the true longitudinal momentum constraint from the KG row

The full metric forcing formerly contained A_tr, A_rr′ and C′. After
using the curved-space radial mixed Einstein equation it contains only
H, together with the definite diagonal correction 4γ r² S (φ′)².
The coupling multiplying H is pφ′ (log DS)′−D r² V′. In particular
the static Jacobi potential does not become the finite-eigenvalue
dynamical answer by simply adding λ. This is one row of the coupled
Einstein–scalar system, not a standalone scalar stability theorem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def logDensitySlope (D S : ℝ→ℝ) (r : ℝ) := deriv D r/D r+deriv S r/S r

def scalarMetricCoupling (D S P : ℝ→ℝ) (vp r : ℝ) :=
  baseFlux S P r*logDensitySlope D S r-D r*r^2*vp

def reducedKG (D S P : ℝ→ℝ) (H u : ℝ→ℂ) (z : ℂ) (coupling lam vp vpp r : ℝ) :=
  probeKG D S u z lam vpp r+
    (scalarMetricCoupling D S P vp r:ℂ)*H r-
    (4*coupling*r^2*S r*(P r)^2:ℝ)*u r

lemma tracefree_inverse_source {D S P : ℝ→ℝ} (H : ℝ→ℂ) {r : ℝ}
    (d : D r≠0) (s : S r≠0) :
    inverseRadialSource D S P (fun x=>(D x:ℂ)/(S x:ℂ)*H x) r=(baseFlux S P r:ℂ)*H r := by
  unfold inverseRadialSource baseFlux
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr d,Complex.ofReal_ne_zero.mpr s] <;> ring

/-- Pointwise elimination in signed areal frequency conventions, valid
also at z=0: it does not divide by the Fourier frequency. -/
theorem eliminate_metric_jet {d s r p vp dp sp coupling : ℝ} (dn : d≠0) (sn : s≠0)
    (z H J Hp Cp u : ℂ)
    (constraint : densitySlope d s dp sp H Hp=(d:ℂ)*(z*J+2*(s:ℂ)*Cp+4*(coupling:ℂ)*(s:ℂ)*(p:ℂ)*u)) :
    ((r:ℂ)^2*(s:ℂ)*(p:ℂ))*(2*Cp)-
      ((d:ℂ)*(r:ℂ)^2*(vp:ℂ)*H+(r:ℂ)^2*(s:ℂ)*(p:ℂ)*Hp)+z*(r:ℂ)^2*(p:ℂ)*J =
      (((r:ℂ)^2*(s:ℂ)*(p:ℂ))*((dp:ℂ)/(d:ℂ)+(sp:ℂ)/(s:ℂ))-(d:ℂ)*(r:ℂ)^2*(vp:ℂ))*H-
      (4:ℂ)*(coupling:ℂ)*(r:ℂ)^2*(s:ℂ)*(p:ℂ)^2*u := by
  unfold densitySlope at constraint
  field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn]
  linear_combination -(r:ℂ)^2*(p:ℂ)*constraint

theorem reduced_KG_from_full {R coupling r vp : ℝ} {D S P : ℝ→ℝ} {H J C0 u : ℝ→ℂ} {z : ℂ}
    (M : MomentumConstraints R coupling D S P z H J C0 u) (e : R<r)
    (dn : ∀ x,R<x → D x≠0) (sn : ∀ x,R<x → S x≠0)
    (d : DifferentiableAt ℝ D r) (s : DifferentiableAt ℝ S r) (h : DifferentiableAt ℝ H r)
    (c : DifferentiableAt ℝ C0 r) (mom : DifferentiableAt ℝ (polarMomentum S u) r)
    (back : HasDerivAt (baseFlux S P) (D r*r^2*vp) r) (lam vpp : ℝ) :
    rawKG D S P u (fun x=>(D x:ℂ)/(S x:ℂ)*H x) (fun x=>(D x:ℂ)*J x)
      (fun x=>2*C0 x) z lam vp vpp r=reducedKG D S P H u z coupling lam vp vpp r := by
  have j:HasDerivAt (fun x : ℝ=>(baseFlux S P x:ℂ)) ((D r*r^2*vp:ℝ):ℂ) r:=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r back
  have eq:inverseRadialSource D S P (fun x=>(D x:ℂ)/(S x:ℂ)*H x) =ᶠ[𝓝 r]
      (fun x=>(baseFlux S P x:ℂ)*H x):=by
    filter_upwards [Ioi_mem_nhds e] with x hx using tracefree_inverse_source H (dn x hx) (sn x hx)
  have inv:=(j.fun_mul h.hasDerivAt).congr_of_eventuallyEq eq
  have tr:=c.hasDerivAt.const_mul (2:ℂ)
  rw [physical_coupled_KG mom tr.differentiableAt inv.differentiableAt back]
  have con:=(density_amplitude_jet d.hasDerivAt s.hasDerivAt h.hasDerivAt).unique (M.radial r e)
  unfold reducedKG metricForcing
  rw [tr.deriv,inv.deriv]
  unfold mixedTimeSource scalarMetricCoupling logDensitySlope baseFlux
  push_cast
  have E:=eliminate_metric_jet (r:=r) (vp:=vp) (dn r e) (sn r e) z (H r) (J r) (deriv H r) (deriv C0 r) (u r) con
  field_simp [Complex.ofReal_ne_zero.mpr (dn r e),Complex.ofReal_ne_zero.mpr (sn r e)] at E ⊢
  linear_combination E

#print axioms reduced_KG_from_full
end AdS4CFT3.Scalar.Thermal.Polar
