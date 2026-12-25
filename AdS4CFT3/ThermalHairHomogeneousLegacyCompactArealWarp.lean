import AdS4CFT3.ThermalHairHomogeneousLocalUniformParameterReadout
import AdS4CFT3.ThermalHairHomogeneousArealOrdinaryFirstJet
import AdS4CFT3.ThermalHairHomogeneousPhysicalMovingCompactProfile

/-! # True mixed jets under the original moving areal pullback u=(R/r)²

The compact solution is parameter-differentiable in local
continuous radial profiles F and F_u; it need not be jointly
C². The physical fixed-radius variation of its pullback is
  w(r)=F_s(t,u)+F_u(t,u) u_s.
Differentiation in r gives
  w_r=F_{su} u_r+F_{uu}u_s u_r+F_u u_{sr}.
The actual parameter derivative of the radial gradient
F_u(s,u) u_r agrees with this, including the third mixed
coordinate term. This is the ordinary first jet required
by the original nonlinear on-shell Einstein–KG variation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

structure LegacyCompactRadialFamilyFirstJet (t:ℝ) (F G:ℝ→ℝ→ℝ) : Prop where
  valueProfile : ∀u∈Ioo (0:ℝ) 1,LocalUniformParameterReadout t u F
  gradientProfile : ∀u∈Ioo (0:ℝ) 1,LocalUniformParameterReadout t u G
  radial : ∀ᶠ s in 𝓝 t,∀u∈Ioo (0:ℝ) 1,HasDerivAt (F s) (G s u) u
  radial2 : ∀u∈Ioo (0:ℝ) 1,DifferentiableAt ℝ (G t) u

def legacyCompactArealPull (R:ℝ→ℝ) (F:ℝ→ℝ→ℝ) (s r:ℝ):ℝ:=
  F s (physicalArealCompactCoordinate (R s) r)

def legacyCompactArealRadial (R r:ℝ):ℝ:= -2*physicalArealCompactCoordinate R r/r

theorem legacyCompactArealRadial_jet {R r:ℝ} (rn:r≠0):
    HasDerivAt (physicalArealCompactCoordinate R) (legacyCompactArealRadial R r) r:=by
  apply (((hasDerivAt_const r R).fun_div (hasDerivAt_id' r) rn).fun_pow 2).congr_deriv
  unfold legacyCompactArealRadial physicalArealCompactCoordinate
  norm_num
  field_simp [rn]
  <;> ring

theorem legacyCompactArealRadial_parameter_jet {R:ℝ→ℝ} {t δR r:ℝ}
    (D:HasDerivAt R δR t) (Rp:0<R t) (rp:0<r):
    HasDerivAt (fun s=>legacyCompactArealRadial (R s) r)
      (2*δR/R t*legacyCompactArealRadial (R t) r) t:=by
  apply (((physicalArealCompact_parameter_jet D Rp rp).const_mul (-2)).div_const r).congr_deriv
  unfold legacyCompactArealRadial
  ring

namespace LegacyCompactRadialFamilyFirstJet
variable {t:ℝ} {F G:ℝ→ℝ→ℝ} (C:LegacyCompactRadialFamilyFirstJet t F G)
include C

theorem actual_moving_parameter_jet
    {R:ℝ→ℝ} {δR r:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t) (hr:R t<r):
    let u:=physicalArealCompactCoordinate (R t) r
    HasDerivAt (fun s=>legacyCompactArealPull R F s r)
      (deriv (fun s=>F s u) t+(2*δR/R t*u)*G t u) t:=by
  let u:=physicalArealCompactCoordinate (R t) r
  have U:=physicalArealCompact_mem Rp hr
  have H:=C.radial.self_of_nhds u U
  have X:=physicalArealCompact_parameter_jet D Rp (Rp.trans hr)
  have J:HasDerivAt (fun s=>F s (physicalArealCompactCoordinate (R s) r))
      (deriv (fun s=>F s u) t+(2*δR/R t*u) • deriv (F t) u) t:=
    (C.valueProfile u U).moving_parameter rfl X H.differentiableAt
  rw [H.deriv,smul_eq_mul] at J
  exact J

theorem actual_radial_gradient_path
    {R:ℝ→ℝ} {r:ℝ} (D:ContinuousAt R t) (Rp:0<R t) (hr:R t<r):
    (fun s=>deriv (legacyCompactArealPull R F s) r)=ᶠ[𝓝 t]
      (fun s=>G s (physicalArealCompactCoordinate (R s) r)*legacyCompactArealRadial (R s) r):=by
  have U:=physicalArealCompact_mem Rp hr
  have X:ContinuousAt (fun s=>physicalArealCompactCoordinate (R s) r) t:=(D.div_const r).pow 2
  filter_upwards [C.radial,X.eventually (isOpen_Ioo.mem_nhds U)] with s H V
  exact ((H _ V).comp r (legacyCompactArealRadial_jet (Rp.trans hr).ne')).deriv

theorem actual_areal_fixed_radial
    {R:ℝ→ℝ} {r:ℝ} (Rp:0<R t) (hr:R t<r):
    DifferentiableAt ℝ (legacyCompactArealPull R F t) r:=
  ((C.radial.self_of_nhds _ (physicalArealCompact_mem Rp hr)).comp r
    (legacyCompactArealRadial_jet (Rp.trans hr).ne')).differentiableAt

end LegacyCompactRadialFamilyFirstJet

#print axioms LegacyCompactRadialFamilyFirstJet.actual_moving_parameter_jet
#print axioms LegacyCompactRadialFamilyFirstJet.actual_radial_gradient_path
end AdS4CFT3.Scalar.Thermal.Homogeneous
