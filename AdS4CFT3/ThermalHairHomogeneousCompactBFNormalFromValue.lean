import AdS4CFT3.ThermalHairHomogeneousLegacyWeakBFReadouts
import AdS4CFT3.ThermalHairHomogeneousLegacyCompactArealWarp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Actual original BF normal from the differentiated compact value profile

For the genuine original scalar define X=r√r φ and
N=r√r(3φ/2+rφ_r). Their true ordinary physical radial
identity is N=rX′. If X(s,r)=α(s)L(r)+B(s,u), with
u=(R(s)/r)² and L=log(r/μ), then the actual nonlinear
radial normal is N=α−2u B_u. This derives the normal
from the original scalar derivative, without assigning
an independent normal field or reconstructing a
linearized asymptotic coefficient.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux.DynamicChart
open scoped Topology

theorem physical_compact_BF_log_split {R μ r:ℝ} (Rp:0<R) (mp:0<μ) (rp:0<r):
    Real.log (r/μ)=Real.log (R/μ)-(1/2)*Real.log (physicalArealCompactCoordinate R r):=by
  unfold physicalArealCompactCoordinate
  rw [Real.log_pow,Real.log_div Rp.ne' rp.ne',Real.log_div rp.ne' mp.ne',Real.log_div Rp.ne' mp.ne']
  push_cast
  ring

theorem legacy_weak_BF_value_radial_jet
    {φ:QBFArealChart→ℝ} {s r:ℝ} (rp:0<r)
    (D:DifferentiableAt ℝ (qBFFamilySlice φ s) r):
    HasDerivAt (legacyOriginalBFValue φ s) (legacyWeakBFNormal φ s r/(r:ℂ)) r:=by
  have V:=backgroundBFValue_radial_jet rp D.hasDerivAt
  convert V.ofReal_comp using 1
  · funext x
    unfold backgroundBFValue backgroundBFWeight legacyOriginalBFValue dynBFWeight qBFFamilySlice
    push_cast <;> rfl
  · unfold backgroundBFNormal backgroundBFWeight legacyWeakBFNormal dynBFWeight qBFFamilySlice
    push_cast <;> ring

theorem physical_compact_BF_log_jet {μ r:ℝ} (mp:0<μ) (rp:0<r):
    HasDerivAt (dynBFLog μ) (1/(r:ℂ)) r:=by
  have J:=((Real.hasDerivAt_log ((div_pos rp mp).ne')).comp r ((hasDerivAt_id' r).div_const μ)).ofReal_comp
  apply J.congr_deriv
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr mp.ne']

theorem actual_weak_compact_BF_normal_from_value
    {φ:QBFArealChart→ℝ} {R μ s r ε:ℝ} (Rp:0<R) (mp:0<μ) (hr:R<r)
    (U:physicalArealCompactCoordinate R r∈Ioo (0:ℝ) ε)
    {α:ℝ} {B:C(PhysicalCompactInterval,ℂ)} {b₁:ℂ}
    (BD:HasDerivAt (frozenPhysicalCompactProfile B) b₁ (physicalArealCompactCoordinate R r))
    (D:DifferentiableAt ℝ (qBFFamilySlice φ s) r)
    (X:∀x>R,physicalArealCompactCoordinate R x∈Ioo (0:ℝ) ε→
      legacyOriginalBFValue φ s x=(α:ℂ)*dynBFLog μ x+
        frozenPhysicalCompactProfile B (physicalArealCompactCoordinate R x)):
    legacyWeakBFNormal φ s r=(α:ℂ)-2*(physicalArealCompactCoordinate R r:ℂ)*b₁:=by
  have rr:=Rp.trans hr
  have U0:=legacyCompactArealRadial_jet (R:=R) rr.ne'
  have G:=((physical_compact_BF_log_jet mp rr).const_mul (α:ℂ)).fun_add (BD.scomp r U0)
  have repr:legacyOriginalBFValue φ s=ᶠ[𝓝 r]
      (fun x=>(α:ℂ)*dynBFLog μ x+frozenPhysicalCompactProfile B (physicalArealCompactCoordinate R x)):=by
    filter_upwards [Ioi_mem_nhds hr,U0.continuousAt.eventually (isOpen_Ioo.mem_nhds U)] with x hx ux
    exact X x hx ux
  have eq:legacyWeakBFNormal φ s r/(r:ℂ)=
      (α:ℂ)*(1/(r:ℂ))+legacyCompactArealRadial R r • b₁:=
    (legacy_weak_BF_value_radial_jet rr D).unique (G.congr_of_eventuallyEq repr)
  unfold legacyCompactArealRadial at eq
  simp only [Complex.real_smul] at eq
  push_cast at eq
  field_simp [Complex.ofReal_ne_zero.mpr rr.ne'] at eq
  linear_combination eq

theorem actual_compact_BF_weighted_normal_identity
    {R μ r α:ℝ} {N b₁:ℂ} (Rp:0<R) (mp:0<μ) (rp:0<r)
    (H:N=(α:ℂ)-2*(physicalArealCompactCoordinate R r:ℂ)*b₁):
    dynBFLog μ r*(N-(α:ℂ))=
      ((Real.log (physicalArealCompactCoordinate R r):ℂ)*
        (physicalArealCompactCoordinate R r:ℂ))*b₁-
        (2*Real.log (R/μ):ℝ) • ((physicalArealCompactCoordinate R r:ℂ)*b₁):=by
  rw [H]
  unfold dynBFLog
  rw [physical_compact_BF_log_split Rp mp rp]
  simp only [Complex.real_smul]
  push_cast
  ring

#print axioms actual_weak_compact_BF_normal_from_value
#print axioms actual_compact_BF_weighted_normal_identity
end AdS4CFT3.Scalar.Thermal.Homogeneous
