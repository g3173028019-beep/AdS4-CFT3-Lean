import AdS4CFT3.ThermalHairHomogeneousCompactBFNormalFromValue
import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellRows
import AdS4CFT3.ThermalHairHomogeneousBackgroundBFNormalJet

/-! # Exact conversion of the dimensionless compact BF expansion to the physical source

In the original compact coordinate u=(R/r)² the BF
scalar can be expressed as
   φ(s,u)=u^{3/4}[-A(s) log u/2+C(s,u)].
The product r√r u^{3/4} is exactly R√R. The physical
source is therefore α=R√R A, not the dimensionless
compact log coefficient A. The finite physical remainder
is R√R [C−A log(R/μ)]. This also gives the ordinary source
parameter derivative, including the moving radius term.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux.DynamicChart
open scoped Topology

def compactBFWeight (u:ℝ):ℝ:=Real.sqrt u*Real.sqrt (Real.sqrt u)

theorem compactBFWeight_pullback {R r:ℝ} (Rp:0<R) (rp:0<r):
    backgroundBFWeight r*compactBFWeight (physicalArealCompactCoordinate R r)=backgroundBFWeight R:=by
  unfold backgroundBFWeight compactBFWeight physicalArealCompactCoordinate
  rw [Real.sqrt_sq (div_nonneg Rp.le rp.le),Real.sqrt_div Rp.le]
  have rn:(Real.sqrt r)≠0:=(Real.sqrt_pos.2 rp).ne'
  field_simp [rp.ne',rn] <;> ring

theorem actual_compact_BF_source_derivative {R A:ℝ→ℝ} {t δR δA:ℝ}
    (DR:HasDerivAt R δR t) (DA:HasDerivAt A δA t) (Rp:0<R t):
    HasDerivAt (fun s=>backgroundBFWeight (R s)*A s)
      ((3/2)*Real.sqrt (R t)*δR*A t+backgroundBFWeight (R t)*δA) t:=by
  have H:HasDerivAt (backgroundBFWeight ∘ R) ((3/2)*Real.sqrt (R t)*δR) t:=
    (backgroundBFWeight_radial_jet Rp).comp t DR
  simpa only [Function.comp_apply] using H.fun_mul DA

theorem actual_compact_BF_value_decomposition
    {R μ r A:ℝ} (Rp:0<R) (mp:0<μ) (rp:0<r) {C:ℂ}:
    (backgroundBFWeight r:ℂ)*(compactBFWeight (physicalArealCompactCoordinate R r):ℂ)*
      (-(A:ℂ)*(Real.log (physicalArealCompactCoordinate R r):ℂ)/2+C)=
      (backgroundBFWeight R*A:ℝ)*dynBFLog μ r+
        (backgroundBFWeight R:ℂ)*(C-(A:ℂ)*(Real.log (R/μ):ℂ)):=by
  rw [←Complex.ofReal_mul,compactBFWeight_pullback Rp rp]
  unfold dynBFLog
  rw [physical_compact_BF_log_split Rp mp rp]
  push_cast
  ring

#print axioms actual_compact_BF_source_derivative
#print axioms actual_compact_BF_value_decomposition
end AdS4CFT3.Scalar.Thermal.Homogeneous
