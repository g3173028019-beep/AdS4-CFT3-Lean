import AdS4CFT3.ThermalHairHomogeneousStaticArealChartMomentumJet
import AdS4CFT3.ThermalHairHomogeneousStaticBFProfileDerivative

/-!
# Actual scalar and normal BF derivatives of a regular nonlinear areal chart

The fixed-radius scalar BF variables are r^{3/2} φ
and r^{3/2}(3 φ/2+rφ_r), the latter equal to the
physical optical BF normal after the genuine
master reconstruction. Their parameter jets depend
only on the true scalar/gradient jets. A
differentiable compact remainder profile then gives
the ordinary derivatives of both BF source and
response as the strong BF trace of the Eulerian
Jacobi perturbation, including its logarithmic
normal remainder. No UV differentiation from
pointwise convergence alone is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

namespace StaticArealFamily
variable {R t:ℝ} {γ K:ℂ} (A:StaticArealFamily R t γ K)

def actualFamilyBFValue (s r:ℝ):ℂ:=(r:ℂ)*(Real.sqrt r:ℂ)*A.scalar s r
def actualFamilyBFNormal (s r:ℝ):ℂ:=(r:ℂ)*(Real.sqrt r:ℂ)*
  ((3/2:ℂ)*A.scalar s r+(r:ℂ)*deriv (A.scalar s) r)
def actualFamilyBFValueVariation (r:ℝ):ℂ:=(r:ℂ)*(Real.sqrt r:ℂ)*A.fixedParamScalar r
def actualFamilyBFNormalVariation (r:ℝ):ℂ:=(r:ℂ)*(Real.sqrt r:ℂ)*
  ((3/2:ℂ)*A.fixedParamScalar r+(r:ℂ)*deriv A.fixedParamScalar r)

theorem JointRegularChart.actual_BFvalue_jet (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    HasDerivAt (fun s=>A.actualFamilyBFValue s r) (A.actualFamilyBFValueVariation r) t:=
  (H.actual_scalarJet A hr).const_mul ((r:ℂ)*(Real.sqrt r:ℂ))

theorem JointRegularChart.actual_BFnormal_jet (H:A.JointRegularChart) {r:ℝ} (hr:R<r):
    HasDerivAt (fun s=>A.actualFamilyBFNormal s r) (A.actualFamilyBFNormalVariation r) t:=
  (((H.actual_scalarJet A hr).const_mul (3/2:ℂ)).fun_add
    ((H.actual_gradientJet A hr).const_mul (r:ℂ))).const_mul ((r:ℂ)*(Real.sqrt r:ℂ))

theorem JointRegularChart.actual_family_strong_BF_variation
    (H:A.JointRegularChart) {K0:Type*} [TopologicalSpace K0] [CompactSpace K0]
    {L:ℝ→ℂ} {α:ℝ→ℂ} {α1:ℂ} {B C:ℝ→C(K0,ℂ)} {B1 C1:C(K0,ℂ)}
    {x:ℝ→K0} {uv:K0}
    (U:Tendsto x atTop (𝓝 uv)) (A1:HasDerivAt α α1 t)
    (Db:HasDerivAt B B1 t) (Dc:HasDerivAt C C1 t)
    (zero:∀ᶠ s in 𝓝 t,C s uv=0) (ne:∀ᶠ r in atTop,L r≠0)
    (X:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,A.actualFamilyBFValue s r=α s*L r+B s (x r))
    (N:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,L r*(A.actualFamilyBFNormal s r-α s)=C s (x r)):
    HasDerivAt (fun s=>B s uv) (B1 uv) t∧
      Tendsto (fun r=>A.actualFamilyBFValueVariation r-α1*L r) atTop (𝓝 (B1 uv))∧
      Tendsto (fun r=>L r*(A.actualFamilyBFNormalVariation r-α1)) atTop (𝓝 0):=by
  obtain ⟨β,V,W⟩:=actual_strong_BF_parameter_pair U A1 Db Dc zero ne X N
  refine ⟨β,?_,?_⟩
  · apply V.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [(H.actual_BFvalue_jet A hr).deriv]
  · apply W.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [(H.actual_BFnormal_jet A hr).deriv]

end StaticArealFamily

#print axioms StaticArealFamily.JointRegularChart.actual_family_strong_BF_variation
end AdS4CFT3.Scalar.Thermal.Homogeneous
