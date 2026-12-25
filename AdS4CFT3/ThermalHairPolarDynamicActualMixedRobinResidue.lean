import AdS4CFT3.ThermalHairPolarDynamicActualWeylSimpleRobin
import Mathlib.Analysis.Calculus.DSlope

/-!
# True scalar Robin susceptibility and simple positive residue

At a Dirichlet-free frequency the normalized metric-free
incoming solution has scalar log-source coefficient 1
and finite part χ=N/D. A unit mixed drive κ α−β=1
has response α=(κ−χ)⁻¹, realized by scaling the complete
original physical wave. At a real simple crossing
χ=κ the residue is −1/χ′, strictly positive real by
the derived physical anti-Herglotz derivative sign and
reality. No claim is made at coincident dark roots.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

def mixedScalarResponse (κ:ℝ) (z:ℂ):ℂ:=((κ:ℂ)-C.response z)⁻¹

theorem mixed_scalar_unit_drive_solved (κ:ℝ) {z:ℂ} (zr:0<z.re)
    (D:C.dirichletDet z≠0) (R:(κ:ℂ)-C.response z≠0):
    ∃β:ℂ,∃w:ℝ→Cell,WeylPacket P z (C.mixedScalarResponse κ z) β w ∧
      (κ:ℂ)*C.mixedScalarResponse κ z-β=1:=by
  obtain ⟨w,W⟩:=C.response_solved zr D
  let a:=C.mixedScalarResponse κ z
  refine ⟨a*C.response z,scaleWave a w,?_,?_⟩
  · simpa only [mul_one] using W.scale a
  · change (κ:ℂ)*a-a*C.response z=1
    dsimp [a,mixedScalarResponse]
    rw [show (κ:ℂ)*((κ:ℂ)-C.response z)⁻¹-((κ:ℂ)-C.response z)⁻¹*C.response z=
      ((κ:ℂ)-C.response z)*((κ:ℂ)-C.response z)⁻¹ by ring,mul_inv_cancel₀ R]

theorem real_response_derivative_is_real (B:WeylBackground P) {a:ℝ}
    (ap:0<a) (D:C.dirichletDet (a:ℂ)≠0):
    (deriv C.response (a:ℂ)).im=0:=by
  let f:=C.response
  have DA:AnalyticAt ℂ f (a:ℂ):=C.response_analyticAt ap D
  have H:HasDerivAt f (deriv f (a:ℂ)) (a:ℂ):=DA.differentiableAt.hasDerivAt
  have T:HasDerivAt (fun r:ℝ=>(f (r:ℂ)).im) (deriv f (a:ℂ)).im a:=by
    have J:=((H.const_mul (-Complex.I)).real_of_complex (z:=a))
    simpa only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
      neg_zero,zero_mul,neg_mul,one_mul,zero_sub,neg_neg,sub_neg_eq_add,zero_add] using J
  have V:∀ᶠ z:ℂ in 𝓝 (a:ℂ),C.dirichletDet z≠0:=(C.dirichlet_analytic _ ap).continuousAt.eventually_ne D
  have E:(fun r:ℝ=>(f (r:ℂ)).im)=ᶠ[𝓝 a] fun _=>0:=by
    filter_upwards [Complex.continuous_ofReal.continuousAt.tendsto.eventually V,Ioi_mem_nhds ap] with r h p
    exact C.response_real_on_free_axis B p h
  exact T.unique ((hasDerivAt_const a (0:ℝ)).congr_of_eventuallyEq E)

theorem mixed_scalar_actual_simple_residue (B:WeylBackground P) {a κ:ℝ}
    (ap:0<a) (D:C.dirichletDet (a:ℂ)≠0) (R:RealRobinMode P κ (a:ℂ)):
    Tendsto (fun z:ℂ=>(z-(a:ℂ))*C.mixedScalarResponse κ z) (𝓝[≠](a:ℂ))
      (𝓝 (-(deriv C.response (a:ℂ))⁻¹)) ∧
    0<(-(deriv C.response (a:ℂ))⁻¹).re ∧ (-(deriv C.response (a:ℂ))⁻¹).im=0:=by
  let f:=C.response
  have eq:f (a:ℂ)=(κ:ℂ):=
    (real_robin_mode_iff_weyl B.mupos ((C.dirichlet_free_iff B ap).mpr D) (C.response_solved ap D)).mp R
  have A:AnalyticAt ℂ f (a:ℂ):=C.response_analyticAt ap D
  have neg:(deriv f (a:ℂ)).re<0:=C.response_derivative_strict_negative B ap D
  have n:deriv f (a:ℂ)≠0:=by intro h;rw [h,Complex.zero_re] at neg;exact lt_irrefl _ neg
  have real:(deriv f (a:ℂ)).im=0:=C.real_response_derivative_is_real B ap D
  let g:=dslope f (a:ℂ)
  have G:ContinuousAt g (a:ℂ):=(A.dslope _).continuousAt
  have gn:g (a:ℂ)≠0:=by simpa only [g,dslope_same] using n
  have L:Tendsto (fun z=>-(g z)⁻¹) (𝓝[≠](a:ℂ)) (𝓝 (-(deriv f (a:ℂ))⁻¹)):=by
    have J:Tendsto (fun z=>-(g z)⁻¹) (𝓝 (a:ℂ)) (𝓝 (-(g (a:ℂ))⁻¹)):=(G.inv₀ gn).neg.tendsto
    have eqg:g (a:ℂ)=deriv f (a:ℂ):=dslope_same _ _
    rw [eqg] at J
    exact J.mono_left nhdsWithin_le_nhds
  refine ⟨?_,?_,?_⟩
  · apply L.congr'
    filter_upwards [self_mem_nhdsWithin,(G.eventually_ne gn).filter_mono nhdsWithin_le_nhds] with z nz ng
    have zne:z-(a:ℂ)≠0:=sub_ne_zero.mpr nz
    have e:(κ:ℂ)-f z=-(z-(a:ℂ))*g z:=by
      have K:=sub_smul_dslope f (a:ℂ) z
      rw [eq,smul_eq_mul] at K
      dsimp only [g]
      linear_combination K
    change -(g z)⁻¹=(z-(a:ℂ))*(((κ:ℂ)-f z)⁻¹)
    rw [e]
    field_simp [zne,ng] <;> ring
  · rw [Complex.neg_re,Complex.inv_re]
    exact neg_pos.mpr (div_neg_of_neg_of_pos neg (Complex.normSq_pos.mpr n))
  · rw [Complex.neg_im,Complex.inv_im,real,neg_zero,zero_div,neg_zero]

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.mixed_scalar_actual_simple_residue
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
