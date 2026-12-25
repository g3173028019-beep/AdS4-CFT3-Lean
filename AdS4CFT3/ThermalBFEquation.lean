import AdS4CFT3.ThermalBFCore
import AdS4CFT3.ThermalEquation

/-! True depth derivatives and the hyperbolic black-hole KG equation
at m²L²=−9/4, using the BF endpoint's own compact radial majorant. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma bfMoment_deriv {a b:ℂ}{u:ℝ}(A:0<a.re)(B:0<b.re)(U:0<u)(j:ℕ):
    HasDerivAt (moment a b 0 j) (-(a+j)*moment a b 0 (j+1) u) u:=by
  let D:=fun v w:ℝ=> -(a+j)*thermalJet a b 0 (j+1) v w
  let c:=u/2;have C:0<c:=half_pos U
  let M:=volume.restrict (Ioi (0:ℝ))
  let V:=fun w:ℝ=>(‖a+(j:ℂ)‖*((1+1/c)^a.re/c^(j+1)))*‖betaRay a b w‖
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=M) (F:=thermalJet a b 0 j) (F':=D) (bound:=V) (s:=Ioi c) (Ioi_mem_nhds (show c<u from half_lt_self U))
  have Z:HasDerivAt (moment a b 0 j) (∫w,D u w∂M) u:=by
    refine (H (Eventually.of_forall (fun v=>(bfJet_meas a b 0 v j).aestronglyMeasurable)) (bfJet_int A B U j) ((measurable_const.mul (bfJet_meas a b 0 u (j+1))).aestronglyMeasurable) ?_ ((betaRay_integrable A B).norm.const_mul _) ?_).2
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w W;intro v G
      unfold D V;rw[norm_mul,norm_neg,mul_assoc];exact mul_le_mul_of_nonneg_left (bfJet_bound A b _ C (show c<v from G).le W) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w W;intro v G
      exact jet_depthD a b 0 j (show 0<w+v by linarith [show 0<w from W,show c<v from G])
  apply Z.congr_deriv;unfold D M moment;rw[integral_const_mul]
theorem bfEuler_jets {a b:ℂ}{u:ℝ}(A:0<a.re)(B:0<b.re)(U:0<u):
    HasDerivAt (eulerMode a b 0) (-a*moment a b 0 1 u) u ∧
    HasDerivAt (deriv (eulerMode a b 0)) (a*(a+1)*moment a b 0 2 u) u:=by
  have J(v:ℝ)(V:0<v):HasDerivAt (eulerMode a b 0) (-a*moment a b 0 1 v) v:=by
    change HasDerivAt (moment a b 0 0) _ _;simpa only[Nat.cast_zero,add_zero,zero_add] using bfMoment_deriv A B V 0
  have E:deriv (eulerMode a b 0) =ᶠ[𝓝 u] fun v=> -a*moment a b 0 1 v:=(show ∀ᶠ v in 𝓝 u,0<v from Ioi_mem_nhds U).mono fun v V=>(J v V).deriv
  refine ⟨J u U,?_⟩;apply (((bfMoment_deriv A B U 1).const_mul (-a)).congr_of_eventuallyEq E).congr_deriv;push_cast;ring
theorem bfEuler_gauss {a b:ℂ}{u:ℝ}(A:0<a.re)(B:0<b.re)(U:0<u):forwardGauss a b 1 (eulerMode a b 0) u=0:=by
  have T:=euler_gauss_from_jets (s:=0) (a:=a) (by simpa only[Complex.ofReal_zero,add_zero] using A) B U (bfJet_int A B U) (bfEuler_jets A B U).1 (bfEuler_jets A B U).2
  simpa only[Complex.ofReal_zero,sub_zero] using T
theorem bf_thermal_equation {k:ℝ}{ω:ℂ}(W:0≤ω.im){u:ℝ}(U:u∈Ioo 0 1):
    compactKG ω (-(9/4)) (angularSpec k) (thermalField 0 k ω) u=0:=by
  have T:=upper_real_parts 0 k ω
  have A:0<(aMode 0 k ω).re:=by rw[T.1];linarith
  have B:0<(bMode 0 k ω).re:=by rw[T.2];linarith
  have H:=compact_gauss ω 0 k (eulerMode (aMode 0 k ω) (bMode 0 k ω) 0) U (fun v V=>(bfEuler_jets A B V.1).1.differentiableAt) (bfEuler_jets A B U.1).2.differentiableAt
  have E:thermalMass 0= -(9/4):=by norm_num [thermalMass]
  unfold thermalField;rw[←E,H];change _*forwardGauss (aMode 0 k ω) (bMode 0 k ω) (1-((0:ℝ):ℂ)) _ u=0
  rw[Complex.ofReal_zero,sub_zero,bfEuler_gauss A B U.1,mul_zero]
#print axioms bf_thermal_equation
end
end AdS4CFT3.Scalar.Thermal
