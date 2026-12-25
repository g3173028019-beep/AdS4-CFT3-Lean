import AdS4CFT3.ThermalBeta
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The horizon-normalized Euler integral and its true first and second
radial derivatives. Norm bounds are independent of the integration coordinate
on compact bulk-depth intervals, for complex physical frequencies. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def thermalJet (a b:ℂ)(s:ℝ)(j:ℕ)(u w:ℝ):ℂ:=
  posPower (a+(s:ℂ)-1) w*posPower (-(b+(s:ℂ))) (1+w)*posPower (-(a+(j:ℂ))) (w+u)
def moment (a b:ℂ)(s:ℝ)(j:ℕ)(u:ℝ):ℂ:=∫w in Ioi (0:ℝ),thermalJet a b s j u w
def eulerMode (a b:ℂ)(s u:ℝ):ℂ:=moment a b s 0 u

private theorem jet_meas (a b:ℂ)(s u:ℝ)(j:ℕ):Measurable (thermalJet a b s j u):=by
  unfold thermalJet
  exact ((posPower_meas _).mul ((posPower_meas _).comp (measurable_const.add measurable_id))).mul ((posPower_meas _).comp (measurable_id.add_const u))

theorem jet_shift (a b:ℂ)(s:ℝ)(j:ℕ){u w:ℝ}(hp:0<w+u):
    thermalJet a b s j u w=thermalJet a b s 0 u w/((w+u:ℝ):ℂ)^j:=by
  have E:posPower (j:ℂ) (w+u)=((w+u:ℝ):ℂ)^j:=by
    have H:=posPower_real (j:ℝ) hp
    simpa only[Complex.ofReal_natCast,Real.rpow_natCast,Complex.ofReal_pow] using H
  unfold thermalJet;rw[show -(a+(j:ℂ))= -a+ -(j:ℂ) by ring,posPower_add,posPower_neg (j:ℂ) (w+u),E];simp only[Nat.cast_zero,add_zero];ring

theorem jet_depthD (a b:ℂ)(s:ℝ)(j:ℕ){u w:ℝ}(hp:0<w+u):
    HasDerivAt (fun v=>thermalJet a b s j v w) (-(a+j)*thermalJet a b s (j+1) u w) u:=by
  have A:=((posPower_deriv (-(a+(j:ℂ))) hp).scomp u ((hasDerivAt_id u).const_add w)).const_mul (posPower (a+(s:ℂ)-1) w*posPower (-(b+(s:ℂ))) (1+w))
  have D:(posPower (-(a+(j:ℂ))) (w+u))/((w+u:ℝ):ℂ)=posPower (-(a+(j+1:ℕ):ℂ)) (w+u):=by
    push_cast;rw[show -(a+((j:ℂ)+1))= -(a+(j:ℂ))+(-1) by ring,posPower_add,posPower_neg (1:ℂ) (w+u),posPower_one hp];push_cast;ring
  apply A.congr_deriv;simp only[one_smul];unfold thermalJet;linear_combination (-(a+j)*(posPower (a+(s:ℂ)-1) w*posPower (-(b+(s:ℂ))) (1+w)))*D

theorem jet_zero_bound {a:ℂ}(ha:0≤a.re)(b:ℂ)(s:ℝ){u w:ℝ}(hu:0≤u)(hw:0<w):
    ‖thermalJet a b s 0 u w‖≤‖betaRay (s:ℂ) b w‖:=by
  have hwu:0<w+u:=by linarith
  have Q:‖posPower (-a) (w+u)‖≤‖posPower (-a) w‖:=by rw[posPower_norm _ hwu,posPower_norm _ hw,Complex.neg_re];exact Real.rpow_le_rpow_of_nonpos hw (by linarith) (by linarith)
  have R:posPower (a+(s:ℂ)-1) w*posPower (-(b+(s:ℂ))) (1+w)*posPower (-a) w=betaRay (s:ℂ) b w:=by
    unfold betaRay;rw[show (s:ℂ)-1=(a+(s:ℂ)-1)+(-a) by ring,posPower_add,add_comm b (s:ℂ)];ring
  unfold thermalJet;simp only[Nat.cast_zero,add_zero];rw[←R];simp only[norm_mul];exact mul_le_mul_of_nonneg_left Q (by positivity)

theorem jet_bound {a:ℂ}(ha:0≤a.re)(b:ℂ)(s:ℝ)(j:ℕ){u w c:ℝ}(hc:0<c)(hu:c≤u)(hw:0<w):
    ‖thermalJet a b s j u w‖≤(1/c^j)*‖betaRay (s:ℂ) b w‖:=by
  have P:0<w+u:=by linarith
  rw[jet_shift a b s j P,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos P]
  calc
    _≤‖betaRay (s:ℂ) b w‖/(w+u)^j:=div_le_div_of_nonneg_right (jet_zero_bound ha b s (by linarith) hw) (by positivity)
    _≤‖betaRay (s:ℂ) b w‖/c^j:=div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hc _) (pow_le_pow_left₀ hc.le (by linarith) _)
    _=_:=by ring

theorem thermalJet_integrable {a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:0<u)(j:ℕ):
    IntegrableOn (thermalJet a b s j u) (Ioi 0):=by
  have H:IntegrableOn (betaRay (s:ℂ) b) (Ioi 0):=betaRay_integrable hs hb
  apply (H.norm.const_mul (1/u^j)).mono' (jet_meas a b s u j).aestronglyMeasurable
  filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w hw;exact jet_bound ha b s j hu le_rfl hw

theorem moment_deriv {a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:0<u)(j:ℕ):
    HasDerivAt (moment a b s j) (-(a+j)*moment a b s (j+1) u) u:=by
  let D:=fun v w:ℝ=> -(a+j)*thermalJet a b s (j+1) v w
  let B:=fun w:ℝ=> (‖a+(j:ℂ)‖*(1/(u/2)^(j+1)))*‖betaRay (s:ℂ) b w‖
  let M:=volume.restrict (Ioi (0:ℝ))
  have I:IntegrableOn (betaRay (s:ℂ) b) (Ioi 0):=betaRay_integrable hs hb
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=M) (F:=thermalJet a b s j) (F':=D) (bound:=B) (s:=Ioi (u/2)) (Ioi_mem_nhds (show u/2<u by linarith))
  have Z:HasDerivAt (moment a b s j) (∫w,D u w∂M) u:=by
    refine (H (Eventually.of_forall (fun v=>(jet_meas a b s v j).aestronglyMeasurable)) (thermalJet_integrable ha hb hs hu j) ((measurable_const.mul (jet_meas a b s u (j+1))).aestronglyMeasurable) ?_ (I.norm.const_mul _) ?_).2
    · filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w hw;intro v hv
      unfold D B;rw[norm_mul,norm_neg,mul_assoc];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact jet_bound ha b s (j+1) (by positivity) (show u/2<v from hv).le hw
    · filter_upwards[ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with w hw;intro v hv
      exact jet_depthD a b s j (by change 0<w at hw;change u/2<v at hv;linarith)
  apply Z.congr_deriv;unfold D M moment;rw[integral_const_mul]

theorem euler_jets {a b:ℂ}{s u:ℝ}(ha:0≤a.re)(hb:0<b.re)(hs:0<s)(hu:0<u):
    HasDerivAt (eulerMode a b s) (-a*moment a b s 1 u) u ∧
    HasDerivAt (deriv (eulerMode a b s)) (a*(a+1)*moment a b s 2 u) u:=by
  have J (t:ℝ)(ht:0<t):HasDerivAt (eulerMode a b s) (-a*moment a b s 1 t) t:=by
    change HasDerivAt (moment a b s 0) _ _
    simpa only[Nat.cast_zero,add_zero,zero_add] using moment_deriv ha hb hs ht 0
  have E:deriv (eulerMode a b s) =ᶠ[𝓝 u] fun v=> -a*moment a b s 1 v:=(show ∀ᶠ v in 𝓝 u,0<v from Ioi_mem_nhds hu).mono fun v hv=>(J v hv).deriv
  refine ⟨J u hu,?_⟩
  have H:=((moment_deriv ha hb hs hu 1).const_mul (-a)).congr_of_eventuallyEq E
  apply H.congr_deriv;push_cast;ring

#print axioms euler_jets
end
end AdS4CFT3.Scalar.Thermal
