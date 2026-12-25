import AdS4CFT3.ThermalCausalTransverse

/-! Direct transform of the retarded timelike cone in the Lorentzian
boundary cylinder. The two independent null variables have positive support,
which is what distinguishes the retarded transform from the half-period one. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

def retKp (xi:ℝ)(ω:ℂ):ℂ:=(ω+(xi:ℂ))/2
def retKm (xi:ℝ)(ω:ℂ):ℂ:=(ω-(xi:ℂ))/2
def coneMass (t v:ℝ):ℝ:=Real.exp v*twoSinh (t+v)*twoSinh (t-v)
def conePref (d xi t v:ℝ)(ω:ℂ):ℂ:=(Real.exp (-v):ℂ)*Complex.exp (I*ω*(t:ℂ))*testH xi v*Complex.ofReal ((Real.exp v)^d)
def causalDensity (d xi:ℝ)(ω:ℂ)(t v x:ℝ):ℂ:=if 0<t+v ∧ 0<t-v then
  conePref d xi t v ω * Complex.ofReal (coneSlice d (coneMass t v) x) else 0

def retardedChart (d xi:ℝ)(ω:ℂ):ℂ:=Complex.ofReal (2*Real.sin (Real.pi*d))*(∫t:ℝ,∫v:ℝ,∫x:ℝ,causalDensity d xi ω t v x)
lemma coneMass_pos {t v:ℝ}(p:0<t+v)(q:0<t-v):0<coneMass t v:=mul_pos (mul_pos (Real.exp_pos _) (twoSinh_pos p)) (twoSinh_pos q)
lemma coneMass_formula (t v:ℝ):coneMass t v=Real.exp v*(2*(Real.cosh t-Real.cosh v)):=by
  let a:=(t+v)/2;let b:=(t-v)/2
  have R:a+b=t:=by unfold a b;ring
  have S:a-b=v:=by unfold a b;ring
  have D:twoSinh (t+v)*twoSinh (t-v)=2*(Real.cosh (a+b)-Real.cosh (a-b)):=by rw[Real.cosh_add,Real.cosh_sub];unfold twoSinh a b;ring
  rw[coneMass,mul_assoc,D,R,S]

lemma cone_factor {t v:ℝ}(hp:0<t+v)(hm:0<t-v)(d xi:ℝ)(ω:ℂ):
    conePref d xi t v ω*Complex.ofReal ((coneMass t v)^(-(d-1/2)))=
    causalLine (d-1/2) (retKp xi ω) (t+v)*causalLine (d-1/2) (retKm xi ω) (t-v):=by
  rw[causal_on hp,causal_on hm,conePref,←posPower_real d (Real.exp_pos _),←posPower_real (-(d-1/2)) (coneMass_pos hp hm),←posPower_real _ (twoSinh_pos hp),←posPower_real _ (twoSinh_pos hm)]
  unfold coneMass;rw[posPower_mul _ (mul_pos (Real.exp_pos _) (twoSinh_pos hp)) (twoSinh_pos hm),posPower_mul _ (Real.exp_pos _) (twoSinh_pos hp)]
  unfold testH horoExp posPower retKp retKm;rw[Complex.ofReal_exp];simp only[Real.log_exp,←Complex.exp_add];congr 1;push_cast;ring

lemma causal_horocycle {d:ℝ}(hd:d<1)(xi:ℝ)(ω:ℂ)(t v:ℝ):
    (∫x:ℝ,causalDensity d xi ω t v x)=(coneBeta d:ℂ)*(causalLine (d-1/2) (retKp xi ω) (v+t)*causalLine (d-1/2) (retKm xi ω) (t-v)):=by
  by_cases W:0<t+v ∧ 0<t-v
  · simp only[causalDensity,if_pos W,integral_const_mul,complex_integral_real,cone_transverse (coneMass_pos W.1 W.2) hd,Complex.ofReal_mul]
    rw[add_comm v t,←cone_factor W.1 W.2,show 1/2-d=-(d-1/2) by ring];ring
  · simp only[causalDensity,if_neg W,integral_zero];rcases not_and_or.mp W with A|B
    · have A':v+t∉Ioi (0:ℝ):=by simpa [add_comm] using A
      simp [causalLine,indicator_of_notMem A']
    · have B':t-v∉Ioi (0:ℝ):=B
      simp [causalLine,indicator_of_notMem B']

lemma ret_args_pos {m:ℝ}{ω:ℂ}(hm:0<m)(hω:0≤ω.im)(xi:ℝ):
    0<(retArg m (retKp xi ω)).re ∧ 0<(retArg m (retKm xi ω)).re:=by
  simp only[retArg_re,retKp,retKm,Complex.div_ofNat_im,Complex.add_im,Complex.sub_im,Complex.ofReal_im,add_zero,sub_zero]
  constructor <;> linarith

def retLineValue (m:ℝ)(k:ℂ):ℂ:=Complex.Gamma (retArg m k)*Complex.Gamma (1-(m:ℂ))/Complex.Gamma (retArg m k+(1-(m:ℂ)))

/-- Complete Fourier–Laplace transform of the causal position kernel in
the whole directly integrable alternate-quantization range 1/2<Δ<1. -/
theorem causal_transform {d:ℝ}{ω:ℂ}(hd:1/2<d)(hD:d<1)(hω:0≤ω.im)(xi:ℝ):
    retardedChart d xi ω=(Real.sin (Real.pi*d)*coneBeta d:ℝ)*
      (retLineValue (d-1/2) (retKp xi ω)*retLineValue (d-1/2) (retKm xi ω)):=by
  let m:=d-1/2;have hm:0<m:=sub_pos.mpr hd;have h1:m<1:=by unfold m;linarith
  obtain ⟨hp,hq⟩:=ret_args_pos hm hω xi
  let f:=causalLine m (retKp xi ω);let g:=causalLine m (retKm xi ω)
  have F:=causal_line_integrable hp h1;have G:=causal_line_integrable hq h1
  have H:=lightcone_integral (causal_meas m (retKp xi ω)) ((causal_meas m (retKm xi ω)).comp measurable_neg) F G.comp_neg
  change (∫t:ℝ,∫v:ℝ,f (v+t)*g (-(v-t)))=(1/2:ℂ)*(∫x:ℝ,f x)*(∫x:ℝ,g (-x)) at H
  unfold retardedChart;simp_rw [causal_horocycle hD,integral_const_mul]
  change _*((coneBeta d:ℂ)*∫t:ℝ,∫v:ℝ,f (v+t)*g (t-v))=_
  have J:(∫t:ℝ,∫v:ℝ,f (v+t)*g (t-v))=(1/2:ℂ)*(∫x:ℝ,f x)*(∫x:ℝ,g x):=by simpa only[neg_sub,integral_neg_eq_self] using H
  rw[J];unfold f g;rw[causal_line_transform hp h1,causal_line_transform hq h1];unfold retLineValue m;push_cast;ring

#print axioms causal_transform
end
end AdS4CFT3.Scalar.Thermal
