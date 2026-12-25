import AdS4CFT3.ThermalCausalBranch
import AdS4CFT3.ThermalCausalMeasure

/-! The boundary Γ response is the absolutely convergent transform
of the geometrically defined retarded discontinuity, including the future
step, the native H² metric, and the invariant chart measure. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

lemma chart_gap (t v x:ℝ):
    coneMass t v-x^2=Real.exp v*(2*(Real.cosh t-Real.cosh (chartRadius (v,x)))):=by
  have H:=h_distance v 0 x
  rw[transverseMass_formula,Real.cosh_zero] at H;field_simp[(Real.exp_pos v).ne'] at H
  rw[coneMass_formula];change Real.exp v*(2*(Real.cosh t-Real.cosh v))-x^2=Real.exp v*(2*(Real.cosh t-Real.cosh (dist (hPoint v x) UpperHalfPlane.I)))
  rw[Real.cosh_eq v,Real.exp_neg];field_simp [(Real.exp_pos v).ne'];linear_combination H
lemma height_le_radius (v x:ℝ):|v|≤chartRadius (v,x):=by
  have G:=chart_gap v v x;rw[coneMass_formula,sub_self,mul_zero,mul_zero,zero_sub] at G
  have L:Real.cosh v≤Real.cosh (chartRadius (v,x)):=by nlinarith [Real.exp_pos v,sq_nonneg x]
  have Z:=Real.cosh_le_cosh.mp L
  change |v|≤|dist (hPoint v x) UpperHalfPlane.I| at Z;rw[abs_of_nonneg dist_nonneg] at Z;exact Z

def causalGeometryPref (xi:ℝ)(ω:ℂ)(t v:ℝ):ℂ:=(Real.exp (-v):ℂ)*Complex.exp (I*ω*(t:ℂ))*testH xi v
def causalPosition (d xi:ℝ)(ω:ℂ)(p:(ℝ×ℝ)×ℝ):ℂ:=if 0<p.1.1 then causalGeometryPref xi ω p.1.1 p.1.2*positionJump d (chartRadius (p.1.2,p.2)) p.1.1 else 0

lemma position_density_off_cone (d xi:ℝ)(ω:ℂ)(t v x:ℝ)(h:t≠chartRadius (v,x)):
    causalPosition d xi ω ((t,v),x)=Complex.ofReal (2*Real.sin (Real.pi*d))*causalDensity d xi ω t v x:=by
  let r:=chartRadius (v,x);have r0:0≤r:=dist_nonneg
  have G:=chart_gap t v x;change coneMass t v-x^2=Real.exp v*(2*(Real.cosh t-Real.cosh r)) at G
  have V:=height_le_radius v x
  change (if 0<t then causalGeometryPref xi ω t v*positionJump d r t else 0)=_
  by_cases T:0<t
  · rw[if_pos T]
    rcases lt_or_gt_of_ne h with H|H
    · rw[spacelike_jump T.le H,mul_zero]
      have C:Real.cosh t<Real.cosh r:=Real.cosh_lt_cosh.mpr (by simpa only[abs_of_pos T,abs_of_nonneg r0] using H)
      have Z:coneMass t v≤x^2:=by nlinarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos v).le (sub_nonpos.mpr C.le)]
      unfold causalDensity;split_ifs <;> simp only[coneSlice_eq_zero Z,Complex.ofReal_zero,mul_zero]
    · have C:Real.cosh r<Real.cosh t:=Real.cosh_lt_cosh.mpr (by simpa only[abs_of_pos T,abs_of_nonneg r0] using H)
      have W:0<t+v ∧ 0<t-v:=by have A:=abs_le.mp V;constructor <;> linarith
      have P:0<2*(Real.cosh t-Real.cosh r):=by linarith
      have J:x^2<coneMass t v:=by nlinarith [mul_pos (Real.exp_pos v) P]
      have X:((Real.exp v)^d)*((Real.exp v)^(-d))=1:=by rw[←Real.rpow_add (Real.exp_pos v),add_neg_cancel,Real.rpow_zero]
      rw[timelike_jump r0 H,causalDensity,if_pos W,coneSlice_eq J,G,Real.mul_rpow (Real.exp_pos v).le P.le];unfold conePref causalGeometryPref;simp only[Complex.ofReal_mul,Complex.ofReal_ofNat]
      have K:=congrArg Complex.ofReal X;simp only[Complex.ofReal_mul,Complex.ofReal_one] at K
      linear_combination -((2:ℂ)*Complex.ofReal (Real.sin (Real.pi*d))*(Real.exp (-v):ℂ)*Complex.exp (I*ω*(t:ℂ))*testH xi v*Complex.ofReal ((2*(Real.cosh t-Real.cosh r))^(-d)))*K
  · have W:¬(0<t+v ∧ 0<t-v):=by rintro ⟨a,b⟩;linarith
    rw[if_neg T,causalDensity,if_neg W,mul_zero]

lemma ae_not_null :∀ᵐ p:(ℝ×ℝ)×ℝ ∂(volume.prod volume).prod volume,p.1.1≠chartRadius (p.1.2,p.2):=by
  have R:Measurable (fun p:(ℝ×ℝ)×ℝ=>chartRadius (p.1.2,p.2)):=chartRadius_cont.measurable.comp (by fun_prop)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (by fun_prop) R).compl).mpr
  apply Eventually.of_forall;intro p
  filter_upwards [volume.ae_ne (Real.sqrt (coneMass p.1 p.2)),volume.ae_ne (-Real.sqrt (coneMass p.1 p.2))] with x h1 h2
  intro E
  have G:=chart_gap p.1 p.2 x;rw[←E,sub_self,mul_zero,mul_zero,sub_eq_zero] at G
  have A:Real.sqrt (coneMass p.1 p.2)=|x|:=by rw[G,Real.sqrt_sq_eq_abs]
  by_cases h:0≤x
  · exact h1 (by rw[A,abs_of_nonneg h])
  · exact h2 (by rw[A,abs_of_neg (lt_of_not_ge h),neg_neg])

theorem causal_position_integrable {d:ℝ}{ω:ℂ}(hd:1/2<d)(hD:d<1)(hω:0≤ω.im)(xi:ℝ):
    Integrable (causalPosition d xi ω) ((volume.prod volume).prod volume):=by
  apply ((causal_product_integrable hd hD hω xi).const_mul (Complex.ofReal (2*Real.sin (Real.pi*d)))).congr
  filter_upwards [ae_not_null] with p hp;exact (position_density_off_cone d xi ω p.1.1 p.1.2 p.2 hp).symm

/-- A direct physical-domain holographic result. R is the retarded
discontinuity of the cylinder primary, integrated against the independent
H² mode; the answer is the whole ingoing gravitational response. -/
theorem physical_retarded_match {s:ℝ}{ω:ℂ}(h:-1<s)(h':s< -(1/2))(hω:0≤ω.im)(xi:ℝ):
    Complex.ofReal (signedPositionNorm s)*(∫p:(ℝ×ℝ)×ℝ,causalPosition (3/2+s) xi ω p ∂(volume.prod volume).prod volume)=2*(s:ℂ)*green s xi ω:=by
  have A:(∫p:(ℝ×ℝ)×ℝ,causalPosition (3/2+s) xi ω p ∂(volume.prod volume).prod volume)=retardedChart (3/2+s) xi ω:=by
    rw[←causal_full_measure (by linarith:1/2<3/2+s) (by linarith) hω,←integral_const_mul];apply integral_congr_ae
    filter_upwards [ae_not_null] with p hp;exact position_density_off_cone _ xi ω p.1.1 p.1.2 p.2 hp
  rw[A,causal_holographic_match h h' hω]

#print axioms physical_retarded_match
end
end AdS4CFT3.Scalar.Thermal
