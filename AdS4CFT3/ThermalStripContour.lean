import AdS4CFT3.ThermalCFTLines
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Horizontal contour deformation with the two remote sides retained and
bounded uniformly. This will transport the explicit boundary two-point
integral through the physical Wightman strip. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology Interval
noncomputable section

def stripZ (x y:ℝ):ℂ:=(x:ℂ)+(y:ℂ)*I
@[simp] lemma stripZ_re (x y:ℝ):(stripZ x y).re=x:=by simp[stripZ,Complex.mul_re]
@[simp] lemma stripZ_im (x y:ℝ):(stripZ x y).im=y:=by simp[stripZ,Complex.mul_im]

/-- Shift a whole-line integral across any finite strip. Numerical samples
or a formal contour displacement would not ensure the caps vanish. -/
theorem shift_strip_integral (F:ℂ→ℂ)(a b:ℝ)(M:ℝ→ℝ)
    (hF:∀z:ℂ,z.im∈uIcc a b→DifferentiableAt ℂ F z)
    (hA:Integrable fun t:ℝ=>F (stripZ t a))(hB:Integrable fun t:ℝ=>F (stripZ t b))
    (hM:∀t y:ℝ,y∈uIcc a b→‖F (stripZ t y)‖≤M t)
    (hL:Tendsto M atBot (𝓝 0))(hR:Tendsto M atTop (𝓝 0)):
    (∫t:ℝ,F (stripZ t a))=∫t:ℝ,F (stripZ t b):=by
  let V:=fun r:ℝ=>∫y in a..b,F (stripZ r y)
  have B(r:ℝ):‖V r‖≤M r*|b-a|:=intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy=>hM r y (uIoc_subset_uIcc hy))
  have T{l:Filter ℝ}(h:Tendsto M l (𝓝 0)):Tendsto V l (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr;apply squeeze_zero (fun _=>norm_nonneg _) B;simpa only[zero_mul] using h.mul_const |b-a|
  let A:=fun r:ℝ=>∫t in -r..r,F (stripZ t a)
  let G:=fun r:ℝ=>∫t in -r..r,F (stripZ t b)
  have R(r:ℝ):A r-G r+I*V r-I*V (-r)=0:=by
    let p:=stripZ (-r) a;let q:=stripZ r b
    have C:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn F p q (by
      intro z hz;apply (hF z _).differentiableWithinAt;have W:=hz.2;change z.im∈uIcc p.im q.im at W;simpa only[p,q,stripZ_im] using W)
    simp only[p,q,stripZ_re,stripZ_im,smul_eq_mul] at C
    exact C
  have p:Tendsto A atTop (𝓝 (∫t:ℝ,F (stripZ t a))):=intervalIntegral_tendsto_integral hA tendsto_neg_atTop_atBot tendsto_id
  have q:Tendsto G atTop (𝓝 (∫t:ℝ,F (stripZ t b))):=intervalIntegral_tendsto_integral hB tendsto_neg_atTop_atBot tendsto_id
  have J:=((p.sub q).add ((T hR).const_mul I)).sub (((T hL).comp tendsto_neg_atTop_atBot).const_mul I)
  have Z:Tendsto (fun r:ℝ=>A r-G r+I*V r-I*V (-r)) atTop (𝓝 (0:ℂ)):=tendsto_const_nhds.congr (fun r=>(R r).symm)
  have D:=tendsto_nhds_unique J Z;simpa only[mul_zero,add_zero,sub_zero,sub_eq_zero] using D

#print axioms shift_strip_integral
end
end AdS4CFT3.Scalar.Thermal
