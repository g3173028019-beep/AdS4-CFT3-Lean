import AdS4CFT3.ThermalConformalCone

/-! The singular conformal light-cone regulator has an integrable quartic
transverse profile. Inversion and w=u−1/u give its exact mass, indispensable
for uniform control through the grazing (t=±v) directions. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def realResolvent (q x:ℝ):ℝ:=(x^2+q^2)⁻¹
lemma real_resolvent_int {q:ℝ}(h:0<q):(∫x:ℝ,realResolvent q x)=Real.pi/q:=by
  have E(x:ℝ):realResolvent q x=(q^2)⁻¹*(1+(q⁻¹*x)^2)⁻¹:=by
    unfold realResolvent;rw[←mul_inv];congr 1;field_simp[h.ne'] <;> ring
  simp_rw[E,integral_const_mul,integral_univ_inv_one_add_mul_sq];rw[abs_of_pos (inv_pos.mpr h)];field_simp[h.ne']
def quarticDen (q u:ℝ):ℝ:=(u^2-1)^2+q^2*u^2
def quarticWeight (q u:ℝ):ℝ:=(quarticDen q u)⁻¹
private def jouko (u:ℝ):ℝ:=u-u⁻¹
private lemma jouko_inj :InjOn jouko (Ioi 0):=by
  intro a ha b hb H;unfold jouko at H;by_contra N;rcases lt_or_gt_of_ne N with L|L
  · have J:=inv_lt_inv₀ hb ha |>.mpr L;linarith
  · have J:=inv_lt_inv₀ ha hb |>.mpr L;linarith
private lemma jouko_image :jouko '' Ioi 0=univ:=by
  apply eq_univ_of_forall;intro w;let r:=Real.sqrt (w^2+4)
  have R:r^2=w^2+4:=Real.sq_sqrt (by positivity)
  have A:|w|<r:=by apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp;rw[sq_abs,R];linarith
  have P:0<(w+r)/2:=by have J: -w≤|w|:=neg_le_abs w;linarith
  refine ⟨(w+r)/2,P,?_⟩;unfold jouko;field_simp [show w+r≠0 by linarith];nlinarith
private lemma jouko_deriv {u:ℝ}(h:u∈Ioi 0):HasDerivAt jouko (1+u⁻¹^2) u:=by
  unfold jouko;convert (hasDerivAt_id u).sub (hasDerivAt_inv h.ne') using 1 <;> first|rfl|simp [inv_pow,one_div] <;> ring

private lemma jac_sum {q u:ℝ}(hq:0<q)(h:0<u):
    |1+u⁻¹^2| • realResolvent q (jouko u)=quarticWeight q u+u^2*quarticWeight q u:=by
  have D:0<quarticDen q u:=add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos hq) (sq_pos_of_pos h))
  have A:(jouko u)^2+q^2=quarticDen q u/u^2:=by unfold jouko quarticDen;field_simp[h.ne'] <;> ring
  rw[abs_of_pos (by positivity:(0:ℝ)<1+u⁻¹^2),smul_eq_mul,realResolvent,A,quarticWeight];field_simp[h.ne',D.ne'] <;> ring

private lemma inverse_image_pos :(fun x:ℝ=>x⁻¹) '' Ioi 0=Ioi 0:=by
  ext x;constructor
  · rintro ⟨y,hy,rfl⟩;change 0<y⁻¹;exact inv_pos.mpr (show 0<y from hy)
  · intro h;refine ⟨x⁻¹,?_,inv_inv _⟩;change 0<x⁻¹;exact inv_pos.mpr (show 0<x from h)
private lemma reciprocal_jac {q u:ℝ}(h:0<u):
    |-(u^2)⁻¹| • quarticWeight q u⁻¹=u^2*quarticWeight q u:=by
  have E:quarticDen q u⁻¹=quarticDen q u/u^4:=by unfold quarticDen;field_simp [h.ne'];ring
  rw[abs_neg,abs_of_pos (by positivity:(0:ℝ)<(u^2)⁻¹),smul_eq_mul,quarticWeight,E,inv_div];unfold quarticWeight;field_simp[h.ne'] <;> ring

/-- Full normalized quartic period by two honest substitutions with
Jacobians and proved integrability. -/
theorem quartic_integral {q:ℝ}(hq:0<q):(∫u:ℝ,quarticWeight q u)=Real.pi/q:=by
  have E:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun u hu=>(jouko_deriv hu).hasDerivWithinAt) jouko_inj (realResolvent q)
  rw[jouko_image,setIntegral_univ,real_resolvent_int hq,setIntegral_congr_fun measurableSet_Ioi (fun u hu=>jac_sum hq hu)] at E
  have S:IntegrableOn (fun u:ℝ=>quarticWeight q u+u^2*quarticWeight q u) (Ioi 0):=Integrable.of_integral_ne_zero (by rw[←E];exact (div_pos Real.pi_pos hq).ne')
  have N(u:ℝ):0≤quarticWeight q u:=by unfold quarticWeight quarticDen;positivity
  have A:IntegrableOn (quarticWeight q) (Ioi 0):=by
    apply S.mono' (by apply Measurable.aestronglyMeasurable;unfold quarticWeight quarticDen;fun_prop)
    filter_upwards with u;rw[Real.norm_eq_abs,abs_of_nonneg (N _)];linarith [mul_nonneg (sq_nonneg u) (N u)]
  have B:IntegrableOn (fun u:ℝ=>u^2*quarticWeight q u) (Ioi 0):=by
    apply S.mono' (by apply Measurable.aestronglyMeasurable;unfold quarticWeight quarticDen;fun_prop)
    filter_upwards with u;rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (N u))];linarith [N u]
  have J:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun u (hu:u∈Ioi (0:ℝ))=>(hasDerivAt_inv hu.ne').hasDerivWithinAt) (inv_injective.injOn (s:=Ioi (0:ℝ))) (quarticWeight q)
  rw[inverse_image_pos,setIntegral_congr_fun measurableSet_Ioi (fun u hu=>reciprocal_jac (q:=q) hu)] at J
  rw[integral_add A B,←J] at E
  have V:(fun u:ℝ=>quarticWeight q |u|)=quarticWeight q:=by funext u;simp[quarticWeight,quarticDen,sq_abs]
  rw[←V,integral_comp_abs];linarith

#print axioms quartic_integral
end
end AdS4CFT3.Scalar.Thermal
