import AdS4CFT3.ThermalConeEnvelope
import AdS4CFT3.ThermalCausalPosition

/-! A single product-integrable majorant uniform all the way to the actual
light cone, in the sharp ordinary-function range 1/2<Δ<1. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma twoSinh_ne {u:ℝ}(h:u≠0):twoSinh u≠0:=by
  intro E;unfold twoSinh at E;have L:Real.sinh (u/2)=0:=(mul_eq_zero.mp E).resolve_left (by norm_num);rw[Real.sinh_eq_zero] at L;apply h;linarith
lemma twoSinh_neg (u:ℝ):twoSinh (-u)= -twoSinh u:=by simp[twoSinh,neg_div]
lemma strip_norm_squared (u σ:ℝ):
    ‖stripCosh (stripZ u σ)‖^2=(twoSinh u)^2+4*(Real.cos (σ/2))^2:=by
  rw[Complex.sq_norm,stripCosh_components,Complex.normSq_apply]
  simp only[Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one];unfold twocosh twoSinh
  linear_combination 4*(Real.cos (σ/2))^2*(Real.cosh_sq_sub_sinh_sq (u/2))+4*(Real.sinh (u/2))^2*(Real.sin_sq_add_cos_sq (σ/2))

lemma block_edge_envelope {d u:ℝ}(hd:0<d)(hu:u≠0)(σ:ℝ):
    ‖stripBlock d (stripZ u σ)‖≤|twoSinh u|^(-d):=by
  rw[stripBlock,Complex.norm_cpow_real];apply Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (twoSinh_ne hu)) _ (neg_nonpos.mpr hd.le)
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp;rw[sq_abs,strip_norm_squared];nlinarith [sq_nonneg (Real.cos (σ/2))]
lemma primary_edge_envelope {d t r:ℝ}(hd:0<d)(hu:t+r≠0)(hv:t-r≠0)(σ:ℝ):
    ‖stripPrimary d r (stripZ t σ)‖≤|2*(Real.cosh t-Real.cosh r)|^(-d):=by
  rw[stripPrimary,(shifted_args t σ r).1,(shifted_args t σ r).2,norm_mul,←positive_sinh_product,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact mul_le_mul (block_edge_envelope hd hu _) (block_edge_envelope hd hv _) (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)

def edgeEnvelope (d:ℝ)(p:(ℝ×ℝ)×ℝ):ℝ:=Real.exp (p.1.2*(d-1/2))*absSlice d (coneMass p.1.1 p.1.2) p.2
lemma envelope_nonneg (d:ℝ)(p:(ℝ×ℝ)×ℝ):0≤edgeEnvelope d p:=mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)
lemma envelope_meas (d:ℝ):Measurable (edgeEnvelope d):=by unfold edgeEnvelope absSlice coneMass twoSinh;fun_prop
def nullWeight (m u:ℝ):ℝ:=|twoSinh u|^(-m)
lemma nullWeight_meas (m:ℝ):Measurable (nullWeight m):=by unfold nullWeight twoSinh;fun_prop
lemma nullWeight_int {m:ℝ}(hm:0<m)(h1:m<1):Integrable (nullWeight m):=by
  let f:=causalLine m 0;have F:Integrable f:=causal_line_integrable (by rw[retArg_re];simp;linarith) h1
  apply (F.norm.add F.comp_neg.norm).congr;filter_upwards [volume.ae_ne (0:ℝ)] with u hu
  rcases lt_or_gt_of_ne hu with N|P
  · have h:0< -u:=neg_pos.mpr N;have Z:u∉Ioi (0:ℝ):=not_lt.mpr N.le
    change ‖causalLine m 0 u‖+‖causalLine m 0 (-u)‖=_
    rw[causal_on h,causalLine,indicator_of_notMem Z];simp only[mul_zero,zero_mul,Complex.exp_zero,one_mul,norm_zero,zero_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (twoSinh_pos h) _)]
    unfold nullWeight;rw[←abs_neg,←twoSinh_neg,abs_of_pos (twoSinh_pos h)]
  · have Z:-u∉Ioi (0:ℝ):=not_lt.mpr (neg_nonpos.mpr P.le)
    change ‖causalLine m 0 u‖+‖causalLine m 0 (-u)‖=_
    rw[causal_on P,causalLine,indicator_of_notMem Z];simp only[mul_zero,zero_mul,Complex.exp_zero,one_mul,norm_zero,add_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (twoSinh_pos P) _),nullWeight,abs_of_pos (twoSinh_pos P)]

lemma coneMass_ae_ne :∀ᵐ p:ℝ×ℝ ∂volume.prod volume,coneMass p.1 p.2≠0:=by
  have M:Measurable (fun p:ℝ×ℝ=>coneMass p.1 p.2):=by unfold coneMass twoSinh;fun_prop
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun M measurable_const).compl).mpr;apply Eventually.of_forall;intro t
  filter_upwards [volume.ae_ne t,volume.ae_ne (-t)] with v h k
  exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (twoSinh_ne (by intro e;apply k;linarith))) (twoSinh_ne (sub_ne_zero.mpr h.symm))

lemma envelope_mass_cancel (m t v:ℝ):
    Real.exp (v*m)*|coneMass t v|^(-m)=nullWeight m (t+v)*nullWeight m (t-v):=by
  unfold coneMass nullWeight;rw[abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),Real.mul_rpow (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg _),Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _),←Real.exp_mul,←mul_assoc,←mul_assoc,←Real.exp_add,show v*m+v*(-m)=0 by ring,Real.exp_zero,one_mul]

set_option maxHeartbeats 650000 in
theorem edge_envelope_integrable {d:ℝ}(hd:1/2<d)(hD:d<1):Integrable (edgeEnvelope d) ((volume.prod volume).prod volume):=by
  let m:=d-1/2;have hm:0<m:=sub_pos.mpr hd;have h1:m<1:=by unfold m;linarith
  apply (integrable_prod_iff (envelope_meas d).aestronglyMeasurable).mpr;constructor
  · filter_upwards [coneMass_ae_ne] with p h
    change Integrable (fun x:ℝ=>Real.exp (p.2*(d-1/2))*absSlice d (coneMass p.1 p.2) x)
    exact (abs_transverse (M:=coneMass p.1 p.2) hd hD h).1.const_mul (Real.exp (p.2*(d-1/2)))
  · have J:=(null_product_integrable (nullWeight_meas m) (nullWeight_meas m) (nullWeight_int hm h1) (nullWeight_int hm h1)).const_mul (envelopeC d)
    apply J.mono' (envelope_meas d).stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [coneMass_ae_ne] with p hp
    change ‖∫x:ℝ,‖edgeEnvelope d (p,x)‖‖≤_
    rw[Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun x:ℝ=>norm_nonneg (edgeEnvelope d (p,x))))]
    have W(x:ℝ):‖edgeEnvelope d (p,x)‖=edgeEnvelope d (p,x):=by rw[Real.norm_eq_abs,abs_of_nonneg (envelope_nonneg _ _)]
    simp_rw[W];unfold edgeEnvelope;dsimp only;rw[integral_const_mul]
    have B:=mul_le_mul_of_nonneg_left (abs_transverse hd hD hp).2 (Real.exp_pos (p.2*m)).le
    change Real.exp (p.2*m)*(∫x:ℝ,absSlice d (coneMass p.1 p.2) x)≤envelopeC d*(nullWeight m (p.2+p.1)*nullWeight m (p.1-p.2))
    rw[add_comm p.2 p.1,←envelope_mass_cancel];exact B.trans_eq (by unfold m;ring)

#print axioms edge_envelope_integrable
end
end AdS4CFT3.Scalar.Thermal
