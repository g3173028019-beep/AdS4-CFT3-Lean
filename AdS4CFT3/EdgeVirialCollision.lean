import AdS4CFT3.EdgeVirialCore
/-! # The two-body collision boundary layer and its integrated weight -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def zoom (k a T:ℝ)(p:ℝ×ℝ):=soft T p.1*soft T (p.1+k*p.2/T)*loss a p.2
def lost (k a T:ℝ):=∫y:ℝ,∫v:ℝ,soft T y*soft T v*loss a (T*((v-y)/k))
lemma loss_bounds (a u:ℝ):0≤loss a u ∧ loss a u≤1:=by unfold loss;have h:=core_bounds a u;exact ⟨by linarith [h.2],by linarith [h.1]⟩
lemma soft_moving {y:ℝ} (hy:y≠0) (c:ℝ):Tendsto (fun T:ℝ=>soft T (y+c/T)) atTop (𝓝 (expo y)):=by
  have hyL:Tendsto (fun T:ℝ=>y+c/T) atTop (𝓝 y):=by simpa using (tendsto_const_nhds (x:=c)).div_atTop tendsto_id|>.const_add y
  have hnum:=hyL.neg.rexp
  have he:∀ᶠ T:ℝ in atTop, exp (-(y+c/T))/(1+exp ((-2*y)*T)*exp (-2*c))=soft T (y+c/T):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    unfold soft;rw [←exp_add];congr 3;field_simp <;> ring
  rcases lt_or_gt_of_ne hy with h|h
  · rw [expo,indicator_of_notMem (show y∉Ioi 0 from not_lt.mpr h.le) _]
    have hb:=tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (show 0< -2*y by linarith))
    have hd:Tendsto (fun T:ℝ=>1+exp ((-2*y)*T)*exp (-2*c)) atTop atTop:=tendsto_atTop_add_const_left _ _ (hb.atTop_mul_const (exp_pos _))
    exact (hnum.div_atTop hd).congr' he
  · rw [expo,indicator_of_mem (show y∈Ioi 0 from h) _]
    have hb:=tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -2*y<0 by linarith))
    have hd:Tendsto (fun T:ℝ=>1+exp ((-2*y)*T)*exp (-2*c)) atTop (𝓝 1):=by simpa only [zero_mul,add_zero,Function.comp_def,id_eq] using (hb.mul_const (exp (-2*c))).const_add 1
    have H:=hnum.div hd one_ne_zero
    rw [div_one] at H;exact H.congr' he
lemma zoom_bound (k a:ℝ) {T:ℝ} (hT:1≤T) (p:ℝ×ℝ):‖zoom k a T p‖≤env p.1*loss a p.2:=by
  have h₁:=soft_bounds hT p.1;have h₂:=soft_bounds hT (p.1+k*p.2/T)
  have hh:0≤loss a p.2:=(loss_bounds _ _).1
  unfold zoom;rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h₁.1 h₂.1) hh)]
  apply mul_le_mul_of_nonneg_right _ hh
  exact (mul_le_of_le_one_right h₁.1 (h₂.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))).trans h₁.2
lemma zoom_cont (k a T:ℝ):Continuous (zoom k a T):=by unfold zoom soft loss core;fun_prop (disch:=intros;positivity)
lemma envelope_loss_int (a:ℝ):Integrable (fun p:ℝ×ℝ=>env p.1*loss a p.2):=
  env_int.mul_prod (loss_int a)
lemma zoom_int (k a:ℝ) {T:ℝ} (hT:1≤T):Integrable (zoom k a T):=
  (envelope_loss_int a).mono' (zoom_cont k a T).aestronglyMeasurable (.of_forall (zoom_bound k a hT))
lemma expo_square:(∫x:ℝ,expo x*expo x)=1/2:=by
  have he(x:ℝ):expo x*expo x=(Ioi (0:ℝ)).indicator (fun y=>exp ((-2:ℝ)*y)) x:=by
    by_cases hx:x∈Ioi (0:ℝ)
    · simp only [expo,hx,indicator_of_mem,←exp_add];congr 1;ring
    · simp [expo,hx]
  simp_rw [he];rw [integral_indicator measurableSet_Ioi,integral_exp_mul_Ioi (by norm_num:(-2:ℝ)<0)];norm_num
lemma zoom_limit(k a:ℝ):
    Tendsto (fun T=>∫p:ℝ×ℝ,zoom k a T p) atTop (𝓝 (length a)):=by
  have hl:(∫p:ℝ×ℝ,(expo p.1*expo p.1)*loss a p.2)=length a:=by
    rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul (fun y:ℝ=>expo y*expo y) (loss a),expo_square,excluded_length];ring
  rw [←hl];apply tendsto_integral_filter_of_dominated_convergence (fun p:ℝ×ℝ=>env p.1*loss a p.2)
  · exact .of_forall fun T=>(zoom_cont k a T).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact .of_forall (zoom_bound k a hT)
  · exact envelope_loss_int a
  · have hy:∀ᵐp:ℝ×ℝ,p.1≠0:=Measure.quasiMeasurePreserving_fst (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))|>.ae (show ∀ᵐ y:ℝ,y≠0 by rw [ae_iff];simp)
    filter_upwards [hy] with p hp;exact ((soft_limit hp).mul (soft_moving hp (k*p.2))).mul_const _
lemma collapse {k T:ℝ} (hk:0<k) (hT:1≤T) (a:ℝ):
    T*lost k a T=k*(∫p:ℝ×ℝ,zoom k a T p):=by
  have ht:0<T:=by linarith
  have inner(y:ℝ):T*(∫v:ℝ,soft T y*soft T v*loss a (T*((v-y)/k)))=k*(∫u:ℝ,zoom k a T (y,u)):=by
    let G(v:ℝ):=soft T y*soft T v*loss a (T*((v-y)/k))
    have he(u:ℝ):G (y+(k/T)*u)=zoom k a T (y,u):=by
      unfold G zoom;dsimp only;rw [show y+k/T*u=y+k*u/T by ring,show T*((y+k*u/T-y)/k)=u by field_simp <;> ring]
    have H:=Measure.integral_comp_mul_left (fun v:ℝ=>G (y+v)) (k/T)
    change (∫u:ℝ,G (y+k/T*u))= _ at H
    simp_rw [he,integral_add_left_eq_self,smul_eq_mul,abs_of_pos (inv_pos.mpr (div_pos hk ht))] at H
    change T*(∫v:ℝ,G v)=_;rw [H];field_simp
  rw [lost,Measure.volume_eq_prod ℝ ℝ,integral_prod _ (zoom_int k a hT),←integral_const_mul,←integral_const_mul]
  exact integral_congr_ae (.of_forall inner)
theorem two_body_weight {k:ℝ} (hk:0<k) (a:ℝ):
    Tendsto (fun T:ℝ=>T*lost k a T) atTop (𝓝 (k*length a)):=by
  apply ((zoom_limit k a).const_mul k).congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;exact (collapse hk hT a).symm
end AdS4CFT3.MassGas.Edge.Virial
