import AdS4CFT3.EdgeVirialCollision
import AdS4CFT3.StripEdgeGrandTerms
/-! # The first connected correction, from the original finite-rank integrals
C₂=Z₂/T²−(Z₁/T)²/2 is the coefficient of the logarithm's formal
fugacity-square term. This theorem does not interchange rank and source
limits for higher terms. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def U(T:ℝ):=∫s:ℝ,soft T s
lemma soft_int {T:ℝ} (hT:1≤T):Integrable (soft T):=by
  apply env_int.mono' (show Continuous (soft T) by unfold soft;fun_prop (disch:=intros;positivity)).aestronglyMeasurable
  exact .of_forall fun y=>by simpa only [Real.norm_of_nonneg (soft_bounds hT y).1] using (soft_bounds hT y).2
lemma pair_two (f:Fin 2→Fin 2→ℝ):pairProd f=f 0 1:=by simp [pairProd,Finset.prod_filter,Fin.prod_univ_two]
lemma one_shape (k:ℕ) (a T:ℝ):(∫y:Vec 1,shape k a T y)=U T:=by
  have he(y:Vec 1):shape k a T y=∏i,soft T (y i):=by simp [shape,pairProd,Finset.prod_filter]
  simp_rw [he];rw [integral_fintype_prod_volume_eq_pow,Fintype.card_fin,pow_one];rfl
lemma two_shape (k:ℕ) (a:ℝ) {T:ℝ} (hT:1≤T):(∫y:Vec 2,shape k a T y)=U T^2-lost k a T:=by
  let g(p:ℝ×ℝ):=soft T p.1*soft T p.2
  let f(p:ℝ×ℝ):=g p*loss a (T*((p.2-p.1)/k))
  have hg:Integrable g:=(soft_int hT).mul_prod (soft_int hT)
  have hf:Integrable f:=by
    apply hg.mono' (show Continuous f by unfold f g soft loss core;fun_prop (disch:=intros;positivity)).aestronglyMeasurable
    apply Eventually.of_forall;intro p;have h₁:0≤g p:=mul_nonneg (soft_bounds hT _).1 (soft_bounds hT _).1
    rw [Real.norm_eq_abs,show f p=g p*loss a (T*((p.2-p.1)/k)) from rfl,abs_of_nonneg (mul_nonneg h₁ (loss_bounds _ _).1)]
    exact mul_le_of_le_one_right h₁ (loss_bounds _ _).2
  have he(y:Vec 2):shape k a T y=(fun p:ℝ×ℝ=>g p-f p) (MeasurableEquiv.finTwoArrow y):=by
    simp only [shape,pair_two,Fin.prod_univ_two,g,f,phase,loss];change soft T (y 0)*soft T (y 1)*core a (T*((y 1-y 0)/(k:ℝ)))=soft T (y 0)*soft T (y 1)-soft T (y 0)*soft T (y 1)*(1-core a (T*((y 1-y 0)/(k:ℝ))));ring
  simp_rw [he]
  rw [(volume_preserving_finTwoArrow ℝ).integral_comp' (fun p=>g p-f p),integral_sub hg hf]
  have h₁:(∫p:ℝ×ℝ,g p)=U T^2:=by unfold g U;rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul,sq]
  have h₂:(∫p:ℝ×ℝ,f p)=lost k a T:=by rw [Measure.volume_eq_prod ℝ ℝ,integral_prod _ hf];rfl
  rw [h₁,h₂]
def normalized (k n:ℕ) (m T:ℝ):=(Mixed.sourceZ k n m (Complex.I*w T)).re/T^n
def second (k:ℕ) (m T:ℝ):=normalized k 2 m T-normalized k 1 m T^2/2
lemma from_source {k:ℕ} (hk:0<k) (n:ℕ) {T:ℝ} (hT:1≤T) (m:ℝ):
    normalized k n m T=coeff k n (LDP.a m)*∫y:Vec n,shape k (LDP.a m) T y:=by
  unfold normalized;rw [Mixed.source_eq hk n m (by simpa [Complex.mul_im] using admissible hT),Mixed.positive_fredholm hk,Complex.ofReal_re,partition_chart hk n (by linarith:0<T)];rfl
def unitRate(k:ℕ)(m:ℝ):=(2*π*(k:ℝ)*cosh (LDP.a m))⁻¹
lemma second_eq {k:ℕ} (hk:0<k) {T:ℝ} (hT:1≤T) (m:ℝ):
    second k m T= -(unitRate k m)^2/2*lost k (LDP.a m) T:=by
  rw [second,from_source hk 2 hT,from_source hk 1 hT,one_shape,two_shape k _ hT]
  unfold coeff unitRate;norm_num;ring
theorem connected_second {k:ℕ} (hk:0<k) (m:ℝ):
    Tendsto (fun T:ℝ=>T*second k m T) atTop (𝓝 (-(unitRate k m)^2/2*(k:ℝ)*length (LDP.a m))):=by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  have H:=(two_body_weight hk' (LDP.a m)).const_mul (-(unitRate k m)^2/2)
  rw [←mul_assoc] at H;apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT;rw [second_eq hk hT];ring
end AdS4CFT3.MassGas.Edge.Virial
