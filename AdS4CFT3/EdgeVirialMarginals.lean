import AdS4CFT3.EdgeVirialSecond
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
/-! # Soft product integrations with one or two tagged eigenvalues -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def sites {n:ℕ}(T:ℝ)(x:Vec n):=∏i,soft T (x i)
def W {n:ℕ}(T:ℝ)(F:Vec n→ℝ):=∫x:Vec n,sites T x*F x
def L (k a T u v:ℝ):=loss a (T*((v-u)/k))
lemma Lsym(k a T u v:ℝ):L k a T u v=L k a T v u:=by
  simp only [L,loss_eq,show T*((v-u)/k)= -(T*((u-v)/k)) by ring,cosh_neg]
lemma sites_nonneg {T:ℝ} (hT:1≤T) {n:ℕ} (x:Vec n):0≤sites T x:=Finset.prod_nonneg fun _ _=>(soft_bounds hT _).1
lemma sites_int (n:ℕ) {T:ℝ} (hT:1≤T):Integrable (@sites n T):=Integrable.fintype_prod (f:=fun _:Fin n=>soft T) (fun _=>soft_int hT)
lemma site_mass (n:ℕ) (T:ℝ):(∫x:Vec n,sites T x)=U T^n:=by unfold sites U;rw [integral_fintype_prod_volume_eq_pow,Fintype.card_fin]
lemma weighted_int {n:ℕ} {T:ℝ} (hT:1≤T) (F:Vec n→ℝ) (hf:Continuous F) (hb:∀x,|F x|≤1):Integrable (fun x:Vec n=>sites T x*F x):=by
  have h:=sites_int n hT
  apply h.mono' (h.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact .of_forall fun x=>by change ‖sites T x*F x‖≤_;rw [norm_mul,Real.norm_of_nonneg (sites_nonneg hT _),Real.norm_eq_abs];exact mul_le_of_le_one_right (sites_nonneg hT _) (hb x)
lemma split {n:ℕ} (i:Fin (n+1)) {T:ℝ} (hT:1≤T) (F:Vec (n+1)→ℝ) (hf:Continuous F) (hb:∀x,|F x|≤1):
    W T F=∫y:Vec n,sites T y*(∫v:ℝ,soft T v*F (i.insertNth v y)):=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  have hp:=MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i)
  let H(x:Vec (n+1)):=sites T x*F x
  have ht:=weighted_int hT F hf hb
  have hI:Integrable (H ∘ e.symm):=hp.integrable_comp_of_integrable ht
  have hi:=hp.integral_comp' H
  unfold W
  change (∫x:Vec (n+1),H x)=_
  rw [←hi,Measure.volume_eq_prod ℝ (Vec n)]
  rw [integral_prod_symm (fun z:ℝ×Vec n=>H (e.symm z)) hI]
  apply integral_congr_ae;apply Eventually.of_forall;intro y
  dsimp only;rw [←integral_const_mul];apply integral_congr_ae;apply Eventually.of_forall;intro v
  change sites T (i.insertNth v y)*F (i.insertNth v y)=sites T y*(soft T v*F (i.insertNth v y))
  rw [sites,Fin.prod_univ_succAbove _ i];simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  unfold sites;ring
lemma mono_site {n:ℕ} (T:ℝ) (i:Fin (n+1)) (f:ℝ→ℝ):
    W T (fun x:Vec (n+1)=>f (x i))=U T^n*(∫s:ℝ,soft T s*f s):=by
  let g(j:Fin (n+1))(s:ℝ):=soft T s*(if j=i then f s else 1)
  have he(x:Vec (n+1)):sites T x*f (x i)=∏j,g j (x j):=by
    unfold sites g;rw [Finset.prod_mul_distrib];simp
  unfold W;simp_rw [he];rw [integral_fintype_prod_volume_eq_prod (fun j=>g j),Fin.prod_univ_succAbove _ i]
  simp only [g,if_true,Fin.succAbove_ne,if_false,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  unfold U;ring
lemma Lcont(k a T:ℝ):Continuous (fun p:ℝ×ℝ=>L k a T p.1 p.2):=by unfold L loss core;fun_prop (disch:=intros;positivity)
set_option maxHeartbeats 500000 in
lemma tagged {n:ℕ} {k T:ℝ} (hk:0<k) (hT:1≤T) (a:ℝ) {i j:Fin (n+2)} (hij:i≠j):
    W T (fun x:Vec (n+2)=>L k a T (x i) (x j))=U T^n*lost k a T:=by
  obtain ⟨i',rfl⟩:=Fin.exists_succAbove_eq hij
  have hc:Continuous (fun x:Vec (n+2)=>L k a T (x (j.succAbove i')) (x j)):=
    by unfold L loss core;fun_prop (disch:=intros;positivity)
  have hb(x:Vec (n+2)):|L k a T (x (j.succAbove i')) (x j)|≤1:=by unfold L;rw [abs_of_nonneg (loss_bounds _ _).1];exact (loss_bounds _ _).2
  rw [split j hT _ hc hb]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  let g(s:ℝ):=∫v:ℝ,soft T v*L k a T s v
  change W T (fun y:Vec (n+1)=>g (y i'))=_
  rw [mono_site];congr 1;unfold lost;apply integral_congr_ae;apply Eventually.of_forall;intro s
  dsimp only;unfold g;rw [←integral_const_mul];apply integral_congr_ae;exact .of_forall fun v=>by change soft T s*(soft T v*L k a T s v)=soft T s*soft T v*L k a T s v;ring
lemma conditional_loss {k T:ℝ} (hk:0<k) (hT:1≤T) (a u:ℝ):
    (∫v:ℝ,soft T v*L k a T u v)≤(k/T)*(2*length a):=by
  have ht:0<T:=by linarith
  let g(s:ℝ):=loss a ((T/k)*s)
  have hgi:Integrable g:=(integrable_comp_mul_left_iff (loss a) (R:=T/k) (div_ne_zero ht.ne' hk.ne')).mpr (loss_int a)
  have hli:Integrable (fun v:ℝ=>g (v-u)):=by simpa only [sub_eq_add_neg] using Double.shift_int _ hgi (-u)
  have eqL(v:ℝ):L k a T u v=g (v-u):=by unfold L g;congr 1;ring
  have H:Integrable (fun v:ℝ=>soft T v*L k a T u v):=by
    apply (soft_int hT).mono' (show Continuous (fun v:ℝ=>soft T v*L k a T u v) by unfold soft L loss core;fun_prop (disch:=intros;positivity)).aestronglyMeasurable
    exact .of_forall fun v=>by unfold L;rw [Real.norm_of_nonneg (mul_nonneg (soft_bounds hT _).1 (loss_bounds _ _).1)];exact mul_le_of_le_one_right (soft_bounds hT _).1 (loss_bounds _ _).2
  apply (integral_mono H hli (fun v=>by rw [←eqL];exact mul_le_of_le_one_left (loss_bounds _ _).1 ((soft_bounds hT _).2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))))).trans_eq
  rw [RealMass.shift_integral g u];unfold g;rw [Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr (div_pos ht hk)),excluded_length,inv_div]
end AdS4CFT3.MassGas.Edge.Virial
