import AdS4CFT3.M2LocalizedThree
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Actual planar localized ABJM graph integrals, k=1, ℓ=2
Four-cycle and three parallel double-edge contractions on the saddle. The graph
kernels and density moments are derived rather than replaced by the published
large-rank Gamma factors. Identifying the continuum saddle as the limit of the
finite-rank microscopic theory is a separate physical input. -/
namespace AdS4CFT3.M2PlanarGraph
noncomputable section
open Set Filter MeasureTheory Real M2LocalizedThree
open scoped Topology BigOperators
def K (x : ℝ) := (cosh (π*x))⁻¹
def K2 (x : ℝ) := ∫ t,K t*K (t-x)
lemma K_pos (x : ℝ) : 0<K x:=inv_pos.mpr (cosh_pos _)
lemma K_le (x : ℝ) : K x≤1:=inv_le_one_of_one_le₀ (one_le_cosh _)
lemma K_cont : Continuous K := (continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀ fun x=>(cosh_pos _).ne'
lemma K_int : Integrable K := by
  have h:=((integrable_comp_mul_left_iff QuantumGas.boltz (R:=2*π) (by positivity)).mpr QuantumGas.boltz_integrable).const_mul 2
  exact h.congr (ae_of_all _ fun x=>by simp [K,QuantumGas.boltz,show 2*π*x/2=π*x by ring];ring)
lemma K2_int (x : ℝ) : Integrable (fun u=>K u*K (u-x)) :=
  K_int.mono' ((K_cont.mul (K_cont.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (ae_of_all _ fun u=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (K_pos _).le (K_pos _).le)]
      simpa using mul_le_mul_of_nonneg_left (K_le (u-x)) (K_pos u).le)

def primitive (x u : ℝ) := (log (cosh (π*u))-log (cosh (π*(u-x))))/π
lemma primitive_deriv (x u : ℝ) : HasDerivAt (primitive x) (sinh (π*x)*(K u*K (u-x))) u := by
  have d:=(((hasDerivAt_id u).const_mul π).cosh.log (cosh_pos _).ne').sub
    ((((hasDerivAt_id u).sub_const x).const_mul π).cosh.log (cosh_pos _).ne')
  have h:=d.div_const π
  have half : sinh (π*x)=sinh (π*u)*cosh (π*(u-x))-cosh (π*u)*sinh (π*(u-x)) := by
    rw [←sinh_sub];congr 1;ring
  convert h using 1
  · rfl
  · simp only [id_eq,mul_one];rw [half];unfold K;field_simp [(cosh_pos _).ne',pi_ne_zero] <;> ring

lemma log_cosh (t : ℝ) : log (cosh t)=t+log (1+exp (-2*t))-log 2 := by
  have eq : cosh t=exp t*(1+exp (-2*t))/2 := by
    rw [cosh_eq,mul_add,mul_one,←Real.exp_add,show t+-2*t= -t by ring]
  rw [eq,Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity),Real.log_exp]
lemma correction (x : ℝ) : Tendsto (fun u:ℝ=>log (1+exp (-2*(π*(u-x))))) atTop (𝓝 0) := by
  have hE : Tendsto (fun u:ℝ=>exp ((-2*π)*u)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [pi_pos]))
  have hh:=(tendsto_const_nhds (x:=(1:ℝ))).add (hE.const_mul (exp (2*π*x)))
  have hs : Tendsto (fun u:ℝ=>1+exp (-2*(π*(u-x)))) atTop (𝓝 1) := by
    simpa only [zero_mul,mul_zero,add_zero,←exp_add,show ∀u:ℝ,2*π*x+(-2*π)*u= -2*(π*(u-x)) by intro;ring] using hh
  simpa only [Function.comp_def,Real.log_one] using ((continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hs)
lemma primitive_top (x : ℝ) : Tendsto (primitive x) atTop (𝓝 x) := by
  have h0:=((tendsto_const_nhds (x:=x)).add (((correction 0).sub (correction x)).div_const π))
  simp only [sub_zero,sub_self,zero_div,add_zero] at h0
  apply h0.congr;intro u;unfold primitive;rw [log_cosh,log_cosh]
  field_simp [pi_ne_zero] <;> ring
lemma primitive_bot (x : ℝ) : Tendsto (primitive x) atBot (𝓝 (-x)) := by
  have ha : Tendsto (fun u:ℝ=>x-u) atBot atTop := by
    simpa [sub_eq_add_neg,add_comm] using (tendsto_atTop_add_const_right atBot x (tendsto_neg_atBot_atTop (G:=ℝ)))
  apply ((primitive_top x).comp ha).neg.congr;intro u
  unfold primitive;simp only [Function.comp_apply,show x-u-x= -u by ring,mul_neg,cosh_neg]
  rw [show π*(x-u)= -(π*(u-x)) by ring,cosh_neg];ring

theorem convolution {x : ℝ} (hx : x≠0) : K2 x=2*x/sinh (π*x) := by
  have h:=integral_of_hasDerivAt_of_tendsto (primitive_deriv x) ((K2_int x).const_mul _) (primitive_bot x) (primitive_top x)
  rw [integral_const_mul] at h
  have hs : sinh (π*x)≠0 := by simpa using mul_ne_zero pi_ne_zero hx
  apply (eq_div_iff hs).2;unfold K2;linarith

def summand (j n : ℕ) (u : ℝ) :=
  (n:ℝ)^j*(u^(j+1)*exp (-(2*π*(n:ℝ)*u)))
def scaleTerm (j : ℕ) : ℝ := ((j+1).factorial:ℝ)/(2*π)^(j+2)
lemma calcGamma (b : ℝ) (hb : 0<b) (i : ℕ) :
    IntegrableOn (fun u:ℝ=>u^i*exp (-(b*u))) (Ioi 0) ∧
    (∫ u:ℝ in Ioi 0,u^i*exp (-(b*u)))=(i.factorial:ℝ)/b^(i+1) := by
  constructor
  · have h:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(i:ℝ)) (p:=1) (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by norm_num) hb
    simpa only [Real.rpow_natCast,Real.rpow_one,neg_mul] using h
  · have h:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(i:ℝ)+1) (by positivity) hb
    simp only [add_sub_cancel_right,Real.rpow_natCast,Gamma_nat_eq_factorial] at h
    rw [show (i:ℝ)+1=((i+1:ℕ):ℝ) by push_cast;rfl,Real.rpow_natCast] at h
    exact h.trans (by simp [div_pow];ring)

lemma term_int (j : ℕ) (hj : j≠0) (n : ℕ) : IntegrableOn (summand j n) (Ioi 0) ∧
    (∫ u:ℝ in Ioi 0,summand j n u)=scaleTerm j*(1/(n:ℝ)^2) := by
  cases n with
  | zero =>
    have he : summand j 0=0:=by funext u;simp [summand,zero_pow hj]
    rw [he];simp [IntegrableOn]
  | succ k =>
    have hb:0<2*π*((k+1:ℕ):ℝ):=by positivity
    obtain ⟨h,d⟩:=calcGamma _ hb (j+1)
    refine ⟨h.const_mul _,?_⟩
    rw [show (∫ u:ℝ in Ioi 0,summand j (k+1) u)=
        ((k+1:ℕ):ℝ)^j*(∫ u:ℝ in Ioi 0,u^(j+1)*exp (-(2*π*((k+1:ℕ):ℝ)*u))) from integral_const_mul ..,d]
    change _=scaleTerm j*(1/((k+1:ℕ):ℝ)^2)
    have hk : ((k+1:ℕ):ℝ)≠0:=by positivity
    simp only [scaleTerm,mul_pow,pow_add];field_simp [hk,pi_ne_zero] <;> ring
lemma sum_integral (j : ℕ) (hj : j≠0) :
    (∫ u:ℝ in Ioi 0,∑' n,summand j n u)=scaleTerm j*(π^2/6) := by
  have H:=(hasSum_zeta_two.mul_left (scaleTerm j))
  have hT (n : ℕ) : ∫ u:ℝ in Ioi 0,‖summand j n u‖=scaleTerm j*(1/(n:ℝ)^2) := by
    rw [←(term_int j hj n).2];apply setIntegral_congr_fun measurableSet_Ioi;intro u hu
    change ‖summand j n u‖=summand j n u
    rw [Real.norm_eq_abs,abs_of_nonneg];unfold summand;have hu':0<u:=hu;positivity
  rw [←integral_tsum_of_summable_integral_norm (fun n=>(term_int j hj n).1) (by simp_rw [hT];exact H.summable)]
  simp_rw [(term_int j hj _).2];exact H.tsum_eq

def decay (u : ℝ):=exp (-2*π*u)
lemma decay_lt {u : ℝ} (hu : 0<u) : ‖decay u‖<1 := by
  rw [decay,Real.norm_eq_abs,abs_of_pos (exp_pos _),show (1:ℝ)=exp 0 by simp,Real.exp_lt_exp];nlinarith [pi_pos]
lemma sum_term (j n : ℕ) (u : ℝ) :
    summand j n u=u^(j+1)*((n:ℝ)^j*(decay u)^n) := by
  unfold summand decay;rw [←Real.exp_nat_mul,show -(2*π*(n:ℝ)*u)=(n:ℝ)*(-2*π*u) by ring];ring

lemma sinh_expr (u : ℝ) : sinh (π*u)=exp (π*u)*(1-decay u)/2 := by
  rw [sinh_eq,mul_sub,mul_one,decay,←exp_add,show π*u+ -2*π*u= -(π*u) by ring]
lemma cosh_expr (u : ℝ) : cosh (π*u)=exp (π*u)*(1+decay u)/2 := by
  rw [cosh_eq,mul_add,mul_one,decay,←exp_add,show π*u+ -2*π*u= -(π*u) by ring]
lemma exp_decay (u : ℝ) : exp (π*u)^2*decay u=1 := by
  rw [sq,←exp_add,decay,←exp_add,show π*u+π*u+-2*π*u=0 by ring,exp_zero]

lemma square_weights {u : ℝ} (hu : 0<u) : K2 u^2=16*∑' n,summand 1 n u := by
  simp_rw [sum_term];rw [tsum_mul_left]
  simp only [pow_one];rw [tsum_coe_mul_geometric_of_norm_lt_one (decay_lt hu),convolution hu.ne',sinh_expr]
  have hn : 1-decay u≠0:=by have h:=decay_lt hu;rw [Real.norm_eq_abs,abs_of_pos (show 0<decay u from exp_pos _)] at h;linarith
  field_simp [hn,(exp_pos _).ne'];linear_combination (norm := (simp only [mul_comm u π];ring)) -16*u^2*exp_decay u
lemma triangle_weights {u : ℝ} (hu : 0<u) : cosh (π*u)*K2 u^3=32*∑' n,summand 2 n u := by
  simp_rw [sum_term];rw [tsum_mul_left,tsum_sq_mul_geometric_of_norm_lt_one (decay_lt hu),convolution hu.ne',sinh_expr,cosh_expr]
  have hn : 1-decay u≠0:=by have h:=decay_lt hu;rw [Real.norm_eq_abs,abs_of_pos (show 0<decay u from exp_pos _)] at h;linarith
  field_simp [hn,(exp_pos _).ne'];linear_combination -32*u^3*(1+decay u)*exp_decay u

lemma K2_abs (x : ℝ) : K2 |x|=K2 x := by
  rcases le_or_gt 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,convolution (neg_ne_zero.mpr h.ne),convolution h.ne];simp only [mul_neg,sinh_neg,neg_div_neg_eq]
def squareGraph := ∫ x:ℝ,K2 x^2
def thetaGraph := ∫ x:ℝ,cosh (π*x)*K2 x^3

lemma square_eval : squareGraph=4/(3*π) := by
  have h:=integral_comp_abs (f:=fun x=>K2 x^2)
  simp only [K2_abs] at h;rw [squareGraph,h]
  have hh : (∫ x:ℝ in Ioi 0,K2 x^2)=16*(scaleTerm 1*(π^2/6)) := by
    calc _=∫ x:ℝ in Ioi 0,16*∑' n,summand 1 n x := setIntegral_congr_fun measurableSet_Ioi fun x hx=>square_weights hx
         _=_ := by rw [integral_const_mul,sum_integral _ (by decide)]
  rw [hh];norm_num [scaleTerm,Nat.factorial];field_simp [pi_ne_zero] <;> ring
lemma theta_eval : thetaGraph=4/π^2 := by
  have hg (x : ℝ) : cosh (π*|x|)=cosh (π*x) := by rw [show π*|x|=|π*x| by simp [abs_mul,abs_of_nonneg pi_pos.le],cosh_abs]
  have h:=integral_comp_abs (f:=fun x=>cosh (π*x)*K2 x^3)
  simp only [K2_abs,hg] at h;rw [thetaGraph,h]
  have hh : (∫ x:ℝ in Ioi 0,cosh (π*x)*K2 x^3)=32*(scaleTerm 2*(π^2/6)) := by
    calc _=∫ x:ℝ in Ioi 0,32*∑' n,summand 2 n x := setIntegral_congr_fun measurableSet_Ioi fun x hx=>triangle_weights hx
         _=_ := by rw [integral_const_mul,sum_integral _ (by decide)]
  rw [hh];norm_num [scaleTerm,Nat.factorial];field_simp [pi_ne_zero] <;> ring

/-- All relative-index integrations of a labelled planar localized cycle or theta graph.
The two common external color faces differ by z.1, and each intermediate face z.2 i
carries two true hyperbolic propagators. -/
def graph (n : ℕ) (F : ℝ→ℝ) (z : ℝ × (Fin n→ℝ)) :=
  F z.1*∏ i,K (z.2 i)*K (z.2 i-z.1)
lemma graph_fiber (n : ℕ) (F : ℝ→ℝ) (u : ℝ) :
    (∫ v:Fin n→ℝ,graph n F (u,v))=F u*K2 u^n := by
  change (∫ v:Fin n→ℝ,F u*∏ i,(fun t=>K t*K (t-u)) (v i))=_
  rw [integral_const_mul];congr 1
  exact (integral_fintype_prod_volume_eq_pow (ι:=Fin n) (fun t=>K t*K (t-u))).trans (by rw [Fintype.card_fin];rfl)
lemma graph_cont (n : ℕ) {F : ℝ→ℝ} (h : Continuous F) : Continuous (graph n F) := by
  unfold graph;apply (h.comp continuous_fst).mul
  apply continuous_finsetProd;intro i _
  have ct : Continuous (fun z:ℝ × (Fin n→ℝ)=>z.2 i) := (continuous_apply i).comp continuous_snd
  exact (K_cont.comp ct).mul (K_cont.comp (ct.sub continuous_fst))
lemma graph_nonneg (n : ℕ) {F : ℝ→ℝ} (h : ∀ x,0≤F x) (z : ℝ × (Fin n→ℝ)) :
    0≤graph n F z :=mul_nonneg (h _) (Finset.prod_nonneg fun i _=>mul_nonneg (K_pos _).le (K_pos _).le)
lemma graph_fubini (n : ℕ) {F : ℝ→ℝ} (hc : Continuous F) (hn : ∀ x,0≤F x)
    (hi : Integrable (fun u=>F u*K2 u^n)) :
    Integrable (graph n F) ∧ (∫ z,graph n F z)=∫ u,F u*K2 u^n := by
  have hh : Integrable (graph n F) := by
    change Integrable _ ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ)))
    apply (integrable_prod_iff (graph_cont n hc).aestronglyMeasurable).2
    constructor
    · apply ae_of_all;intro x
      have q : Integrable (fun y:Fin n→ℝ=>∏ i,K (y i)*K (y i-x)) :=
        Integrable.fintype_prod (f:=fun (_:Fin n) t=>(K t*K (t-x))) (μ:=fun _=>volume) (fun _=>K2_int x)
      exact q.const_mul (F x)
    ·
      have e (x : ℝ) : (∫ v:Fin n→ℝ,‖graph n F (x,v)‖)=F x*K2 x^n := by
        simp_rw [Real.norm_eq_abs,abs_of_nonneg (graph_nonneg n hn _)];exact graph_fiber .. 
      simpa only [e] using hi
  exact ⟨hh,(integral_prod _ hh).trans (by simp_rw [graph_fiber])⟩

theorem four_cycle : Integrable (graph 2 1) ∧ (∫ z,graph 2 1 z)=4/(3*π) := by
  have ho : Integrable (fun x:ℝ=>K2 x^2) := Integrable.of_integral_ne_zero (show squareGraph≠0 by rw [square_eval];positivity)
  obtain ⟨hi,h⟩:=graph_fubini 2 (F:=1) continuous_const (fun _=>zero_le_one) (by simpa using ho)
  exact ⟨hi,(by simpa [squareGraph] using h.trans (by simpa [squareGraph] using square_eval))⟩
theorem three_double_edges :
    Integrable (graph 3 (fun u=>cosh (π*u))) ∧ (∫ z,graph 3 (fun u=>cosh (π*u)) z)=4/π^2 := by
  have ho : Integrable (fun x:ℝ=>cosh (π*x)*K2 x^3) := Integrable.of_integral_ne_zero
    (show thetaGraph≠0 by rw [theta_eval];positivity)
  obtain ⟨hi,h⟩:=graph_fubini 3 (F:=fun x=>cosh (π*x)) (by fun_prop) (fun _=>(cosh_pos _).le) ho
  exact ⟨hi,h.trans theta_eval⟩

def rho (x : ℝ) := max (sqrt 2-2*|x|) 0
lemma rho_cont : Continuous rho := by unfold rho;fun_prop
lemma rho_lo (x : ℝ) : 0≤rho x:=le_max_right _ _
lemma rho_hi (x : ℝ) : rho x≤sqrt 2 := max_le (by linarith [abs_nonneg x]) (sqrt_nonneg _)
lemma profile_moment (m : ℕ) (hm : m≠0) :
    (∫ x:ℝ,rho x^m)=sqrt 2^(m+1)/(m+1:ℝ) := by
  let R:ℝ:=sqrt 2/2
  have hr:0≤R:=by unfold R;positivity
  let f (t : ℝ):=(sqrt 2-2*t)^m
  have eq (x:ℝ) : rho x^m=(Iic R).indicator f |x| := by
    by_cases hx:|x|≤R
    · rw [indicator_of_mem hx];unfold rho f;rw [max_eq_left (by dsimp [R] at hx;linarith)]
    · rw [indicator_of_notMem hx];unfold rho;rw [max_eq_right (by dsimp [R] at hx;linarith),zero_pow hm]
  simp_rw [eq];rw [integral_comp_abs,setIntegral_indicator measurableSet_Iic]
  change 2*(∫u in Ioc 0 R,f u)=_;rw [←intervalIntegral.integral_of_le hr]
  let P (t : ℝ):= -((sqrt 2-2*t)^(m+1))/(2*((m:ℝ)+1))
  have d (t:ℝ) : HasDerivAt P (f t) t := by
    have h:=((((hasDerivAt_const t (sqrt 2)).sub ((hasDerivAt_id t).const_mul 2)).pow (m+1)).neg).div_const (2*((m:ℝ)+1))
    convert h using 1
    · rfl
    · simp only [Pi.sub_apply,id_eq,mul_one,zero_sub,Nat.cast_succ,Nat.add_sub_cancel];unfold f
      field_simp <;> ring
  have hi : (∫ t in 0..R,f t)=P R-P 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>d t)
    ((show Continuous f by unfold f;fun_prop).intervalIntegrable ..)
  rw [hi];unfold P R;rw [show sqrt 2-2*(sqrt 2/2)=0 by ring];simp only [zero_pow (by omega : m+1≠0),
    mul_zero,sub_zero,neg_zero,zero_div,zero_sub];field_simp <;> ring

lemma density_mass : (∫ x:ℝ,rho x)=1 := by
  have h:=profile_moment 1 (by decide);norm_num [sqrtTwoEven] at h
  simpa [sq_sqrt (by norm_num : (0:ℝ)≤2)] using h
lemma density_int : Integrable rho := Integrable.of_integral_ne_zero (by rw [density_mass];norm_num)

abbrev Rel (n : ℕ) := ℝ × (Fin n→ℝ)
def anchored (n : ℕ) (F : ℝ→ℝ) (ε x : ℝ) (v : Rel n) :=
  rho x*rho (x+ε*v.1)*(∏ i,rho (x+ε*v.2 i))*graph n F v
def collapsed (n : ℕ) (F : ℝ→ℝ) (ε : ℝ) :=
  ∫ z : ℝ × Rel n,anchored n F ε z.1 z.2

lemma anchored_bound (n : ℕ) {F : ℝ→ℝ} (hn : ∀ x,0≤F x) (ε x : ℝ) (v : Rel n) :
    ‖anchored n F ε x v‖ ≤ rho x*(sqrt 2^(n+1)*graph n F v) := by
  have hp : ∏ i,rho (x+ε*v.2 i)≤sqrt 2^n := by
    have H:=Finset.prod_le_prod₀ (s:=Finset.univ) (fun (i:Fin n) _=>rho_lo (x+ε*v.2 i)) (fun i _=>rho_hi (x+ε*v.2 i))
    simpa using H
  have hpn : 0≤∏ i,rho (x+ε*v.2 i):=Finset.prod_nonneg (fun _ _=>rho_lo _)
  unfold anchored;rw [Real.norm_eq_abs,abs_of_nonneg (by positivity [rho_lo x,rho_lo (x+ε*v.1),graph_nonneg n hn v])]
  calc _≤(rho x*sqrt 2*sqrt 2^n)*graph n F v := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (rho_hi _) (rho_lo _)) hp hpn
              (mul_nonneg (rho_lo _) (sqrt_nonneg _))) (graph_nonneg n hn _)
       _=_ :=by rw [pow_succ];ring
lemma anchored_cont (n : ℕ) {F : ℝ→ℝ} (hc : Continuous F) (ε : ℝ) :
    Continuous (fun z:ℝ×Rel n=>anchored n F ε z.1 z.2) := by
  unfold anchored
  have hu : Continuous (fun z:ℝ×Rel n=>z.2.1):=continuous_fst.comp continuous_snd
  have hv (i:Fin n) : Continuous (fun z:ℝ×Rel n=>z.2.2 i):=(continuous_apply i).comp (continuous_snd.comp continuous_snd)
  exact (((rho_cont.comp continuous_fst).mul (rho_cont.comp (continuous_fst.add (continuous_const.mul hu)))).mul
    (continuous_finsetProd _ (fun i _=>rho_cont.comp (continuous_fst.add (continuous_const.mul (hv i)))))).mul
      ((graph_cont n hc).comp continuous_snd)

lemma collapse_limit (n : ℕ) {F : ℝ→ℝ} (hc : Continuous F) (hn : ∀ x,0≤F x) (hi : Integrable (graph n F)) :
    Tendsto (collapsed n F) (𝓝 0)
      (𝓝 ((∫ x:ℝ,rho x^(n+2))*(∫ v:Rel n,graph n F v))) := by
  have B : Integrable (fun z:ℝ×Rel n=>rho z.1*(sqrt 2^(n+1)*graph n F z.2)) :=
    density_int.mul_prod (hi.const_mul _)
  have lim (z : ℝ×Rel n) : Tendsto (fun ε=>anchored n F ε z.1 z.2) (𝓝 0)
      (𝓝 (rho z.1^(n+2)*graph n F z.2)) := by
    have hx : Continuous (fun ε=>anchored n F ε z.1 z.2) := by
      unfold anchored;apply Continuous.mul _ continuous_const
      apply Continuous.mul (continuous_const.mul (rho_cont.comp (continuous_const.add (continuous_id.mul continuous_const))))
      exact continuous_finsetProd Finset.univ (f:=fun i ε=>rho (z.1+ε*z.2.2 i)) (fun i _=>by fun_prop [rho])
    convert hx.continuousAt.tendsto (x:=0) using 1
    simp [anchored,pow_succ,mul_assoc,mul_left_comm,mul_comm]
  have h:=tendsto_integral_filter_of_dominated_convergence (fun z:ℝ×Rel n=>rho z.1*(sqrt 2^(n+1)*graph n F z.2))
    (.of_forall fun ε=>(anchored_cont n hc ε).aestronglyMeasurable) (.of_forall fun ε=>ae_of_all _ fun z=>anchored_bound n hn ε z.1 z.2)
    B (ae_of_all _ lim)
  have rest : (∫ a:ℝ×Rel n,rho a.1^(n+2)*graph n F a.2)=_ := integral_prod_mul (μ:=volume) (ν:=volume) (fun x=>rho x^(n+2)) (graph n F)
  rw [rest] at h;exact h

def shift (n : ℕ) (x : ℝ) : Rel n := (x,fun _=>x)
def physical (n : ℕ) (F : ℝ→ℝ) (L x : ℝ) (v : Rel n) :=
  rho x*rho v.1*(∏ i,rho (v.2 i))*
    (F (L*(v.1-x))*∏ i,K (L*(v.2 i-x))*K (L*(v.2 i-v.1)))
def realGraph (n : ℕ) (F : ℝ→ℝ) (L : ℝ) :=
  L^(n+1)*∫ x:ℝ,∫ v:Rel n,physical n F L x v
lemma transported (n : ℕ) (F : ℝ→ℝ) {L : ℝ} (hL : 0<L) (x : ℝ) (v : Rel n) :
    physical n F L x v=anchored n F L⁻¹ x (L • (v-shift n x)) := by
  have remove (t : ℝ) : x+L⁻¹*(L*(t-x))=t:=by field_simp [hL.ne'] <;> ring
  have diff (y z : ℝ) : L*(y-x)-L*(z-x)=L*(y-z):=by ring
  change _=rho x*rho (x+L⁻¹*(L*(v.1-x)))*(∏ i,rho (x+L⁻¹*(L*(v.2 i-x))))*
    (F (L*(v.1-x))*∏ i,K (L*(v.2 i-x))*K (L*(v.2 i-x)-L*(v.1-x)))
  simp only [physical,remove,diff]
lemma anchored_int (n : ℕ) {F : ℝ→ℝ} (hc : Continuous F) (hn : ∀ x,0≤F x) (hi : Integrable (graph n F)) (ε : ℝ) :
    Integrable (fun z:ℝ×Rel n=>anchored n F ε z.1 z.2) :=
  (density_int.mul_prod (hi.const_mul (sqrt 2^(n+1)))).mono' (anchored_cont n hc ε).aestronglyMeasurable
    (ae_of_all _ fun z=>anchored_bound n hn ε z.1 z.2)

lemma rescale (n : ℕ) {F : ℝ→ℝ} (hc : Continuous F) (hn : ∀ x,0≤F x) (hi : Integrable (graph n F))
    {L : ℝ} (hL : 0<L) : realGraph n F L=collapsed n F L⁻¹ := by
  letI : (volume:Measure (Fin n→ℝ)).IsAddHaarMeasure:=MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  letI : (volume:Measure (Rel n)).IsAddHaarMeasure:=by change ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))).IsAddHaarMeasure;infer_instance
  have rank : Module.finrank ℝ (Rel n)=n+1 := by simp [Rel,Module.finrank_prod,Module.finrank_pi,Nat.add_comm]
  have fiber (x : ℝ) : (∫ v:Rel n,physical n F L x v)=(L^(n+1))⁻¹*∫ v:Rel n,anchored n F L⁻¹ x v := by
    simp_rw [transported n F hL]
    calc _=∫ v:Rel n,anchored n F L⁻¹ x (L • v) :=
             integral_sub_right_eq_self (fun v:Rel n=>anchored n F L⁻¹ x (L • v)) (shift n x)
         _=_ := by simpa only [rank,smul_eq_mul] using
                    (Measure.integral_comp_smul_of_nonneg volume (anchored n F L⁻¹ x) L (hR:=hL.le))
  have joint : (∫z:ℝ×Rel n,anchored n F L⁻¹ z.1 z.2)=∫x:ℝ,∫v:Rel n,anchored n F L⁻¹ x v := integral_prod _ (anchored_int n hc hn hi _)
  unfold realGraph collapsed;simp_rw [fiber];rw [integral_const_mul,joint]
  field_simp [hL.ne']

lemma saddle_limit (n : ℕ) {F : ℝ→ℝ} (hc : Continuous F) (hn : ∀ x,0≤F x) (hi : Integrable (graph n F)) :
    Tendsto (realGraph n F) atTop (𝓝 ((sqrt 2^(n+3)/(n+3:ℝ))*(∫ z:Rel n,graph n F z))) := by
  have H:=(collapse_limit n hc hn hi).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [profile_moment (n+2) (by omega),show ((n+2:ℕ):ℝ)+1=(n:ℝ)+3 by push_cast;ring] at H
  exact H.congr' (eventually_of_mem (Ioi_mem_atTop 0) (fun L hL=>(rescale n hc hn hi hL).symm))

/-- The `N^{3/2}`-divided connected continuum single-trace Wick graphs. 4 and 64 are the
marked planar pairings 2j and 8j₁j₂j₃ at j=jᵢ=2, with four or six propagators. -/
def B (L : ℝ) := 4/(8*π)^4*realGraph 2 1 L
def C (L : ℝ) := 64/(8*π)^6*realGraph 3 (fun u=>cosh (π*u)) L
def bconst := (64*sqrt 2/(15*π))/(8*π)^4
def cconst := (1024/(3*π^2))/(8*π)^6

theorem B_limit : Tendsto B atTop (𝓝 bconst) := by
  have H:=(saddle_limit 2 (F:=1) continuous_const (fun _=>zero_le_one) four_cycle.1).const_mul (4/(8*π)^4)
  rw [four_cycle.2] at H;simp only [Nat.cast_ofNat] at H
  have eq : 4/(8*π)^4*(sqrt 2^(2+3)/((2:ℝ)+3)*(4/(3*π)))=bconst :=by norm_num [bconst,sqrtTwo5];ring
  rw [eq] at H;exact H
theorem C_limit : Tendsto C atTop (𝓝 cconst) := by
  have H:=(saddle_limit 3 (F:=fun u=>cosh (π*u)) (by fun_prop) (fun _=>(cosh_pos _).le) three_double_edges.1).const_mul (64/(8*π)^6)
  rw [three_double_edges.2] at H;simp only [Nat.cast_ofNat] at H
  have eq : 64/(8*π)^6*(sqrt 2^(3+3)/((3:ℝ)+3)*(4/π^2))=cconst :=by norm_num [cconst,show sqrt 2^6=(2:ℝ)^3 from sqrtTwoEven 3];ring
  rw [eq] at H;exact H

/-- This independent normalized planar graph limit uses neither the published MPW
three-Gamma formula nor any bulk OPE coefficient. -/
theorem ratio_limit : Tendsto (fun L=>C L^2/B L^3) atTop (𝓝 (750/(π*sqrt 2))) := by
  have hb : bconst^3≠0:=by unfold bconst;positivity
  have H:=(C_limit.pow 2).div (B_limit.pow 3) hb
  have eq : cconst^2/bconst^3=750/(π*sqrt 2) := by
    unfold bconst cconst;field_simp [pi_ne_zero,show sqrt 2≠0 by positivity];ring_nf
    rw [sq_sqrt (by norm_num : (0:ℝ)≤2)] <;> ring
  rw [eq] at H;exact H

/-- Fixed k=1, compare the continuum planar saddle ratio evaluated at its *physical*
L=√N to the flux-normalized actual degree-four bulk tree, not to an imported CFT value. -/
theorem graph_bulk_match {R : ℕ→ℝ} {ell:ℝ} (he:0<ell) (hR:∀n,0<n→0<R n)
    (flux : ∀n,0<n→(6/R n)*(R n^7*Gravity.unitLensVolume 1)=(2*π*ell)^6*(n:ℝ)) :
    Tendsto (fun n:ℕ=> C (sqrt n)^2/B (sqrt n)^3 -
      scale n*(full222 (KKChiralThree.prefactor (R n/2) (Gravity.reducedNewton ell (R n) 1)))^2) atTop (𝓝 0) := by
  have H:=ratio_limit.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have V : ∀ᶠ n:ℕ in atTop,scale n*(full222 (KKChiralThree.prefactor (R n/2) (Gravity.reducedNewton ell (R n) 1)))^2=750/(π*sqrt 2) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0<(n:ℝ):=by exact_mod_cast hn
    rw [projected_comparison,KKChiralThree.flux_squared_222 (by decide) hn (hR _ hn) he (flux _ hn)]
    simp only [Nat.cast_one,mul_one];rw [sqrt_mul (by norm_num),pow_succ (n:ℝ) 2,sqrt_mul (sq_nonneg _),sqrt_sq hn'.le]
    unfold scale;field_simp [pi_ne_zero,hn'.ne',(sqrt_pos.mpr hn').ne',show sqrt 2≠0 by positivity] <;> ring
  apply (H.sub_const (750/(π*sqrt 2)) |>.congr' ?_ ) |> (by simpa only [sub_self] using ·)
  filter_upwards [V] with n hh;rw [hh];rfl

#print axioms four_cycle
#print axioms three_double_edges
#print axioms saddle_limit
#print axioms graph_bulk_match
end
end AdS4CFT3.M2PlanarGraph

