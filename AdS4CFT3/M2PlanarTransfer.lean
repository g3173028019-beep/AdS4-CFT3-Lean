import AdS4CFT3.M2Nonplanar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
/-! # Finite protected planar Wick graphs from a one-dimensional eigenvalue transport
No random-ensemble local law is assumed established. Global scaled O(1) displacement
allows square-root quantile edge cells; o(1) is required only locally inside the support.
-/
namespace AdS4CFT3.M2PlanarTransfer
noncomputable section
open Finset Real MeasureTheory Filter Set M2PlanarWick M2PlanarGraph
open scoped Topology ENNReal BigOperators BoundedContinuousFunction
/-- Stability under arbitrary additive errors in the two arguments of a hyperbolic propagator. -/
lemma cosh_shift (x h : ℝ) : cosh (x+h)≤exp |h| *cosh x := by
  rw [cosh_eq,cosh_eq,exp_add,neg_add,exp_add]
  have a:=exp_le_exp.mpr (le_abs_self h)
  have b:=exp_le_exp.mpr (neg_le_abs h)
  nlinarith only [mul_le_mul_of_nonneg_left a (exp_pos x).le,mul_le_mul_of_nonneg_left b (exp_pos (-x)).le]
lemma cosh_scaled_shift (x h : ℝ) : cosh (π*(x+h))≤exp (π*|h|)*cosh (π*x) := by
  simpa [mul_add,abs_mul,abs_of_pos pi_pos] using cosh_shift (π*x) (π*h)
lemma K_shift (x h : ℝ) : K (x+h)≤exp (π*|h|)*K x := by
  have H:=cosh_scaled_shift (x+h) (-h)
  simp only [add_neg_cancel_right,abs_neg] at H
  unfold K;field_simp [(cosh_pos _).ne'];simpa [mul_comm] using H
def coherent (F : ℝ→ℝ) : Prop := ∀x h,F (x+h)≤exp (π*|h|)*F x
lemma coherent_one : coherent 1 := by
  intro x h;change (1:ℝ)≤exp (π*|h|)*1;rw [mul_one];exact one_le_exp (by positivity)
lemma coherent_cosh : coherent (fun x=>cosh (π*x)) := cosh_scaled_shift
/-- Perturb every actual face by its own error, rather than treating edge shifts
as independent random noise. -/
def perturb (n:ℕ) (z : Rel n) (a b : ℝ) (c : Fin n→ℝ) : Rel n :=
  (z.1+(b-a),fun i=>z.2 i+(c i-a))
lemma graph_perturb (n:ℕ) {F:ℝ→ℝ} (hn : ∀x,0≤F x) (hF : coherent F) (z : Rel n) (a b : ℝ) (c : Fin n→ℝ)
    {C:ℝ} (ha:|a|≤C) (hb:|b|≤C) (hc:∀i,|c i|≤C) :
    graph n F (perturb n z a b c)≤exp (π*(2*C))^(2*n+1)*graph n F z := by
  let E:=exp (π*(2*C))
  have ratio {r s:ℝ} (hr:|r|≤C) (hs:|s|≤C) : exp (π*|r-s|)≤E := by
    apply exp_le_exp.mpr;apply mul_le_mul_of_nonneg_left _ pi_pos.le
    linarith [abs_sub r s]
  have Hf : F (z.1+(b-a))≤E*F z.1 := (hF _ _).trans (mul_le_mul_of_nonneg_right (ratio hb ha) (hn _))
  have Hk (x r s : ℝ) (hr:|r|≤C) (hs:|s|≤C) : K (x+(r-s))≤E*K x :=
    (K_shift _ _).trans (mul_le_mul_of_nonneg_right (ratio hr hs) (K_pos _).le)
  have Hp:=Finset.prod_le_prod₀ (s:=Finset.univ) (fun (i:Fin n) _=>mul_nonneg (K_pos (z.2 i+(c i-a))).le (K_pos (z.2 i-z.1+(c i-b))).le)
    (fun i _=>mul_le_mul (Hk (z.2 i) (c i) a (hc i) ha) (Hk (z.2 i-z.1) (c i) b (hc i) hb) (K_pos _).le (mul_nonneg (exp_pos _).le (K_pos _).le))
  change F (z.1+(b-a))*(∏ i,K (z.2 i+(c i-a))*K ((z.2 i+(c i-a))-(z.1+(b-a))))≤_
  simp_rw [show ∀i,(z.2 i+(c i-a))-(z.1+(b-a))=z.2 i-z.1+(c i-b) by intro i;ring]
  calc
    _ ≤ E*F z.1*∏ i,(E*K (z.2 i))*(E*K (z.2 i-z.1)) :=
      mul_le_mul Hf Hp (Finset.prod_nonneg fun i _=>mul_nonneg (K_pos _).le (K_pos _).le) (mul_nonneg (exp_pos _).le (hn _))
    _ = _ := by
      simp_rw [show ∀i,(E*K (z.2 i))*(E*K (z.2 i-z.1))=E^2*(K (z.2 i)*K (z.2 i-z.1)) by intro i;ring]
      rw [Finset.prod_mul_distrib];simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←pow_mul]
      change E*F z.1*(E^(2*n)*_)=E^(2*n+1)*(F z.1*_);rw [pow_succ];ring

/-- Quantitative one-body condition, independent of the test graph. The
second line is local uniform o(1) on the open bulk and imposes no such bound
at either endpoint where the limiting density vanishes. -/
structure LocalTransport (L : ℕ→ℝ) (T : ℕ→ℝ→ℝ) : Prop where
  measurable : ∀n,Measurable (T n)
  positive : ∀n,0<L n
  global : ∃C : ℝ,∀n x,|L n*(T n x-x)|≤C
  bulk : ∀x,0<rho x→∀ y : ℕ→ℝ,Tendsto y atTop (𝓝 x)→
    Tendsto (fun n=>L n*(T n (y n)-y n)) atTop (𝓝 0)

def err (L : ℝ) (T : ℝ→ℝ) (x : ℝ) := L*(T x-x)
def shifted (L x u : ℝ) := x+L⁻¹*u
def warped (n : ℕ) (L : ℝ) (T : ℝ→ℝ) (x : ℝ) (z : Rel n) :=
  perturb n z (err L T x) (err L T (shifted L x z.1)) (fun i=>err L T (shifted L x (z.2 i)))
def densityPart (n:ℕ) (L x : ℝ) (v : Rel n) :=
  rho x*rho (shifted L x v.1)*(∏i,rho (shifted L x (v.2 i)))
def near (n : ℕ) (F:ℝ→ℝ) (L:ℝ) (T:ℝ→ℝ) (x:ℝ) (v:Rel n) := densityPart n L x v*graph n F (warped n L T x v)
lemma near_meas (n:ℕ) {F:ℝ→ℝ} (hF:Continuous F) (L:ℝ) {T:ℝ→ℝ} (hm:Measurable T) :
    Measurable (fun z:ℝ×Rel n=>near n F L T z.1 z.2) := by
  unfold near densityPart warped perturb err shifted
  apply Measurable.mul
  · have hu : Continuous (fun z:ℝ×Rel n=>z.2.1):=continuous_fst.comp continuous_snd
    have hv (i:Fin n) : Continuous (fun z:ℝ×Rel n=>z.2.2 i):=(continuous_apply i).comp (continuous_snd.comp continuous_snd)
    have hp := continuous_finsetProd Finset.univ (f:=fun (i:Fin n) (z:ℝ×Rel n)=>rho (z.1+L⁻¹*z.2.2 i))
      (fun i _=>rho_cont.comp (continuous_fst.add (continuous_const.mul (hv i))))
    exact (((rho_cont.comp continuous_fst).mul (rho_cont.comp (continuous_fst.add (continuous_const.mul hu)))).mul hp).measurable
  · apply (graph_cont n hF).measurable.comp;fun_prop

lemma density_nonneg (n:ℕ) (L x:ℝ) (v:Rel n) : 0≤densityPart n L x v :=
  mul_nonneg (mul_nonneg (rho_lo _) (rho_lo _)) (Finset.prod_nonneg fun _ _=>rho_lo _)
def constRatio (n:ℕ) (C:ℝ) := exp (π*(2*C))^(2*n+1)
lemma near_bound (n:ℕ) {F:ℝ→ℝ} (hn:∀x,0≤F x) (hF:coherent F) (L:ℝ) (T:ℝ→ℝ) {C:ℝ}
    (H:∀x,|L*(T x-x)|≤C) (x:ℝ) (v:Rel n) :
    ‖near n F L T x v‖≤constRatio n C*(rho x*(sqrt 2^(n+1)*graph n F v)) := by
  have hE:0≤constRatio n C:=by unfold constRatio;positivity
  have hh:=graph_perturb n hn hF v (err L T x) (err L T (shifted L x v.1)) (fun i=>err L T (shifted L x (v.2 i))) (H x) (H _) (fun _=>H _)
  have hp:=density_nonneg n L x v
  have hb:=anchored_bound n hn L⁻¹ x v
  have Ha : anchored n F L⁻¹ x v=densityPart n L x v*graph n F v:=rfl
  rw [Ha,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (graph_nonneg n hn v))] at hb
  rw [near,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hp (graph_nonneg n hn _))]
  apply le_trans (mul_le_mul_of_nonneg_left hh hp)
  change _ ≤ constRatio n C*_
  calc
    _ = constRatio n C*(densityPart n L x v*graph n F v) := by unfold constRatio;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hE

lemma shift_lim {L:ℕ→ℝ} (hl:Tendsto L atTop atTop) (x t:ℝ) :
    Tendsto (fun j=>shifted (L j) x t) atTop (𝓝 x) := by
  have hi:Tendsto (fun j=>(L j)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hl
  simpa only [shifted,zero_mul,add_zero] using (tendsto_const_nhds (x:=x)).add (hi.mul_const t)

lemma warped_lim (n:ℕ) {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:LocalTransport L T) (hl:Tendsto L atTop atTop)
    (x:ℝ) (hx:0<rho x) (z:Rel n) : Tendsto (fun j=>warped n (L j) (T j) x z) atTop (𝓝 z) := by
  have a:=H.bulk x hx (fun _=>x) tendsto_const_nhds
  have errlim (s:ℝ) := H.bulk x hx (fun j=>shifted (L j) x s) (shift_lim hl x s)
  apply Tendsto.prodMk_nhds
  · simpa only [warped,perturb,err,sub_zero,add_zero] using (tendsto_const_nhds (x:=z.1)).add ((errlim z.1).sub a)
  · apply tendsto_pi_nhds.mpr;intro i
    simpa only [warped,perturb,err,sub_zero,add_zero] using (tendsto_const_nhds (x:=z.2 i)).add ((errlim (z.2 i)).sub a)

lemma near_lim (n:ℕ) {F:ℝ→ℝ} (hc:Continuous F) {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:LocalTransport L T) (hl:Tendsto L atTop atTop)
    (x:ℝ) (z:Rel n) : Tendsto (fun j=>near n F (L j) (T j) x z) atTop (𝓝 (rho x^(n+2)*graph n F z)) := by
  by_cases hx:rho x=0
  · simp [near,densityPart,hx]
  · have hd (s:ℝ):Tendsto (fun j=>rho (shifted (L j) x s)) atTop (𝓝 (rho x)):=rho_cont.continuousAt.tendsto.comp (shift_lim hl x s)
    have hprod:=tendsto_finsetProd Finset.univ (fun (i:Fin n) _=>hd (z.2 i))
    have hg:=(graph_cont n hc).continuousAt.tendsto.comp (warped_lim n H hl x (lt_of_le_of_ne (rho_lo x) (fun e=>hx e.symm)) z)
    have hh:=(((tendsto_const_nhds (x:=rho x)).mul (hd z.1)).mul hprod).mul hg
    have E : rho x*rho x*(∏_i:Fin n,rho x)=rho x^(n+2) :=by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_succ];ring
    rw [E] at hh;exact hh

lemma near_int (n:ℕ) {F:ℝ→ℝ} (hc:Continuous F) (hn:∀x,0≤F x) (hF:coherent F) (hi:Integrable (graph n F))
    {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:LocalTransport L T) (j:ℕ) :
    Integrable (fun z:ℝ×Rel n=>near n F (L j) (T j) z.1 z.2) := by
  obtain ⟨C,hC⟩:=H.global
  exact ((density_int.mul_prod (hi.const_mul (sqrt 2^(n+1)))).const_mul (constRatio n C)).mono'
    (near_meas n hc _ (H.measurable j)).aestronglyMeasurable (ae_of_all _ fun z=>near_bound n hn hF _ _ (hC j) z.1 z.2)

/-- Anchored graph DCT at its physical microscopic coordinate scale. -/
theorem transport_limit (n:ℕ) {F:ℝ→ℝ} (hc:Continuous F) (hn:∀x,0≤F x) (hF:coherent F) (hi:Integrable (graph n F))
    {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:LocalTransport L T) (hl:Tendsto L atTop atTop) :
    Tendsto (fun j=>∫z:ℝ×Rel n,near n F (L j) (T j) z.1 z.2) atTop
      (𝓝 ((∫x:ℝ,rho x^(n+2))*(∫v:Rel n,graph n F v))) := by
  obtain ⟨C,hC⟩:=H.global
  have hi' := (density_int.mul_prod (hi.const_mul (sqrt 2^(n+1)))).const_mul (constRatio n C)
  have hh:=tendsto_integral_of_dominated_convergence (fun z:ℝ×Rel n=>constRatio n C*(rho z.1*(sqrt 2^(n+1)*graph n F z.2)))
    (fun j=>(near_meas n hc (L j) (H.measurable j)).aestronglyMeasurable) hi'
    (fun j=>ae_of_all _ fun z=>near_bound n hn hF _ _ (hC j) z.1 z.2) (ae_of_all _ fun z=>near_lim n hc H hl z.1 z.2)
  rw [integral_prod_mul (μ:=volume) (ν:=volume) (fun x=>rho x^(n+2)) (graph n F)] at hh
  exact hh

def coord (n:ℕ) (L:ℝ) (T:ℝ→ℝ) (x:ℝ) (v:Rel n) : Rel n :=
  (L*(T v.1-T x),fun i=>L*(T (v.2 i)-T x))
def physicalT (n:ℕ) (F:ℝ→ℝ) (L:ℝ) (T:ℝ→ℝ) (x:ℝ) (v:Rel n) :=
  rho x*rho v.1*(∏i,rho (v.2 i))*graph n F (coord n L T x v)
def raw (n:ℕ) (F:ℝ→ℝ) (L:ℝ) (T:ℝ→ℝ) :=
  L^(n+1)*∫x:ℝ,∫v:Rel n,physicalT n F L T x v

lemma shifted_cancel {L:ℝ} (h:0<L) (x y:ℝ) : shifted L x (L*(y-x))=y := by
  unfold shifted;field_simp [h.ne'] <;> ring
lemma warped_cancel (n:ℕ) {L:ℝ} (hl:0<L) (T:ℝ→ℝ) (x:ℝ) (v:Rel n) :
    warped n L T x (L • (v-shift n x))=coord n L T x v := by
  have e (y:ℝ) : L*(y-x)+(err L T (shifted L x (L*(y-x)))-err L T x)=L*(T y-T x) := by
    rw [shifted_cancel hl];unfold err;ring
  exact Prod.ext (e _) (funext fun i=>e _)
lemma physical_eq_near (n:ℕ) (F:ℝ→ℝ) {L:ℝ} (hL:0<L) (T:ℝ→ℝ) (x:ℝ) (v:Rel n) :
    physicalT n F L T x v=near n F L T x (L • (v-shift n x)) := by
  rw [near,warped_cancel n hL];unfold densityPart physicalT
  change _=rho x*rho (shifted L x (L*(v.1-x)))*(∏i,rho (shifted L x (L*(v.2 i-x))))*_
  simp only [shifted_cancel hL]

lemma raw_near (n:ℕ) {F:ℝ→ℝ} (hc:Continuous F) (hn:∀x,0≤F x) (hF:coherent F) (hi:Integrable (graph n F))
    {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:LocalTransport L T) (j:ℕ) :
    raw n F (L j) (T j)=∫z:ℝ×Rel n,near n F (L j) (T j) z.1 z.2 := by
  letI : (volume:Measure (Fin n→ℝ)).IsAddHaarMeasure:=MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  letI : (volume:Measure (Rel n)).IsAddHaarMeasure:=by change ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))).IsAddHaarMeasure;infer_instance
  have rank : Module.finrank ℝ (Rel n)=n+1 :=by simp [M2PlanarGraph.Rel,Module.finrank_prod,Module.finrank_pi,Nat.add_comm]
  have fiber (x:ℝ) : (∫v:Rel n,physicalT n F (L j) (T j) x v)=((L j)^(n+1))⁻¹*∫v:Rel n,near n F (L j) (T j) x v := by
    simp_rw [physical_eq_near n F (H.positive j)]
    calc
      _ = ∫v:Rel n,near n F (L j) (T j) x ((L j) • v) :=
        integral_sub_right_eq_self (fun v:Rel n=>near n F (L j) (T j) x ((L j) • v)) (shift n x)
      _ = _ := by simpa only [rank,smul_eq_mul] using
        (Measure.integral_comp_smul_of_nonneg volume (near n F (L j) (T j) x) (L j) (hR:=(H.positive j).le))
  have joint : (∫ z:ℝ×Rel n,near n F (L j) (T j) z.1 z.2)=∫x:ℝ,∫v:Rel n,near n F (L j) (T j) x v := integral_prod _ (near_int n hc hn hF hi H j)
  unfold raw;simp_rw [fiber];rw [integral_const_mul,joint]
  field_simp [(H.positive j).ne']

lemma raw_limit (n:ℕ) {F:ℝ→ℝ} (hc:Continuous F) (hn:∀x,0≤F x) (hF:coherent F) (hi:Integrable (graph n F))
    {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:LocalTransport L T) (hl:Tendsto L atTop atTop) :
    Tendsto (fun j=>raw n F (L j) (T j)) atTop (𝓝 ((∫x:ℝ,rho x^(n+2))*(∫v:Rel n,graph n F v))) :=
  (transport_limit n hc hn hF hi H hl).congr fun j=>(raw_near n hc hn hF hi H j).symm

def tentMeasure : Measure ℝ := volume.withDensity (fun x=>ENNReal.ofReal (rho x))
lemma tent_integral (f:ℝ→ℝ) : (∫x,f x ∂tentMeasure)=∫x,rho x*f x := by
  have h:=integral_withDensity_eq_integral_toReal_smul (μ:=volume) (f:=fun x=>ENNReal.ofReal (rho x)) (ENNReal.measurable_ofReal.comp rho_cont.measurable)
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) f
  simpa only [tentMeasure,ENNReal.toReal_ofReal (rho_lo _),smul_eq_mul] using h
lemma tent_is_probability : IsProbabilityMeasure tentMeasure := by
  constructor
  have h:=tent_integral (fun _=>1);simp [density_mass] at h
  have ht:tentMeasure univ ≠ ∞ := by
    intro bad;simp [Measure.real, bad,ENNReal.toReal_top] at h
  simpa [Measure.real,ENNReal.ofReal_toReal ht] using congrArg ENNReal.ofReal h

/-- A one-dimensional pushforward law. No multi-index observable appears in
these inputs. -/
structure Spectrum (X : ∀j:ℕ,Fin (j+1)→ℝ) (L : ℕ→ℝ) (T : ℕ→ℝ→ℝ) extends LocalTransport L T : Prop where
  law : ∀j,Measure.map (T j) tentMeasure=(M2Nonplanar.empirical (X j) : Measure ℝ)

lemma quadrature {X : ∀j:ℕ,Fin (j+1)→ℝ} {L : ℕ→ℝ} {T : ℕ→ℝ→ℝ} (H:Spectrum X L T)
    (j:ℕ) (f:ℝ→ℝ) (hm:Measurable f) :
    (∫x:ℝ,rho x*f (T j x))=(M2Nonplanar.R j)⁻¹*∑i,f (X j i) := by
  rw [←tent_integral (fun x=>f (T j x)),←integral_map (H.measurable j).aemeasurable hm.aestronglyMeasurable,H.law]
  rw [M2Nonplanar.empirical,ProbabilityMeasure.toMeasure_map,integral_map (measurable_of_finite _).aemeasurable hm.aestronglyMeasurable]
  exact M2Nonplanar.uniform_integral _

def edge (L a b u:ℝ) := K (L*(u-a))*K (L*(u-b))
lemma edge_meas (L:ℝ) : Measurable (fun z:ℝ×ℝ×ℝ=>edge L z.1 z.2.1 z.2.2) := by
  unfold edge;apply Measurable.mul <;> apply K_cont.measurable.comp <;> fun_prop

def relDensity (n:ℕ) (v:Rel n) :=rho v.1*∏i,rho (v.2 i)
lemma relD_nonneg (n:ℕ) (v:Rel n) : 0≤relDensity n v := mul_nonneg (rho_lo _) (Finset.prod_nonneg fun _ _=>rho_lo _)
lemma relD_int (n:ℕ) : Integrable (relDensity n) :=
  density_int.mul_prod (Integrable.fintype_prod (f:=fun (_:Fin n) x=>rho x) (μ:=fun _=>volume) fun _=>density_int)
lemma fiber_int (n:ℕ) {F:ℝ→ℝ} (h:Continuous F) {M:ℝ} (hb:∀z,|graph n F z|≤M)
    (L:ℝ) {T:ℝ→ℝ} (hm:Measurable T) (x:ℝ) : Integrable (physicalT n F L T x) := by
  have hg:Measurable (fun v:Rel n=>graph n F (coord n L T x v)) := by
    apply (graph_cont n h).measurable.comp;unfold coord;fun_prop
  have eq : physicalT n F L T x=fun v=>rho x*relDensity n v*graph n F (coord n L T x v) := by
    funext v;unfold physicalT relDensity;ring
  rw [eq];apply ((relD_int n).const_mul (rho x*M)).mono' (((relD_int n).aestronglyMeasurable.const_mul (rho x)).mul hg.aestronglyMeasurable)
  apply ae_of_all;intro v
  change ‖rho x*relDensity n v*graph n F (coord n L T x v)‖≤(rho x*M)*relDensity n v
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rho_lo x),abs_of_nonneg (relD_nonneg n v)]
  calc
    _ ≤ rho x*relDensity n v*M := mul_le_mul_of_nonneg_left (hb _) (mul_nonneg (rho_lo _) (relD_nonneg n v))
    _ = _ := by ring

lemma at_pair (n:ℕ) (F:ℝ→ℝ) (L:ℝ) (T:ℝ→ℝ) (x y:ℝ) :
    (∫w:Fin n→ℝ,physicalT n F L T x (y,w))=
    (rho x*rho y*F (L*(T y-T x)))*(∫u:ℝ,rho u*edge L (T x) (T y) (T u))^n := by
  have eq (w:Fin n→ℝ) : physicalT n F L T x (y,w)=
      (rho x*rho y*F (L*(T y-T x)))*(∏i,rho (w i)*edge L (T x) (T y) (T (w i))) := by
    simp only [physicalT,coord,graph,edge,Finset.prod_mul_distrib]
    simp_rw [show ∀i,L*(T (w i)-T x)-L*(T y-T x)=L*(T (w i)-T y) by intro;ring]
    ring
  simp_rw [eq];rw [integral_const_mul,integral_fintype_prod_volume_eq_pow (ι:=Fin n) (fun u=>rho u*edge L (T x) (T y) (T u)),Fintype.card_fin]

def doubleFinite (n:ℕ) (F:ℝ→ℝ) {I:Type*} [Fintype I] (L:ℝ) (X:I→ℝ) :=
  ∑a,∑b,F (L*(X b-X a))*(∑z,edge L (X a) (X b) (X z))^n



lemma graph_bound_square (z:Rel 2) : |graph 2 1 z|≤1 := by
  rw [abs_of_nonneg (graph_nonneg 2 (F:=1) (fun _=>zero_le_one) z)]
  change 1*∏i,K (z.2 i)*K (z.2 i-z.1)≤1;rw [one_mul]
  apply Finset.prod_le_one₀ (fun _ _=>mul_nonneg (K_pos _).le (K_pos _).le)
  intro i _;simpa using mul_le_mul (K_le (z.2 i)) (K_le (z.2 i-z.1)) (K_pos _).le zero_le_one

lemma pair_bound (x y:ℝ) : cosh (π*x)*(K y*K (y-x))≤2 := by
  have h : cosh (π*x) ≤ 2*cosh (π*y)*cosh (π*(y-x)) := by
    have H:=cosh_pos (π*y+π*(y-x));rw [cosh_add] at H
    rw [show π*x=π*y-π*(y-x) by ring,cosh_sub]
    linarith
  unfold K;field_simp [(cosh_pos _).ne'];linarith
lemma graph_bound_triangle (z:Rel 3) : |graph 3 (fun x=>cosh (π*x)) z|≤2 := by
  rw [abs_of_nonneg (graph_nonneg 3 (fun x=>(cosh_pos (π*x)).le) z)]
  unfold graph;rw [Fin.prod_univ_succ]
  have hr : (∏i:Fin 2,K (z.2 i.succ)*K (z.2 i.succ-z.1))≤1 := by
    apply Finset.prod_le_one₀ (fun _ _=>mul_nonneg (K_pos _).le (K_pos _).le)
    intro i _;simpa using mul_le_mul (K_le (z.2 i.succ)) (K_le (z.2 i.succ-z.1)) (K_pos _).le zero_le_one
  rw [←mul_assoc];exact (mul_le_mul_of_nonneg_right (pair_bound z.1 (z.2 0)) (Finset.prod_nonneg fun _ _=>mul_nonneg (K_pos _).le (K_pos _).le)).trans (by linarith)

def packed (n:ℕ) (F:ℝ→ℝ) {I:Type*} (L:ℝ) (X:I→ℝ) (g:Fin (n+2)→I) :=
  F (L*(X (g 1)-X (g 0)))*∏i:Fin n,edge L (X (g 0)) (X (g 1)) (X (g i.succ.succ))

lemma pack_sum (n:ℕ) (F:ℝ→ℝ) {I:Type*} [Fintype I] (L:ℝ) (X:I→ℝ) :
    (∑g:Fin (n+2)→I,packed n F L X g)=doubleFinite n F L X := by
  classical
  unfold doubleFinite;rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2)=>I)) (packed n F L X),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro a _
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1)=>I)),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro b _
  change (∑g:Fin n→I,F (L*(X b-X a))*(∏i:Fin n,edge L (X a) (X b) (X (g i))))=_
  rw [←Finset.mul_sum,←Fintype.prod_sum (fun (_:Fin n) (k:I)=>edge L (X a) (X b) (X k))];simp

lemma exact_finite_planes {I:Type*} [Fintype I] [DecidableEq I] (L:ℝ) (X:I→ℝ) (t0 t1 t2:ℝ) :
    planarSum (n:=8) 2 4 (fun i=>L*X i) (timeAt t0 t1 0)=4*doubleFinite 2 1 L X ∧
    planarSum (n:=12) 3 5 (fun i=>L*X i) (timeAt t0 t1 t2)=64*doubleFinite 3 (fun x=>cosh (π*x)) L X := by
  obtain ⟨a,b⟩:=all_planar_matrix_sums (fun i=>L*X i) t0 t1 t2
  constructor
  · rw [a,←pack_sum];apply congrArg (4*·);apply Finset.sum_congr rfl;intro g _
    norm_num [doubleEdges,packed,edge,Fin.prod_univ_succ,mul_sub]
  · rw [b,←pack_sum];apply congrArg (64*·);apply Finset.sum_congr rfl;intro g _
    rw [show π*(L*X (g 0)-L*X (g 1))= -(π*(L*(X (g 1)-X (g 0)))) by ring,cosh_neg]
    norm_num [doubleEdges,packed,edge,Fin.prod_univ_succ,mul_sub]
set_option maxHeartbeats 600000 in
lemma raw_discrete (n:ℕ) {F:ℝ→ℝ} (hc:Continuous F) {M:ℝ} (hb:∀z,|graph n F z|≤M)
    {X:∀j:ℕ,Fin (j+1)→ℝ} {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:Spectrum X L T) (j:ℕ) :
    raw n F (L j) (T j)=(L j)^(n+1)*((M2Nonplanar.R j)⁻¹)^(n+2)*doubleFinite n F (L j) (X j) := by
  let L':=L j
  let x':=X j
  let b:=(M2Nonplanar.R j)⁻¹
  let score (x y:ℝ) := F (L'*(y-x))*(b*∑ k,edge L' x y (x' k))^n
  have meas (g h u : ℝ→ℝ) (hg:Measurable g) (hh:Measurable h) (hu:Measurable u) :
      Measurable (fun v=>edge L' (g v) (h v) (u v)) :=
    (K_cont.measurable.comp (measurable_const.mul (hu.sub hg))).mul (K_cont.measurable.comp (measurable_const.mul (hu.sub hh)))
  have sm (g h:ℝ→ℝ) (hg:Measurable g) (hh:Measurable h) : Measurable (fun v=>score (g v) (h v)) := by
    unfold score;apply (hc.measurable.comp (measurable_const.mul (hh.sub hg))).mul
    apply Measurable.pow_const;apply measurable_const.mul
    exact Finset.measurable_fun_sum (f:=fun (k:Fin (j+1)) (v:ℝ)=>edge L' (g v) (h v) (x' k)) Finset.univ (fun k _=>meas g h (fun _=>x' k) hg hh measurable_const)
  have inner (x y:ℝ) : (∫u:ℝ,rho u*edge L' x y (T j u))=b*∑ k,edge L' x y (x' k) :=
    quadrature H j _ (meas _ _ _ measurable_const measurable_const measurable_id)
  have fiber (x:ℝ) : (∫v:Rel n,physicalT n F L' (T j) x v)=rho x*(b*∑i,score (T j x) (x' i)) := by
    have hh: (∫v:Rel n,physicalT n F L' (T j) x v)=∫y:ℝ,∫w:Fin n→ℝ,physicalT n F L' (T j) x (y,w) :=
      integral_prod _ (fiber_int n hc hb _ (H.measurable j) x)
    rw [hh];simp_rw [at_pair,inner]
    have e (y:ℝ) : (rho x*rho y*F (L'*(T j y-T j x)))*(b*∑k,edge L' (T j x) (T j y) (x' k))^n=
      rho x*(rho y*score (T j x) (T j y)) := by unfold score;ring
    simp_rw [e];rw [integral_const_mul];apply congrArg (rho x*·)
    exact quadrature H j (fun y=>score (T j x) y) (sm (fun _=>T j x) id measurable_const measurable_id)
  let outerTest (x:ℝ):=b*∑i,score x (x' i)
  have ms : Measurable (fun x:ℝ=>∑i:Fin (j+1),score x (x' i)) :=
    Finset.measurable_fun_sum (f:=fun (k:Fin (j+1)) (x:ℝ)=>score x (x' k)) Finset.univ (fun k _=>sm id (fun _=>x' k) measurable_id measurable_const)
  have mo : Measurable outerTest := ms.const_mul b
  have outer:=quadrature H j outerTest mo
  change (∫x:ℝ,rho x*(b*∑i,score (T j x) (x' i)))=b*∑a,b*∑i,score (x' a) (x' i) at outer
  unfold raw;change L'^(n+1)*(∫x:ℝ,∫v:Rel n,physicalT n F L' (T j) x v)=_
  simp_rw [fiber];rw [outer]
  change _=L'^(n+1)*b^(n+2)*doubleFinite n F L' x'
  unfold score doubleFinite;simp_rw [mul_pow]
  simp only [Finset.mul_sum,pow_succ];apply Finset.sum_congr rfl;intro a _
  apply Finset.sum_congr rfl;intro y _;ring

def tentLaw : ProbabilityMeasure ℝ := ⟨tentMeasure,tent_is_probability⟩
instance : NullSingletonClass (tentLaw:Measure ℝ) := by
  change NullSingletonClass (volume.withDensity _);infer_instance
lemma transport_id {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:LocalTransport L T) (hl:Tendsto L atTop atTop) (x:ℝ) :
    Tendsto (fun j=>T j x) atTop (𝓝 x) := by
  obtain ⟨C,HC⟩:=H.global
  have hlim : Tendsto (fun j=>C/L j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  have habs:=squeeze_zero (fun j=>abs_nonneg (T j x-x)) (fun j=>(le_div_iff₀ (H.positive j)).mpr (by
    have h:=HC j x;rw [abs_mul,abs_of_pos (H.positive j)] at h;simpa [mul_comm] using h)) hlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact habs

/-- Weak convergence needed for omitted Wick sectors follows from the same
single-coordinate transport. It is not assumed a second time. -/
theorem weak_of_transport {X:∀j:ℕ,Fin (j+1)→ℝ} {L:ℕ→ℝ} {T:ℕ→ℝ→ℝ} (H:Spectrum X L T)
    (hl:Tendsto L atTop atTop) : Tendsto (fun j=>M2Nonplanar.empirical (X j)) atTop (𝓝 tentLaw) := by
  letI : IsProbabilityMeasure tentMeasure:=tent_is_probability
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr;intro f
  have hh:=tendsto_integral_of_dominated_convergence (μ:=tentMeasure) (fun _ : ℝ=>‖f‖)
    (F:=fun j x=>f (T j x)) (fun j=>(f.continuous.measurable.comp (H.measurable j)).aestronglyMeasurable)
    (integrable_const _) (fun j=>ae_of_all _ fun x=>f.norm_coe_le_norm (T j x))
    (f:=fun x=>f x) (ae_of_all _ fun x=>f.continuous.continuousAt.tendsto.comp (transport_id H.toLocalTransport hl x))
  exact hh.congr fun j=>by rw [←H.law j,integral_map (H.measurable j).aemeasurable f.continuous.aestronglyMeasurable]

def scale (n:ℕ) := sqrt (M2Nonplanar.R n)
lemma scale_pos (n:ℕ) : 0<scale n:=sqrt_pos.mpr (M2Nonplanar.R_pos n)
lemma scale_large : Tendsto scale atTop atTop := Real.tendsto_sqrt_atTop.comp M2Nonplanar.rank_atTop
lemma norm4 (j:ℕ) : scale j^3*(M2Nonplanar.R j)⁻¹^4 = (M2Nonplanar.R j^2*sqrt (M2Nonplanar.R j))⁻¹ := by
  have e (q r:ℝ) (hq:q≠0) (h:q^2=r) : q^3*r⁻¹^4=(r^2*q)⁻¹ := by subst r;field_simp [hq] <;> ring
  exact e _ _ (scale_pos j).ne' (sq_sqrt (M2Nonplanar.R_pos j).le)
lemma norm5 (j:ℕ) : scale j^4*(M2Nonplanar.R j)⁻¹^5 = (M2Nonplanar.R j^3)⁻¹ := by
  let r:=M2Nonplanar.R j;have hs : (sqrt r)^2=r:=sq_sqrt (M2Nonplanar.R_pos j).le
  change (sqrt r)^4*r⁻¹^5=(r^3)⁻¹;rw [show (sqrt r)^4=((sqrt r)^2)^2 by ring,hs]
  field_simp [(M2Nonplanar.R_pos j).ne']

def allWick (m:ℕ) [NeZero (4*m)] {I:Type*} [Fintype I] [DecidableEq I] (σ:I→ℝ) (t:ℕ→ℝ) :=
  ((diagrams m).map fun p=>matrixSum (n:=4*m) p σ t).sum
lemma split_diagrams (d:List Diagram) (n f:ℕ) (T:Diagram→ℝ) :
    (d.map T).sum=((d.filter fun p=>faces n p=f).map T).sum+((d.filter fun p=>faces n p != f).map T).sum := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    by_cases he:faces n x=f <;> simp [he,ih] <;> ring
lemma all_add (m f:ℕ) [NeZero (4*m)] {I:Type*} [Fintype I] [DecidableEq I] (σ:I→ℝ) (t:ℕ→ℝ) :
  allWick m σ t=planarSum (n:=4*m) m f σ t+M2Nonplanar.omittedSum (m:=m) f σ t := split_diagrams _ _ _ _

def finiteB (X:∀j:ℕ,Fin (j+1)→ℝ) (a b:ℝ) (j:ℕ) :=
  allWick 2 (fun i=>scale j*X j i) (timeAt a b 0)/(M2Nonplanar.R j^2*scale j)/(8*π)^4
def finiteC (X:∀j:ℕ,Fin (j+1)→ℝ) (a b c:ℝ) (j:ℕ) :=
  allWick 3 (fun i=>scale j*X j i) (timeAt a b c)/M2Nonplanar.R j^3/(8*π)^6

theorem finite_limits {X:∀j:ℕ,Fin (j+1)→ℝ} {T:ℕ→ℝ→ℝ} (H:Spectrum X scale T) (a b c:ℝ) :
    Tendsto (finiteB X a b) atTop (𝓝 bconst) ∧ Tendsto (finiteC X a b c) atTop (𝓝 cconst) := by
  have hB:=raw_limit 2 (F:=1) continuous_const (fun _=>zero_le_one) coherent_one four_cycle.1 H.toLocalTransport scale_large
  have hC:=raw_limit 3 (F:=fun u=>cosh (π*u)) (by fun_prop) (fun _=>(cosh_pos _).le) coherent_cosh three_double_edges.1 H.toLocalTransport scale_large
  rw [four_cycle.2,profile_moment (2+2) (by decide)] at hB
  rw [three_double_edges.2,profile_moment (3+2) (by decide)] at hC
  have omittedB:=M2Nonplanar.nonplanar_two (fun j i=>scale j*X j i) (timeAt a b 0)
  have omittedC:=M2Nonplanar.nonplanar_three X (weak_of_transport H scale_large) scale_large (timeAt a b c)
  have beq : (4*((sqrt 2^(2+2+1)/(((2+2:ℕ):ℝ)+1))*(4/(3*π)))+0)/(8*π)^4=bconst := by
    norm_num [bconst,M2LocalizedThree.sqrtTwo5];ring
  have ceq : (64*((sqrt 2^(3+2+1)/(((3+2:ℕ):ℝ)+1))*(4/π^2))+0)/(8*π)^6=cconst := by
    norm_num [cconst,show sqrt 2^6=(2:ℝ)^3 from M2LocalizedThree.sqrtTwoEven 3];ring
  constructor
  · have h:=((hB.const_mul 4).add omittedB).div_const ((8*π)^4)
    rw [beq] at h;apply h.congr;intro j
    change (4*raw 2 1 (scale j) (T j)+_)/_=_
    have rd:=raw_discrete 2 (F:=1) continuous_const graph_bound_square H j
    change raw 2 1 (scale j) (T j)=scale j^3*(M2Nonplanar.R j)⁻¹^4*_ at rd
    rw [norm4] at rd
    unfold finiteB;rw [all_add 2 4,(exact_finite_planes (scale j) (X j) a b c).1,rd];unfold scale;ring
  · have h:=((hC.const_mul 64).add omittedC).div_const ((8*π)^6)
    rw [ceq] at h;apply h.congr;intro j
    change (64*raw 3 (fun u=>cosh (π*u)) (scale j) (T j)+_)/_=_
    have rd:=raw_discrete 3 (F:=fun u=>cosh (π*u)) (by fun_prop) graph_bound_triangle H j
    change raw 3 (fun u=>cosh (π*u)) (scale j) (T j)=scale j^4*(M2Nonplanar.R j)⁻¹^5*_ at rd
    rw [norm5] at rd
    unfold finiteC;rw [all_add 3 5,(exact_finite_planes (scale j) (X j) a b c).2,rd];ring

/-- The independently evaluated normalized *full microscopic Wick sum at fixed
eigenvalues* for every configuration sequence satisfying the one-body transport
law, with all genera included. The ABJM ensemble itself is not implicitly
identified with a deterministic quantile sequence. -/
theorem complete_word_ratio {X:∀j:ℕ,Fin (j+1)→ℝ} {T:ℕ→ℝ→ℝ} (H:Spectrum X scale T) (a b c:ℝ) :
    Tendsto (fun j=>(finiteC X a b c j)^2/(finiteB X a b j)^3) atTop (𝓝 (750/(π*sqrt 2))) := by
  obtain ⟨hb,hc⟩:=finite_limits H a b c
  have nz:bconst^3≠0:=by unfold bconst;positivity
  have h:=(hc.pow 2).div (hb.pow 3) nz
  have constEq:cconst^2/bconst^3=750/(π*sqrt 2):= by
    have B:=M2PlanarGraph.B_limit;have C:=M2PlanarGraph.C_limit
    exact tendsto_nhds_unique ((C.pow 2).div (B.pow 3) nz) M2PlanarGraph.ratio_limit
  rw [constEq] at h
  exact h.congr (fun _=>rfl)
end
#print axioms complete_word_ratio
#print axioms weak_of_transport
end AdS4CFT3.M2PlanarTransfer
