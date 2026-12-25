import AdS4CFT3.StripEdgeGrand
/-! # The Laplace/generating functional and void probabilities
The limiting random finite configuration is a Poisson point process of
intensity λe⁻ʸ 1(y>0)dy. The marked-law theorem already treats arbitrary
bounded measurable functions of the configuration and its count. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Grand
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def marks (g:ℝ→ℝ):Test:=fun _ y=>∏i,g (y i)
def ave (g:ℝ→ℝ):=∫s:ℝ,g s*expo s
lemma marks_meas {g:ℝ→ℝ} (hg:Measurable g) (n:ℕ):Measurable (marks g n):=
  Finset.measurable_fun_prod _ (fun i _=>hg.comp (measurable_pi_apply i))
lemma marks_bound {g:ℝ→ℝ} (hb:∀s,|g s|≤1) (n:ℕ) (y:Vec n):|marks g n y|≤1:=by
  unfold marks;rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _=>abs_nonneg _) (fun _ _=>hb _)
lemma marks_moment (g:ℝ→ℝ) (n:ℕ):moment n (marks g n)=ave g^n:=by
  have he(y:Vec n):marks g n y*limitD y=∏i,g (y i)*expo (y i):=by simp only [marks,limitD,Finset.prod_mul_distrib]
  unfold moment; simp_rw [he];rw [integral_fintype_prod_volume_eq_pow (ι:=Fin n) (fun s:ℝ=>g s*expo s),Fintype.card_fin];rfl
theorem point_process {k:ℕ} (hk:0<k) (m:ℝ) {z:ℝ} (hz:0≤z) (g:ℝ→ℝ)
    (hg:Measurable g) (hb:∀s,|g s|≤1):
    Tendsto (fun T=>expct k m z T (marks g)) atTop (𝓝 (exp (intensity k m z*(ave g-1)))):=by
  let l:=intensity k m z
  have hel(n:ℕ):(exp (-l)*power l n)*moment n (marks g n)=exp (-l)*power (l*ave g) n:=by
    rw [marks_moment];unfold power;rw [mul_pow];ring
  have H:=marked_limit hk m hz (marks g) (marks_meas hg) (marks_bound hb)
  change Tendsto _ _ (𝓝 (∑'n:ℕ,(exp (-l)*power l n)*moment n (marks g n))) at H
  simp_rw [hel,tsum_mul_left,series,←exp_add] at H
  simpa only [show -l+l*ave g=l*(ave g-1) by ring] using H
def avoid (E:Set ℝ):Test:=by
  classical
  exact fun _ y=>if ∀i,y i∉E then 1 else 0
def expoContent (E:Set ℝ):=∫s in E,expo s
lemma avoid_eq (E:Set ℝ):avoid E=marks (Eᶜ.indicator (fun _=>1)):=by
  classical
  funext n y;unfold marks avoid
  split_ifs with h
  · symm;exact Finset.prod_eq_one fun i _=>indicator_of_mem (show y i∈Eᶜ from h i) _
  · push_neg at h;obtain ⟨i,hi⟩:=h;symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (show y i∉Eᶜ from not_not.mpr hi) _)
lemma void_ave {E:Set ℝ} (hE:MeasurableSet E):ave (Eᶜ.indicator (fun _=>1))=1-expoContent E:=by
  have he(s:ℝ):Eᶜ.indicator (fun _=>(1:ℝ)) s*expo s=Eᶜ.indicator expo s:=by
    by_cases h:s∈Eᶜ <;> simp [h]
  unfold ave expoContent;simp_rw [he];rw [integral_indicator hE.compl]
  linarith only [integral_add_compl hE expo_int,expo_mass]
theorem void_probability {k:ℕ} (hk:0<k) (m:ℝ) {z:ℝ} (hz:0≤z) {E:Set ℝ} (hE:MeasurableSet E):
    Tendsto (fun T=>expct k m z T (avoid E)) atTop (𝓝 (exp (-(intensity k m z)*expoContent E))):=by
  have hb(s:ℝ):|Eᶜ.indicator (fun _=>(1:ℝ)) s|≤1:=by by_cases h:s∈Eᶜ <;> simp [h]
  have H:=point_process hk m hz _ (measurable_const.indicator hE.compl) hb
  rw [void_ave hE,←avoid_eq,show intensity k m z*(1-expoContent E-1)= -(intensity k m z)*expoContent E by ring] at H
  exact H
theorem maximum_cdf {k:ℕ} (hk:0<k) (m:ℝ) {z b:ℝ} (hz:0≤z) (hb:0≤b):
    Tendsto (fun T=>expct k m z T (avoid (Ioi b))) atTop (𝓝 (exp (-(intensity k m z)*exp (-b)))):=by
  have he:expoContent (Ioi b)=exp (-b):=by
    unfold expoContent
    have h:(∫s:ℝ in Ioi b,expo s)=∫s:ℝ in Ioi b,exp (-s):=by
      apply setIntegral_congr_fun measurableSet_Ioi;intro s hs
      exact indicator_of_mem (show s∈Ioi (0:ℝ) from hb.trans_lt hs) _
    rw [h,integral_exp_neg_Ioi]
  simpa only [he] using void_probability hk m hz (E:=Ioi b) measurableSet_Ioi
end AdS4CFT3.MassGas.Edge.Grand
