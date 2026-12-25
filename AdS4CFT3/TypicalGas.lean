import AdS4CFT3.ModeConcentration

/-! # A varying-rank typical filter with super-polynomially small exceptional sets
Convergence in this filter transfers to expectations for all polynomially bounded
continuous observables. No single ambient probability space, or coupling of the
different ranks, is assumed. -/
noncomputable section
namespace AdS4CFT3.MassGas.Spectral
open AdS4CFT3.MassGas Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

abbrev Config := (n:ℕ) × Vec n
def Rapid (k:ℕ) (s:(n:ℕ)→Set (Vec n)) : Prop :=
  ∀d:ℕ,Tendsto (fun n:ℕ=>(n:ℝ)^d*(ensemble k n).real (s n)) atTop (𝓝 0)
lemma rapid_empty (k:ℕ) : Rapid k (fun _=>∅) := fun d=>by simp
lemma rapid_mono {k:ℕ} (hk:0<k) {S T:(n:ℕ)→Set (Vec n)} (hT:Rapid k T)
    (h:∀ᶠ n:ℕ in atTop,S n⊆T n) : Rapid k S := by
  intro d;apply squeeze_zero' (Eventually.of_forall fun n=>mul_nonneg (by positivity) measureReal_nonneg) _ (hT d)
  filter_upwards [h] with n hn;have := probability hk n
  exact mul_le_mul_of_nonneg_left (measureReal_mono hn) (by positivity)
lemma rapid_union {k:ℕ} (hk:0<k) {S T:(n:ℕ)→Set (Vec n)} (hS:Rapid k S) (hT:Rapid k T) :
    Rapid k (fun n=>S n∪T n) := by
  intro d
  have H : Tendsto (fun n:ℕ=>(n:ℝ)^d*(ensemble k n).real (S n)+(n:ℝ)^d*(ensemble k n).real (T n)) atTop (𝓝 0) := by
    simpa using (hS d).add (hT d)
  apply squeeze_zero' (Eventually.of_forall fun n=>mul_nonneg (by positivity) measureReal_nonneg) _ H
  apply Eventually.of_forall;intro n;rw [←mul_add];exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (by positivity)

def typical (k:ℕ) (hk:0<k) : Filter Config where
  sets := {S| Rapid k (fun n=>{p:Vec n|(⟨n,p⟩:Config)∉S})}
  univ_sets := by simpa using rapid_empty k
  sets_of_superset := fun hsub h=>rapid_mono hk hsub (.of_forall fun _ _ h' hs=>h' (h hs))
  inter_sets := fun hx hy=>rapid_mono hk (rapid_union hk hx hy) (.of_forall fun n p hp=>by
    change ¬(_∈_∧_∈_) at hp;exact not_and_or.mp hp)

lemma rank_tendsto {k:ℕ} (hk:0<k) : Tendsto (fun x:Config=>x.1) (typical k hk) atTop := by
  apply tendsto_atTop.2;intro i
  change Rapid k (fun n=>{p:Vec n|¬i≤n})
  exact rapid_mono hk (rapid_empty k) (by filter_upwards [eventually_ge_atTop i] with n hn;intros p hp;exact hp hn)
lemma nat_le_size {n:ℕ} (hn:0<n) : (n:ℝ)≤Tilt.size n := by
  have hr:1≤sqrt (n:ℝ) := (Real.one_le_sqrt).2 (by exact_mod_cast hn)
  unfold Tilt.size;exact le_mul_of_one_le_right (Nat.cast_nonneg _) hr
lemma rapid_exp {k:ℕ} {S:(n:ℕ)→Set (Vec n)} {b:ℝ} (hb:0<b)
    (H:∀ᶠ n:ℕ in atTop,(ensemble k n).real (S n)≤2*exp (-b*Tilt.size n)) : Rapid k S := by
  intro d
  have ht:Tendsto (fun n:ℕ=>b*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hb
  have lim:=((tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp ht).const_mul ((2:ℝ)/b^d)
  have lim' : Tendsto (fun n:ℕ=> (n:ℝ)^d*(2*exp (-(b*(n:ℝ))))) atTop (𝓝 0) := by
    rw [mul_zero] at lim;apply lim.congr;intro n;dsimp;rw [mul_pow];field_simp [hb.ne']
  apply squeeze_zero' (.of_forall fun n=>mul_nonneg (by positivity) measureReal_nonneg) _ lim'
  filter_upwards [H,eventually_gt_atTop (0:ℕ)] with n hn hpos
  apply mul_le_mul_of_nonneg_left _ (by positivity);apply hn.trans;gcongr
  nlinarith only [mul_le_mul_of_nonneg_left (nat_le_size hpos) hb.le]

theorem typical_mode {k:ℕ} (hk:0<k) (l:ℕ) :
    Tendsto (fun x:Config=>scaledMode k l x.2) (typical k hk) (𝓝 (v k l)) := by
  apply Metric.tendsto_nhds.mpr;intro δ hd
  obtain ⟨b,hb,h⟩:=concentration hk l hd
  change Rapid k (fun n=>{p:Vec n|¬dist (scaledMode k l p) (v k l)<δ})
  simpa only [Real.dist_eq,not_lt] using rapid_exp hb h

/-- Uniformly polynomial majorants transfer a typical limit to an actual integral. -/
theorem expectation {k:ℕ} (hk:0<k) (F:(n:ℕ)→Vec n→ℝ) (a:ℝ) (hc:∀n,Measurable (F n))
    (hT:Tendsto (fun z:Config=>F z.1 z.2) (typical k hk) (𝓝 a))
    {C:ℝ} {d:ℕ} (hB:∀ᶠ n:ℕ in atTop,∀x,|F n x-a|≤C*(n:ℝ)^d) :
    Tendsto (fun n=>∫x,F n x ∂ensemble k n) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr;intro ε he
  let δ:=ε/2;have hd:0<δ:=half_pos he
  let B (n:ℕ):Set (Vec n):={x|δ≤|F n x-a|}
  have htyp:=Metric.tendsto_nhds.mp hT δ hd
  change Rapid k (fun n=>{x:Vec n|¬dist (F n x) a<δ}) at htyp
  have hR:Rapid k B := by simpa only [Real.dist_eq,not_lt,B] using htyp
  have H:=((hR d).const_mul C).eventually (Iio_mem_nhds (show C*0<δ by simpa using hd))
  filter_upwards [hB,H] with n hbound hn
  have := probability hk n;let μ:=ensemble k n
  have hm:MeasurableSet (B n):=measurableSet_le measurable_const (continuous_abs.measurable.comp ((hc n).sub_const a))
  have hA:Integrable (fun x=>F n x-a) μ := (integrable_const (μ:=μ) (C*n^d)).mono' ((hc n).sub_const a).aestronglyMeasurable (.of_forall hbound)
  have hI:Integrable (F n) μ := by
    convert hA.add (integrable_const (μ:=μ) a) using 1;ext x;dsimp;ring
  have hpoint (x:Vec n) : |F n x-a|≤δ+(B n).indicator (fun _=>C*n^d) x := by
    by_cases hx:x∈B n
    · rw [indicator_of_mem hx];linarith [hbound x]
    · rw [indicator_of_notMem hx,add_zero];exact le_of_lt (lt_of_not_ge hx)
  have hL:=integral_mono hA.abs ((integrable_const (μ:=μ) δ).add ((integrable_const _).indicator hm)) hpoint
  simp only [Pi.add_apply] at hL
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),integral_const,integral_indicator_const _ hm] at hL
  rw [Real.dist_eq]
  have hId : (∫x,F n x ∂μ)-a=∫x,F n x-a ∂μ := by rw [integral_sub hI (integrable_const _),integral_const];simp
  change |(∫x,F n x ∂μ)-a|<ε
  rw [hId]
  apply lt_of_le_of_lt (abs_integral_le_integral_abs.trans hL)
  change C*((n:ℝ)^d*μ.real (B n))<δ at hn
  simp [μ,smul_eq_mul];dsimp [δ] at *;nlinarith

end AdS4CFT3.MassGas.Spectral
