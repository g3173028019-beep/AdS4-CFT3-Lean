import AdS4CFT3.TwoSourceFourier
/-! # Original two-node ABJM oscillatory Gaussian regulator
Both hyperbolic determinants have independent (possibly complex) shifts.
Fourier exchange, exact oscillatory Gaussian integration and removal of
the common regulator are justified at each finite rank. -/
noncomputable section
namespace AdS4CFT3.MassGas.Mixed
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Set Filter Real
open scoped Topology
def det {n:ℕ} (d:ℂ) (z:DVec n):ℂ:=(Matrix.of fun i j=>entry d (z.1 i-z.2 j)).det
def original (k n:ℕ) (d e:ℂ) (eps:ℝ):ℂ:=
  originalPref n*∫z:DVec n,posW (csLevel k) eps z*(det d z*det e z)
def reg2 {n:ℕ} (d e:ℂ) (a eps:ℝ) (σ τ:Perm n):ℂ:=
  ∫z:DVec n,posW a eps z*(linked d σ z*linked e τ z)
def raw2 {n:ℕ} (d e:ℂ) (a:ℝ) (ρ:Perm n):ℂ:=
  ∫q:Vec n,single e q*∏i,entry d (relFreq a ρ q i)
def full {n:ℕ} (d e:ℂ) (a eps:ℝ) (σ τ:Perm n) (z v:DVec n):ℂ:=
  posW a eps z*(torus d e v*phase σ τ z v)
lemma F_int {n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π) (a:ℝ) {eps:ℝ} (hε:0<eps) (σ τ:Perm n):
    Integrable (Function.uncurry (full d e a eps σ τ)) (volume.prod volume) := by
  apply ((posW_integrable (n:=n) a hε).norm.mul_prod (torus_int (n:=n) hd he).norm).mono'
  · have hc:Continuous (Function.uncurry (full d e a eps σ τ)):=((posW_cont a eps).comp continuous_fst).mul
      (((torus_cont d e).comp continuous_snd).mul (phase_cont σ τ))
    exact hc.aestronglyMeasurable
  · exact .of_forall fun v=>by simp [Function.uncurry,full,phase_norm]
lemma original_inner {n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π) (a eps:ℝ) (σ τ:Perm n) (z:DVec n):
    (∫v:DVec n,full d e a eps σ τ z v)=posW a eps z*(linked d σ z*linked e τ z):=by
  unfold full;rw [integral_const_mul,double_inverse hd he]
lemma reg2_fourier {n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π) (a:ℝ) {eps:ℝ} (hε:0<eps) (σ τ:Perm n):
    reg2 d e a eps σ τ=∫v:DVec n,torus d e v*∏i,paired a eps (plusFreq v i) (minusFreq σ τ v i):=by
  unfold reg2;simp_rw [←original_inner hd he]
  rw [integral_integral_swap (F_int hd he a hε σ τ)]
  apply integral_congr_ae;apply Eventually.of_forall;intro v
  unfold full;simp_rw [mul_left_comm (posW a eps _) (torus d e v),integral_const_mul,pos_transform hε]
lemma zero_integral {n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π) (a:ℝ) (ρ:Perm n):
    (∫v:DVec n,torus d e v*∏i,char (relFreq a ρ v.2 i) (v.1 i))=raw2 d e a ρ := by
  let F(v:DVec n):=torus d e v*∏i,char (relFreq a ρ v.2 i) (v.1 i)
  have hF:Integrable F:=by
    apply (torus_int hd he).norm.mono'
    · have hc:Continuous F:=by unfold F char relFreq;have h:=@torus_cont n d e;fun_prop
      exact hc.aestronglyMeasurable
    · exact .of_forall fun v=>by simp [F,norm_prod,char_norm]
  change (∫v:DVec n,F v)=_
  rw [Measure.volume_eq_prod (Vec n) (Vec n),integral_prod_symm F hF]
  apply integral_congr_ae;apply Eventually.of_forall;intro q
  let g (i:Fin n) (p:ℝ):=aux d p*char (relFreq a ρ q i) p
  have hh(p:Vec n):F (p,q)=single e q*∏i,g i (p i):=by
    unfold F torus;change (single d p*single e q)*(∏i,_) = _
    simp only [single,g,Finset.prod_mul_distrib];ring
  simp_rw [hh,integral_const_mul,integral_fintype_prod_volume_eq_prod,g,one_inverse hd]
lemma reg2_limit {n:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π) {a:ℝ} (ha:0<a) (σ τ:Perm n):
    Tendsto (fun eps=>reg2 d e a eps σ τ) (𝓝[>] 0) (𝓝 (((π/a:ℝ):ℂ)^n*raw2 d e a (rel σ τ))) := by
  let F (eps:ℝ) (v:DVec n):=torus d e v*∏i,paired a eps (plusFreq v i) (minusFreq σ τ v i)
  have hpos:∀ᶠ eps:ℝ in 𝓝[>] 0,0<eps:=self_mem_nhdsWithin
  have H:Tendsto (fun eps=>∫v:DVec n,F eps v) (𝓝[>] 0) (𝓝 (∫v,F 0 v)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun v:DVec n=>‖torus d e v‖*(π/a)^n)
    · apply Eventually.of_forall;intro eps
      have hc:Continuous (F eps):=by unfold F plusFreq minusFreq paired damp;have h:=@torus_cont n d e;fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [hpos] with eps hε
      apply Eventually.of_forall;intro v
      simp only [F,norm_mul,norm_prod];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc _≤∏_i:Fin n,π/a:=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun _ _=>paired_bound ha hε.le _ _)
           _=_:=by simp [div_pow]
    · exact (torus_int (n:=n) hd he).norm.mul_const _
    · apply Eventually.of_forall;intro v
      have hc(i:Fin n):=continuous_paired ha (plusFreq v i) (minusFreq σ τ v i)
      suffices hh:Continuous (fun eps=>F eps v) from hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      unfold F;fun_prop
  have h:Tendsto (fun eps=>reg2 d e a eps σ τ) (𝓝[>] 0) (𝓝 (∫v,F 0 v)):=by
    apply H.congr';filter_upwards [hpos] with eps hε;exact (reg2_fourier hd he a hε σ τ).symm
  simpa only [F,phase_cancel ha,mul_left_comm (torus d e _) (((π/a:ℝ):ℂ)^n),integral_const_mul,zero_integral hd he] using h
lemma det_sum {n:ℕ} (d:ℂ) (z:DVec n):det d z=∑σ:Perm n,sgn σ*linked d σ z:=by
  let A:Matrix (Fin n) (Fin n) ℂ:=Matrix.of fun i j=>entry d (z.1 i-z.2 j)
  have h:=Matrix.det_apply' A.transpose;rw [Matrix.det_transpose] at h
  simpa [det,A,sgn,linked,link,Matrix.transpose_apply] using h
lemma reg_sum {n k:ℕ} {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π) {eps:ℝ} (hε:0<eps):
    original k n d e eps=originalPref n*∑σ:Perm n,∑τ:Perm n,(sgn σ*sgn τ)*reg2 d e (csLevel k) eps σ τ:=by
  let g (σ τ:Perm n) (z:DVec n):=(sgn σ*sgn τ)*(posW (csLevel k) eps z*(linked d σ z*linked e τ z))
  have hg(σ τ:Perm n):Integrable (g σ τ):=by
    have h:Integrable (fun z:DVec n=>∫v,full d e (csLevel k) eps σ τ z v):=(F_int hd he (csLevel k) hε σ τ).integral_prod_left
    simp only [original_inner hd he] at h
    exact h.const_mul _
  have hh(z:DVec n):posW (csLevel k) eps z*(det d z*det e z)=∑σ:Perm n,∑τ:Perm n,g σ τ z:=by
    rw [det_sum,det_sum];simp only [Finset.sum_mul,Finset.mul_sum];rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro σ _;apply Finset.sum_congr rfl;intro τ _;unfold g;ring
  unfold original;simp_rw [hh]
  rw [integral_finsetSum _ (fun σ _=>integrable_finsetSum _ (fun τ _=>hg σ τ))]
  simp_rw [integral_finsetSum _ (fun τ _=>hg _ τ)];simp [g,reg2,integral_const_mul]
theorem original_to_terms {k:ℕ} (hk:0<k) (n:ℕ) {d e:ℂ} (hd:|d.im|<π) (he:|e.im|<π):
    Tendsto (original k n d e) (𝓝[>] 0) (𝓝 (originalPref n*(n.factorial:ℂ)*((π/csLevel k:ℝ):ℂ)^n*
       ∑ρ:Perm n,sgn ρ*raw2 d e (csLevel k) ρ)):=by
  let c:=((π/csLevel k:ℝ):ℂ)^n
  have ht(σ τ:Perm n):=(reg2_limit hd he (csLevel_pos hk) σ τ).const_mul (sgn σ*sgn τ)
  have hs:=(tendsto_finsetSum Finset.univ (fun σ _=>tendsto_finsetSum Finset.univ (fun τ _=>ht σ τ))).const_mul (originalPref n)
  change Tendsto _ _ (𝓝 (originalPref n*∑σ:Perm n,∑τ:Perm n,(sgn σ*sgn τ)*(c*raw2 d e (csLevel k) (rel σ τ)))) at hs
  simp_rw [mul_left_comm (sgn _*sgn _) c,←Finset.mul_sum] at hs;rw [relative_sum] at hs
  apply Filter.Tendsto.congr' (f₁:=fun eps:ℝ=>originalPref n*∑σ:Perm n,∑τ:Perm n,(sgn σ*sgn τ)*reg2 d e (csLevel k) eps σ τ)
  · filter_upwards [show ∀ᶠ eps:ℝ in 𝓝[>] 0,0<eps from self_mem_nhdsWithin] with eps hε;exact (reg_sum hd he hε).symm
  · convert hs using 2 <;> dsimp [c] <;> ring
end AdS4CFT3.MassGas.Mixed
