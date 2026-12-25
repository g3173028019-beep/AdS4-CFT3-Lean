import AdS4CFT3.OscillatoryPermutation

/-! # Both real mass deformations of the rank-one ABJM sphere matrix integral

The eigenvalues x,y are 2π times the standard Cartan variables. The
opposite Chern–Simons phases are symmetrically Gaussian-damped before
taking the positive regulator to zero. Sech self-duality, absolute Fubini,
then dominated convergence prove the answer without an oscillatory δ
substitution or differentiating an unevaluated oscillatory integral. -/
noncomputable section
namespace AdS4CFT3.RankOneMass
open Oscillatory QuantumGas MeasureTheory Real Filter Set
open scoped Topology ComplexConjugate

def singleW (c p : ℝ) : ℂ := (fourierWeight p:ℂ)*char c p
def weight (c d : ℝ) (w : ℝ×ℝ) : ℂ := singleW c w.1*singleW d w.2
def waves (a ε : ℝ) (z : ℝ×ℝ) : ℂ := wave a ε z.1*conj (wave a ε z.2)
def phase (z w : ℝ×ℝ) : ℂ := char (z.1-z.2) w.1*char (z.1-z.2) w.2
def matter (c d : ℝ) (z : ℝ×ℝ) : ℂ := (boltz (c+(z.1-z.2)):ℂ)*boltz (d+(z.1-z.2))
def raw (a c d ε : ℝ) : ℂ := ∫ z : ℝ×ℝ, waves a ε z*matter c d z

lemma single_cont (c : ℝ) : Continuous (singleW c) := by unfold singleW char; fun_prop
lemma weight_cont (c d : ℝ) : Continuous (weight c d) :=
  ((single_cont c).comp continuous_fst).mul ((single_cont d).comp continuous_snd)
lemma waves_cont (a ε : ℝ) : Continuous (waves a ε) := by unfold waves; fun_prop
lemma phase_continuous : Continuous (fun p : (ℝ×ℝ)×(ℝ×ℝ) => phase p.1 p.2) := by unfold phase char; fun_prop
lemma single_int (c : ℝ) : Integrable (singleW c) := by
  have h : Integrable (fun p : ℝ => (fourierWeight p:ℂ)) := Complex.ofRealCLM.integrable_comp fourierWeight_integrable
  apply h.norm.mono' (single_cont c).aestronglyMeasurable
  exact .of_forall fun p => by simp [singleW,char_norm]
lemma weight_int (c d : ℝ) : Integrable (weight c d) := (single_int c).mul_prod (single_int d)
lemma waves_int (a : ℝ) {ε : ℝ} (he : 0<ε) : Integrable (waves a ε) :=
  (wave_integrable a he).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp (wave_integrable a he))

lemma weighted_inverse (c d : ℝ) (z : ℝ×ℝ) :
    (∫ w : ℝ×ℝ, weight c d w*phase z w)=matter c d z := by
  have hf (w : ℝ×ℝ) : weight c d w*phase z w =
      singleW (c+(z.1-z.2)) w.1*singleW (d+(z.1-z.2)) w.2 := by
    simp only [weight,phase,singleW,←char_add]; ring
  simp_rw [hf]
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul (μ:=volume) (ν:=volume)
    (singleW (c+(z.1-z.2))) (singleW (d+(z.1-z.2)))]
  simp only [singleW,sech_inverse,matter]

lemma paired_transform (a : ℝ) {ε : ℝ} (he : 0<ε) (w : ℝ×ℝ) :
    (∫ z : ℝ×ℝ, waves a ε z*phase z w)=paired a ε (w.1+w.2) (w.1+w.2) := by
  let s:=w.1+w.2
  let u (x : ℝ) := char s x*wave a ε x
  have hp (z : ℝ×ℝ) : phase z w=char s z.1*conj (char s z.2) := by
    rw [char_conj]; unfold phase char; rw [←Complex.exp_add,←Complex.exp_add]
    congr 1; dsimp [s]; push_cast; ring
  have hf (z : ℝ×ℝ) : waves a ε z*phase z w=u z.1*conj (u z.2) := by
    rw [hp]; simp only [u,waves,map_mul]; ring
  simp_rw [hf]
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul (μ:=volume) (ν:=volume) u (fun x : ℝ => conj (u x)),integral_conj]
  exact coeff_paired he _ _

lemma raw_fourier (a c d : ℝ) {ε : ℝ} (he : 0<ε) :
    raw a c d ε = ∫ w : ℝ×ℝ, weight c d w*paired a ε (w.1+w.2) (w.1+w.2) := by
  let F (z w : ℝ×ℝ) := waves a ε z*(weight c d w*phase z w)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hm := (waves_int a he).norm.mul_prod (weight_int c d).norm
    apply hm.mono'
    · have hc : Continuous (Function.uncurry F) := by unfold Function.uncurry F; exact ((waves_cont a ε).comp continuous_fst).mul (((weight_cont c d).comp continuous_snd).mul phase_continuous)
      exact hc.aestronglyMeasurable
    · exact .of_forall fun v => by simp [Function.uncurry,F,phase,norm_mul,char_norm]
  calc
    raw a c d ε = ∫ z : ℝ×ℝ, ∫ w : ℝ×ℝ, F z w := by
      unfold raw F; simp_rw [integral_const_mul,weighted_inverse]
    _ = ∫ w : ℝ×ℝ, ∫ z : ℝ×ℝ, F z w := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae; apply Filter.Eventually.of_forall; intro w
      unfold F
      simp_rw [mul_left_comm (waves a ε _) (weight c d w),integral_const_mul,paired_transform a he]

theorem raw_limit {a : ℝ} (ha : 0<a) (c d : ℝ) :
    Tendsto (raw a c d) (𝓝[>] 0) (𝓝 (((π/a:ℝ):ℂ)*(boltz c:ℂ)*boltz d)) := by
  let F (ε : ℝ) (w : ℝ×ℝ) := weight c d w*paired a ε (w.1+w.2) (w.1+w.2)
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0<ε := self_mem_nhdsWithin
  have ht : Tendsto (fun ε => ∫ w : ℝ×ℝ, F ε w) (𝓝[>] 0) (𝓝 (∫ w, F 0 w)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w : ℝ×ℝ => ‖weight c d w‖*(π/a))
    · apply Filter.Eventually.of_forall; intro ε
      have hc : Continuous (F ε) := by unfold F paired damp; have h := weight_cont c d; fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards [hp] with ε he
      exact .of_forall fun w => by
        dsimp only [F]; rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (paired_bound ha he.le _ _) (norm_nonneg _)
    · exact (weight_int c d).norm.mul_const _
    · apply Filter.Eventually.of_forall; intro w
      exact (continuous_const.mul (continuous_paired ha _ _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he (w : ℝ×ℝ) : F 0 w=((π/a:ℝ):ℂ)*(singleW c w.1*singleW d w.2) := by
    simp [F,weight,paired_zero ha,char]; ring
  simp_rw [he,integral_const_mul] at ht
  rw [Measure.volume_eq_prod ℝ ℝ,integral_prod_mul (μ:=volume) (ν:=volume) (singleW c) (singleW d)] at ht
  simp only [singleW,sech_inverse] at ht
  rw [mul_assoc]
  apply ht.congr'
  filter_upwards [hp] with ε hε
  exact (raw_fourier a c d hε).symm

/-- Original eigenvalues are scaled by 2π; the second link is reversed, and
evenness of cosh allows its mass to be written with a minus sign. -/
def localized (k : ℕ) (mp mm ε : ℝ) : ℂ :=
  raw (csLevel k) (π*mp) (-π*mm) ε/(2*(π:ℂ))^2
def Z (k : ℕ) (mp mm : ℝ) : ℝ :=
  (4*(k:ℝ)*cosh (π*mp/2)*cosh (π*mm/2))⁻¹

theorem localized_limit {k : ℕ} (hk : 0<k) (mp mm : ℝ) :
    Tendsto (localized k mp mm) (𝓝[>] 0) (𝓝 (Z k mp mm:ℂ)) := by
  have h := (raw_limit (csLevel_pos hk) (π*mp) (-π*mm)).div_const ((2*(π:ℂ))^2)
  convert h using 2
  · rfl
  · simp only [Z,boltz,csLevel,neg_mul,neg_div,cosh_neg]
    push_cast
    field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne',show (π:ℂ)≠0 by exact_mod_cast Real.pi_pos.ne']
    ring

end AdS4CFT3.RankOneMass
