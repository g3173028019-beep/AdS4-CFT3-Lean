import AdS4CFT3.HydroDensityCausalRays
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# A full causal model in which only the infrared statement is true

The finite-band sum rule holds for the model even though its *bare* thermal
density has infinite mass on every positive ultraviolet tail. Thus the
distinction between a weighted static dispersion sum, a finite-band bare
sum and an improper whole-frequency integral is necessary, even without
an undamped mode, subtractions, or a nonpositive spectral measure.
-/
noncomputable section
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Benchmark

theorem static_at {h b d γ c q : ℝ} (dp : 0<d) (cn : c≠0) (qn : q≠0) :
    (realResponse h b d γ c q 0).re=h^2/d+2*b*c^2/(c^2+(γ*q)^2) := by
  have er := (relax_parts (d*q^2) (0:ℝ)).1
  have ev : (relax (d*q^2) 0).re=1/(d*q^2) := by
    rw [← Complex.ofReal_zero,er]; simp only [zero_pow (by decide : 2≠0),add_zero]
    field_simp [dp.ne',qn]
  simp only [realResponse,response,Complex.ofReal_zero,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Dispersive.static_value,ev]
  unfold Dispersive.static
  have n := (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero cn) (sq_nonneg (γ*q))).ne'
  rw [show (c*q)^2+(γ*q^2)^2=q^2*(c^2+(γ*q)^2) by ring]
  field_simp [dp.ne',qn,n]

theorem static_limit {h b d γ c : ℝ} (dp : 0<d) (cn : c≠0)
    {q : ℕ → ℝ} (qn : ∀ n, q n≠0) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => (realResponse h b d γ c (q n) 0).re) atTop (𝓝 (h^2/d+2*b)) := by
  have C : ContinuousAt (fun x : ℝ => h^2/d+2*b*c^2/(c^2+(γ*x)^2)) 0 := by
    fun_prop (disch := simp [cn])
  have lim := C.tendsto.comp qz
  have iden : h^2/d+2*b*c^2/(c^2+(γ*0)^2)=h^2/d+2*b := by simp [cn]
  rw [iden] at lim
  exact lim.congr (fun n => (static_at dp cn (qn n)).symm)

theorem forward_continuous {β h b d γ c q : ℝ} (hb : 0<β) (dp : 0<d)
    (gp : 0<γ) (qn : q≠0) : Continuous (forward β h b d γ c q) := by
  have ger := mul_pos gp (sq_pos_of_ne_zero qn)
  have der := mul_pos dp (sq_pos_of_ne_zero qn)
  have C (v : ℝ) : Continuous (Dispersive.den v (γ*q^2)) := by unfold Dispersive.den; fun_prop
  have A : Continuous (relaxKernel (d*q^2)) := by
    unfold relaxKernel
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun ω =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos der) (sq_nonneg ω)).ne')
  have B : Continuous (Dispersive.kernel (c*q) (γ*q^2)) := continuous_const.div
    ((C (c*q)).mul (C (-(c*q)))) (fun ω => mul_ne_zero (Dispersive.den_pos _ ω ger).ne'
      (Dispersive.den_pos _ ω ger).ne')
  have J : Continuous (budgetKernel h b d γ c q) :=
    (continuous_const.mul A).add (continuous_const.mul B)
  exact (continuous_const.mul J).div (Kubo.kernel_continuous hb)
    (fun ω => (Kubo.kernel_positive hb ω).ne')

theorem forward_band {β h b d γ c q : ℝ} (hb : 0<β) (dp : 0<d) (gp : 0<γ)
    (qn : q≠0) (Ω : ℝ) : IntegrableOn (forward β h b d γ c q) (band Ω) :=
  ((forward_continuous hb dp gp qn).continuousOn.integrableOn_compact (isCompact_Icc
    (α:=ℝ) (a:= -Ω) (b:=Ω))).mono_set Ioo_subset_Icc_self

/-- No abstract dispersion or tightness hypothesis is required for this
particular model, and the frequency bandwidth Ω is not a regulator for q. -/
theorem actual_band_limit {β h b d γ c Ω : ℝ} (hb : 0<β) (bn : 0≤b) (dp : 0<d)
    (gp : 0<γ) (cp : 0<c) (cs : c^2=1/2) (Ωp : 0<Ω) {q : ℕ → ℝ}
    (qp : ∀ n, 0<q n) (qz : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun n => irWeight Ω (forward β h b d γ c) (q n)) atTop
      (𝓝 ((2*π/β)*(h^2/d+2*b))) := by
  have R := measured_run (h:=h) hb bn dp gp cp cs qp qz
  apply R.band_limit Ωp (genuine_dispersion hb dp gp q (fun n => (qp n).ne'))
    (fun n => forward_band hb dp gp (qp n).ne' Ω) (static_limit dp cp.ne' (fun n => (qp n).ne') qz)
  unfold modeMass; ring

theorem lower_by_relax {h b d γ c q : ℝ} (bn : 0≤b) (gp : 0<γ) (qn : q≠0) (ω : ℝ) :
    h^2*q^2*relaxKernel (d*q^2) ω ≤ budgetKernel h b d γ c q ω := by
  have n := kernel_positive (h:=0) (d:=d) (c:=c) bn gp qn ω
  simp only [budgetKernel,zero_pow (by decide : 2≠0),zero_mul,zero_add] at n
  unfold budgetKernel; linarith

/-- The Bose asymmetry contains, on the positive axis, at least the
zero-temperature absorption. This statement does not extend to the
negative axis, where detailed balance exponentially suppresses the tail. -/
theorem forward_ge_absorption {β h b d γ c q ω : ℝ} (hb : 0<β) (bn : 0≤b)
    (gp : 0<γ) (qn : q≠0) (wp : 0<ω) :
    2*(ω*budgetKernel h b d γ c q ω)≤forward β h b d γ c q ω := by
  have F := (measured_pair hb h b d gp c q ω).unsymmetrized hb.ne' wp.ne'
  rw [F,absorption gp]
  have e : 0<1-Real.exp (-β*ω) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) wp))
  apply (le_div_iff₀ e).mpr
  have n : 0≤2*(ω*budgetKernel h b d γ c q ω) :=
    mul_nonneg (by norm_num) (mul_nonneg wp.le (kernel_positive bn gp qn _))
  nlinarith only [mul_nonneg n (Real.exp_pos (-β*ω)).le]

theorem positive_tail_lower {β h b d γ c q ω : ℝ} (hb : 0<β) (bn : 0≤b)
    (dp : 0<d) (gp : 0<γ) (qn : q≠0) (large : d*q^2≤ω) :
    h^2*q^2/ω ≤ forward β h b d γ c q ω := by
  have z := mul_pos dp (sq_pos_of_ne_zero qn)
  have wp := z.trans_le large
  have sp := (add_pos_of_nonneg_of_pos (sq_nonneg (d*q^2)) (sq_pos_of_pos wp))
  have cmp : (d*q^2)^2 ≤ ω^2 := sq_le_sq' (by linarith) large
  have h0 : 0≤h^2*q^2 := by positivity
  calc h^2*q^2/ω ≤ 2*(ω*(h^2*q^2*relaxKernel (d*q^2) ω)) := by
         unfold relaxKernel; field_simp [wp,sp]
         nlinarith only [mul_nonneg h0 (sub_nonneg.mpr cmp)]
       _ ≤ 2*(ω*budgetKernel h b d γ c q ω) := by
         gcongr; exact lower_by_relax bn gp qn _
       _ ≤ _ := forward_ge_absorption hb bn gp qn wp

/-- The *same* positive density that obeys the exact finite-q static
dispersion law and the bare finite-band mass theorem is not integrable
on any positive half-line. Its diffusive high-frequency tail alone
forces logarithmic divergence whenever hq ≠ 0. -/
theorem no_bare_tail {β h b d γ c q : ℝ} (hb : 0<β) (hn : h≠0) (bn : 0≤b)
    (dp : 0<d) (gp : 0<γ) (qn : q≠0) (R : ℝ) :
    ¬IntegrableOn (forward β h b d γ c q) (Ioi R) := by
  intro fi
  let L := max R (d*q^2)
  have Lw : d*q^2≤L := le_max_right _ _
  have p := mul_pos (sq_pos_of_ne_zero hn) (sq_pos_of_ne_zero qn)
  have small : Ioi L ⊆ Ioi R := Ioi_subset_Ioi (le_max_left _ _)
  have dom := (fi.mono_set small).const_mul (h^2*q^2)⁻¹
  apply not_integrableOn_Ioi_inv (a:=L)
  apply dom.mono' measurable_inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=L))] with ω w
  have hw := Lw.trans (le_of_lt (show L<ω from w))
  have ow := (mul_pos dp (sq_pos_of_ne_zero qn)).trans_le hw
  have atω := positive_tail_lower (h:=h) (c:=c) hb bn dp gp qn hw
  rw [Real.norm_eq_abs,abs_inv,abs_of_pos ow,← div_eq_inv_mul]
  apply (le_div_iff₀ p).mpr
  simpa only [div_eq_mul_inv,mul_comm] using atω

end AdS4CFT3.Planar.Hydro.Spectral.Benchmark
