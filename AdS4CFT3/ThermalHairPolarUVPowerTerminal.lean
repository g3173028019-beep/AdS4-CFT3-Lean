import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic

/-!
# A quantitative one-sided terminal trace from an integrable BF forcing

Control of the unweighted derivative alone would lose the logarithmic
slope estimate in the Wronskian. A power margin gives an explicit tail
bound, so multiplication by log r still leaves a vanishing error.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter MeasureTheory Real
open scoped Topology

theorem terminal_power {c K δ : ℝ} (cp : 0<c) (k : 0≤K) (d : 0<δ) {f g : ℝ→ℂ}
    (J : ∀ r,c≤r → HasDerivAt f (g r) r) (B : ∀ r,c≤r → ‖g r‖≤K*r^(-1-δ)) :
    let L:=limUnder atTop f
    Tendsto f atTop (𝓝 L) ∧ (∀r,c≤r → ‖f r-L‖≤(K/δ)/r^δ) ∧
    Tendsto (fun r : ℝ=>(log r:ℂ)*(f r-L)) atTop (𝓝 0) := by
  have neg: -1-δ< -1:=by linarith
  have integ (r : ℝ) (h : c≤r) : IntegrableOn g (Ioi r):=by
    apply ((integrableOn_Ioi_rpow_of_lt neg (cp.trans_le h)).const_mul K).mono'
    · have eq:g=ᵐ[volume.restrict (Ioi r)] deriv f:=by
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi r) measurableSet_Ioi] with t e using (J t (h.trans e.le)).deriv.symm
      exact ((measurable_deriv f).aestronglyMeasurable).congr eq.symm
    · filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi r) measurableSet_Ioi] with t e using B t (h.trans e.le)
  let L:=limUnder atTop f
  have FL:Tendsto f atTop (𝓝 L):=tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun _ h=>J _ h.le) (integ c le_rfl)
  have est (r : ℝ) (h : c≤r) : ‖f r-L‖≤(K/δ)/r^δ:=by
    have p:=cp.trans_le h
    have I:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (e : t∈Ici r)=>J t (h.trans e)) (integ r h) FL
    have bound:=MeasureTheory.norm_integral_le_of_norm_le (μ:=volume.restrict (Ioi r))
      ((integrableOn_Ioi_rpow_of_lt neg p).const_mul K)
      (show ∀ᵐ t ∂volume.restrict (Ioi r),‖g t‖≤K*t^(-1-δ) by
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi r) measurableSet_Ioi] with t e using B t (h.trans e.le))
    rw [I,integral_const_mul,integral_Ioi_rpow_of_lt neg p] at bound
    rw [norm_sub_rev]
    convert bound using 1
    rw [show -1-δ+1= -δ by ring,Real.rpow_neg p.le]
    ring
  refine ⟨FL,est,?_⟩
  have L0:=((isLittleO_log_rpow_atTop d).tendsto_div_nhds_zero).const_mul (K/δ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
    (show Tendsto (fun t : ℝ=>(K/δ)*(log t/t^δ)) atTop (𝓝 0) by simpa only [Pi.div_def,mul_zero] using L0)
  filter_upwards [eventually_ge_atTop c,eventually_ge_atTop (1:ℝ)] with t h one
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg one)]
  exact (mul_le_mul_of_nonneg_left (est t h) (Real.log_nonneg one)).trans_eq (by ring)

#print axioms terminal_power
end AdS4CFT3.Scalar.Thermal.Polar.UV
