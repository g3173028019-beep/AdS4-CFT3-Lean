import AdS4CFT3.ThermalHairPolarUVTruePencil

/-!
# Uniform strong BF normal and renormalization-scale identification

The Jordan momentum in the analytic proof is not the original AdS
normal derivative. The latter has a genuine O(r^{-1/4}) correction from
the KG velocity. Its logarithmic weight and the finite-part subtraction
therefore still vanish uniformly on the spectral disk. Changing the
scale to μ maps β to β+log(μ)α, so all physical schemes use the same
holomorphic slope with an explicit analytic contact shift.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real MeasureTheory UniformBoundary
open scoped Topology

variable {Ω : Set ℂ} {c M L : ℝ} {q : ℝ→Geo} {γ lam : ℂ} {y : ℂ→ℝ→Cell}

def trueNormal (y : ℂ→ℝ→Cell) (r : ℝ) (z : ℂ) :=
  ((r^(3/2:ℝ):ℝ):ℂ)*((3/2:ℂ)*y z r 3+(r:ℂ)*deriv (fun t=>y z t 3) r)

def scalePart (μ : ℝ) (y : ℂ→ℝ→Cell) (z : ℂ) :=
  terminal (valueTrace y) z+(Real.log μ:ℂ)*terminal (slopeTrace y) z

theorem WindowFlow.normal_correction (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r : ℝ} (h : c≤r) :
    trueNormal y r z-slopeTrace y r z=((r^(3/2:ℝ):ℝ):ℂ)*cutRemainder q γ lam y r z 3 := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  have j:=hasDerivAt_pi.mp (F.radial z hz r h) 3
  unfold trueNormal slopeTrace;rw [j.deriv]
  change _*((3/2:ℂ)*y z r 3+(r:ℂ)*((r:ℂ)⁻¹*(-(3/2:ℂ)*y z r 3+y z r 4+cutRemainder q γ lam y r z 3)))-_=_
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne'];ring

theorem WindowFlow.explicit_slope_error (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r : ℝ} (h : c≤r) :
    ‖slopeTrace y r z-terminal (slopeTrace y) z‖≤4*monitor c M L/r^(1/4:ℝ) := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  have b:=F.common_momentum.uniform_error hz h
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-(5/4):ℝ)< -1) rp] at b
  rw [norm_sub_rev];apply b.trans_eq
  rw [show (-(5/4):ℝ)+1= -(1/4:ℝ) by norm_num,Real.rpow_neg rp.le];ring

theorem WindowFlow.explicit_value_error (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r : ℝ} (h : c≤r) :
    ‖valueTrace y r z-terminal (valueTrace y) z‖≤72*monitor c M L/r^(1/8:ℝ) := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  have b:=F.common_value.uniform_error hz h
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-(9/8):ℝ)< -1) rp] at b
  rw [norm_sub_rev];apply b.trans_eq
  rw [show (-(9/8):ℝ)+1= -(1/8:ℝ) by norm_num,Real.rpow_neg rp.le];ring

theorem WindowFlow.true_normal_bound (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r : ℝ} (h : c≤r) :
    ‖trueNormal y r z-terminal (slopeTrace y) z‖≤5*monitor c M L/r^(1/4:ℝ) := by
  have rp:=zero_lt_one.trans (F.cutoff.trans_le h)
  have b:‖trueNormal y r z-slopeTrace y r z‖≤monitor c M L/r^(1/4:ℝ):=by
    rw [F.normal_correction hz h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos rp _)]
    apply (mul_le_mul_of_nonneg_left (F.matter_bound hz h).1 (Real.rpow_nonneg rp.le _)).trans_eq
    rw [show (7/4:ℝ)=3/2+1/4 by norm_num,Real.rpow_add rp]
    unfold monitor;field_simp [(Real.rpow_pos_of_pos rp (3/2:ℝ)).ne',(Real.rpow_pos_of_pos rp (1/4:ℝ)).ne'] <;> ring
  apply (norm_sub_le_norm_sub_add_norm_sub _ (slopeTrace y r z) _).trans
  exact (add_le_add b (F.explicit_slope_error hz h)).trans_eq (by ring)

theorem scaled_value_split {r μ : ℝ} (rp : 0<r) (mp : 0<μ) (z : ℂ) (y : ℂ→ℝ→Cell) :
    ((r^(3/2:ℝ):ℝ):ℂ)*y z r 3-(Real.log (r/μ):ℂ)*terminal (slopeTrace y) z-scalePart μ y z=
    (valueTrace y r z-terminal (valueTrace y) z)+(Real.log r:ℂ)*(slopeTrace y r z-terminal (slopeTrace y) z) := by
  unfold scalePart valueTrace;rw [Real.log_div rp.ne' mp.ne'];push_cast;ring

theorem WindowFlow.uniform_physical_value (F : WindowFlow Ω c M L q γ lam y) {z : ℂ} (hz : z∈Ω) {r μ : ℝ} (h : c≤r) (mp : 0<μ) :
    ‖((r^(3/2:ℝ):ℝ):ℂ)*y z r 3-(Real.log (r/μ):ℂ)*terminal (slopeTrace y) z-scalePart μ y z‖≤
      104*monitor c M L/r^(1/8:ℝ) := by
  have r1:=F.cutoff.le.trans h;have rp:=zero_lt_one.trans_le r1
  have a:=F.explicit_slope_error hz h;have b:=F.explicit_value_error hz h
  have nk:0≤monitor c M L:=by
    have Lp:0≤L:=(norm_nonneg _).trans (F.initial z hz);have M0:=F.error_nonneg
    unfold monitor transientScale;positivity
  have lg:=Real.log_le_rpow_div rp.le (show (0:ℝ)<1/8 by norm_num)
  have cap:Real.log r≤8*r^(1/8:ℝ):=by linarith
  rw [scaled_value_split rp mp]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg r1)]
  apply (add_le_add b (mul_le_mul cap a (norm_nonneg _) (by positivity))).trans_eq
  rw [show (1/4:ℝ)=1/8+1/8 by norm_num,Real.rpow_add rp]
  field_simp [(Real.rpow_pos_of_pos rp (1/8:ℝ)).ne'] <;> ring

#print axioms WindowFlow.true_normal_bound
#print axioms WindowFlow.uniform_physical_value
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
