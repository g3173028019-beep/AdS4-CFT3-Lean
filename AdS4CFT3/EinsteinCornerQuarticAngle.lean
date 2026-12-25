import AdS4CFT3.EinsteinCornerQuarticDomination

/-!
# The integrated cubic deficit of a near-straight AdS₄ wedge

After rationalization the differentiated opening density has an
explicit 9/(1+y²)² majorant throughout 0≤1/H≤1. This controls the
moving turning region and yields the definite coefficient −3π/4,
rather than inferring it from a formal expansion under an improper
integral. See arXiv:1511.04077, (V.3).
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

theorem true_cubic_opening {u : ℝ} (U : u∈Ioc (0:ℝ) 1) :
    (((π-opening u)/u)-π)/u^2=2*∫y in Ioi (0:ℝ),angleCorrection u y := by
  have J (y : ℝ) : angleCore u y=(1+y^2)⁻¹+u^2*angleCorrection u y := by
    rw [angular_fit,exact_second_angle (sq_nonneg u) (base_strict y)]; rw [one_div]; rfl
  rw [opening_deficit U.1]; simp_rw [J]
  rw [integral_add integrable_inv_one_add_sq.integrableOn (((angle_correction_L1 ⟨U.1.le,U.2⟩).const_mul (u^2)).integrableOn),
    integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero,integral_const_mul]
  field_simp [U.1.ne'] <;> ring

theorem cubic_opening :
    Tendsto (fun u:ℝ=>(((π-opening u)/u)-π)/u^2) (𝓝[>] (0:ℝ)) (𝓝 (-3*π/4)) := by
  have M (u : ℝ) : Measurable (angleCorrection u) := by unfold angleCorrection anglesCorr anglesN anglesE anglesP baseSq; fun_prop
  have point (y : ℝ) : Tendsto (fun u=>angleCorrection u y) (𝓝[>] (0:ℝ)) (𝓝 ((-3/2:ℝ)*cauchySecond y)) := by
    have s:=base_strict y
    have E : angleCorrection 0 y=(-3/2:ℝ)*cauchySecond y := by
      unfold angleCorrection cauchySecond; rw [zero_pow (by decide : (2:ℕ)≠0),angle_correction_origin s]; ring
    rw [←E]; apply ContinuousAt.continuousWithinAt
    have pc : Continuous (fun u:ℝ=>anglesP (u^2) (baseSq y)) := by unfold anglesP; fun_prop
    have ec : Continuous (fun u:ℝ=>anglesE (u^2) (baseSq y)) := by unfold anglesE anglesP; fun_prop
    have nc : Continuous (fun u:ℝ=>anglesN (u^2) (baseSq y)) := by unfold anglesN; fun_prop
    have P:=(p_bounds (sq_nonneg (0:ℝ)) s).1
    have e:=s.trans_le (p_bounds (sq_nonneg (0:ℝ)) s).2.2
    have a : anglesE ((0:ℝ)^2) (baseSq y)+baseSq y≠0 := (add_pos e s).ne'
    have b : baseSq y*(anglesP ((0:ℝ)^2) (baseSq y)+anglesE ((0:ℝ)^2) (baseSq y))≠0 := (mul_pos s (add_pos P e)).ne'
    unfold angleCorrection anglesCorr
    fun_prop (disch:=first | exact a | exact b)
  have D:=integrated_second (v:= -3/2) (C:=9) M (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u U
    intro y; have V:=angle_corr_bound ⟨sq_nonneg u,pow_le_one₀ U.1.le U.2.le⟩ (base_at_least_one y)
    simpa only [angleCorrection,cauchySecond,mul_one_div] using V) point
  have L:=D.const_mul (2:ℝ); rw [show 2*((-3/2:ℝ)*(π/4))= -3*π/4 by ring] at L
  apply L.congr'; filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u U using (true_cubic_opening ⟨U.1,U.2.le⟩).symm

#print axioms cubic_opening
end AdS4CFT3.EinsteinCorner
