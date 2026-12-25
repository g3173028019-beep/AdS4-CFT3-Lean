import AdS4CFT3.EinsteinCornerQuadrature
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The absolutely convergent Einstein corner coefficient and its smooth limit

Subtracting the leading area-law density leaves a positive, integrable
defect on the full y half-line. With u = 1/H the ostensibly tiny
difference of two near-unit roots can be rationalized *before*
integration. Its u⁻²-normalized limit is the integrable Cauchy density
1/[2(1+y²)]; this controls the smooth limit with no unproved exchange
of differentiation, cutoff removal or integration.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def densityU (u y : ℝ) := sqrt ((u^2+(1+y^2))/(2*u^2+(1+y^2)))
def areaCore (u y : ℝ) := 1/((2*u^2+(1+y^2))*(1+densityU u y))
def finitePart (H : ℝ) := ∫y in Ioi (0:ℝ),1-angularArea H y
def coefficient (L G H : ℝ) := L^2/(2*G)*finitePart H

theorem densityU_pos (u y : ℝ) : 0<densityU u y := sqrt_pos.mpr (by positivity)
theorem core_pos (u y : ℝ) : 0<areaCore u y := by
  unfold areaCore; have P:=densityU_pos u y; positivity

theorem rational_density (u y : ℝ) : 1-densityU u y=u^2*areaCore u y := by
  have D : 0<2*u^2+(1+y^2) := by positivity
  have S : 0<1+densityU u y := by linarith only [densityU_pos u y]
  have Q : densityU u y^2=(u^2+(1+y^2))/(2*u^2+(1+y^2)) := sq_sqrt (by positivity)
  have Q' := (eq_div_iff D.ne').mp Q
  unfold areaCore; rw [mul_one_div,eq_div_iff (mul_ne_zero D.ne' S.ne')]
  linear_combination (norm:=ring_nf) -Q'

theorem same_density {H : ℝ} (P : 0<H) (y : ℝ) : angularArea H y=densityU H⁻¹ y := by
  unfold angularArea densityU; congr 1
  have D : (2+H^2*(1+y^2))≠0 := by positivity
  have E : 2*H⁻¹^2+(1+y^2)≠0 := by positivity
  field_simp [P.ne',D,E] <;> ring

theorem densityU_continuous (u : ℝ) : Continuous (densityU u) := by
  unfold densityU; fun_prop (disch:=first | positivity | intro x; positivity)
theorem core_continuous (u : ℝ) : Continuous (areaCore u) := by
  have C:=densityU_continuous u
  unfold areaCore; fun_prop (disch:=first | positivity | intro x; have F:=densityU_pos u x; positivity)
theorem core_parameter (u y : ℝ) : ContinuousAt (fun v=>areaCore v y) u := by
  have d : ContinuousAt (fun v=>densityU v y) u := by unfold densityU; fun_prop (disch:=first | positivity | intro x; positivity)
  unfold areaCore; fun_prop (disch:=first | positivity | exact (by have P:=densityU_pos u y; positivity))

theorem core_domination (u y : ℝ) : areaCore u y≤(1+y^2)⁻¹ := by
  have E : 0<1+y^2 := by positivity
  unfold areaCore; rw [one_div]
  apply inv_anti₀ E
  have Q : 0≤2*u^2+(1+y^2) := by positivity
  nlinarith only [mul_nonneg Q (densityU_pos u y).le,sq_nonneg u]

theorem core_L1 (u : ℝ) : Integrable (areaCore u) := by
  apply integrable_inv_one_add_sq.mono' (core_continuous u).aestronglyMeasurable
  exact ae_of_all _ fun y=>by rw [Real.norm_eq_abs,abs_of_pos (core_pos u y)]; exact core_domination u y

theorem area_L1 {H : ℝ} (P : 0<H) : Integrable (fun y=>1-angularArea H y) := by
  simpa only [same_density P,rational_density] using (core_L1 H⁻¹).const_mul (H⁻¹^2)

theorem core_origin (y : ℝ) : areaCore 0 y=(1/2:ℝ)*(1+y^2)⁻¹ := by
  simp [areaCore,densityU,show (1+y^2)≠0 by positivity]; ring

theorem scaled_area_exact {H : ℝ} (P : 0<H) :
    H^2*finitePart H=∫y in Ioi (0:ℝ),areaCore H⁻¹ y := by
  unfold finitePart; simp_rw [same_density P,rational_density]; rw [integral_const_mul]
  field_simp [P.ne']

theorem core_integral_origin :
    Tendsto (fun u:ℝ=>∫y in Ioi (0:ℝ),areaCore u y) (𝓝 0) (𝓝 (π/4)) := by
  have C : Tendsto (fun u:ℝ=>∫y in Ioi (0:ℝ),areaCore u y) (𝓝 0) (𝓝 (∫y in Ioi (0:ℝ),areaCore 0 y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y:ℝ=>(1+y^2)⁻¹)
    · exact Eventually.of_forall fun u=>(core_continuous u).aestronglyMeasurable
    · exact Eventually.of_forall fun u=>ae_of_all _ fun y=>by
        rw [Real.norm_eq_abs,abs_of_pos (core_pos u y)]; exact core_domination u y
    · exact integrable_inv_one_add_sq.integrableOn
    · exact ae_of_all _ fun y=>(core_parameter 0 y).tendsto
  simp_rw [core_origin] at C
  rw [integral_const_mul,integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero] at C
  convert C using 2 <;> ring

theorem smooth_area (L G : ℝ) :
    Tendsto (fun H:ℝ=>H^2*coefficient L G H) atTop (𝓝 (π*L^2/(8*G))) := by
  have C:=(core_integral_origin.comp tendsto_inv_atTop_zero).const_mul (L^2/(2*G))
  have E : L^2/(2*G)*(π/4)=π*L^2/(8*G) := by
    by_cases Z : G=0
    · simp [Z]
    · field_simp [Z] <;> ring
  rw [E] at C; apply C.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H P
  change L^2/(2*G)*(∫y in Ioi (0:ℝ),areaCore H⁻¹ y)=_
  rw [←scaled_area_exact P]; unfold coefficient; ring

#print axioms scaled_area_exact
#print axioms smooth_area
end AdS4CFT3.EinsteinCorner
