import AdS4CFT3.EinsteinCornerHamiltonianCurrent
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Actual finite-angle Legendre identity after integration

On each compact positive turning band, the shape derivative is
bounded by a multiple of 1/(1+x²). The moving-chart current vanishes
at zero and infinity. Thus the finite part and opening of the true
wedge obey d[fin+pΩ/2]/du=p′Ω/2. This statement is independent of
any conjectural smooth expansion or numerical interpolation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner.Hamilton

def potential (u : ℝ) := finitePart u⁻¹+p u*opening u/2
def bandFloor (m : ℝ) := min ((m/2)^2) 1

theorem angle_integrable {u : ℝ} (h : 0<u) : Integrable (halfAngle u) := by
  apply ((peak_L1 h).sub ((angleCore_L1 u).const_mul u)).congr
  exact ae_of_all _ fun x=>(peak_subtraction h x).symm.trans (physical_opening h x)

theorem area_u_integrable (u : ℝ) : Integrable (fun x=>1-densityU u x) := by
  exact ((core_L1 u).const_mul (u^2)).congr (ae_of_all _ fun x=>(rational_density u x).symm)

theorem potential_integrable {u : ℝ} (h : 0<u) : Integrable (conjugate u) :=
  ((area_u_integrable u).add ((angle_integrable h).const_mul (p u))).congr (ae_of_all _ (conjugation h))

theorem literal_half {u : ℝ} (h : 0<u) : (∫x in Ioi (0:ℝ),halfAngle u x)=opening u/2 := by
  unfold opening; simp_rw [physical_opening h]; ring

theorem literal_potential {u : ℝ} (h : 0<u) : potential u=∫x in Ioi (0:ℝ),conjugate u x := by
  simp_rw [←conjugation h]
  rw [integral_add (area_u_integrable u).integrableOn ((angle_integrable h).const_mul (p u)).integrableOn,
    integral_const_mul,literal_half h]
  unfold potential finitePart; simp_rw [same_density (inv_pos.mpr h),inv_inv]; ring

theorem slope_dominator {m u : ℝ} (hm : 0<m) (U : u∈Ioo (m/2) (2*m)) (x : ℝ) :
    |gSlope u x|≤(20*m/bandFloor m)*(1+x^2)⁻¹ := by
  have l:=half_pos hm; have up:=l.trans U.1; let c:=bandFloor m
  have cp : 0<c := lt_min (sq_pos_of_pos l) zero_lt_one
  have c1 : c≤1 := min_le_right _ _
  have cu : c≤u^2 := (min_le_left _ _).trans (pow_le_pow_left₀ l.le U.1.le 2)
  have r:=r_pos up x; have y : 0<1+x^2 := by positivity
  have B : c*(1+x^2)≤radialSq u x := by
    rw [mul_add,mul_one]; exact add_le_add cu (mul_le_of_le_one_left (sq_nonneg x) c1)
  calc
    _ ≤ 5*u*weight u x := slope_bound up x
    _ ≤ 5*u*(2/radialSq u x) := mul_le_mul_of_nonneg_left (weight_bound up x).2 (by positivity)
    _ = 10*u/radialSq u x := by ring
    _ ≤ (20*m)/radialSq u x := div_le_div_of_nonneg_right (by linarith only [U.2]) r.le
    _ ≤ (20*m)/(c*(1+x^2)) := div_le_div_of_nonneg_left (by positivity) (mul_pos cp y) B
    _ = _ := by change 20*m/(c*(1+x^2))=(20*m/c)*(1+x^2)⁻¹; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem integrated_shape_jet {u : ℝ} (h : 0<u) :
    IntegrableOn (gSlope u) (Ioi (0:ℝ)) ∧
    HasDerivAt (fun v=>∫x in Ioi (0:ℝ),conjugate v x) (∫x in Ioi (0:ℝ),gSlope u x) u := by
  have M (v:ℝ) : Measurable (conjugate v) := by unfold conjugate weight d a radialSq; fun_prop
  have D : Measurable (gSlope u) := by unfold gSlope weightU weight d a radialSq; fun_prop
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (0:ℝ)))
      (F:=conjugate) (F':=gSlope) (bound:=fun x=>(20*u/bandFloor u)*(1+x^2)⁻¹)
      (Ioo_mem_nhds (half_lt_self h) (show u<2*u by linarith only [h]))
      (Eventually.of_forall (fun v=>(M v).aestronglyMeasurable)) (potential_integrable h).integrableOn D.aestronglyMeasurable
  · exact ae_of_all _ fun x v V=>by rw [Real.norm_eq_abs]; exact slope_dominator h V x
  · exact (integrable_inv_one_add_sq.const_mul _).integrableOn
  · exact ae_of_all _ fun x v V=>conjugate_jet ((half_pos h).trans V.1) x

theorem displacement_integrable {u : ℝ} (h : 0<u) : IntegrableOn (shiftSlope u) (Ioi (0:ℝ)) := by
  apply (((angle_integrable h).const_mul (pSlope u)).integrableOn.sub (integrated_shape_jet h).1).congr
  apply ae_of_all _; intro x
  change pSlope u*halfAngle u x-gSlope u x=shiftSlope u x
  linarith only [conjugate_force h x]

theorem integrated_displacement {u : ℝ} (h : 0<u) : (∫x in Ioi (0:ℝ),shiftSlope u x)=0 := by
  have J:=integrated_shape_jet h
  have L:=displacement_integrable h
  have F:=integral_Ioi_of_hasDerivAt_of_tendsto' (fun x (_:x∈Ici (0:ℝ))=>displacement_jet h x) L (displacement_infty h)
  simpa only [displacement_zero,sub_zero] using F

theorem first_law_potential {u : ℝ} (h : 0<u) : HasDerivAt potential (pSlope u*opening u/2) u := by
  have J:=integrated_shape_jet h
  have L:=displacement_integrable h
  have E : (∫x in Ioi (0:ℝ),gSlope u x+shiftSlope u x)=∫x in Ioi (0:ℝ),pSlope u*halfAngle u x :=
    setIntegral_congr_fun measurableSet_Ioi (fun x _=>conjugate_force h x)
  rw [integral_add J.1 L,integrated_displacement h,add_zero,integral_const_mul,literal_half h] at E
  apply (J.2.congr_deriv (E.trans (by ring))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with v V using literal_potential V

#print axioms first_law_potential
end AdS4CFT3.EinsteinCorner.Hamilton
