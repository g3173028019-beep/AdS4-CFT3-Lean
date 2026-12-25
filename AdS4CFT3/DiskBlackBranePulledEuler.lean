import AdS4CFT3.DiskBlackBraneDilationDictionary
import AdS4CFT3.DiskBlackBraneUVCauchy

/-!
# Cylindrical stationarity of the actual polar extremal

No extra second derivative is postulated. Inverting the exact Legendre
map along a regular polar orbit recovers the interior differentiability
of its slope. The finite-area momentum/force dictionary can therefore
be differentiated on the actual branch. The resulting fixed-depth
momentum equation is pulled back with its positive geometric Jacobian.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

theorem extremal_slope_differentiable {m t : ℝ} {u p : ℝ→ℝ} (E : Extremal m u p) (ht : t∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ p t := by
  let F (x : ℝ) : Phase := (x,u x,radialFlux m u p x)
  have ex := E.exterior t (Ioo_subset_Ioc_self ht)
  have W : F t∈phaseDomain m := ⟨ex,ang_pos ht,sub_pos.mpr (momentum_cone ht ex (p t))⟩
  have D : DifferentiableAt ℝ F t := differentiableAt_id.prodMk
    ((E.tangent t ht).differentiableAt.prodMk (E.equation t ht).differentiableAt)
  have Q := ((phaseField_smooth W).differentiableAt (by norm_num)).comp t D
  have H : DifferentiableAt ℝ (fun x=>(phaseField m (F x)).2.1) t := Q.snd.fst
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
  exact (velocity_momentum hy (E.exterior y (Ioo_subset_Ioc_self hy)) (p y)).symm

theorem cylindrical_slope_differentiable {m t : ℝ} {u p : ℝ→ℝ} (E : Extremal m u p) (ht : t∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (fun x=>cylinderSlope x (p x)) t := by
  have P := extremal_slope_differentiable E ht
  have A : DifferentiableAt ℝ ang t := by unfold ang; fun_prop
  have B := (A.sqrt (ang_pos ht).ne').mul (((differentiableAt_const (c := (1:ℝ)))).add (differentiableAt_id.mul P))
  apply ((A.mul P).sub differentiableAt_id).div B
  exact (mul_pos (sqrt_pos.mpr (ang_pos ht)) (incline_pos E (Ioo_subset_Ioc_self ht))).ne'

theorem pulled_depth_euler {M R t : ℝ} {u p : ℝ→ℝ} (E : Extremal (M*R^3) u p) (hR : 0<R) (ht : t∈Ioo (0:ℝ) 1) :
    HasDerivAt (fun x=>depthMomentum M (height R u x) (cylinderRadius R u x) (cylinderSlope x (p x)))
      (heightJac R (u t) t (p t)*depthSource M (height R u t) (cylinderSlope t (p t))) t := by
  let Z := height R u
  let Y := cylinderRadius R u
  let S (x : ℝ) := cylinderSlope x (p x)
  let J := heightJac R (u t) t (p t)
  have inc := incline_pos E (Ioo_subset_Ioc_self ht)
  have jp : 0<J := mul_pos (mul_pos hR (exp_pos _)) inc
  have hp : 0<Z t := mul_pos (mul_pos hR (exp_pos _)) ht.1
  have ext := E.exterior t (Ioo_subset_Ioc_self ht)
  have ex : M*(Z t)^3<1 := (coordinate_load M R t (u t)) ▸ ext
  have DZ : HasDerivAt Z J t := cylinder_height_derivative E ht
  have DY : HasDerivAt Y (S t*J) t := by
    apply (cylinder_radius_derivative E ht).congr_deriv
    exact (div_eq_iff jp.ne').mp (meridian_ratio hR ht inc)
  have DS := (cylindrical_slope_differentiable E ht).hasDerivAt
  have X := transverse_factor_pos (R:=R) (u:=u t) hR ht inc
  apply transfer_cylinder_stationarity (Z:=Z) (Y:=Y) (S:=S) hp ex DZ DY DS X.ne'
  have H : HasDerivAt (fun x=>dilMomentum M (Z x) (Y x) (S x)) (force t (load (M*R^3) t (u t)) (p t)) t := by
    apply (E.equation t ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact (polar_momentum_dilation hR hx (E.exterior x (Ioo_subset_Ioc_self hx)) (incline_pos E (Ioo_subset_Ioc_self hx))).symm
  exact H.congr_deriv (polar_force_dilation hR ht ext inc)

#print axioms pulled_depth_euler
end AdS4CFT3.DiskThermal.BlackBrane
