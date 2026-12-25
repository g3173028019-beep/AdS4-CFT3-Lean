import AdS4CFT3.LensFlux
import AdS4CFT3.ChartOrientation

/-! The ambient angular seven-form used for descent is exactly the internal
magnetic form of the verified local supergravity solution. This compares
signed coefficients, not merely norms or top-degree densities. -/
noncomputable section
namespace AdS4CFT3.LensFluxChart
open FluxForms Stereographic LensFlux Gravity ChartOrientation

def pack : SphereGeometry.E →L[ℝ] Transverse :=
  LinearMap.toContinuousLinearMap ambientBasis.toBasis.equivFun.symm.toLinearMap

theorem pack_repr (x : SphereGeometry.E) (i : Fin 8) : ambientBasis.toBasis.repr (pack x) i=x i :=
  congrFun (ambientBasis.toBasis.equivFun.apply_symm_apply x) i

theorem pack_norm_sq (x : SphereGeometry.E) : ‖pack x‖^2 = SphereGeometry.dot x x := by
  rw [← ambientBasis.repr.norm_map (pack x),EuclideanSpace.real_norm_sq_eq]
  simp only [SphereGeometry.dot,pow_two, ← ambientBasis.coe_toBasis_repr_apply,pack_repr]

def unitChart (y : Y) : SevenSphere := ⟨pack (embed 1 y),by
  apply mem_sphere_zero_iff_norm.mpr
  have h := (pack_norm_sq (embed 1 y)).trans (sphere_constraint 1 y)
  nlinarith [norm_nonneg (pack (embed 1 y))]⟩

theorem embed_diff (R : ℝ) (y : Y) : DifferentiableAt ℝ (embed R) y := by
  apply differentiableAt_pi.mpr; intro i; cases i using Fin.cases with
  | zero =>
    change DifferentiableAt ℝ (fun y : Y => scale R y-R) y
    unfold scale internalScale; fun_prop (disch := exact (denom_pos y).ne')
  | succ i =>
    change DifferentiableAt ℝ (fun y : Y => scale R y*y i) y
    unfold scale internalScale; fun_prop (disch := exact (denom_pos y).ne')

theorem unitChart_diff (y : Y) : DifferentiableAt ℝ (fun z => (unitChart z).val) y :=
  pack.differentiableAt.comp y (embed_diff 1 y)

theorem chart_fderiv (y u : Y) :
    fderiv ℝ (fun z => (unitChart z).val) y u = pack (tangent 1 y u) := by
  let ln (t : ℝ) : Y := y+t • u
  have hh : HasDerivAt ln u 0 := by
    apply hasDerivAt_pi.mpr; intro j
    simpa [ln] using (hasDerivAt_const (0:ℝ) (y j)).fun_add ((hasDerivAt_id' (0:ℝ)).mul_const (u j))
  have h0 : y=ln 0 := by simp [ln]
  have hl := (unitChart_diff y).hasFDerivAt.comp_hasDerivAt_of_eq 0 hh h0
  have hr := pack.hasFDerivAt.comp_hasDerivAt 0 (embed_hasDerivAt 1 hh)
  have hrr : HasDerivAt ((fun z => (unitChart z).val) ∘ ln) (pack (tangent 1 y u)) 0 := by
    rw [h0]; exact hr
  exact hl.unique hrr

/-- Ordered row coordinates transported by the chosen orthonormal coordinate
basis use exactly the ordinary row determinant (basis matrices store columns). -/
theorem ambient_det_pack (rows : Matrix (Fin 8) (Fin 8) ℝ) :
    ambientBasis.toBasis.det (fun i => pack (rows i)) = rows.det := by
  rw [Module.Basis.det_apply]
  have h : ambientBasis.toBasis.toMatrix (fun i => pack (rows i)) = rows.transpose := by
    ext i j; exact pack_repr (rows j) i
  rw [h,Matrix.det_transpose]

def pullAngular (y : Y) : Y [⋀^Fin 7]→ₗ[ℝ] ℝ :=
  (angular (unitChart y)).compLinearMap (fderiv ℝ (fun z => (unitChart z).val) y).toLinearMap

private theorem basis_vec : (Pi.basisFun ℝ (Fin 7) : Fin 7 → Y)=unit := by
  funext i j; simp [Pi.basisFun_apply,Pi.single_apply,unit,eq_comm]

theorem pullAngular_basis (y : Y) : pullAngular y (Pi.basisFun ℝ (Fin 7)) = scale 1 y^7 := by
  rw [basis_vec]; simp only [pullAngular,AlternatingMap.compLinearMap_apply,angular,AlternatingMap.curryLeft_apply_apply]
  let T := fderiv ℝ (fun z => (unitChart z).val) y
  have hw : Matrix.vecCons (unitChart y).val (fun i => T (unit i)) = fun i => pack ((chartJac 1 y) i) := by
    funext i; cases i using Fin.cases with
    | zero =>
      change pack (embed 1 y) = pack (fun j => embed 1 y j/1)
      simp
    | succ j => exact chart_fderiv y (unit j)
  change ambientBasis.toBasis.det (Matrix.vecCons (unitChart y).val (fun i => T (unit i))) = _
  rw [hw,ambient_det_pack,chart_oriented_density 1 one_ne_zero]

private theorem standard_top (n : ℕ) : (coordinateVolume n) (Pi.basisFun ℝ (Fin n)) = 1 := by
  let m : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => Pi.basisFun ℝ (Fin n) i j)
  change m.det = 1
  have hm : m = 1 := by
    ext i j; simp [m,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [hm,Matrix.det_one]

private theorem standard_det (n : ℕ) : (coordinateVolume n).toAlternatingMap = (Pi.basisFun ℝ (Fin n)).det := by
  have h := (coordinateVolume n).toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin n))
  have ho : (coordinateVolume n).toAlternatingMap (Pi.basisFun ℝ (Fin n)) = 1 := standard_top n
  rwa [ho,one_smul] at h

private theorem top_by_basis {n : ℕ} (a : Coord n [⋀^Fin n]→ₗ[ℝ] ℝ) (c : ℝ)
    (h : a (Pi.basisFun ℝ (Fin n)) = c) : a = c • (coordinateVolume n).toAlternatingMap := by
  have he := a.eq_smul_basis_det (Pi.basisFun ℝ (Fin n))
  rwa [h,← standard_det] at he

theorem chart_angular (y : Y) : pullAngular y =
    (scale 1 y^7) • (coordinateVolume 7).toAlternatingMap :=
  top_by_basis (pullAngular y) _ (pullAngular_basis y)

/-- Complete coefficient/differential dictionary: the oriented pullback
used for covering descent equals the internal factor of ⋆F on the very
same stereographic chart, on every seven-tuple. -/
theorem stereographic_magnetic_plot (R f : ℝ) (y : Y) (v : Fin 7 → Y) :
    magneticPlot R f unitChart y v = sevenVolume R (-f) y v := by
  have hh := DFunLike.congr_fun (chart_angular y) v
  simp only [pullAngular,AlternatingMap.compLinearMap_apply,ContinuousLinearMap.coe_coe,smul_apply,smul_eq_mul] at hh
  unfold magneticPlot sevenVolume
  rw [hh]
  simp only [smul_apply,smul_eq_mul,ContinuousAlternatingMap.coe_toAlternatingMap]
  have h : internalScale R y = R*scale 1 y := by
    change 2*R/(1+Stereographic.sq y)=R*(2*1/(1+Stereographic.sq y)); ring
  rw [h]; ring

end AdS4CFT3.LensFluxChart
