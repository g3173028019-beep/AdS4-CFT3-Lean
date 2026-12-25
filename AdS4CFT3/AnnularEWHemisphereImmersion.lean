import AdS4CFT3.AnnularEWGeodesicLift

/-!
# Actual hemisphere immersion of any planar parameter map

Lift a C² coordinate map into the fixed Poincaré hemisphere and use
true spatial derivatives along every parameter line. Its H³ area
density is exactly twice the absolute Cartesian Jacobian, including
at the axis and at degenerate points of the parametrization.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

def AreaChart.body (F : AreaChart) (b : ℝ) (q : ChartPlane) := hemLift b (F.X q) (F.Y q)
def mapTangent (p : ChartPlane→UpperCoord) (q v : ChartPlane) : UpperCoord :=
  ⟨directional (fun k=>(p k).x) v q,directional (fun k=>(p k).y) v q,directional (fun k=>(p k).z) v q⟩

theorem AreaChart.body_derivatives (F : AreaChart) (b : ℝ) :
    Differentiable ℝ (fun k=>(F.body b k).x) ∧ Differentiable ℝ (fun k=>(F.body b k).y) ∧
    Differentiable ℝ (fun k=>(F.body b k).z) := by
  have X := F.regularX.differentiable (by decide)
  have Y := F.regularY.differentiable (by decide)
  have P : Differentiable ℝ F.p := (X.pow 2).add (Y.pow 2)
  have U : Differentiable ℝ (fun k=>1+F.p k) := (differentiable_const (1:ℝ)).add P
  have V : Differentiable ℝ (fun k=>2+F.p k) := (differentiable_const (2:ℝ)).add P
  have pos (q) : 0<1+F.p q := add_pos_of_pos_of_nonneg zero_lt_one (F.p_nonnegative q)
  have T : Differentiable ℝ (fun k=>sqrt (2+F.p k)) := V.sqrt (fun q=>(add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<2) (F.p_nonnegative q)).ne')
  have I : Differentiable ℝ (fun k=>(1+F.p k)⁻¹) := U.inv (fun q=>(pos q).ne')
  have N : Differentiable ℝ (fun k=>b*sqrt (2+F.p k)) := (differentiable_const b).mul T
  have R : Differentiable ℝ (fun k=>b*sqrt (2+F.p k)/(1+F.p k)) := by
    simp_rw [div_eq_mul_inv]; exact N.mul I
  have Z : Differentiable ℝ (fun k=>b/(1+F.p k)) := by
    simp_rw [div_eq_mul_inv]; exact (differentiable_const b).mul I
  exact ⟨R.mul X,R.mul Y,Z⟩

def AreaChart.hemisphere (F : AreaChart) {b : ℝ} (bp : 0<b) : SpatialImmersion where
  point := F.body b
  tangent := mapTangent (F.body b)
  upper := fun q=>lift_upper bp _ _
  actual := by
    intro q w
    obtain ⟨X,Y,Z⟩ := F.body_derivatives b
    exact ⟨direction_linear _ (X q) w,direction_linear _ (Y q) w,direction_linear _ (Z q) w⟩
  smoothX := by
    have e : (fun q=>planeX (F.body b q))=F.X := funext (fun q=>(projection_inverts_lift bp _ _).1)
    rw [e]; exact F.regularX
  smoothY := by
    have e : (fun q=>planeY (F.body b q))=F.Y := funext (fun q=>(projection_inverts_lift bp _ _).2)
    rw [e]; exact F.regularY

theorem AreaChart.hemisphere_chart (F : AreaChart) {b : ℝ} (bp : 0<b) : (F.hemisphere bp).chart=F := by
  have X : (F.hemisphere bp).chart.X=F.X := funext (fun q=>(projection_inverts_lift bp _ _).1)
  have Y : (F.hemisphere bp).chart.Y=F.Y := funext (fun q=>(projection_inverts_lift bp _ _).2)
  have same : ∀(A B:AreaChart),A.X=B.X → A.Y=B.Y → A=B := by
    rintro ⟨x,y,h,k⟩ ⟨z,w,l,m⟩ rfl rfl; rfl
  exact same _ _ X Y

theorem AreaChart.hemisphere_density (F : AreaChart) {b : ℝ} (bp : 0<b) (q : ChartPlane) :
    (F.hemisphere bp).density q=2*|F.jac eS eT q| := by
  let M:=F.hemisphere bp
  have ort (v : ChartPlane) : dot3 (M.point q) (M.tangent q v)=0 := by
    have D := lift_tangent_orthogonal (M.actual q v) (M.upper _) (b:=b) (fun s=>lift_sphere bp _ _)
    simpa [lineAt] using D
  change areaGram (M.point q) _ _=_
  rw [hemispherical_saturation (M.upper q) (ort eS) (ort eT),←global_flux_jacobian (M.upper q),
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have A := M.tangents eS q
  have B := M.tangents eT q
  have E : M.chart=F := F.hemisphere_chart bp
  rw [E] at A B
  simp only [AreaChart.jac,A.1,A.2,B.1,B.2]

#print axioms AreaChart.hemisphere_density
end AdS4CFT3.AnnularRT.Wedge
