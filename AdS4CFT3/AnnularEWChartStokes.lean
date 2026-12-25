import AdS4CFT3.AnnularEWChartCurl
import AdS4CFT3.AnnularEWFluxJacobian

/-!
# Cartesian Stokes bound for a true spatial chart

The primitive is evaluated on all four oriented boundary edges of a
unit-square parametrization. By the divergence theorem, its circulation
is the gated signed projected area, whose absolute density is bounded
by the induced H³ spatial area even when the chart hits the polar axis.
The proof does not require a regular angular foliation or positive
angular Jacobian.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

def eS : ChartPlane := (1,0)
def eT : ChartPlane := (0,1)
def squareDom := Icc ((0,0):ChartPlane) (1,1)
def AreaChart.circulation (F : AreaChart) (n : ℕ) (c : ℝ) :=
  (∫s in (0:ℝ)..1,F.form n c eS (s,0))+(∫t in (0:ℝ)..1,F.form n c eT (1,t))-
  (∫s in (0:ℝ)..1,F.form n c eS (s,1))-(∫t in (0:ℝ)..1,F.form n c eT (0,t))

theorem gateB_continuous (n : ℕ) : Continuous (gateB n) := by
  apply (continuous_const.sub (continuous_id.pow (n+1))).if_le continuous_const continuous_id continuous_const
  intro x h; change x=1 at h; change (1:ℝ)-x^(n+1)=0; rw [h,one_pow,sub_self]

def AreaChart.signed (F : AreaChart) (n : ℕ) (c : ℝ) (q : ChartPlane) :=
  2*gateB n (F.p q/c)*F.jac eS eT q

theorem AreaChart.signed_continuous (F : AreaChart) (n : ℕ) (c : ℝ) : Continuous (F.signed n c) := by
  have P : Continuous F.p := (F.regularX.continuous.pow 2).add (F.regularY.continuous.pow 2)
  have V (v : ChartPlane) := (directional_smooth F.regularX v).continuous
  have W (v : ChartPlane) := (directional_smooth F.regularY v).continuous
  have J : Continuous (F.jac eS eT) := ((V eS).mul (W eT)).sub ((V eT).mul (W eS))
  exact (continuous_const.mul ((gateB_continuous n).comp (P.div_const c))).mul J

theorem AreaChart.stokes (F : AreaChart) (n : ℕ) {c : ℝ} (cp : 0<c) :
    (∫q in squareDom,F.signed n c q)=F.circulation n c := by
  let f:=F.form n c eT
  let g:=fun q=> -F.form n c eS q
  have J : ∀q:ChartPlane,fderiv ℝ f q (1,0)+fderiv ℝ g q (0,1)=F.signed n c q := by
    intro q; change _+fderiv ℝ (-F.form n c eS) q (0,1)=_
    rw [fderiv_neg]
    change directional (F.form n c eT) eS q+ -(directional (F.form n c eS) eT q)=_
    rw [←sub_eq_add_neg]; exact F.pulled_curl n cp eS eT q
  have H := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
    ((0,0):ChartPlane) ((1,1):ChartPlane) (show ((0,0):ChartPlane)≤(1,1) from ⟨zero_le_one,zero_le_one⟩)
    (F.form_regular n c eT).continuous.continuousOn (F.form_regular n c eS).continuous.neg.continuousOn
    (fun q _=>(F.form_regular n c eT q).hasFDerivAt) (fun q _=>(F.form_regular n c eS q).neg.hasFDerivAt)
    (by simp_rw [J]; exact (F.signed_continuous n c).continuousOn.integrableOn_compact isCompact_Icc)
  simp_rw [J] at H
  unfold squareDom circulation
  rw [H]; dsimp [f,g]; simp only [intervalIntegral.integral_neg]; ring

structure SpatialImmersion where
  point : ChartPlane→UpperCoord
  tangent : ChartPlane→ChartPlane→UpperCoord
  upper : ∀q,0<(point q).z
  actual : ∀q w,VelocityAt (fun s=>point (lineAt q w s)) (tangent q w) 0
  smoothX : ContDiff ℝ 2 (fun q=>planeX (point q))
  smoothY : ContDiff ℝ 2 (fun q=>planeY (point q))

def SpatialImmersion.chart (M : SpatialImmersion) : AreaChart := ⟨_,_,M.smoothX,M.smoothY⟩
def SpatialImmersion.density (M : SpatialImmersion) (q : ChartPlane) :=
  areaGram (M.point q) (M.tangent q eS) (M.tangent q eT)

theorem SpatialImmersion.tangents (M : SpatialImmersion) (v q : ChartPlane) :
    directional M.chart.X v q=rateX (M.point q) (M.tangent q v) ∧
    directional M.chart.Y v q=rateY (M.point q) (M.tangent q v) := by
  have E : lineAt q v 0=q := by simp [lineAt]
  have H := global_plane_d (M.actual q v) (M.upper (lineAt q v 0))
  rw [E] at H
  exact ⟨(direction_linear _ (M.smoothX.differentiable (by decide) q) v).unique H.1,
         (direction_linear _ (M.smoothY.differentiable (by decide) q) v).unique H.2⟩

theorem SpatialImmersion.comass (M : SpatialImmersion) (n : ℕ) {c : ℝ} (cp : 0<c) (q : ChartPlane) :
    |M.chart.signed n c q|≤M.density q := by
  have B := gate_range n (div_nonneg (M.chart.p_nonnegative q) cp.le)
  have T := projection_decreases_area (M.upper q) (M.tangent q eS) (M.tangent q eT)
  have H : 2*|M.chart.jac eS eT q|≤M.density q := by
    simpa only [AreaChart.jac,(M.tangents eS q).1,(M.tangents eS q).2,
      (M.tangents eT q).1,(M.tangents eT q).2,SpatialImmersion.density] using T
  unfold AreaChart.signed
  rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) B.1)]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) B.2) (abs_nonneg _)).trans H

theorem SpatialImmersion.flux_le_area (M : SpatialImmersion) (n : ℕ) {c : ℝ} (cp : 0<c)
    (finite : IntegrableOn M.density squareDom) : M.chart.circulation n c≤∫q in squareDom,M.density q := by
  rw [←M.chart.stokes n cp]; apply integral_mono_ae ((M.chart.signed_continuous n c).continuousOn.integrableOn_compact isCompact_Icc) finite
  exact Eventually.of_forall (fun q=>(le_abs_self _).trans (M.comass n cp q))

#print axioms AreaChart.stokes
#print axioms SpatialImmersion.flux_le_area
end AdS4CFT3.AnnularRT.Wedge
