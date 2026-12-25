import AdS4CFT3.ThermalHairPolarDynamicRobinUVScale
import AdS4CFT3.ThermalHairPolarDynamicUVFaceBounds

/-!
# Robin BF face estimate including the running logarithmic coordinate

The new parameter theta is retained as a tangential coordinate
of the BF face. Thus the scalar quotient is bounded without
requiring theta to vanish as fast as rho (indeed it only decays
as an inverse logarithm). The physical corrected numerator is
C¹ and vanishes for every theta on the exact BF face.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter
open scoped Topology

abbrev RobinCoordinates:=Coordinates×ℝ

def robinCoordinateScalar (g l:ℝ) (x:RobinCoordinates):ℝ:=
  robinV22scaled (fromCoordinates g l x.1) x.2

theorem robin_scalar_smooth (g l:ℝ) (x:RobinCoordinates)
    (H:Nondegenerate (fromCoordinates g l x.1)):
    ContDiffAt ℝ 1 (robinCoordinateScalar g l) x:=by
  have hd:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).d) x:=by
    change ContDiffAt ℝ 1 (fun y:RobinCoordinates=>y.1 0) x
    have h:ContDiffAt ℝ 1 (fun y:Coordinates=>y 0) x.1:=by fun_prop
    exact h.comp x contDiffAt_fst
  have hF:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).F) x:=by
    change ContDiffAt ℝ 1 (fun y:RobinCoordinates=>y.1 1) x
    have h:ContDiffAt ℝ 1 (fun y:Coordinates=>y 1) x.1:=by fun_prop
    exact h.comp x contDiffAt_fst
  have hL:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).L) x:=by
    change ContDiffAt ℝ 1 (fun y:RobinCoordinates=>y.1 2) x
    have h:ContDiffAt ℝ 1 (fun y:Coordinates=>y 2) x.1:=by fun_prop
    exact h.comp x contDiffAt_fst
  have hP':ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).P) x:=by
    change ContDiffAt ℝ 1 (fun y:RobinCoordinates=>y.1 3) x
    have h:ContDiffAt ℝ 1 (fun y:Coordinates=>y 3) x.1:=by fun_prop
    exact h.comp x contDiffAt_fst
  have hQ:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).Q) x:=by
    change ContDiffAt ℝ 1 (fun y:RobinCoordinates=>y.1 4) x
    have h:ContDiffAt ℝ 1 (fun y:Coordinates=>y 4) x.1:=by fun_prop
    exact h.comp x contDiffAt_fst
  have hρ:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).rho) x:=by
    change ContDiffAt ℝ 1 (fun y:RobinCoordinates=>y.1 5) x
    have h:ContDiffAt ℝ 1 (fun y:Coordinates=>y 5) x.1:=by fun_prop
    exact h.comp x contDiffAt_fst
  have hg:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).gamma) x:=contDiffAt_const
  have hl:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>(fromCoordinates g l y.1).lam) x:=contDiffAt_const
  have hf0:=H.speed
  have hd0:=H.lapse
  have hl0:=H.ell
  have hg0:=H.coupling
  have hL2:=H.angular
  have hT0:=H.total
  have hθ:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>y.2) x:=contDiffAt_snd
  have e:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>E (fromCoordinates g l y.1)) x:=by
    simp only [E];fun_prop
  have t:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>T (fromCoordinates g l y.1)) x:=by
    simp only [T];fun_prop
  have fd:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>FDot (fromCoordinates g l y.1)) x:=by
    simp only [FDot];fun_prop
  have hv':ContDiffAt ℝ 1 (fun y:RobinCoordinates=>hV (fromCoordinates g l y.1)) x:=by
    simp only [hV];fun_prop (disch := first | assumption | positivity)
  have b:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>Bhat (fromCoordinates g l y.1)) x:=by
    simp only [Bhat];fun_prop (disch := first | assumption | positivity)
  have k2:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>K12 (fromCoordinates g l y.1)) x:=by
    simp only [K12];fun_prop (disch := first | assumption | positivity)
  have k3:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>K22 (fromCoordinates g l y.1)) x:=by
    simp only [K22];fun_prop (disch := first | assumption | positivity)
  have dr:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>drift22 (fromCoordinates g l y.1)) x:=by
    simp only [drift22];fun_prop
  have c:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>cHat (fromCoordinates g l y.1)) x:=by
    simp only [cHat];fun_prop (disch := first | assumption | positivity)
  have extra:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>extraBload (fromCoordinates g l y.1)) x:=by
    simp only [extraBload];fun_prop
  have eb:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>extraBhat (fromCoordinates g l y.1)) x:=by
    simp only [extraBhat];fun_prop (disch := first | assumption | positivity)
  have bh:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>bHat (fromCoordinates g l y.1)) x:=by
    simp only [bHat];fun_prop
  have cb:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>correctedBhat (fromCoordinates g l y.1)) x:=by
    simp only [correctedBhat];fun_prop
  have rd:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>robinBhatDot (fromCoordinates g l y.1) y.2) x:=by
    simp only [robinBhatDot];fun_prop
  have rb:ContDiffAt ℝ 1 (fun y:RobinCoordinates=>robinBhat (fromCoordinates g l y.1) y.2) x:=by
    simp only [robinBhat];fun_prop
  have v:ContDiffAt ℝ 1 (fun y:Coordinates=>correctedV22scaled (fromCoordinates g l y)) x.1:=
    (regular_normalized_potentials g l x.1 H).2.2
  have v':ContDiffAt ℝ 1 (fun y:RobinCoordinates=>correctedV22scaled (fromCoordinates g l y.1)) x:=
    v.comp x contDiffAt_fst
  unfold robinCoordinateScalar
  simp only [robinV22scaled]
  fun_prop

theorem robin_face_projection_zero (g l theta:ℝ) (x:Coordinates)
    (H:Nondegenerate (fromCoordinates g l (bfProjection x))):
    robinCoordinateScalar g l (bfProjection x,theta)=0:=by
  change robinV22scaled (fromCoordinates g l (bfProjection x)) theta=0
  rw [bf_projection_data] at H ⊢
  let q:=fromCoordinates g l x
  apply robin_scalar_face_exact q theta H.lapse H.ell H.coupling H.harmonic H.angular
  have t:=H.total
  change q.L+2*q.gamma*q.d*q.P^2≠0 at t
  convert t using 1 <;> ring

theorem robin_face_projection_distance (x:Coordinates) (theta C:ℝ)
    (C1:1≤C) (p:0≤x 5) (f:|x 1-x 0|≤C*x 5) (m:|x 6+9/4|≤C*x 5):
    ‖((x,theta):RobinCoordinates)-(bfProjection x,theta)‖≤C*x 5:=by
  change ‖(x-bfProjection x,theta-theta)‖≤C*x 5
  rw [sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact scalar_face_distance x C1 p f m

set_option maxHeartbeats 400000 in
theorem robin_scalar_UV_bounded {g l C:ℝ} {x:ℝ → Coordinates} {theta:ℝ→ℝ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0)
    (X:Tendsto x atTop (𝓝 (uvOrigin l))) (Th:Tendsto theta atTop (𝓝 0)) (C1:1≤C)
    (P:∀ᶠ r in atTop,0<x r 5)
    (F:∀ᶠ r in atTop,|x r 1-x r 0|≤C*x r 5)
    (M:∀ᶠ r in atTop,|x r 6+9/4|≤C*x r 5):
    ∃ K:ℝ,0≤K ∧ ∀ᶠ r in atTop,
      ‖robinV22scaled (fromCoordinates g l (x r)) (theta r)/x r 5‖≤K:=by
  let u:ℝ → RobinCoordinates:=fun r=>(x r,theta r)
  let v:ℝ → RobinCoordinates:=fun r=>(bfProjection (x r),theta r)
  have U:Tendsto u atTop (𝓝 (uvOrigin l,0)):=X.prodMk_nhds Th
  have V:Tendsto v atTop (𝓝 (uvOrigin l,0)):=(bf_projection_limit X).prodMk_nhds Th
  have smooth:ContDiffAt ℝ 1 (robinCoordinateScalar g l) (uvOrigin l,0):=
    robin_scalar_smooth g l _ (uv_origin_nondegenerate g l gn ln l2)
  have H:=coordinates_eventually_nondegenerate gn ln l2 (bf_projection_limit X)
  have Z:∀ᶠ r in atTop,robinCoordinateScalar g l (v r)=0:=by
    exact H.mono fun r h=>robin_face_projection_zero g l (theta r) (x r) h
  have B:∀ᶠ r in atTop,‖u r-v r‖≤C*x r 5:=by
    filter_upwards [P,F,M] with r p f m
    exact robin_face_projection_distance (x r) (theta r) C C1 p.le f m
  exact smooth_face_quotient_bounded (E:=RobinCoordinates) (f:=robinCoordinateScalar g l)
    (x:=u) (y:=v) (rho:=fun r=>x r 5) (a:=(uvOrigin l,0)) (C:=C)
    smooth U V Z P B (by linarith)

#print axioms robin_scalar_UV_bounded
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
