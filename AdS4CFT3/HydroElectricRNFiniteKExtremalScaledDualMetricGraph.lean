import AdS4CFT3.HydroElectricRNFiniteKExtremalScaledLongMatrix
import AdS4CFT3.HydroElectricRNFiniteKExtremalAxialScaledMatrix
import AdS4CFT3.HydroElectricRNFiniteKExtremalDualMetricLabGraph
/-!
# Physical common-normalization all-angle metric-driven lab graph

The truly covariant displacement differs from the printed
canonical axial coefficient under an independent metric
drive. Its corrected Z=G_YA/2−μ/k and physical electric
normalization A₀=2y/(-s) are used throughout this graph.
The positive-real diagonal L,U and hence source determinant
remain the actual strictly positive-real ones. Arbitrary
two metric and two electrical sources determine one
electric representative; all four lab current/normal
response rows then follow by the exact Schur complement.
The sign b in this lab chart is the negative of the
oriented bulk Hodge parameter in Planar.Dyon.rotate.
-/
noncomputable section
set_option maxHeartbeats 450000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_scaled_extremal_dual_metric (F:ExtremePhysicalFamily) {s:ℂ} (S:0≤s.re) (s0:s≠0):
    ∃R:Readout,∃U GYY GYA GAA:ℂ,
      U=GAA/(-s)∧0<(longitudinalL s R).re∧0<U.re∧
      ∀c b:ℝ,c^2+b^2=1→∀h g Ex Ey:ℂ,
        let L:=longitudinalL s R
        let V:=longitudinalV (F.μ*F.q) F.μ s R
        let Z:=scaledMetricCurrent F.μ (F.μ*F.q) GYA
        let W:=longitudinalW (F.μ*F.q) R
        let T:=longitudinalT R
        let N:=2*GYA/(-s)
        let x:=dualMetricOrigX L U V Z c b h g Ex Ey
        let y:=dualMetricOrigY L U V Z c b h g Ex Ey
        ActualScaledLongitudinal F s R h x∧
        ActualScaledTransverse F.μ (F.μ*F.q) s GYY GYA GAA g y∧
        labDen L U c b≠0∧
        (c:ℂ)*x+(b:ℂ)*(U*y+Z*g)=Ex∧
        (c:ℂ)*y-(b:ℂ)*(L*x+V*h)=Ey∧
        (c:ℂ)*(L*x+V*h)+(b:ℂ)*y=
          L/labDen L U c b*Ex+labHall L U c b*Ey+
          (c:ℂ)*V/labDen L U c b*h-(b:ℂ)*L*Z/labDen L U c b*g∧
        (c:ℂ)*(U*y+Z*g)-(b:ℂ)*x=
          U/labDen L U c b*Ey-labHall L U c b*Ex+
          (b:ℂ)*U*V/labDen L U c b*h+(c:ℂ)*Z/labDen L U c b*g∧
        W*x+T*h=(c:ℂ)*W/labDen L U c b*Ex-(b:ℂ)*U*W/labDen L U c b*Ey+
          (T-(b:ℂ)^2*W*U*V/labDen L U c b)*h-(c:ℂ)*(b:ℂ)*W*Z/labDen L U c b*g∧
        GYY*g+N*y=(b:ℂ)*L*N/labDen L U c b*Ex+(c:ℂ)*N/labDen L U c b*Ey+
          (c:ℂ)*(b:ℂ)*N*V/labDen L U c b*h+
          (GYY-(b:ℂ)^2*L*N*Z/labDen L U c b)*g∧
        (∀x' y':ℂ,(c:ℂ)*x'+(b:ℂ)*(U*y'+Z*g)=Ex→
          (c:ℂ)*y'-(b:ℂ)*(L*x'+V*h)=Ey→x'=x∧y'=y):=by
  let k:=F.μ*F.q
  let n:=2*F.μ
  have hk:k≠0:=mul_ne_zero F.μ0.ne' F.q0
  have n2:n^2=12:=by dsimp [n];nlinarith [F.μsq]
  have cm:(k*n)^2=4*3*F.K:=by unfold ExtremePhysicalFamily.K;change (k*n)^2=4*3*k^2;rw [mul_pow,n2];ring
  obtain ⟨p,m,_,_,E⟩:=actual_extremal_longitudinal_matrix F.Kpos F.μ0.ne' S s0
  let R:=FluidGravity.DyonicEquilibrium.Longitudinal.response 3 (F.K:ℂ) (F.μ:ℂ)
    (rootP 3 F.K:ℂ) (rootM 3 F.K:ℂ) p m
  obtain ⟨ψ,ψd,v,vd,I,B,Lp⟩:=F.actual_longitudinal_admittance_positive S s0
  have H:(F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v).a_t=R.densityElectric:=by
    have J:=(E 0 1 zeroLabMetric _ ψ ψd v vd I B).2
    simpa [extremalChargeReadout,zeroLabMetric,Readout.charge,R] using J
  rw [H] at Lp
  obtain ⟨ap,am,_,_,AR⟩:=ext_axial_actual_response_matrix F.Kpos cm S s0
  let GYY:=extResponseYY F.K ap am
  let GYA:=extResponseYA F.K (k*n) ap am
  let GAA:=extResponseAA F.K ap am
  let U:=GAA/(-s)
  obtain ⟨Y,D,A,DA,P,y0,a0,_⟩:=extremal_complete_mixed_dirichlet F.Kpos cm S s0 0 1
  have Up:=actual_extremal_transverse_positive_real F.Kpos cm S s0 P y0 a0
  have E0:canonical s A DA=GAA:=by simpa [y0,a0,GAA] using (AR Y D A DA P).2
  rw [E0] at Up
  refine ⟨R,U,GYY,GYA,GAA,rfl,Lp,Up,?_⟩
  intro c b angle h g Ex Ey
  let L:=longitudinalL s R
  let V:=longitudinalV k F.μ s R
  let Z:=scaledMetricCurrent F.μ k GYA
  let W:=longitudinalW k R
  let T:=longitudinalT R
  let N:=2*GYA/(-s)
  let x:=dualMetricOrigX L U V Z c b h g Ex Ey
  let y:=dualMetricOrigY L U V Z c b h g Ex Ey
  have det:=ext_lab_den_nonzero Lp Up angle
  obtain ⟨a,b',jx,jy,en,sh⟩:=dual_metric_lab_source_graph (V:=V) (Z:=Z) (W:=W) (T:=T)
    (M:=GYY) (N:=N) angle det h g Ex Ey
  have Long:=actual_scaled_longitudinal_of_matrix F S s0 E h x
  have Ax:=actual_scaled_transverse_of_matrix F.μ0.ne' F.μsq hk S s0 AR g y
  exact ⟨Long,Ax,det,a,b',jx,jy,en,sh,fun x' y' X Y=>dual_metric_lab_unique det h g Ex Ey x' y' X Y⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
