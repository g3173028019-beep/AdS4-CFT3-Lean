import AdS4CFT3.HydroElectricRNFiniteKExtremalDualMetricTransverse
import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicMetricActual
/-!
# Full two-metric-drive physical extremal dyonic graph

At each nonzero closed-causal frequency and finite physical
momentum, independent longitudinal and transverse metric
invariants and independent laboratory electric sources
have a unique Hodge-source inversion. The actual electric
representative is built from the previously proven direct
covariant longitudinal and transverse fields. The canonical
transverse stress is further tied to actual integrated
Schwarzschild cubic normal data, including the charged Ward
contact, while the laboratory electric source/current and
normal response Schur complements are exact.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def ActualDualLongitudinal (F:ExtremePhysicalFamily) (s:ℂ) (R:Readout) (h x:ℂ):Prop:=
  ∃ψ ψd v vd:ℝ→ℂ,
    let M:=metricDrivenSource F h
    let G:=electricDrivenSource F x
    let P:=F.normalFromPair s M G ψ v
    InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd∧
      CoupledUV 3 F.K F.μ s h (-I*((F.μ*F.q:ℝ):ℂ)*x) M P ψ ψd v vd∧
      ExtremeEFDirectOn F s ψ ψd v vd∧
      extremalEnergyReadout M P=longitudinalW (F.μ*F.q) R*x+longitudinalT R*h∧
      -I*s/((F.μ*F.q:ℝ):ℂ)*extremalChargeReadout F.K F.μ M P=
        longitudinalL s R*x+longitudinalV (F.μ*F.q) F.μ s R*h

theorem ext_dual_Longitudinal_witness {F:ExtremePhysicalFamily} {s:ℂ} {R:Readout} {U:ℂ}
    (G:∀c b:ℝ,c^2+b^2=1→∀h Ex Ey:ℂ,
      let L:=longitudinalL s R
      let V:=longitudinalV (F.μ*F.q) F.μ s R
      let W:=longitudinalW (F.μ*F.q) R
      let T:=longitudinalT R
      let x:=metricOrigX L U V c b h Ex Ey
      let y:=metricOrigY L U V c b h Ex Ey
      ActualMetricDrivenGraph F s R U h x y∧labDen L U c b≠0∧
      (c:ℂ)*x+(b:ℂ)*U*y=Ex∧
      (c:ℂ)*y-(b:ℂ)*(L*x+V*h)=Ey∧
      W*x+T*h=(c:ℂ)*W/labDen L U c b*Ex-(b:ℂ)*U*W/labDen L U c b*Ey+
        (T-(b:ℂ)^2*W*U*V/labDen L U c b)*h)
    (h x:ℂ):ActualDualLongitudinal F s R h x:=by
  have H:ActualMetricDrivenGraph F s R U h x 0:=by
    simpa [metricOrigX,metricOrigY,labDen] using (G 1 0 (by norm_num) h x 0).1
  exact H.longitudinal

theorem actual_extremal_full_dual_metric_driven {F:ExtremePhysicalFamily} {s:ℂ}
    (S:0≤s.re) (s0:s≠0):
    ∃R:Readout,∃U GYY GYA GAA:ℂ,
      U=GAA/(-s)∧0<(longitudinalL s R).re∧0<U.re∧
      ∀c b:ℝ,c^2+b^2=1→∀h g Ex Ey:ℂ,
        let L:=longitudinalL s R
        let V:=longitudinalV (F.μ*F.q) F.μ s R
        let W:=longitudinalW (F.μ*F.q) R
        let T:=longitudinalT R
        let N:=GYA/(-s)
        let x:=dualMetricOrigX L U V GYA c b h g Ex Ey
        let y:=dualMetricOrigY L U V GYA c b h g Ex Ey
        ActualDualLongitudinal F s R h x∧
        ActualDualTransverse (F.μ*F.q) (2*F.μ) s GYY GYA GAA g y∧
        labDen L U c b≠0∧
        (c:ℂ)*x+(b:ℂ)*(U*y+GYA*g)=Ex∧
        (c:ℂ)*y-(b:ℂ)*(L*x+V*h)=Ey∧
        (c:ℂ)*(L*x+V*h)+(b:ℂ)*y=
          L/labDen L U c b*Ex+labHall L U c b*Ey+(c:ℂ)*V/labDen L U c b*h-
            (b:ℂ)*L*GYA/labDen L U c b*g∧
        (c:ℂ)*(U*y+GYA*g)-(b:ℂ)*x=
          U/labDen L U c b*Ey-labHall L U c b*Ex+(b:ℂ)*U*V/labDen L U c b*h+
            (c:ℂ)*GYA/labDen L U c b*g∧
        W*x+T*h=(c:ℂ)*W/labDen L U c b*Ex-(b:ℂ)*U*W/labDen L U c b*Ey+
          (T-(b:ℂ)^2*W*U*V/labDen L U c b)*h-
            (c:ℂ)*(b:ℂ)*W*GYA/labDen L U c b*g∧
        GYY*g+N*y=(b:ℂ)*L*N/labDen L U c b*Ex+(c:ℂ)*N/labDen L U c b*Ey+
          (c:ℂ)*(b:ℂ)*N*V/labDen L U c b*h+
          (GYY-(b:ℂ)^2*L*N*GYA/labDen L U c b)*g∧
        (∀x' y':ℂ,(c:ℂ)*x'+(b:ℂ)*(U*y'+GYA*g)=Ex→
          (c:ℂ)*y'-(b:ℂ)*(L*x'+V*h)=Ey→x'=x∧y'=y):=by
  let k:=F.μ*F.q
  let n:=2*F.μ
  have hk:k≠0:=mul_ne_zero F.μ0.ne' F.q0
  have n2:n^2=12:=by dsimp [n];nlinarith [F.μsq]
  have cm:(k*n)^2=4*3*F.K:=by unfold ExtremePhysicalFamily.K;change (k*n)^2=4*3*k^2;rw [mul_pow,n2];ring
  obtain ⟨R,U,Lp,Up,G⟩:=actual_extremal_metric_driven_all_angle F S s0
  obtain ⟨a,b,_,_,AR⟩:=ext_axial_actual_response_matrix F.Kpos cm S s0
  let GYY:=extResponseYY F.K a b
  let GYA:=extResponseYA F.K (k*n) a b
  let GAA:=extResponseAA F.K a b
  have W:ActualMetricDrivenGraph F s R U 0 0 1:=by
    simpa [metricOrigX,metricOrigY,labDen] using (G 1 0 (by norm_num) 0 0 1).1
  obtain ⟨Y,D,A,DA,V,Y0,A0,_,E⟩:=W.transverse
  have Eq:U=GAA/(-s):=by
    have H:canonical s A DA=GAA/(-s):=by
      have J:canonical s A DA=GYA*Y 0+GAA*A 0:=(AR Y D A DA V).2
      rw [J,Y0,A0]
      ring
    rw [mul_one] at E
    exact E.symm.trans H
  refine ⟨R,U,GYY,GYA,GAA,Eq,Lp,Up,?_⟩
  intro c b angle h g Ex Ey
  let L:=longitudinalL s R
  let V:=longitudinalV k F.μ s R
  let W:=longitudinalW k R
  let T:=longitudinalT R
  let N:=GYA/(-s)
  let x:=dualMetricOrigX L U V GYA c b h g Ex Ey
  let y:=dualMetricOrigY L U V GYA c b h g Ex Ey
  have det:=ext_lab_den_nonzero Lp Up angle
  obtain ⟨a,b,jx,jy,en,sh⟩:=dual_metric_lab_source_graph (V:=V) (Z:=GYA) (W:=W) (T:=T)
    (M:=GYY) (N:=N) angle det h g Ex Ey
  have Long:ActualDualLongitudinal F s R h x:=ext_dual_Longitudinal_witness G h x
  have Ax:ActualDualTransverse k n s GYY GYA GAA g y:=
    actual_extremal_dual_transverse_of_matrix hk n2 S s0 AR g y
  exact ⟨Long,Ax,det,a,b,jx,jy,en,sh,fun x' y' X Y=>dual_metric_lab_unique det h g Ex Ey x' y' X Y⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
