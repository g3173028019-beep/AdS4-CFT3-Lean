import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicMetricGraph
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

theorem actual_extremal_metric_driven_all_angle (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0):
    ∃R:Readout,∃U:ℂ,0<(longitudinalL s R).re∧0<U.re∧
      ∀c b:ℝ,c^2+b^2=1→∀h Ex Ey:ℂ,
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
          (T-(b:ℂ)^2*W*U*V/labDen L U c b)*h:=by
  let k:=F.μ*F.q
  let n:=2*F.μ
  have hk:k≠0:=mul_ne_zero F.μ0.ne' F.q0
  have n2:n^2=12:=by dsimp [n];nlinarith [F.μsq]
  have cm:(k*n)^2=4*3*F.K:=by unfold ExtremePhysicalFamily.K;change (k*n)^2=4*3*k^2;rw [mul_pow,n2];ring
  obtain ⟨p,m,_,_,E⟩:=actual_extremal_longitudinal_matrix F.Kpos F.μ0.ne' S s0
  let R:=FluidGravity.DyonicEquilibrium.Longitudinal.response 3 (F.K:ℂ) (F.μ:ℂ) (rootP 3 F.K:ℂ) (rootM 3 F.K:ℂ) p m
  obtain ⟨ψ,ψd,v,vd,G,B,Lp⟩:=F.actual_longitudinal_admittance_positive S s0
  have H: (F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v).a_t=R.densityElectric:=by
    have J:=(E 0 1 zeroLabMetric _ ψ ψd v vd G B).2
    simpa [extremalChargeReadout,zeroLabMetric,Readout.charge,R] using J
  rw [H] at Lp
  obtain ⟨ap,am,_,_,AR⟩:=ext_axial_actual_response_matrix F.Kpos cm S s0
  let GAA:=extResponseAA F.K ap am
  let U:=GAA/(-s)
  obtain ⟨Y,DY,A,DA,P,y0,a0,_⟩:=extremal_complete_mixed_dirichlet F.Kpos cm S s0 0 1
  have Ap:=actual_extremal_transverse_positive_real F.Kpos cm S s0 P y0 a0
  have E0:canonical s A DA=GAA:=by simpa [y0,a0,GAA] using (AR Y DY A DA P).2
  rw [E0] at Ap
  refine ⟨R,U,Lp,Ap,?_⟩
  intro c b angle h Ex Ey
  let L:=longitudinalL s R
  let V:=longitudinalV k F.μ s R
  let W:=longitudinalW k R
  let T:=longitudinalT R
  let x:=metricOrigX L U V c b h Ex Ey
  let y:=metricOrigY L U V c b h Ex Ey
  have det:=ext_lab_den_nonzero Lp Ap angle
  obtain ⟨q₁,q₂,_,_,q₃⟩:=metric_lab_graph (V:=V) (W:=W) (T:=T) angle det h Ex Ey
  refine ⟨?_,det,q₁,q₂,q₃⟩
  constructor
  · let M:=metricDrivenSource F h
    let G:=electricDrivenSource F x
    obtain ⟨φ,φd,v,vd,A,B,_⟩:=F.actual_coupled_extremal S s0 M G
    rw [metric_drive_actual_h,metric_drive_actual_z] at B
    obtain ⟨E1,E2⟩:=E h (-I*(k:ℂ)*x) M _ φ φd v vd A B
    obtain ⟨J1,J2⟩:=physical_complex_longitudinal_currents k F.μ hk s R h x
    refine ⟨φ,φd,v,vd,A,B,extreme_ef_direct_on F S s0 A,E1.trans J1,?_⟩
    have Kc:(F.K:ℂ)=(k:ℂ)^2:=by change (((k^2:ℝ):ℂ))=(k:ℂ)^2;push_cast <;>rfl
    have J2':-I*s/(k:ℂ)*(R.charge h (-I*(k:ℂ)*x)-3/(2*(F.μ:ℂ)*(F.K:ℂ))*h)=
        longitudinalL s R*x+longitudinalV k F.μ s R*h:=by rw [Kc];exact J2
    exact (congrArg (fun z:ℂ=> -I*s/(k:ℂ)*z) E2).trans J2' 
  · obtain ⟨Y,DY,A,DA,B,Y0,A0,_⟩:=extremal_complete_mixed_dirichlet F.Kpos cm S s0 0 (y/(-s))
    have E:canonical s A DA=U*y:=by
      have H:canonical s A DA=GAA*(y/(-s)):=by simpa [Y0,A0,GAA] using (AR Y DY A DA B).2
      rw [H]
      unfold U
      ring
    exact ⟨Y,DY,A,DA,B,Y0,A0,actual_axial_covariant_on hk n2 S s0 B,E⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
