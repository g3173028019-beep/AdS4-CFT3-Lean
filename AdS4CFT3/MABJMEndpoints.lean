import AdS4CFT3.MABJMLimit
/-! RG endpoint rigidity: a complete regular chamber orbit that
ever lies strictly in the physical interior connects Warner IR
and the ABJM UV vacuum. No other asymptotic endpoint is possible.
The statement deliberately separates existence of such an orbit. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

theorem complete_orbit_endpoints {T X:ℝ→ℝ}
    (h:∀r,chamber (T r) (X r))
    (dt:∀r,HasDerivAt T (flowT (T r) (X r)) r)
    (dx:∀r,HasDerivAt X (flowX (T r) (X r)) r)
    (h0:warner<T 0 ∧ 0<X 0):
    Tendsto T atTop (𝓝 0) ∧ Tendsto X atTop (𝓝 0) ∧
    Tendsto T atBot (𝓝 warner) ∧ Tendsto X atBot (𝓝 (1/3)):=by
  have mt:Monotone T:=monotone_of_deriv_nonneg (fun r=>(dt r).differentiableAt) (fun r=>by
    rw [(dt r).deriv];exact (chamber_velocity (h r)).1)
  have mx:Antitone X:=antitone_of_deriv_nonpos (fun r=>(dx r).differentiableAt) (fun r=>by
    rw [(dx r).deriv];exact (chamber_velocity (h r)).2.1)
  have bt:BddAbove (range T):=⟨0,by rintro _ ⟨r,rfl⟩;exact (h r).1.2⟩
  have bd:BddBelow (range T):=⟨warner,by rintro _ ⟨r,rfl⟩;exact (h r).1.1⟩
  have bx:BddBelow (range X):=⟨0,by rintro _ ⟨r,rfl⟩;exact (h r).2.1⟩
  have bu:BddAbove (range X):=⟨1,by
    rintro _ ⟨r,rfl⟩;exact (h r).2.2.trans (nullcline_bounds (h r).1).2.le⟩
  let tU:=⨆ r,T r
  let xU:=⨅ r,X r
  let tI:=⨅ r,T r
  let xI:=⨆ r,X r
  have tUlim:Tendsto T atTop (𝓝 tU):=tendsto_atTop_ciSup mt bt
  have xUlim:Tendsto X atTop (𝓝 xU):=tendsto_atTop_ciInf mx bx
  have tIlim:Tendsto T atBot (𝓝 tI):=tendsto_atBot_ciInf mt bd
  have xIlim:Tendsto X atBot (𝓝 xI):=tendsto_atBot_ciSup mx bu
  have hu:=limit_chamber h tUlim xUlim
  have hi:=limit_chamber h tIlim xIlim
  have du:=flow_limit hu tUlim xUlim
  have di:=flow_limit hi tIlim xIlim
  have eu:flowT tU xU=0 ∧ flowX tU xU=0:=
    ⟨convergent_derivative_zero dt tUlim du.1,convergent_derivative_zero dx xUlim du.2⟩
  have ei:flowT tI xI=0 ∧ flowX tI xI=0:=
    ⟨convergent_derivative_zero_bot dt tIlim di.1,convergent_derivative_zero_bot dx xIlim di.2⟩
  have u: tU=0 ∧ xU=0:=by
    rcases (chamber_equilibria hu).mp eu with a|a
    · exact a
    · have hm:T 0≤tU:=le_ciSup bt 0
      linarith [h0.1,a.1]
  have i:tI=warner ∧ xI=1/3:=by
    rcases (chamber_equilibria hi).mp ei with a|a
    · have hm:X 0≤xI:=le_ciSup bu 0
      linarith [h0.2,a.2]
    · exact a
  simpa [u.1,u.2,i.1,i.2] using And.intro tUlim (And.intro xUlim (And.intro tIlim xIlim))

#print axioms complete_orbit_endpoints
end AdS4CFT3.MABJM
