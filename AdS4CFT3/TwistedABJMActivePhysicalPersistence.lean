import AdS4CFT3.TwistedABJMRegularQuotientOpenness
import AdS4CFT3.TwistedABJMActiveQuotientOrbits
/-! # Every active physical quotient vacuum has a unique nearby active branch
For an active regular coefficient zero the exact quotient
Jacobian is invertible. The complex IFT supplies its unique local
smooth chemical-parameter branch. The actual root-regularity
openness theorem and joint quotient-Jacobian continuity preserve
both physical Weyl-distinctness and nonzero handle on this branch.
For nearby balanced parameters it therefore realizes an original
regular active physical Weyl orbit, not just an auxiliary zero. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

theorem quotientJacobian_det_continuousAt(k:ℕ)(τ:ℂ)(p:JointParam N)(ny:∀a,p.1 a≠0):
    ContinuousAt (fun q:JointParam N=>(quotientJacobian k τ q.1 q.2).det) p:=by
  have D:Continuous (fun m:Matrix (CoeffIndex N) (CoeffIndex N) ℂ=>m.det):=by
    simp_rw [Matrix.det_apply']
    fun_prop
  exact D.continuousAt.comp' (quotientJacobian_joint_continuousAt k τ p ny)

theorem actual_active_quotient_branch_persistence {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(c:CoeffPoint N)(H:ActiveQuotientVacuum k τ Y c):
    ∃G:Flavors→CoeffPoint N,G Y=c∧ContDiffAt ℂ 2 G Y∧
      (∀ᶠy in 𝓝 Y,ActiveQuotientVacuum k τ y (G y)∧
        (balanced y→∃z:CoeffPoint N,ActiveOriginalVacuum k τ y z∧coefficientMap z=G y))∧
      (∀ᶠp:JointParam N in 𝓝 (Y,c),quotientRows k τ p.1 p.2=0↔G p.1=p.2):=by
  obtain ⟨⟨Rg,Q⟩,D⟩:=H
  obtain ⟨G,G0,Gsmooth,Gzero,unique⟩:=actual_quotient_local_implicit_branch k τ Y c ny Q D
  obtain ⟨ε,ep,near⟩:=quotientRootRegular_neighborhood Rg
  have Gcont:ContinuousAt G Y:=Gsmooth.continuousAt
  have GT:Tendsto G (𝓝 Y) (𝓝 c):=by simpa only [G0] using Gcont.tendsto
  have Ynear:∀ᶠy in 𝓝 Y,‖y-Y‖<ε:=by
    have E:∀ᶠy in 𝓝 Y,y∈Metric.ball Y ε:=Metric.ball_mem_nhds Y ep
    exact E.mono (fun y h=>by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  have Cnear:∀ᶠy in 𝓝 Y,‖G y-c‖<ε:=
    (GT.eventually (Metric.ball_mem_nhds c ep)).mono (fun y H=>by simpa only [Metric.mem_ball,dist_eq_norm] using H)
  have Dcont:ContinuousAt (fun y:Flavors=>(quotientJacobian k τ y (G y)).det) Y:=by
    have F:ContinuousAt (fun y:Flavors=>(y,G y)) Y:=continuousAt_id.prodMk Gcont
    have T:=quotientJacobian_det_continuousAt k τ (Y,c) ny
    exact ContinuousAt.comp_of_eq (f:=fun y:Flavors=>(y,G y))
      (g:=fun q:JointParam N=>(quotientJacobian k τ q.1 q.2).det) T F (by simp [G0])
  have DN:∀ᶠy in 𝓝 Y,(quotientJacobian k τ y (G y)).det≠0:=
    Dcont.eventually_ne (by simpa only [G0] using D)
  have NZ:∀ᶠy:Flavors in 𝓝 Y,∀a,y a≠0:=by
    apply eventually_all.mpr
    intro a
    exact (continuous_apply a).continuousAt.eventually_ne (ny a)
  refine ⟨G,G0,Gsmooth,?_,unique⟩
  filter_upwards [Ynear,Cnear,Gzero,DN,NZ] with y HY HC Qr De Ny
  have T:ActiveQuotientVacuum k τ y (G y):=⟨⟨near y (G y) HY HC,Qr⟩,De⟩
  refine ⟨T,?_⟩
  intro B
  obtain ⟨z,E⟩:=activeQuotient_realized Ny B (⟨G y,T⟩:ActiveQuotientPoint N k τ y)
  exact ⟨z.val,z.property,E⟩

#print axioms actual_active_quotient_branch_persistence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
