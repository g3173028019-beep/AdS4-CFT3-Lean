import AdS4CFT3.TwistedABJMJointFlavorHolonomyQuotientSmooth
import AdS4CFT3.TwistedABJMActiveOriginalContinuation
import AdS4CFT3.TwistedABJMActualCompleteIndexLocalSourceResponse
/-! # Actual active original germs varying both chemical and topological sources

An actual active regular quotient zero has a nonzero
quotient determinant. The verified joint Y,τ,c polynomial
smoothness and partial derivative give the complex
implicit function theorem simultaneously in all flavor
fugacities and the actual topological holonomy. Openness
of the true regular characteristic roots and quotient
Jacobian preserves the active root. The verified local
inverse coefficient chart then realizes a smooth ordered
original Cartan branch over the joint parameter space,
with genuine active regular solutions for nearby balanced
Y. This does not establish local exhaustion of the whole
active spectrum when τ moves, but supplies each individual
source-response branch for arbitrary balanced chemical
and topological directions. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

theorem actual_joint_quotient_local_implicit_branch(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N)
    (ny:∀a,Y a≠0)(Z:quotientRows k τ Y c=0)(H:(quotientJacobian k τ Y c).det≠0):
    ∃G:JointFlavorHolonomyParam→CoeffPoint N,G (Y,τ)=c∧ContDiffAt ℂ 2 G (Y,τ)∧
      (∀ᶠp in 𝓝 (Y,τ),quotientRows k p.2 p.1 (G p)=0)∧
      (∀ᶠq:JointFlavorHolonomyRootParam N in 𝓝 ((Y,τ),c),
        quotientRows k q.1.2 q.1.1 q.2=0↔G q.1=q.2):=by
  let p:JointFlavorHolonomyRootParam N:=((Y,τ),c)
  let f:=jointFlavorHolonomyRows (N:=N) k
  have smooth:ContDiffAt ℂ 2 f p:=joint_flavor_holonomy_rows_smooth k p ny
  have vert:(fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ JointFlavorHolonomyParam (CoeffPoint N))=
      fderiv ℂ (quotientRows k τ Y) c:=by
    apply ContinuousLinearMap.ext
    intro v
    exact (joint_flavor_holonomy_partial_c_derivative k p ny v).symm
  have inv:((fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ JointFlavorHolonomyParam (CoeffPoint N))).IsInvertible:=by
    rw [vert]
    exact quotient_derivative_invertible k τ Y c H
  let G:=smooth.implicitFunction (by norm_num) inv
  have E:f p=0:=Z
  refine ⟨G,smooth.implicitFunction_apply_self (by norm_num) inv,
    smooth.contDiffAt_implicitFunction (by norm_num) inv,?_,?_⟩
  · filter_upwards [smooth.eventually_apply_implicitFunction (by norm_num) inv] with q e
    exact e.trans E
  · filter_upwards [smooth.eventually_apply_eq_iff_implicitFunction (by norm_num) inv] with q e
    change quotientRows k q.1.2 q.1.1 q.2=f p↔G q.1=q.2 at e
    rw [E] at e
    exact e

theorem actual_joint_active_quotient_branch_persistence {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(c:CoeffPoint N)(H:ActiveQuotientVacuum k τ Y c):
    ∃G:JointFlavorHolonomyParam→CoeffPoint N,G (Y,τ)=c∧ContDiffAt ℂ 2 G (Y,τ)∧
      (∀ᶠp in 𝓝 (Y,τ),ActiveQuotientVacuum k p.2 p.1 (G p)∧
        (balanced p.1→∃z:CoeffPoint N,ActiveOriginalVacuum k p.2 p.1 z∧coefficientMap z=G p))∧
      (∀ᶠq:JointFlavorHolonomyRootParam N in 𝓝 ((Y,τ),c),
        quotientRows k q.1.2 q.1.1 q.2=0↔G q.1=q.2):=by
  obtain ⟨⟨Rg,Q⟩,D⟩:=H
  obtain ⟨G,G0,Gsmooth,Gzero,unique⟩:=actual_joint_quotient_local_implicit_branch k τ Y c ny Q D
  obtain ⟨ε,ep,near⟩:=quotientRootRegular_neighborhood Rg
  have Gcont:ContinuousAt G (Y,τ):=Gsmooth.continuousAt
  have GT:Tendsto G (𝓝 (Y,τ)) (𝓝 c):=by simpa only [G0] using Gcont.tendsto
  have YT:Tendsto (Prod.fst:JointFlavorHolonomyParam→Flavors) (𝓝 (Y,τ)) (𝓝 Y):=continuous_fst.continuousAt.tendsto
  have Ynear:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),‖p.1-Y‖<ε:=
    (YT.eventually (show ∀ᶠ y in 𝓝 Y,y∈Metric.ball Y ε from Metric.ball_mem_nhds Y ep)).mono
      (fun p h=>by simpa only [Metric.mem_ball,dist_eq_norm] using h)
  have Cnear:∀ᶠp in 𝓝 (Y,τ),‖G p-c‖<ε:=
    (GT.eventually (Metric.ball_mem_nhds c ep)).mono (fun p H=>by simpa only [Metric.mem_ball,dist_eq_norm] using H)
  have Dcont:ContinuousAt (fun p:JointFlavorHolonomyParam=>(quotientJacobian k p.2 p.1 (G p)).det) (Y,τ):=by
    have F:ContinuousAt (fun p:JointFlavorHolonomyParam=>(p,G p)) (Y,τ):=continuousAt_id.prodMk Gcont
    have M:ContinuousAt (fun q:JointFlavorHolonomyRootParam N=>(quotientJacobian k q.1.2 q.1.1 q.2).det) ((Y,τ),c):=by
      have T:Continuous (fun m:Matrix (CoeffIndex N) (CoeffIndex N) ℂ=>m.det):=by
        simp_rw [Matrix.det_apply']
        fun_prop
      exact T.continuousAt.comp' (joint_flavor_holonomy_quotientJacobian_continuous k ((Y,τ),c) ny)
    exact ContinuousAt.comp_of_eq (f:=fun p:JointFlavorHolonomyParam=>(p,G p))
      (g:=fun q:JointFlavorHolonomyRootParam N=>(quotientJacobian k q.1.2 q.1.1 q.2).det) M F (by simp [G0])
  have DN:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),(quotientJacobian k p.2 p.1 (G p)).det≠0:=
    Dcont.eventually_ne (by simpa only [G0] using D)
  have NZ:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),∀a,p.1 a≠0:=by
    apply eventually_all.mpr;intro a
    exact (show ContinuousAt (fun p:JointFlavorHolonomyParam=>p.1 a) (Y,τ) by fun_prop).eventually_ne (ny a)
  refine ⟨G,G0,Gsmooth,?_,unique⟩
  filter_upwards [Ynear,Cnear,Gzero,DN,NZ] with p HY HC Qr De Ny
  have T:ActiveQuotientVacuum k p.2 p.1 (G p):=⟨⟨near p.1 (G p) HY HC,Qr⟩,De⟩
  refine ⟨T,?_⟩
  intro B
  obtain ⟨z,E⟩:=activeQuotient_realized Ny B (⟨G p,T⟩:ActiveQuotientPoint N k p.2 p.1)
  exact ⟨z.val,z.property,E⟩

theorem actual_joint_active_original_continuation {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)(V:ActiveOriginalVacuum k τ Y z):
    ∃G:JointFlavorHolonomyParam→CoeffPoint N,
      G (Y,τ)=z∧ContDiffAt ℂ 2 G (Y,τ)∧
      (∀ᶠp in 𝓝 (Y,τ),balanced p.1→ActiveOriginalVacuum k p.2 p.1 (G p))∧
      (∀ᶠq:JointFlavorHolonomyRootParam N in 𝓝 ((Y,τ),coefficientMap z),
        quotientRows k q.1.2 q.1.1 q.2=0↔coefficientMap (G q.1)=q.2):=by
  have A:=activeOriginal_to_quotient ny B (⟨z,V⟩:ActiveOriginalPoint N k τ Y)
  obtain ⟨F,E,Fs,Fa,Fu⟩:=actual_joint_active_quotient_branch_persistence ny (coefficientMap z) A
  obtain ⟨R,R0,Rs,RR,_⟩:=local_physical_root_chart V.1.1 V.1.2.1
  let G:=R∘F
  have Ft:Tendsto F (𝓝 (Y,τ)) (𝓝 (coefficientMap z)):=by simpa only [E] using Fs.continuousAt.tendsto
  have eq:∀ᶠp in 𝓝 (Y,τ),coefficientMap (G p)=F p:=Ft.eventually RR
  have nonzero:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),∀a,p.1 a≠0:=by
    apply eventually_all.mpr
    intro a
    exact (show ContinuousAt (fun p:JointFlavorHolonomyParam=>p.1 a) (Y,τ) by fun_prop).eventually_ne (ny a)
  have Rs':ContDiffAt ℂ 2 R (F (Y,τ)):=by rw [E];exact Rs
  refine ⟨G,by simp [G,E,R0],Rs'.comp (Y,τ) Fs,?_,?_⟩
  · filter_upwards [Fa,eq,nonzero] with p H C Ny By
    exact active_quotient_every_root_active Ny By (by rw [C];exact H.1)
  · have FT:Tendsto (Prod.fst:JointFlavorHolonomyRootParam N→JointFlavorHolonomyParam)
      (𝓝 ((Y,τ),coefficientMap z)) (𝓝 (Y,τ)):=continuous_fst.continuousAt.tendsto
    have EQ:∀ᶠq:JointFlavorHolonomyRootParam N in 𝓝 ((Y,τ),coefficientMap z),coefficientMap (G q.1)=F q.1:=FT.eventually eq
    filter_upwards [Fu,EQ] with q H T
    simpa only [T] using H

/-- Every active original root admits an actual analytic source
germ in each balanced chemical direction and arbitrary log
topological direction. The root velocities are exactly the
unique microscopic J-inverse solution derived earlier. -/
theorem actual_active_exponential_source_germ_exists {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(z:CoeffPoint N)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ):
    let Yt:=actualExponentialChemicalSource Y h
    let τt:=actualExponentialTopologicalSource τ u
    ∃zt:ℂ→CoeffPoint N,zt 0=z∧
      (∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t))∧
      (∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a)
        (z a*actualChemicalHolonomyDrift R h u a) 0):=by
  dsimp only
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  obtain ⟨G,G₀,Gs,GA,GU⟩:=actual_joint_active_original_continuation ny B z R
  let p(t:ℂ):JointFlavorHolonomyParam:=(Yt t,τt t)
  let zt:=G∘p
  have Y0:Yt 0=Y:=actual_exponential_chemical_source_at_zero Y h
  have τ0:τt 0=τ:=actual_exponential_topological_source_at_zero τ u
  have p0:p 0=(Y,τ):=by simp only [p,Y0,τ0]
  have z0:zt 0=z:=by change G (p 0)=z;rw [p0,G₀]
  have YD:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0:=actual_exponential_chemical_source_derivative Y h
  have UD:HasDerivAt τt (τ*u) 0:=actual_exponential_topological_source_derivative τ u
  have Ydiff:HasDerivAt Yt (fun a=>Y a*h a) 0:=hasDerivAt_pi.mpr YD
  have pd:HasDerivAt p ((fun a=>Y a*h a),τ*u) 0:=Ydiff.prodMk UD
  have gd:DifferentiableAt ℂ G (p 0):=by rw [p0];exact Gs.differentiableAt (by norm_num)
  have zd:DifferentiableAt ℂ zt 0:=gd.comp 0 pd.differentiableAt
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by simpa only [p0] using pd.continuousAt.tendsto
  have A:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t):=
    (pt.eventually GA).mono (fun t E=>E (actual_exponential_chemical_source_balanced B HB t))
  let w(a:CoeffIndex N):ℂ:=deriv zt 0 a/z a
  have V(a:CoeffIndex N):HasDerivAt (fun t=>zt t a) (z a*w a) 0:=by
    have F:=(hasDerivAt_pi.mp zd.hasDerivAt) a
    apply F.congr_deriv
    have nz:z a≠0:=by cases a with
      | inl i=>exact R.1.2.2.1.1 i
      | inr j=>exact R.1.2.2.1.2.1 j
    unfold w
    field_simp [nz]
  have E:=actual_branch_chemical_holonomy_drift_identifies Y0 z0 τ0 ny YD V UD R (A.mono (fun _ V=>V.1.2.2.2))
  exact ⟨zt,z0,A,fun a=>by rw [←E];exact V a⟩

#print axioms actual_joint_quotient_local_implicit_branch
#print axioms actual_joint_active_quotient_branch_persistence
#print axioms actual_joint_active_original_continuation
#print axioms actual_active_exponential_source_germ_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
