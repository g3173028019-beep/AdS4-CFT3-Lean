import AdS4CFT3.S3AbelianConnection
/-! # Global smooth unitary trivialization of every flat rank-one KWY connection
The gauge is the exponential of the actual global stereographic primitive. It
parallel-transports in all three tangent directions and has norm one everywhere
on S³. No flat holonomy or simple-connectedness axiom is used. -/
noncomputable section
namespace AdS4CFT3.OneLoop.SphereGauge
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.BPS AdS4CFT3.OneLoop.RadialGauge AdS4CFT3.OneLoop.MatrixModes
open Set Filter Metric Complex
open scoped Quaternion ContDiff Topology Matrix
private theorem compact_component (A:Connection 1)(ha:compactReal A)(i:Fin 3)(q:H):
    (A i 0 0).val q=(component A i q:ℂ)*I := by
  have hh:=congrArg (fun X:M 1=>(X 0 0).val q) (ha i)
  change star ((A i 0 0).val q)= - (A i 0 0).val q at hh
  have hr:=congrArg Complex.re hh
  change ((A i 0 0).val q).re= -((A i 0 0).val q).re at hr
  apply Complex.ext
  · simp;linarith
  · simp [component]
def phase (p:ℝ):ℂ:=Complex.exp ((-p:ℝ)*Complex.I)
private theorem phase_smooth : ContDiff ℝ ∞ phase :=
  ((Complex.ofRealCLM.contDiff.comp contDiff_id.neg).mul contDiff_const).cexp
def SmoothOnS3 (U:H→ℂ):Prop:=∀q:S3,∃u:H→ℂ,ContDiffAt ℝ ∞ u q.val ∧
    ∀ᶠy in 𝓝 q.val,‖y‖=1→U y=u y
/-- Frames give all intrinsic tangent directions. This is the actual U(1)
differential equation dU+A U=0, not just an existence claim for a potential. -/
def ParallelGauge (A:Connection 1)(U:H→ℂ):Prop:=
  SmoothOnS3 U ∧ (∀q:S3,‖U q.val‖=1) ∧ ∀(i:Fin 3)(q:S3),HasDerivAt
    (fun t:ℝ=>U (q.val*rotor i t)) (-((A i 0 0).val q.val)*U q.val) 0
theorem flat_unitary_trivialization (A:Connection 1)(ha:compactReal A)
    (hF:∀(i:Fin 3)(q:S3),evalM q.val (magnetic A i)=0):
    ∃U:H→ℂ,ParallelGauge A U := by
  obtain ⟨P,hP⟩:=global_primitive (form_smooth A) (flat_form_closed A hF)
  refine ⟨phase ∘ P,?_,?_,?_⟩
  · intro q
    obtain ⟨p,hp,he,_⟩:=hP q.val (mem_sphere_zero_iff_norm.mp q.property)
    refine ⟨phase ∘ p,phase_smooth.contDiffAt.comp q.val hp,?_⟩
    filter_upwards [he] with y hy hy';exact congrArg phase (hy hy')
  · intro q;exact Complex.norm_exp_ofReal_mul_I _
  · intro i q
    have hq:=mem_sphere_zero_iff_norm.mp q.property
    obtain ⟨p,hp,he,hD⟩:=hP q.val hq
    let g:ℝ→H:=fun t=>q.val*rotor i t
    have hg:g 0=q.val:=by simp [g,rotor]
    have hdir:HasDerivAt g (frame i q.val) 0:=by
      have h0:HasDerivAt g (frame i (g 0)) 0:=flow_direction i q.val 0
      rwa [hg] at h0
    have hu(t:ℝ):‖g t‖=1:=by simp [g,norm_mul,hq,norm_rotor]
    have de:=hD g 0 hdir.differentiableAt hu hg
    have hpq:DifferentiableAt ℝ p (g 0):=hg ▸ hp.differentiableAt (by simp)
    have hv:=((hpq.comp 0 hdir.differentiableAt).hasFDerivAt.hasDerivAt)
    rw [de] at hv
    have dg:fderiv ℝ g 0 1=frame i q.val:=by rw [hdir.hasFDerivAt.fderiv];simp
    change HasDerivAt (p ∘ g) (oneForm A q.val (fderiv ℝ g 0 1)) 0 at hv
    rw [dg,form_frame,hq,one_pow,one_mul] at hv
    have hge:(P ∘ g)=ᶠ[𝓝 0] p ∘ g:=by
      have hlim:Tendsto g (𝓝 0) (𝓝 q.val):=hg ▸ hdir.continuousAt
      filter_upwards [hlim.eventually he] with t ht;exact ht (hu t)
    have hyd:HasDerivAt (P ∘ g) (component A i q.val) 0:=hv.congr_of_eventuallyEq hge
    have hex:=(hyd.neg.ofReal_comp.mul_const Complex.I).cexp
    change HasDerivAt (fun t:ℝ=>phase (P (g t))) (phase (P (g 0))*((-(component A i q.val):ℝ)*Complex.I)) 0 at hex
    rw [hg] at hex
    convert hex using 1
    · rfl
    · rw [compact_component A ha i q.val]
      change -((component A i q.val:ℂ)*I)*phase (P q.val)=_
      push_cast;ring
/-- Every rank-one vector-multiplet fixed saddle has an honest global
parallel U(1) gauge and a constant auxiliary/scalar pair. -/
theorem rank_one_fixed_saddle (A:Connection 1)(ha:compactReal A)(s d:M 1)(hs:sᴴ= -s)(hd:dᴴ= -d)
    (h:fixed A s d): (∃U,ParallelGauge A U) ∧ ∃s₀:ℂ,∀q:S3,(s 0 0).val q.val=s₀ ∧ (d 0 0).val q.val= -s₀ := by
  obtain ⟨hF,hD,haux⟩:=(vector_fixed_locus A ha s d hs hd).mp h
  refine ⟨flat_unitary_trivialization A ha hF,?_⟩
  let q₀:S3:=⟨1,mem_sphere_zero_iff_norm.mpr norm_one⟩
  have hc:∀i:Fin 3,∀q:S3,(dv i (s 0 0)).val q.val=0:=by
    intro i q
    have hh:=congrArg (fun X:CM 1=>X 0 0) (hD i q)
    change (dv i (s 0 0)).val q.val+(evalM q.val (bracket (A i) s)) 0 0=0 at hh
    simpa [bracket,Matrix.mul_apply,mul_comm] using hh
  refine ⟨(s 0 0).val q₀.val,?_⟩
  intro q
  have hq:=zero_derivatives_constant (s 0 0) hc q q₀
  refine ⟨hq,?_⟩
  have hdq:=congrArg (fun X:CM 1=>X 0 0) (haux q)
  change (d 0 0).val q.val= -(s 0 0).val q.val at hdq
  rw [hdq,hq]
#print axioms flat_unitary_trivialization
#print axioms rank_one_fixed_saddle
end AdS4CFT3.OneLoop.SphereGauge
