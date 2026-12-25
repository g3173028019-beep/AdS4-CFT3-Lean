import AdS4CFT3.ThermalHairPolarDynamicCoupledEnergyCriterion

/-!
# Off-axis exclusion for a true symmetric two-field spectral pencil

If the genuine first-order phase equation has a real Hamiltonian
part and frequency dependence only in the positive symmetric
lower-left spectral weight, its imaginary canonical energy derivative
is Im(z²) times the configuration norm. Multiplying by Im(z²) gives
a monotone flux with definite derivative. Zero horizon and BF
boundary values exclude every off-axis growing mode, without any
sign assumption on the frequency-independent potential. This is
the spectral-reality step for the actual finite-hair polar system.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex ComplexConjugate Filter Set
open scoped Topology

structure SpectralWeight where
  a : ℝ
  c : ℝ
  b : ℝ

def spectralVelocity (A:RealBlocks) (K:SpectralWeight) (q:ℂ) (u:Canonical):Canonical:=
  let v:=canonicalVelocity A u
  ⟨v.x,v.y,v.p+q*(K.a*u.x+K.c*u.y),v.q+q*(K.c*u.x+K.b*u.y)⟩

def imaginaryEnergy (u:Canonical):ℝ:=(conj u.x*u.p+conj u.y*u.q).im

theorem pencil_imaginary_energy_density (A:RealBlocks) (K:SpectralWeight) (q:ℂ) (u:Canonical):
    let v:=spectralVelocity A K q u
    (conj v.x*u.p+conj u.x*v.p+conj v.y*u.q+conj u.y*v.q).im=
      q.im*quadratic K.a K.c K.b u.x u.y:=by
  dsimp [spectralVelocity,canonicalVelocity,quadratic]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im]
  ring

structure PencilPath (R:ℝ) (A:ℝ→RealBlocks) (K:ℝ→SpectralWeight) (q:ℂ) (u:ℝ→Canonical):Prop where
  xpos:∀r>R,HasDerivAt (fun t=>(u t).x) (spectralVelocity (A r) (K r) q (u r)).x r
  ypos:∀r>R,HasDerivAt (fun t=>(u t).y) (spectralVelocity (A r) (K r) q (u r)).y r
  ppos:∀r>R,HasDerivAt (fun t=>(u t).p) (spectralVelocity (A r) (K r) q (u r)).p r
  qpos:∀r>R,HasDerivAt (fun t=>(u t).q) (spectralVelocity (A r) (K r) q (u r)).q r

theorem pencil_imaginary_energy_jet {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q:ℂ}
    {u:ℝ→Canonical} (H:PencilPath R A K q u) {r:ℝ} (hr:R<r):
    HasDerivAt (fun t=>imaginaryEnergy (u t))
      (q.im*quadratic (K r).a (K r).c (K r).b (u r).x (u r).y) r:=by
  have X:=((H.xpos r hr).star).fun_mul (H.ppos r hr)
  have Y:=((H.ypos r hr).star).fun_mul (H.qpos r hr)
  have j:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (X.fun_add Y)
  apply j.congr_deriv
  change (conj (spectralVelocity (A r) (K r) q (u r)).x*(u r).p+
    conj (u r).x*(spectralVelocity (A r) (K r) q (u r)).p+
    (conj (spectralVelocity (A r) (K r) q (u r)).y*(u r).q+
    conj (u r).y*(spectralVelocity (A r) (K r) q (u r)).q)).im=_
  rw [←add_assoc]
  exact pencil_imaginary_energy_density (A r) (K r) q (u r)

theorem pencil_offaxis_exclusion {R:ℝ} {A:ℝ→RealBlocks} {K:ℝ→SpectralWeight} {q:ℂ}
    {u:ℝ→Canonical} (H:PencilPath R A K q u) (qn:q.im≠0)
    (positive:∀r>R,0<(K r).a ∧ 0<(K r).b-(K r).c^2/(K r).a)
    (kinetic:∀r>R,0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11)
    (ir:Tendsto (fun r=>imaginaryEnergy (u r)) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (fun r=>imaginaryEnergy (u r)) atTop (𝓝 0)):
    ∀r>R,(u r).x=0 ∧ (u r).y=0 ∧ (u r).p=0 ∧ (u r).q=0:=by
  let F:=fun r=>q.im*imaginaryEnergy (u r)
  have ir0:Tendsto F (𝓝[>]R) (𝓝 0):=by simpa [F] using ir.const_mul q.im
  have uv0:Tendsto F atTop (𝓝 0):=by simpa [F] using uv.const_mul q.im
  have J(r:ℝ)(hr:R<r):HasDerivAt F
      (q.im^2*quadratic (K r).a (K r).c (K r).b (u r).x (u r).y) r:=by
    convert (pencil_imaginary_energy_jet H hr).const_mul q.im using 1 <;> ring
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r h=>(J r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (J r h).differentiableAt.differentiableWithinAt
    · intro r hr;rw [interior_Ioi] at hr;rw [(J r hr).deriv]
      exact mul_nonneg (sq_nonneg _) (real_quadratic_strict (positive r hr).1 (positive r hr).2 _ _).1
  have zero(r:ℝ)(hr:R<r):F r=0:=by
    apply le_antisymm
    · apply ge_of_tendsto uv0
      filter_upwards [eventually_gt_atTop r] with t h
      exact mono hr (hr.trans h) h.le
    · apply le_of_tendsto ir0
      filter_upwards [Ioo_mem_nhdsGT hr] with t h
      exact mono h.1 hr h.2.le
  have xy(r:ℝ)(hr:R<r):(u r).x=0 ∧ (u r).y=0:=by
    have e:HasDerivAt F 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with t h;exact zero t h)
    have j: q.im^2*quadratic (K r).a (K r).c (K r).b (u r).x (u r).y=0:=(J r hr).unique e
    exact (real_quadratic_strict (positive r hr).1 (positive r hr).2 _ _).2.mp
      ((mul_eq_zero.mp j).resolve_left (pow_ne_zero 2 qn))
  intro r hr
  obtain ⟨x,y⟩:=xy r hr
  have x0:HasDerivAt (fun t=>(u t).x) 0 r:=(hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with t h;exact (xy t h).1)
  have y0:HasDerivAt (fun t=>(u t).y) 0 r:=(hasDerivAt_const r (0:ℂ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with t h;exact (xy t h).2)
  have e: (spectralVelocity (A r) (K r) q (u r)).x=0:=(H.xpos r hr).unique x0
  have f: (spectralVelocity (A r) (K r) q (u r)).y=0:=(H.ypos r hr).unique y0
  dsimp [spectralVelocity,canonicalVelocity] at e f
  rw [x,y,mul_zero,mul_zero,zero_add,zero_add] at e f
  have kn:(A r).k22-(A r).k12^2/(A r).k11≠0:=(kinetic r hr).2.ne'
  have an:(A r).k11≠0:=(kinetic r hr).1.ne'
  have j:(↑((A r).k22-(A r).k12^2/(A r).k11):ℂ)*(u r).q=0:=by
    push_cast
    linear_combination (norm:=field_simp [Complex.ofReal_ne_zero.mpr an] <;> ring)
      f-((↑(A r).k12:ℂ)/(↑(A r).k11:ℂ))*e
  have Q: (u r).q=0:=(mul_eq_zero.mp j).resolve_left (Complex.ofReal_ne_zero.mpr kn)
  rw [Q,mul_zero,add_zero] at e
  have P:(u r).p=0:=(mul_eq_zero.mp e).resolve_left (Complex.ofReal_ne_zero.mpr an)
  exact ⟨x,y,P,Q⟩

theorem squared_growth_offaxis {z:ℂ} (zr:0<z.re) (zi:z.im≠0):
    (z^2-1).im≠0:=by
  rw [pow_two,Complex.sub_im,Complex.one_im,sub_zero,Complex.mul_im]
  have e:z.re*z.im+z.im*z.re=2*z.re*z.im:=by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by norm_num) zr.ne') zi

#print axioms pencil_imaginary_energy_density
#print axioms pencil_offaxis_exclusion
#print axioms squared_growth_offaxis
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
