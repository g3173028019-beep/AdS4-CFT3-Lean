import AdS4CFT3.MellinMixedKKLogDensity
/-! # The full bulk differential mixed optical law

For every continuous internal charge detector, the actual angular average
on the massless S⁹, weighted by the residual Einstein propagator, equals
the explicit one-dimensional logarithmic density. No KK-resolved
boundary Einstein tree beyond those already derived is assumed; this
new differential statement is on the independent eleven-dimensional side. -/
namespace AdS4CFT3.MellinMixedKKAngularLaw
open Real MeasureTheory Set Polynomial MellinKKPhaseSphere MellinMixedKKAngularMoments
open MellinMixedKKJointSphere MellinMixedKKLogDensity
open MellinKKPhaseDictionary (sqpoint pmap)
open MellinKKPhaseBernstein (clamp clampp)
open scoped Topology unitInterval
noncomputable section
theorem mass_step (d:ℕ):mass (d+1)*((d:ℝ)+5)=mass d*(d+7/2):=by
  have q:=joint (d+1) 0;have p:=joint d 0
  simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,base] at q p
  rw [show (d:ℝ)+1+5=d+5+1 by ring,show (d:ℝ)+1+7/2=d+7/2+1 by ring,
    Gamma_add_one (by positivity),Gamma_add_one (by positivity)] at q
  apply (mul_right_cancel₀ (Gamma_pos_of_pos (by positivity:0<(d:ℝ)+5)).ne')
  linear_combination q-((d:ℝ)+7/2)*p
theorem Wstep (d:ℕ):W (d+1)*(2*(d:ℝ)+9)*(2*(d:ℝ)+8)=W d*(2*(d:ℝ)+7)^2:=by
  rw [moments,moments,show mass (d+1)=mass d*((d:ℝ)+7/2)/(d+5) from (eq_div_iff (by positivity)).2 (mass_step d)]
  push_cast;field_simp (disch:=positivity) <;>ring
theorem matched (d:ℕ):W d=W 0*D d:=by
  induction d with
  | zero=>rw [Dzero,mul_one]
  | succ n ih=>
    have k:=Wstep n;rw [ih] at k
    apply (mul_right_cancel₀ (by positivity:(2*(n:ℝ)+9)*(2*n+8)≠0))
    linear_combination k-W 0*Dstep n
def weight (s:S9):ℝ:=(1-v s^2)⁻¹
theorem wi:Integrable weight Ω:=by
  by_contra h
  have z:W 0=0:=by simpa [W,weight,one_div] using (integral_undef h)
  rw [not_contact.1] at z;linarith [MellinKKPhaseDictionary.mass_pos]
variable {α:Type*} [MeasurableSpace α]
def T (μ:Measure α)(w:α→ℝ)(g:α→I)(f:C(I,ℝ)):ℝ:=∫z,w z*f (g z) ∂μ
theorem ti {μ:Measure α}{w:α→ℝ}{g:α→I}(hw:Integrable w μ)(hg:Measurable g)(f:C(I,ℝ)):
    Integrable (fun z=>w z*f (g z)) μ:=by
  refine (hw.norm.mul_const ‖f‖).mono' (hw.aestronglyMeasurable.mul ((f.continuous.measurable.comp hg).aestronglyMeasurable)) (.of_forall fun z=>?_)
  rw [norm_mul];exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _)
theorem tc {μ:Measure α}{w:α→ℝ}{g:α→I}(hw:Integrable w μ)(hg:Measurable g):Continuous (T μ w g):=by
  suffices LipschitzWith ⟨∫z,‖w z‖ ∂μ,integral_nonneg fun _=>norm_nonneg _⟩ (T μ w g) from this.continuous
  apply LipschitzWith.of_dist_le_mul;intro f k
  simp only [dist_eq_norm,T,←integral_sub (ti hw hg f) (ti hw hg k)]
  calc
    _≤∫z,‖w z*f (g z)-w z*k (g z)‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫z,‖w z‖*‖f-k‖ ∂μ:=by
      apply integral_mono (((ti hw hg f).sub (ti hw hg k)).norm) (hw.norm.mul_const _)
      intro z;change ‖w z*f (g z)-w z*k (g z)‖≤‖w z‖*‖f-k‖;rw [←mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (f-k) _) (norm_nonneg _)
    _=_:=integral_mul_const _ _
theorem ta {μ:Measure α}{w:α→ℝ}{g:α→I}(hw:Integrable w μ)(hg:Measurable g)(f k:C(I,ℝ)):
    T μ w g (f+k)=T μ w g f+T μ w g k:=by
  unfold T;simp only [ContinuousMap.add_apply,mul_add];exact integral_add (ti hw hg f) (ti hw hg k)
def ray:Measure ℝ:=volume.restrict (Ioc (0:ℝ) 1)
def sqc (z:ℝ):I:=clamp (z^2)
theorem scm:Measurable sqc:=((continuous_projIcc (h:=zero_le_one)).comp (continuous_pow 2)).measurable
theorem pi5:Integrable (P 5) ray:=((pc 5).intervalIntegrable (μ:=volume) 0 1).1
def A:=T Ω weight sqpoint
def B:=T ray (P 5) sqc
theorem mono (d:ℕ)(c:ℝ):A (pmap (monomial d c))=W 0*(224/(5*π))*B (pmap (monomial d c)):=by
  have va:A (pmap (monomial d c))=c*W d:=by
    unfold A T W;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with s
    change (1-v s^2)⁻¹*(monomial d c).eval (x s^2)=_
    rw [eval_monomial,←pow_mul];ring
  have vb:224/(5*π)*B (pmap (monomial d c))=c*D d:=by
    unfold B T D ray;rw [intervalIntegral.integral_of_le zero_le_one,mul_comm c (_*_),mul_assoc,←integral_mul_const]
    congr 1;apply setIntegral_congr_fun measurableSet_Ioc;intro r hr
    change P 5 r*(monomial d c).eval (clamp (r^2):ℝ)=_
    rw [eval_monomial,clampp ⟨sq_nonneg _,pow_le_one₀ hr.1.le hr.2⟩,←pow_mul]
    unfold P
    rw [show 2*d+5+1=2*d+6 by omega,pow_add];ring
  rw [va,matched,mul_assoc,vb];ring
theorem polys (p:ℝ[X]):A (pmap p)=W 0*(224/(5*π))*B (pmap p):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>rw [MellinKKPhaseDictionary.pmap_add,show A (pmap p+pmap q)=A (pmap p)+A (pmap q) from ta wi MellinKKPhaseDictionary.cs.measurable _ _,
      show B (pmap p+pmap q)=B (pmap p)+B (pmap q) from ta pi5 scm _ _,hp,hq];ring
  | monomial d c=>exact mono d c
theorem weak (f:C(I,ℝ)):A f=W 0*(224/(5*π))*B f:=by
  let S:Set C(I,ℝ):={g | A g=W 0*(224/(5*π))*B g}
  have closed:IsClosed S:=isClosed_eq (tc wi MellinKKPhaseDictionary.cs.measurable) (continuous_const.mul (tc pi5 scm))
  have all:(polynomialFunctions I:Set C(I,ℝ))⊆S:=by
    rw [polynomialFunctions_coe];rintro _ ⟨p,rfl⟩;exact polys p
  exact closure_minimal all closed (continuousMap_mem_polynomialFunctions_closure 0 1 f)
/-- Independent differential M-theory prediction; on 0<r<1,
L r is equivalently log ((1+sqrt(1-r²))/r). -/
theorem physical (f:C(ℝ,ℝ)):
    (∫s:S9,f (x s)/(1-v s^2) ∂Ω)/W 0=
    224/(5*π)*(∫r in (0:ℝ)..1,r^6*L r*f r):=by
  let F:C(I,ℝ):=⟨fun z=>f (sqrt z.val),f.continuous.comp (continuous_sqrt.comp continuous_subtype_val)⟩
  have a:A F=∫s:S9,f (x s)/(1-v s^2) ∂Ω:=by
    apply integral_congr_ae;filter_upwards with s
    change (1-v s^2)⁻¹*f (sqrt (x s^2))=_;rw [sqrt_sq (height s).1];ring
  have b:B F=∫r in (0:ℝ)..1,r^6*L r*f r:=by
    rw [intervalIntegral.integral_of_le zero_le_one];apply setIntegral_congr_fun measurableSet_Ioc;intro r hr
    change r^6*L r*f (sqrt (clamp (r^2):ℝ))=_
    rw [clampp ⟨sq_nonneg _,pow_le_one₀ hr.1.le hr.2⟩,sqrt_sq hr.1.le]
  have eq:=weak F;rw [a,b] at eq
  apply (div_eq_iff (by rw [not_contact.1];have :=MellinKKPhaseDictionary.mass_pos;positivity)).2
  rw [eq];ring
#print axioms matched
#print axioms physical
end
end AdS4CFT3.MellinMixedKKAngularLaw
