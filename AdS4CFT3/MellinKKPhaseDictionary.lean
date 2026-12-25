import AdS4CFT3.MellinKKPhaseMoment
import Mathlib.Topology.ContinuousMap.Weierstrass
/-! # Direct equality with the normalized round S⁹ angular distribution

Polynomial density on the *squared* internal fraction upgrades matching of
Gaussian moments to equality for every continuous observable. Hence the
limit of the genuine k=2 R⁴|R⁴ cut measures equals an independently
constructed eleven-dimensional bulk two-body angular marginal. -/
namespace AdS4CFT3.MellinKKPhaseDictionary
open Real Set Filter Polynomial MeasureTheory MellinKKPhaseSphere MellinKKPhaseMoment
open MellinKKPhaseBernstein MellinKKPhaseLimit
open scoped Topology unitInterval
noncomputable section
def sqpoint (s:S9):I:=⟨x s^2,⟨sq_nonneg _,by nlinarith [(height s).1,(height s).2,mul_nonneg (height s).1 (sub_nonneg.mpr (height s).2)]⟩⟩
theorem cs:Continuous sqpoint:=Continuous.subtype_mk (((WithLp.continuous_fst (p:=2) (α:=E 7) (β:=E 3)).comp continuous_subtype_val).norm.pow 2) _
def A (f:C(I,ℝ)):ℝ:=∫s:S9,f (sqpoint s) ∂Ω
def B (f:C(I,ℝ)):ℝ:=∫r in (0:ℝ)..1,density r*f (clamp (r^2))
theorem cden:Continuous density:=by unfold density;fun_prop
theorem cb (f:C(I,ℝ)):Continuous (fun r=>density r*f (clamp (r^2))):=
  cden.mul (f.continuous.comp ((continuous_projIcc (h:=zero_le_one)).comp (continuous_pow 2)))
theorem ia (f:C(I,ℝ)):Integrable (fun s=>f (sqpoint s)) Ω:=
  (f.continuous.comp cs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem ca:Continuous A:=by
  suffices LipschitzWith ⟨Ω.real univ,measureReal_nonneg⟩ A from this.continuous
  apply LipschitzWith.of_dist_le_mul;intro f g
  simp only [dist_eq_norm,A];rw [←integral_sub (ia f) (ia g)]
  have h:=norm_integral_le_of_norm_le_const (μ:=Ω) (f:=fun s=>f (sqpoint s)-g (sqpoint s)) (C:=‖f-g‖)
    (.of_forall (fun s=>ContinuousMap.norm_coe_le_norm (f-g) (sqpoint s)))
  change _≤Ω.real univ*‖f-g‖
  exact h.trans_eq (mul_comm _ _)
theorem cb' : Continuous B:=by
  suffices LipschitzWith 1 B from this.continuous
  apply LipschitzWith.of_dist_le_mul;intro f g;simp only [NNReal.coe_one,one_mul,dist_eq_norm,B]
  rw [←intervalIntegral.integral_sub ((cb f).intervalIntegrable _ _) ((cb g).intervalIntegrable _ _)]
  have t:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun r=>density r*f (clamp (r^2))-density r*g (clamp (r^2))) (C:=‖f-g‖) (by
      intro r hr;rw [←mul_sub,norm_mul];have h:r∈Set.Ioc (0:ℝ) 1:=by simpa using hr
      have e:‖density r‖≤1:=by
        rw [density,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
        have a:r^6≤1:=pow_le_one₀ h.1.le h.2
        have b:sqrt (1-r^2)≤1:=by simpa using sqrt_le_sqrt (by nlinarith [sq_nonneg r]:1-r^2≤1)
        simpa using mul_le_mul a b (sqrt_nonneg _) (by norm_num:0≤(1:ℝ))
      exact (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans (by
        rw [one_mul];exact ContinuousMap.norm_coe_le_norm (f-g) _))
  simpa using t
theorem addA (f g:C(I,ℝ)):A (f+g)=A f+A g:=integral_add (ia f) (ia g)
theorem addB (f g:C(I,ℝ)):B (f+g)=B f+B g:=by
  unfold B;simp only [ContinuousMap.add_apply,mul_add]
  exact intervalIntegral.integral_add ((cb f).intervalIntegrable _ _) ((cb g).intervalIntegrable _ _)
def pmap (P:ℝ[X]):C(I,ℝ):=Polynomial.toContinuousMapOnAlgHom I P
theorem pmap_add (p q:ℝ[X]):pmap (p+q)=pmap p+pmap q:=map_add _ _ _
theorem mon (d:ℕ)(c:ℝ):A (pmap (monomial d c))=mass 0*K*B (pmap (monomial d c)):=by
  have va:A (pmap (monomial d c))=c*mass d:=by
    unfold A mass;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with s
    change (monomial d c).eval (x s^2)=_;simp only [eval_monomial,←pow_mul]
  have vb:B (pmap (monomial d c))=c*moment d:=by
    unfold B moment;rw [←intervalIntegral.integral_const_mul];apply intervalIntegral.integral_congr;intro r hr
    have h:r∈Set.Icc (0:ℝ) 1:=by simpa using hr
    change density r*(monomial d c).eval (clamp (r^2):ℝ)=_
    rw [eval_monomial,clampp ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩];ring
  rw [va,vb,matching d];ring
theorem polys (P:ℝ[X]):A (pmap P)=mass 0*K*B (pmap P):=by
  induction P using Polynomial.induction_on' with
  | add p q hp hq=>rw [pmap_add,addA,addB,hp,hq];ring
  | monomial d c=>exact mon d c
theorem agree (f:C(I,ℝ)):A f=mass 0*K*B f:=by
  let S:Set C(I,ℝ):={g | A g=mass 0*K*B g}
  have closed:IsClosed S:=isClosed_eq ca (continuous_const.mul cb')
  have all:(polynomialFunctions I:Set C(I,ℝ))⊆S:=by
    rw [polynomialFunctions_coe];rintro _ ⟨P,rfl⟩;exact polys P
  exact closure_minimal all closed (continuousMap_mem_polynomialFunctions_closure 0 1 f)
theorem mass_pos:0<mass 0:=by
  letI : NeZero Ω:=⟨Measure.toSphere_ne_zero volume⟩
  simpa [mass] using (measureReal_univ_pos (μ:=Ω))
def sphere (f:C(ℝ,ℝ)):ℝ:=(∫s:S9,f (x s) ∂Ω)/mass 0
theorem density_eq (f:C(ℝ,ℝ)):sphere f=law f:=by
  let F:C(I,ℝ):=⟨fun z=>f (sqrt z.val),f.continuous.comp (Real.continuous_sqrt.comp continuous_subtype_val)⟩
  have a:A F=∫s:S9,f (x s) ∂Ω:=by
    unfold A;apply integral_congr_ae;filter_upwards with s
    change f (sqrt (x s^2))=f (x s);rw [sqrt_sq (height s).1]
  have b:B F=∫r in (0:ℝ)..1,density r*f r:=by
    unfold B;apply intervalIntegral.integral_congr;intro r hr
    have h:r∈Set.Icc (0:ℝ) 1:=by simpa using hr
    change density r*f (sqrt (clamp (r^2):ℝ))=_
    rw [clampp ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩,sqrt_sq h.1]
  have z:=agree F;rw [a,b] at z
  unfold sphere law;rw [z];unfold K density;field_simp [mass_pos.ne'] <;>ring
/-- The limit of the actual AdS/CFT tree-unitarity sum equals the
actual bulk massless two-particle angular average, weakly on [0,1]. -/
theorem recovered (f:C(ℝ,ℝ)):Tendsto (fun m=>MellinKKPhasePhysical.cut 2 m f) atTop (𝓝 (sphere f)):=by
  rw [density_eq];exact MellinKKPhasePhysical.normalized_k2 f
#print axioms recovered
end
end AdS4CFT3.MellinKKPhaseDictionary
