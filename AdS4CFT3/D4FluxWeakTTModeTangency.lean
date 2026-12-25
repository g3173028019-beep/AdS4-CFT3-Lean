import AdS4CFT3.D4FluxWeakTTActualHilbertReduction
import AdS4CFT3.D4FluxRaritaSmoothSpectralExhaustion

/-! # Weak normal constraint forces exact tangency of finite modes

Each finite ordinary Hilbert layer carries continuous polynomial
representatives. Coordinate multiplication by a real normal
coordinate is symmetric in the actual Haar L² pairing. Testing
normal multiplication against the polynomial radial contraction
therefore forces that contraction to vanish in L²; full support
of the angular measure turns it into a true pointwise identity.
This is what makes each constrained finite ordinary layer a
genuine transverse polynomial mode, rather than eight unrelated
ordinary spinors. -/
noncomputable section
namespace AdS4CFT3.D4FluxWeakTTModeTangency
open D4FluxRaritaWeylCliffordAlgebra (Axis tangency slash)
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxOrdinarySphereHilbertCore (project Hilb B Index)
open D4FluxOrdinarySphereContinuousCore (Fun evF evF_apply N N_eval)
open D4FluxOrdinaryPolynomialOrbit (atPoint at_evF)
open D4FluxPolynomialAngularDiracQuotient (rep)
open D4FluxTTPolynomialConstraintCore (normalTest)
open D4FluxWeakTTActualHilbertReduction
open D4FluxRealSphereRotationalGreen (pair integral_pair)
open D4FluxRealSpherePolynomialDensity (coord eval_apply)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify)
open D4FluxOrdinarySmoothSpectralResolution (supported poly_support normal_support project_inj_supported)
open D4FluxRaritaSmoothPolynomialLift (Field component tangent normalField lift_negative lift_positive)
open D4FluxRaritaActualChiralParity (grading)
open D4FluxRaritaChiralKernelRank (CM CM_mem)
open D4FluxRaritaActualTowerRank (Kernel valueMap)
open D4FluxRaritaActualTowerPhysicalResidual (positiveMap)
open D4FluxAmbientSphereCliffordSplit (normal normal_square)
open D4FluxRaritaPolynomialFieldJets (G G_full evaluate evaluate_X)
open scoped InnerProductSpace

theorem eval_X_field (a:Axis) (f:F) (c:Bool) (s:D4FluxEightCliffordChiralRealization.Ket):
    evF (actual.X a f) c s=coord a*evF f c s:=by
  ext n
  simp only [evF_apply,ContinuousMap.mul_apply,evaluate_X,Pi.smul_apply,smul_eq_mul]
  rfl
theorem pair_coord (a:Axis) (f g:C(Sphere,ℂ)):
    pair (coord a*f) g=pair f (coord a*g):=by
  rw [integral_pair,integral_pair]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with n
  simp only [ContinuousMap.mul_apply,RCLike.inner_apply,map_mul]
  have H:star (coord a n)=coord a n:=by
    change star ((n.1 a:ℝ):ℂ)=((n.1 a:ℝ):ℂ)
    simp
  change (starRingEnd ℂ) (coord a n)=coord a n at H
  rw [H]
  ring
theorem project_coord (b:Bool) (a:Axis) (f g:F):
    inner ℂ (project b (evF (actual.X a f))) (project b (evF g))=
      inner ℂ (project b (evF f)) (project b (evF (actual.X a g))):=by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro s _
  change pair (evF (actual.X a f) b s) (evF g b s)=pair (evF f b s) (evF (actual.X a g) b s)
  rw [eval_X_field,eval_X_field,pair_coord]

def vectorRep (b:Bool) (w:Axis→F):H:=HV b (fun a=>rep (w a))
theorem normal_pair (b:Bool) (w:Axis→F) (f:F):
    inner ℂ (HV b (normalTest f)) (vectorRep b w)=
      inner ℂ (project b (evF f)) (project b (evF (tangency actual w))):=by
  rw [PiLp.inner_apply,tangency,map_sum,map_sum,inner_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact project_coord b a f (w a)
theorem pointwise_normal {b:Bool} (w:Axis→F) (hs:∀a,supported b (evF (w a)))
    (h:vectorRep b w∈transverse b):
    tangent (fun n a=>atPoint (evF (w a)) n):=by
  let r:=tangency actual w
  have H:=Submodule.inner_right_of_mem_orthogonal (normal_test_mem b r) h
  rw [normal_pair] at H
  have E:project b (evF r)=0:=inner_self_eq_zero.mp H
  have hr:supported b (evF r):=by
    intro c hc s
    change evF (tangency actual w) c s=0
    rw [tangency,map_sum,Finset.sum_apply,Finset.sum_apply]
    apply Finset.sum_eq_zero;intro a _
    rw [eval_X_field,hs a c hc s,mul_zero]
  have Z:evF r=0:=project_inj_supported b hr (by intro c hc s;rfl) (by rw [E,map_zero])
  intro n
  have P:=congrArg (fun f:Fun=>atPoint f n) Z
  rw [at_evF] at P
  change evaluate (complexify n.1) r=0 at P
  simpa only [r,tangency,map_sum,evaluate_X,at_evF,D4FluxActualOrdinarySphereModes.value] using P

theorem neg_representatives (b:Bool) (p:ℕ) (v:H) (hv:v∈BV b (p,false)):
    ∃u:Axis→CM grading b (p:ℂ),vectorRep b (fun a=>(u a).1)=v:=by
  have H:∀a,∃u:CM grading b (p:ℂ),project b (evF u.1)=hEquiv v a:=by
    intro a
    have hi: hEquiv v a∈B b (p,false):=(mem_BV _ _ _).mp hv a
    exact hi
  choose u hu using H
  refine ⟨u,?_⟩
  apply hEquiv.injective
  funext a
  exact hu a
theorem pos_representatives (b:Bool) (p:ℕ) (v:H) (hv:v∈BV b (p,true)):
    ∃u:Axis→CM grading (!b) (p:ℂ),vectorRep b (fun a=>slash actual (u a).1)=v:=by
  have H:∀a,∃u:CM grading (!b) (p:ℂ),project b (N (evF u.1))=hEquiv v a:=by
    intro a
    have hi:hEquiv v a∈B b (p,true):=(mem_BV _ _ _).mp hv a
    exact hi
  choose u hu using H
  refine ⟨u,?_⟩
  apply hEquiv.injective
  funext a
  change project b (evF (slash actual (u a).1))=hEquiv v a
  rw [←N_eval]
  exact hu a

theorem negative_lift (b:Bool) (p:ℕ) (v:H) (hv:v∈BV b (p,false)⊓transverse b):
    ∃u:Axis→CM grading b (p:ℂ),∃!k:Kernel p b,
      valueMap p b k=(fun n a=>evaluate (complexify n.1) (u a).1) ∧
      vectorRep b (fun a=>(u a).1)=v:=by
  obtain ⟨u,hu⟩:=neg_representatives b p v hv.1
  let w:Axis→F:=fun a=>(u a).1
  have hs:∀a,supported b (evF (w a)):=fun a=>poly_support b _ ((CM_mem grading b _ _).mp (u a).2).2
  have ht:=pointwise_normal w hs (by rw [hu];exact hv.2)
  have HC:component p b (fun n a=>evaluate (complexify n.1) (w a)):=fun a=>⟨u a,fun n=>rfl⟩
  have Ht:tangent (fun n a=>evaluate (complexify n.1) (w a)):=by simpa only [at_evF,D4FluxActualOrdinarySphereModes.value] using ht
  obtain ⟨k,hk,Huniq⟩:=lift_negative p b _ Ht HC
  refine ⟨u,k,⟨hk,hu⟩,?_⟩
  intro l hl;exact Huniq l hl.1
theorem positive_lift (b:Bool) (p:ℕ) (v:H) (hv:v∈BV b (p,true)⊓transverse b):
    ∃u:Axis→CM grading (!b) (p:ℂ),∃!k:Kernel p (!b),
      positiveMap p b k=(fun n a=>normal G (complexify n.1) (evaluate (complexify n.1) (u a).1)) ∧
      vectorRep b (fun a=>slash actual (u a).1)=v:=by
  obtain ⟨u,hu⟩:=pos_representatives b p v hv.1
  let w:Axis→F:=fun a=>slash actual (u a).1
  have hs:∀a,supported b (evF (w a)):=by
    intro a;rw [show w a=slash actual (u a).1 from rfl,←N_eval]
    exact normal_support b _ ((CM_mem grading (!b) _ _).mp (u a).2).2
  have ht:=pointwise_normal w hs (by rw [hu];exact hv.2)
  let W:Field:=fun n a=>normal G (complexify n.1) (evaluate (complexify n.1) (u a).1)
  have HW:(fun n a=>atPoint (evF (w a)) n)=W:=by
    funext n a
    exact (at_evF _ _).trans (D4FluxActualOrdinarySphereModes.slash_eval _ _)
  rw [HW] at ht
  have HC:component p (!b) (normalField W):=by
    intro a
    refine ⟨u a,?_⟩
    intro n
    exact (normal_square G G_full _ (D4FluxRaritaHomogeneousSphereRestriction.complex_unit n) _).symm
  obtain ⟨k,hk,Huniq⟩:=lift_positive p b _ ht HC
  refine ⟨u,k,⟨hk,hu⟩,?_⟩
  intro l hl;exact Huniq l hl.1
end D4FluxWeakTTModeTangency
#print axioms AdS4CFT3.D4FluxWeakTTModeTangency.negative_lift
#print axioms AdS4CFT3.D4FluxWeakTTModeTangency.positive_lift
