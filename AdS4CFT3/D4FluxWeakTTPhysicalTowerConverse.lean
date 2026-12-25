import AdS4CFT3.D4FluxWeakTTPhysicalTowerSpan

/-! # The actual transverse tower obeys all three Hilbert weak tests

For a finite ordinary eigenvector, Green symmetry (equivalently
the already proven finite spectral reduction) permits the shifted
angular operator to move onto the eigenvalue. The constraint
commutators then imply that a tangent eigenvector annihilates not
only all normal tests but also gamma and gradient tests. The
normal Clifford involution on the evaluated sphere ensures that
the generated tests are all such tests, not a restricted subset.
This proves the reverse inclusion needed to identify the weak
TT Hilbert space with the actual physical tower's closed span. -/
noncomputable section
namespace AdS4CFT3.D4FluxWeakTTPhysicalTowerConverse
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash tangency)
open D4FluxOrdinarySphereContinuousCore (Fun evF N N_eval N_square)
open D4FluxRaritaActualTowerRank (Kernel)
open D4FluxRaritaActualTowerPhysicalResidual (coefficients coefficients_mono coefficients_tangent)
open D4FluxTTPolynomialConstraintCore
open D4FluxPolynomialAngularDiracQuotient (R rep weight orbit_unique E)
open D4FluxTTConstraintSphereInvariance (T P grad_eval)
open D4FluxWeakTTModeTangency
open D4FluxWeakTTActualHilbertReduction
open D4FluxWeakTTPhysicalTowerSpan
open D4FluxOrdinarySphereHilbertCore (Index eigenvalue B neg_project_mem pos_project_mem)
open D4FluxOrdinaryPolynomialOrbit (atPoint orbit_at)
open D4FluxRaritaHomogeneousSphereRestriction (Sphere complexify complex_unit)
open D4FluxActualOrdinarySphereModes (projectedJet projected_radial_zero)
open D4FluxAmbientSphereCliffordSplit (unit)
open scoped InnerProductSpace

theorem shifted_pair (b:Bool) (i:Index) (v:H) (hv:v∈BV b i) (q:V):
    inner ℂ (HV b (LV q)) v=star (weight i)*inner ℂ (HV b q) v:=by
  obtain ⟨f,hf,Hf⟩:=decomposition q
  have H:(∑k∈f.support,f k)=q:=Hf
  rw [←H,map_sum,map_sum,map_sum,sum_inner,sum_inner,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  rw [(mem_EV k _).mp (hf k),map_smul,inner_smul_left]
  by_cases h:k=i
  · subst k;rfl
  · rw [different_orthogonal b h (HV_mode b k _ (hf k)) hv,mul_zero,mul_zero]
theorem slash_twice (f:F):evF (slash actual (slash actual f))=evF f:=by
  rw [←N_eval,←N_eval,N_square]
theorem gamma_twice (f:F):gammaTest (slash actual (slash actual f))=gammaTest f:=by
  funext a;apply Subtype.ext
  change evF (actual.Γ a (slash actual (slash actual f)))=evF (actual.Γ a f)
  rw [D4FluxPolynomialOrbitalOperator.eval_gamma,D4FluxPolynomialOrbitalOperator.eval_gamma,slash_twice]

theorem gradient_respects {f g:F} (h:evF f=evF g):gradientTest f=gradientTest g:=by
  funext a
  apply Subtype.ext
  change evF (P a f)=evF (P a g)
  funext c s;ext n
  let x:=complexify n.1
  have hx:unit x:=complex_unit n
  have E (u:F):projectedJet x u a=
      ∑i:Axis,x i • atPoint (D4FluxOrdinaryPolynomialOrbit.orbit u i a) n:=by
    simp only [orbit_at,smul_sub,Finset.sum_sub_distrib,smul_smul,←Finset.sum_smul,←pow_two,hx,one_smul]
    have Q: (∑i:Axis,(x i*x a) • projectedJet x u i)=0:=by
      simp only [mul_comm _ (x a),←smul_smul,←Finset.smul_sum,projected_radial_zero x hx,smul_zero]
    rw [Q,sub_zero]
    change projectedJet x u a=(∑i:Axis,x i*x i) • projectedJet x u a
    simp only [←pow_two]
    rw [show (∑i:Axis,x i^2)=1 from hx,one_smul]
  have H:projectedJet x f a=projectedJet x g a:=by
    rw [E,E,orbit_unique h]
  have HH:(D4FluxRaritaPolynomialFieldJets.evaluate x (P a f))=
      D4FluxRaritaPolynomialFieldJets.evaluate x (P a g):=by
    rw [grad_eval,grad_eval,H]
  simpa only [D4FluxOrdinarySphereContinuousCore.evF_apply] using congrFun (congrFun HH c) s

theorem gamma_from_normal (b:Bool) (i:Index) (v:H) (hv:v∈BV b i)
    (hn:∀f,inner ℂ (HV b (normalTest f)) v=0) (f:F):
    inner ℂ (HV b (gammaTest f)) v=0:=by
  have E:=shifted_pair b i v hv (normalTest (slash actual f))
  rw [LV_normal,map_sub,inner_sub_left,hn,hn,mul_zero,zero_sub, gamma_twice,neg_eq_zero] at E
  exact E

theorem gradient_from_normal (b:Bool) (i:Index) (v:H) (hv:v∈BV b i)
    (hn:∀f,inner ℂ (HV b (normalTest f)) v=0) (f:F):
    inner ℂ (HV b (gradientTest f)) v=0:=by
  have hg:=gamma_from_normal b i v hv hn
  have E:=shifted_pair b i v hv (gammaTest (slash actual f))
  simp only [LV_gamma,map_add,map_smul,inner_add_left,inner_smul_left,hg,hn,mul_zero,zero_add,add_zero] at E
  rw [gradient_respects (slash_twice f)] at E
  exact (mul_eq_zero.mp E).resolve_left (by norm_num)

theorem weak_of_eigen_tangent (b:Bool) (i:Index) (v:H) (hv:v∈BV b i)
    (hn:∀f,inner ℂ (HV b (normalTest f)) v=0):v∈transverse b:=by
  change v∈(C.map (HV b))ᗮ
  rw [Submodule.mem_orthogonal]
  intro c hc
  obtain ⟨q,hq,rfl⟩:=hc
  induction hq using Submodule.span_induction with
  | mem q hq=>
    rcases hq with (⟨f,rfl⟩|⟨f,rfl⟩)|⟨f,rfl⟩
    · exact hn _
    · exact gamma_from_normal b i v hv hn _
    · exact gradient_from_normal b i v hv hn _
  | zero=>simp
  | add q r _ _ hq hr=>simp [map_add,inner_add_left,hq,hr]
  | smul a q _ hq=>simp [map_smul,inner_smul_left,hq]

theorem negative_mem (b:Bool) (p:ℕ) (u:Kernel p b):
    negativeRep p b u∈BV b (p,false)⊓transverse b:=by
  have M:negativeRep p b u∈BV b (p,false):=by
    rw [mem_BV]
    intro a
    exact neg_project_mem b p _ (coefficients_mono p b u a)
  refine ⟨M,weak_of_eigen_tangent b (p,false) _ M ?_⟩
  intro f
  rw [negative_apply,normal_pair,coefficients_tangent,map_zero,map_zero,inner_zero_right]
theorem positive_mem (b:Bool) (p:ℕ) (u:Kernel p (!b)):
    positiveRep p b u∈BV b (p,true)⊓transverse b:=by
  have M:positiveRep p b u∈BV b (p,true):=by
    rw [mem_BV]
    intro a
    change D4FluxOrdinarySphereHilbertCore.project b (evF (slash actual (coefficients p (!b) u a)))∈_
    rw [←N_eval]
    exact pos_project_mem b p _ (coefficients_mono p (!b) u a)
  refine ⟨M,weak_of_eigen_tangent b (p,true) _ M ?_⟩
  intro f
  have Z:tangency actual (fun a=>slash actual (coefficients p (!b) u a))=0:=by
    have H:=coefficients_tangent p (!b) u
    simp only [tangency] at H ⊢
    rw [show (∑a,actual.X a (slash actual (coefficients p (!b) u a)))=
      slash actual (∑a,actual.X a (coefficients p (!b) u a)) by
      rw [map_sum];apply Finset.sum_congr rfl;intro a _
      exact (D4FluxTTConstraintWeylCommutators.slash_X actual a _).symm,H,map_zero]
  rw [positive_apply,normal_pair,Z,map_zero,map_zero,inner_zero_right]
theorem exact_layer (b:Bool) (i:Index):BV b i⊓transverse b=physical b i:=by
  apply le_antisymm (layer b i)
  rcases i with ⟨p,s⟩
  cases s
  · rintro v ⟨u,rfl⟩;exact negative_mem b p u
  · rintro v ⟨u,rfl⟩;exact positive_mem b p u
theorem complete_physical (b:Bool):
    (⨆i:Index,physical b i).topologicalClosure=transverse b:=by
  simp_rw [←exact_layer b]
  exact complete b
end D4FluxWeakTTPhysicalTowerConverse
#print axioms AdS4CFT3.D4FluxWeakTTPhysicalTowerConverse.exact_layer
#print axioms AdS4CFT3.D4FluxWeakTTPhysicalTowerConverse.complete_physical
