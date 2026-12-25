import AdS4CFT3.D4FluxPolynomialAngularDiracQuotient
import AdS4CFT3.D4FluxFiniteSpectralConstraintReduction

/-! # Exact finite spectral invariance of transverse polynomial tests

Work on the actual quotient of polynomial restrictions. Vector
fields have eight ordinary spinor components; finite mode sums
exhaust this space. The span of the physical normal, gamma and
gradient test vector polynomials is invariant under the component
orbital Dirac by the three proven Weyl commutators. It follows
that every finite spectral selection of a test vector remains
a linear combination of the same three constraints. -/
noncomputable section
namespace AdS4CFT3.D4FluxTTPolynomialConstraintCore
open D4FluxRaritaActualPolynomialOps (F actual)
open D4FluxRaritaWeylCliffordAlgebra (Axis slash)
open D4FluxOrdinarySphereContinuousCore (Fun evF)
open D4FluxOrdinarySphereHilbertCore (Index)
open D4FluxPolynomialAngularDiracQuotient
open D4FluxTTConstraintSphereInvariance (T P T_on_normal T_on_gamma T_on_gradient)
open D4FluxFiniteSpectralConstraintReduction (isolate)
abbrev V:=Axis→R
def LV:V→ₗ[ℂ] V:=LinearMap.pi fun a=>L.comp (LinearMap.proj a)
def EV (i:Index):Submodule ℂ V:=Submodule.pi Set.univ (fun _:Axis=>E i)
theorem mem_EV (i:Index) (v:V):v∈EV i↔LV v=weight i • v:=by
  rw [EV,Submodule.mem_pi]
  simp only [Set.mem_univ,true_implies,mem_E]
  exact ⟨fun h=>funext h,fun h a=>congrFun h a⟩
theorem vector_algebraic:(⨆i,EV i)=⊤:=by
  let S:Submodule ℂ V:=⨆i,EV i
  have H (a:Axis): (⨆i,E i)≤S.comap (LinearMap.single ℂ (fun _:Axis=>R) a):=by
    apply iSup_le
    intro i r hr
    apply (le_iSup EV i)
    rw [EV,Submodule.mem_pi]
    intro j _
    by_cases h:j=a
    · subst j;simpa using hr
    · change Pi.single (M:=fun _:Axis=>R) a r j∈E i
      rw [Pi.single_eq_of_ne h]
      exact (E i).zero_mem
  have Q (a:Axis) (r:R):LinearMap.single ℂ (fun _:Axis=>R) a r∈S:=
    H a (by rw [total_algebraic];exact Submodule.mem_top)
  apply eq_top_iff.mpr
  intro v _
  have Rv:(∑a:Axis,LinearMap.single ℂ (fun _:Axis=>R) a (v a))=v:=by
    funext a
    rw [Finset.sum_apply,Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      change Pi.single (M:=fun _:Axis=>R) b (v b) a=0
      exact Pi.single_eq_of_ne (Ne.symm hb) _
    · simp
  rw [←Rv]
  exact S.sum_mem fun a _=>Q a _

def normalTest (f:F):V:=fun a=>rep (actual.X a f)
def gammaTest (f:F):V:=fun a=>rep (actual.Γ a f)
def gradientTest (f:F):V:=fun a=>rep (P a f)
def C:Submodule ℂ V:=Submodule.span ℂ (Set.range normalTest∪Set.range gammaTest∪Set.range gradientTest)
theorem normal_mem (f:F):normalTest f∈C:=Submodule.subset_span (Or.inl (Or.inl ⟨f,rfl⟩))
theorem gamma_mem (f:F):gammaTest f∈C:=Submodule.subset_span (Or.inl (Or.inr ⟨f,rfl⟩))
theorem gradient_mem (f:F):gradientTest f∈C:=Submodule.subset_span (Or.inr ⟨f,rfl⟩)
theorem LV_normal (f:F):LV (normalTest f)=normalTest (T f+f)-gammaTest (slash actual f):=by
  funext a
  apply Subtype.ext
  have H:=congrFun (T_on_normal f) a
  rw [show LV (normalTest f) a=L (normalTest f a) by rfl]
  rw [show normalTest f a=rep (actual.X a f) by rfl,L_rep]
  exact H
theorem LV_gamma (f:F):LV (gammaTest f)=gammaTest (T f-(2:ℂ) • f)+
    (2:ℂ) • gradientTest (slash actual f)+(2:ℂ) • normalTest (slash actual (f-T f)):=by
  funext a
  apply Subtype.ext
  have H:=congrFun (T_on_gamma f) a
  rw [show LV (gammaTest f) a=L (gammaTest f a) by rfl]
  rw [show gammaTest f a=rep (actual.Γ a f) by rfl,L_rep]
  exact H
theorem LV_gradient (f:F):LV (gradientTest f)=gradientTest (T f+f)-gammaTest (slash actual (T f)):=by
  funext a
  apply Subtype.ext
  have H:=congrFun (T_on_gradient f) a
  rw [show LV (gradientTest f) a=L (gradientTest f a) by rfl]
  rw [show gradientTest f a=rep (P a f) by rfl,L_rep]
  exact H
theorem invariant:∀v∈C,LV v∈C:=by
  have E:C≤C.comap LV:=by
    apply Submodule.span_le.mpr
    rintro _ ((⟨f,rfl⟩|⟨f,rfl⟩)|⟨f,rfl⟩)
    · change LV (normalTest f)∈C
      rw [LV_normal];exact C.sub_mem (normal_mem _) (gamma_mem _)
    · change LV (gammaTest f)∈C
      rw [LV_gamma]
      exact C.add_mem (C.add_mem (gamma_mem _) (C.smul_mem _ (gradient_mem _))) (C.smul_mem _ (normal_mem _))
    · change LV (gradientTest f)∈C
      rw [LV_gradient];exact C.sub_mem (gradient_mem _) (gamma_mem _)
  exact fun _ hv=>E hv
theorem decomposition (v:V):∃f:Index→₀ V,(∀i,f i∈EV i)∧(f.sum fun _ z=>z)=v:=by
  apply (Submodule.mem_iSup_iff_exists_finsupp EV v).mp
  rw [vector_algebraic];exact Submodule.mem_top
theorem selected_constraint {v:V} (hv:v∈C) (i:Index):
    ∃f:Index→₀ V,(∀k,f k∈EV k)∧(f.sum fun _ z=>z)=v∧f i∈C:=by
  obtain ⟨f,hf,H⟩:=decomposition v
  refine ⟨f,hf,H,?_⟩
  by_cases hi:i∈f.support
  · have HS:(∑k∈f.support,f k)∈C:=by
      change (∑k∈f.support,f k)=v at H
      rwa [H]
    exact isolate LV weight weight_inj C invariant i f.support f
      (fun k=>(mem_EV k _).mp (hf k)) hi HS
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact C.zero_mem
end D4FluxTTPolynomialConstraintCore
#print axioms AdS4CFT3.D4FluxTTPolynomialConstraintCore.selected_constraint
