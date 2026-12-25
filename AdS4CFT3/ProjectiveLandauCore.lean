import AdS4CFT3.ProjectiveLandauSpectrum
/-! A differential graph core for the CP³ magnetic Bochner Laplacian.
Generators use only coordinate polynomial derivatives, never spectral
labels. The positive operator is also the negative toric covariant
divergence on every chart-interior polynomial. -/
noncomputable section
set_option maxHeartbeats 1300000
namespace AdS4CFT3.ProjectiveLandauCore
open ABJM MvPolynomial ProjectiveLandauBasis ProjectiveChargedHilbert ProjectiveLandauSpectrum ProjectiveMagneticModes SpherePolynomialDensity LensFischer ToricGram ToricLift ProjectiveLandauWaves
open scoped BigOperators LinearPMap Topology
def eu (s:Fin 4→MixedIndex) (P:MixedPolynomial):MixedPolynomial:=∑i,X (s i)*pderiv (s i) P
theorem eu_add (s:Fin 4→MixedIndex) (P Q:MixedPolynomial):eu s (P+Q)=eu s P+eu s Q:=by simp [eu,map_add,mul_add,Finset.sum_add_distrib]
theorem eu_nsmul (s:Fin 4→MixedIndex) (n:ℕ) (P:MixedPolynomial):eu s (n • P)=n • eu s P:=by
  simp [eu,map_nsmul,mul_smul_comm,Finset.smul_sum];apply Finset.sum_congr rfl;intro i _;ring
theorem eu_monomial (s:Fin 4→MixedIndex) (e:Ex) (c:ℂ):
    eu s (monomial e c)=(∑i,e (s i)) • monomial e c:=by simp only [eu,X_mul_pderiv_monomial,Finset.sum_smul]
theorem eulers {a b:ℕ} {P:MixedPolynomial} (h:P∈biSpace a b):
    eu Sum.inl P=a • P ∧ eu Sum.inr P=b • P:=by
  change IsWeightedHomogeneous biWeight P (a,b) at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp [eu]
  | add p q _ _ hp hq => simp [eu_add,hp,hq,smul_add]
  | monomial e c he =>
    rw [biWeight_eq] at he
    have l:=congrArg Prod.fst he;have r:=congrArg Prod.snd he
    change (splitExponent e).1.degree=a at l;change (splitExponent e).2.degree=b at r
    rw [Finsupp.degree_eq_sum] at l r
    exact ⟨(eu_monomial _ _ _).trans (congrArg (fun m:ℕ=>m • monomial e c) l),
      (eu_monomial _ _ _).trans (congrArg (fun m:ℕ=>m • monomial e c) r)⟩
def diff (P:MixedPolynomial):MixedPolynomial:=
  4 • eu Sum.inl (eu Sum.inr P)+6 • (eu Sum.inl P+eu Sum.inr P)-4 • (mixedRadius*mixedTrace P)
theorem global_formula {a b:ℕ} {P:MixedPolynomial} (h:P∈biSpace a b):
    diff P=(lambda a b:ℂ) • P-4 • (mixedRadius*mixedTrace P):=by
  have E:=eulers h
  have C:(lambda a b:ℂ)=((4*a*b+6*(a+b):ℕ):ℂ):=by unfold lambda;push_cast;ring
  rw [diff,E.2,eu_nsmul,E.1,C]
  simp only [nsmul_eq_mul, MvPolynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    map_add,map_mul,map_ofNat,MvPolynomial.C_eq_natCast];ring
theorem geometric {a b:ℕ} {P:MixedPolynomial} (h:P∈biSpace a b) (t p:ToricGram.Vec 3) (ht:Regular t):
    evaluate (diff P) t p = -ProjectiveLandauOperator.lap ((a:ℝ)-b) (evaluate P) t p:=by
  let u:Gravity.SevenSphere:=⟨z t p,by rw [mem_sphere_zero_iff_norm];exact sphere _ _ (fun i=>(ht.1 i).le) ht.2.le⟩
  have R:mixedEval (z t p).ofLp mixedRadius=1:=by change mixedEval (fun i=>u.val i) mixedRadius=1;rw [←spherePoly_apply,sphere_radius_one];rfl
  rw [global_formula h,(compute h).2 _ _ ht]
  change mixedEval (z t p).ofLp ((lambda a b:ℂ) • P-4 • (mixedRadius*mixedTrace P))=_
  unfold mixedEval at R; simp only [evaluate,mixedEval,MvPolynomial.smul_eq_C_mul,map_sub,map_mul,eval_C,map_nsmul,R,one_mul];simp only [nsmul_eq_mul,Nat.cast_ofNat];ring
theorem harmonic {N j:ℕ} (P:harmonicBiforms (N+j) j):diff P.val.val=(band N j:ℂ) • P.val.val:=by
  rw [global_formula P.val.property,show mixedTrace P.val.val=0 from P.property,mul_zero,smul_zero,sub_zero,levels];rfl
def generators (N:ℕ):Set (Space N × Space N):={z|∃(j:ℕ)(P:harmonicBiforms (N+j) j),
    z.1=mapBlock N j P ∧ z.2.val=poly (diff P.val.val)}
def coreGraph (N:ℕ):Submodule ℂ (Space N × Space N):=Submodule.span ℂ (generators N)
theorem generator (N j:ℕ) (p:harmonicBiforms (N+j) j):
    (mapBlock N j p,(band N j:ℂ) • mapBlock N j p)∈generators N:=by
  refine ⟨j,p,rfl,?_⟩;rw [harmonic,map_smul];rfl
theorem core_le (N:ℕ):coreGraph N ≤ (positiveLaplacian N).graph:=by
  apply Submodule.span_le.mpr;rintro ⟨x,y⟩ ⟨j,p,rfl,hy⟩
  rw [harmonic,map_smul] at hy
  have ey:y=(band N j:ℂ) • mapBlock N j p:=Subtype.ext hy
  obtain ⟨h,E⟩:=(mem_eigenspace N _ _).mp (level_eigen N (d:=j) (u:=mapBlock N j p) ⟨p,rfl⟩)
  rw [ey,←E];exact (positiveLaplacian N).mem_graph ⟨_,h⟩
theorem graph_closure (N:ℕ):(coreGraph N).topologicalClosure=(positiveLaplacian N).graph:=by
  apply le_antisymm (Submodule.topologicalClosure_minimal _ (core_le N) (selfAdjoint N).isClosed)
  rw [positiveLaplacian,HilbertDiagonal.eigen_graph_core];apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;obtain ⟨p,h⟩:=basis_mode N i
  change (basis N i,(band N i.1:ℂ) • basis N i)∈coreGraph N
  rw [←h];exact Submodule.subset_span (generator N i.1 p)
def core (N:ℕ):Space N→ₗ.[ℂ]Space N:=(coreGraph N).toLinearPMap
theorem graph_eq (N:ℕ):(core N).graph=coreGraph N:=Submodule.toLinearPMap_graph_eq _ (fun _ hz h0=>(positiveLaplacian N).graph_fst_eq_zero_snd (core_le N hz) h0)
theorem closure_eq (N:ℕ):(core N).closure=positiveLaplacian N:=by
  have cl:(core N).IsClosable:=⟨positiveLaplacian N,(congrArg Submodule.topologicalClosure (graph_eq N)).trans (graph_closure N)⟩
  apply LinearPMap.eq_of_eq_graph;rw [←cl.graph_closure_eq_closure_graph,graph_eq,graph_closure]
theorem self_adjoint (N:ℕ):IsSelfAdjoint (core N).closure:=by rw [closure_eq];exact selfAdjoint N
end AdS4CFT3.ProjectiveLandauCore
#print axioms AdS4CFT3.ProjectiveLandauCore.geometric
#print axioms AdS4CFT3.ProjectiveLandauCore.closure_eq
#print axioms AdS4CFT3.ProjectiveLandauCore.self_adjoint
