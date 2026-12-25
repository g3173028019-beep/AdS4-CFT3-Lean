import AdS4CFT3.CP2FormBasis
/-! The graph on all basic horizontal polynomial one-forms, applying the
actual first-order grad/div/curl operators, closes to the self-adjoint
Hilbert Hodge operator. This is stronger than checking eigenvalues on
individual test functions or assuming essential self-adjointness. -/
noncomputable section
namespace AdS4CFT3.CP2FormClosure
open CP2OneForm CP2FormBand CP2FormSplit CP2FormComplete CP2FormL2 CP2FormHilbert CP2FormBasis
open MvPolynomial ProjectiveBiform
open scoped Topology LinearPMap
abbrev D:=D4GaugeModes.hodge
theorem gradR (m:ℕ) (f:P):grad (m+1) (rho*f)=Rv (grad m f):=by
 funext i;simp [grad,Rv,pderiv_mul,(pderiv_mixedRadius 2 _).1];ring
theorem curlR (f:P):curl (rho*f)=Rv (curl f):=by
 funext i;fin_cases i <;> simp [curl,Rv,pderiv_mul,(pderiv_mixedRadius 2 _).2] <;> ring
theorem gradAdd (m:ℕ) (f g:P):grad m (f+g)=grad m f+grad m g:=by funext i;simp [grad,mul_add];ring
theorem curlAdd (f g:P):curl (f+g)=curl f+curl g:=by funext i;fin_cases i <;> simp [curl,mul_add] <;> ring
theorem Dadd (m:ℕ) (u v:V):D m (u+v)=D m u+D m v:=by
 simp only [D,D4GaugeModes.hodge,Tadd,Sadd,gradAdd,curlAdd,smul_add];abel
theorem DR (m:ℕ) (v:Level m):D (m+1) (Rv (val v))=Rv (D m (val v)):=by
 rw [D,D4GaugeModes.hodge,TR,horizontal,zero_add,SR,gradR,curlR]
 funext i;simp [Rv,D,D4GaugeModes.hodge,MvPolynomial.smul_eq_C_mul];ring
theorem evalR (v:V):evaluateVec (Rv v)=evaluateVec v:=by funext i;exact radius_one _
theorem evalAdd (v u:V):evaluateVec (v+u)=evaluateVec v+evaluateVec u:=by funext i;exact map_add _ _ _
theorem evalSmul (a:ℂ) (v:V):evaluateVec (a • v)=a • evaluateVec v:=by funext i;exact map_smul (ProjectiveSectionL2.poly 2) a (v i)
theorem fromStep (m:ℕ) (v:Level m) (f:H (m+1) (m+1)) (g:H m (m+3)):
 fromBand (m+1) (step m (v,f,g))=fromBand m v+gPlace m f+cPlace m g:=by
 apply Subtype.ext;apply PiLp.ext;intro i
 have Eq:=congrFun (modes m v f g) i
 simp only [Submodule.coe_add,PiLp.add_apply]
 change realize (step m (v,f,g)) i=realize v i+(gPlace m f).val.ofLp i+(cPlace m g).val.ofLp i
 rw [gf,cf];exact Eq
theorem Dstep (m:ℕ) (v:Level m) (f:H (m+1) (m+1)) (g:H m (m+3)):
 evaluateVec (D (m+1) (val (step m (v,f,g))))=evaluateVec (D m (val v))+
   (band (.inl m):ℂ) • G m f+(band (.inr m):ℂ) • C m g:=by
 change evaluateVec (D (m+1) (Rv (val v)+grad (m+1) f.val.val+curl g.val.val))=_
 rw [Dadd,Dadd,DR]
 simp only [D,D4GaugeModes.neutral (m+1) f,D4GaugeModes.primitive m g]
 rw [evalAdd,evalAdd,evalR,evalSmul,evalSmul]
 change _+_ • G m f+_ • C m g=_+_ • G m f+_ • C m g
 simp only [band,Sum.elim_inl,Sum.elim_inr];push_cast;ring_nf
theorem block_graph {l:Label} {x:F} (hx:x∈block l):(x,(band l:ℂ) • x)∈hodge.graph:=by
 obtain ⟨h,H⟩:=eigen hx;rw [←H];exact hodge.mem_graph ⟨x,h⟩
theorem action (m:ℕ) (v:Level m):∃y:F,(fromBand m v,y)∈hodge.graph ∧ y.val.ofLp=evaluateVec (D m (val v)):=by
 induction m with
 | zero=>
  rw [no_prior_zero v,map_zero];refine ⟨0,hodge.graph.zero_mem,?_⟩
  have Hd:D 0 0=0:=by simp [D,D4GaugeModes.hodge,T,S,D4GaugeModes.grad_zero,D4GaugeModes.curl_zero]
  change _=evaluateVec (D 0 0);rw [Hd];funext i;exact (map_zero (ProjectiveSectionL2.poly 2)).symm
 | succ m ih=>
  obtain ⟨⟨v,f,g⟩,rfl⟩:=onto m v
  obtain ⟨y,hy,E⟩:=ih v
  let a:ℂ:=band (.inl m);let b:ℂ:=band (.inr m)
  refine ⟨y+a • gPlace m f+b • cPlace m g,?_,?_⟩
  · rw [fromStep];exact hodge.graph.add_mem (hodge.graph.add_mem hy (block_graph (l:=.inl m) ⟨f,rfl⟩)) (block_graph (l:=.inr m) ⟨g,rfl⟩)
  · rw [Dstep,←E,←gf,←cf];rfl
def generators:Set (F×F):={p|∃(m:ℕ)(v:Level m),p.1=fromBand m v ∧ p.2.val.ofLp=evaluateVec (D m (val v))}
def graph:Submodule ℂ (F×F):=Submodule.span ℂ generators
theorem core_le:graph≤hodge.graph:=by
 apply Submodule.span_le.mpr;rintro ⟨x,y⟩ ⟨m,v,rfl,E⟩
 obtain ⟨t,M,Q⟩:=action m v
 have e:y=t:=Subtype.ext (PiLp.ext (fun i=>congrFun (E.trans Q.symm) i))
 rw [e];exact M
theorem band_source (i:Ix):∃(m:ℕ)(v:Level m),basis i=fromBand m v:=by
 obtain ⟨l,i⟩:=i
 cases l with
 | inl m=>obtain ⟨p,E⟩:=unit_mem (⟨.inl m,i⟩:Ix);exact ⟨m+1,step m (0,p,0),E.symm⟩
 | inr m=>obtain ⟨p,E⟩:=unit_mem (⟨.inr m,i⟩:Ix);exact ⟨m+1,step m (0,0,p),E.symm⟩
theorem closure:graph.topologicalClosure=hodge.graph:=by
 apply le_antisymm (Submodule.topologicalClosure_minimal _ core_le selfAdjoint.isClosed)
 rw [CP2FormBasis.hodge,HilbertDiagonal.eigen_graph_core];apply Submodule.topologicalClosure_mono
 apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩;obtain ⟨m,v,e⟩:=band_source i
 apply Submodule.subset_span;refine ⟨m,v,e,?_⟩
 obtain ⟨t,h,E⟩:=action m v
 have h':((basis i),(lam i:ℂ) • basis i)∈hodge.graph:=block_graph (unit_mem i)
 rw [←e] at h
 have j:=hodge.graph_fst_eq_zero_snd (hodge.graph.sub_mem h' h) (sub_self (basis i))
 have eq:(lam i:ℂ) • basis i=t:=sub_eq_zero.mp j
 change (((lam i:ℂ) • basis i):F).val.ofLp=_
 rw [eq,E]
def core:F→ₗ.[ℂ]F:=graph.toLinearPMap
theorem core_graph:core.graph=graph:=Submodule.toLinearPMap_graph_eq _ (fun _ h z=>hodge.graph_fst_eq_zero_snd (core_le h) z)
theorem essential:core.closure=hodge:=by
 have H:core.IsClosable:=⟨hodge,(congrArg Submodule.topologicalClosure core_graph).trans closure⟩
 apply LinearPMap.eq_of_eq_graph;rw [←H.graph_closure_eq_closure_graph,core_graph,closure]
end AdS4CFT3.CP2FormClosure
#print axioms AdS4CFT3.CP2FormClosure.essential
