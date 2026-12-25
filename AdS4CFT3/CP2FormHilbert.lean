import AdS4CFT3.CP2FormComplete
import AdS4CFT3.CP2FormPairs
import AdS4CFT3.D4GaugeModes
/-! Closed Hilbert space of genuine L² projective (1,0)-forms and
orthogonal finite-dimensional levels. Real-slice conjugation provides
the corresponding (0,1) levels. -/
noncomputable section
namespace AdS4CFT3.CP2FormHilbert
open CP2OneForm CP2FormBand CP2FormSplit CP2FormL2 CP2FormComplete CP2FormPairs CP2FormAdjoint
open ProjectiveSphere ProjectiveSectionL2 ProjectiveBiform
abbrev Big:=PiLp 2 (fun _:Fin 3=>U)
def component (i:Fin 3):Big→L[ℂ]U:=PiLp.proj 2 _ i
def rad:Big→L[ℂ]U:=∑i,(M (z i)).comp (component i)
def F:Submodule ℂ Big:=LinearMap.ker rad.toLinearMap⊓⨅i,(sector 2 (-1)).comap (component i).toLinearMap
theorem mem_F (v:Big):v∈F ↔ Horizontal v.ofLp ∧ Equivariant v.ofLp:=by
 simp only [F,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.mem_ker]
 change rad v=0 ∧ _ ↔ _
 simp only [rad,Horizontal,Fin.sum_univ_three,ContinuousLinearMap.comp_apply];rfl
theorem space_closed:IsClosed (F:Set Big):=by
 change IsClosed ((LinearMap.ker rad.toLinearMap:Set Big)∩_)
 apply rad.isClosed_ker.inter
 simp only [Submodule.coe_iInf];apply isClosed_iInter;intro i;exact (closed 2 (-1)).preimage (component i).continuous
instance:CompleteSpace F:=space_closed.completeSpace_coe
/-- Injectivity of equal-bidegree scalar restriction in actual L². -/
theorem poly_faithful (a b:ℕ):Function.Injective (fun f:Bi a b=>poly 2 f.val):=by
 intro f g h
 have e:spherePoly 2 f.val=spherePoly 2 g.val:=ContinuousMap.toLp_injective (angularMeasure 2) h
 apply Subtype.ext;apply ProjectiveRealForm.mixedEval_injective 2;funext x
 obtain ⟨r,u,R⟩:=transverse_ray 2 (WithLp.toLp 2 x)
 have vz:x=r • (fun i=>u.val i):=congrArg (fun w:ToricLift.E 2=>fun i=>w i) R
 change ProjectiveBochner.mixedEval 2 x f.val=ProjectiveBochner.mixedEval 2 x g.val
 rw [vz,ProjectiveRealForm.mixedEval_smul 2 f.property,ProjectiveRealForm.mixedEval_smul 2 g.property]
 congr 1;simpa only [spherePoly_apply] using congrArg (fun h:SFun 2=>h u) e
def fromBand (m:ℕ):Level m→ₗ[ℂ]F where
 toFun v:=⟨WithLp.toLp 2 (realize v),(mem_F _).mpr (geometric v)⟩
 map_add' a b:=by apply Subtype.ext;apply PiLp.ext;intro i;exact map_add (poly 2) (val a i) (val b i)
 map_smul' c a:=by apply Subtype.ext;apply PiLp.ext;intro i;exact map_smul (poly 2) c (val a i)
theorem bandInj (m:ℕ):Function.Injective (fromBand m):=by
 intro f g e;apply Subtype.ext;funext i
 exact poly_faithful m (m+1) (congrArg (fun v:F=>v.val i) e)
def gPlace (m:ℕ):CP2FormBand.H (m+1) (m+1)→ₗ[ℂ]F:=
 (fromBand (m+1)).comp ((step m).comp ((LinearMap.inr ℂ _ _).comp (LinearMap.inl ℂ _ _)))
def cPlace (m:ℕ):CP2FormBand.H m (m+3)→ₗ[ℂ]F:=
 (fromBand (m+1)).comp ((step m).comp ((LinearMap.inr ℂ _ _).comp (LinearMap.inr ℂ _ _)))
theorem g_inj (m:ℕ):Function.Injective (gPlace m):=by
 intro x y e
 have h:((0,x,0):Triple m)=((0,y,0):Triple m):=step_inj m (bandInj (m+1) e)
 exact congrArg (fun t:Triple m=>t.2.1) h
theorem c_inj (m:ℕ):Function.Injective (cPlace m):=by
 intro x y e
 have h:((0,0,x):Triple m)=((0,0,y):Triple m):=step_inj m (bandInj (m+1) e)
 exact congrArg (fun t:Triple m=>t.2.2) h
theorem gf (m:ℕ) (f:CP2FormBand.H (m+1) (m+1)):(gPlace m f).val.ofLp=G m f:=by
 change realize (step m (0,f,0))=G m f
 rw [modes];have Z:realize (0:Level m)=0:=by funext i;exact map_zero (poly 2)
 have C0:C m 0=0:=by funext i;change poly 2 (curl 0 i)=0;rw [D4GaugeModes.curl_zero];exact map_zero _
 rw [Z,C0,zero_add,add_zero]
theorem cf (m:ℕ) (f:CP2FormBand.H m (m+3)):(cPlace m f).val.ofLp=C m f:=by
 change realize (step m (0,0,f))=C m f
 rw [modes];have Z:realize (0:Level m)=0:=by funext i;exact map_zero (poly 2)
 have G0:G m 0=0:=by funext i;change poly 2 (grad (m+1) 0 i)=0;rw [D4GaugeModes.grad_zero];exact map_zero _
 rw [Z,G0,zero_add,zero_add]
abbrev Label:=Sum ℕ ℕ
def block:Label→Submodule ℂ F:=Sum.elim (fun m=>LinearMap.range (gPlace m)) (fun m=>LinearMap.range (cPlace m))
theorem gg (a b:ℕ) (f:CP2FormBand.H (a+1) (a+1)) (g:CP2FormBand.H (b+1) (b+1)):
 inner ℂ (gPlace a f) (gPlace b g)=((b:ℂ)+1)*(b+3)*Pinner f.val.val g.val.val:=by
 change inner ℂ (gPlace a f).val (gPlace b g).val=_
 rw [PiLp.inner_apply]
 change (∑i,inner ℂ ((gPlace a f).val.ofLp i) ((gPlace b g).val.ofLp i))=_
 rw [gf,gf];exact scalar_pair f.val.property b g
theorem cc (a b:ℕ) (f:CP2FormBand.H a (a+3)) (g:CP2FormBand.H b (b+3)):
 inner ℂ (cPlace a f) (cPlace b g)=((b:ℂ)+2)*(b+3)*Pinner f.val.val g.val.val:=by
 change inner ℂ (cPlace a f).val (cPlace b g).val=_
 rw [PiLp.inner_apply]
 change (∑i,inner ℂ ((cPlace a f).val.ofLp i) ((cPlace b g).val.ofLp i))=_
 rw [cf,cf];exact primitive_pair _ b g
theorem gc (a b:ℕ) (f:CP2FormBand.H (a+1) (a+1)) (g:CP2FormBand.H b (b+3)):
 inner ℂ (gPlace a f) (cPlace b g)=0:=by
 change inner ℂ (gPlace a f).val (cPlace b g).val=_
 rw [PiLp.inner_apply]
 change (∑i,inner ℂ ((gPlace a f).val.ofLp i) ((cPlace b g).val.ofLp i))=_
 rw [gf,cf];exact cross f.val.property b g.val
theorem orth {l k:Label} (hl:l≠k) {v u:F} (hv:v∈block l) (hu:u∈block k):inner ℂ v u=0:=by
 rcases l with a|a <;> rcases k with b|b <;> obtain ⟨f,rfl⟩:=hv <;> obtain ⟨g,rfl⟩:=hu
 · rw [gg];have h:a≠b:=by tauto
   have q:=grade_orthogonal 2 (by omega:(a+1)+(a+1)≠(b+1)+(b+1)) f g
   change Pinner f.val.val g.val.val=0 at q;rw [q,mul_zero]
 · exact gc _ _ _ _
 · rw [←inner_conj_symm,gc,map_zero]
 · rw [cc];have h:a≠b:=by tauto
   have q:=grade_orthogonal 2 (by omega:a+(a+3)≠b+(b+3)) f g
   change Pinner f.val.val g.val.val=0 at q;rw [q,mul_zero]
end AdS4CFT3.CP2FormHilbert
#print axioms AdS4CFT3.CP2FormHilbert.orth
