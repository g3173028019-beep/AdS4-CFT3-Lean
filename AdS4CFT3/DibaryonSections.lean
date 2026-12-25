import AdS4CFT3.ProjectiveInterpolation
/-! Holomorphic homogeneous-coordinate sections, not just polynomial
trial states. All holomorphic degree-N sections of O(N) come from a
unique homogeneous polynomial, with no assumption of algebraicity or
smoothness at the omitted cone point. Degree zero is treated separately. -/
noncomputable section
namespace AdS4CFT3.DibaryonSections
open ProjectiveHolomorphic ProjectiveInterpolation MvPolynomial
abbrev C4:=A 4
abbrev P:=MvPolynomial (Fin 4) ℂ
abbrev NZ:={x:C4//x≠0}
def unit:C4:=fun _=>1
theorem unit_ne:unit≠0:=by intro e;exact one_ne_zero (congrFun e 0)
theorem degree_zero {f:C4→ℂ} (hf:Punctured 0 f) (a b:C4) (ha:a≠0) (hb:b≠0):f a=f b:=by
  by_cases ba:b=a
  · rw [ba]
  have n:b-a≠0:=sub_ne_zero.mpr ba
  by_cases escape:∀t:ℂ,a+t • (b-a)≠0
  · obtain ⟨q,hq,eval⟩:=line_free hf a (b-a) n escape
    have ea:=eval 0;have eb:=eval 1;rw [Polynomial.eq_C_of_natDegree_le_zero hq] at ea eb
    simp only [zero_smul,add_zero,one_smul,Polynomial.eval_C] at ea eb
    rw [show a+(b-a)=b by abel] at eb;exact ea.trans eb.symm
  · push_neg at escape;obtain ⟨t,h⟩:=escape
    have ht:t≠0:=by intro eq;rw [eq,zero_smul,add_zero] at h;exact ha h
    have e:t • b=(t-1) • a:=by rw [smul_sub] at h;rw [sub_smul,one_smul];linear_combination (norm:=abel) h
    have bb:b=(t⁻¹*(t-1)) • a:=by rw [mul_smul,←e,inv_smul_smul₀ ht]
    have c:t⁻¹*(t-1)≠0:=by intro z;rw [z,zero_smul] at bb;exact hb bb
    rw [bb,hf.2 _ _ c ha,pow_zero,one_mul]
theorem extend {N:ℕ} {f:C4→ℂ} (hf:Punctured N f):∃g:C4→ℂ,Wave N g ∧ ∀x≠0,g x=f x:=by
  rcases Nat.eq_zero_or_pos N with h|h
  · subst N;exact ⟨fun _=>f unit,⟨differentiableOn_const _,fun a x=>by simp⟩,fun x hx=>degree_zero hf unit x unit_ne hx⟩
  · exact extension_pos h hf
theorem polynomial_holomorphic (p:P):Differentiable ℂ (fun x:C4=>eval x p):=by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using differentiable_const (𝕜:=ℂ) (E:=C4) c
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.fun_mul (differentiable_apply i)
theorem weight {N:ℕ} {g:C4→ℂ} (h:Wave N g) (p:P) (rep:∀x,eval x p=g x):p.IsHomogeneous N:=by
  have eq:ABJM.phasePull 2 p=(2:ℂ)^N • p:=by
    apply MvPolynomial.funext;intro x;rw [ABJM.eval_phasePull,rep,h.2,MvPolynomial.smul_eq_C_mul,map_mul,eval_C,rep]
  intro d hd
  have c:=congrArg (fun q:P=>q.coeff d) eq
  change (ABJM.phasePull 2 p).coeff d=((2:ℂ)^N • p).coeff d at c
  rw [ABJM.coeff_phasePull,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul] at c
  have e:((2:ℕ)^d.degree)=(2:ℕ)^N:=by exact_mod_cast mul_right_cancel₀ hd c
  have w:=Nat.pow_right_injective (by decide : 1<(2:ℕ)) e
  simpa only [Finsupp.degree_eq_weight_one,Pi.one_def] using w
theorem classification {N:ℕ} {f:C4→ℂ} (hf:Punctured N f):
    ∃! p:homogeneousSubmodule (Fin 4) ℂ N,∀x≠0,eval x p.val=f x:=by
  obtain ⟨g,hg,G⟩:=extend hf
  obtain ⟨p,hp⟩:=finite_polynomial 4 N g (lines hg)
  let P':homogeneousSubmodule (Fin 4) ℂ N:=⟨p,weight hg p hp⟩
  have good:∀x≠0,eval x P'.val=f x:=fun x hx=>(hp x).trans (G x hx)
  refine ⟨P',good,?_⟩;intro q eq
  apply Subtype.ext;apply MvPolynomial.funext;intro x;by_cases hx:x=0
  · subst x
    have A:eval ((0:ℂ) • unit) q.val=(0:ℂ)^N * eval unit q.val:=q.property.eval_smul 0 unit
    have B:eval ((0:ℂ) • unit) P'.val=(0:ℂ)^N * eval unit P'.val:=P'.property.eval_smul 0 unit
    rw [zero_smul,eq unit unit_ne] at A;rw [zero_smul,good unit unit_ne] at B;exact A.trans B.symm
  · exact (eq x hx).trans (good x hx).symm
/-- The homogeneous-coordinate presentation of H⁰(O(N)): actual functions
on nonzero frames, with holomorphicity and the scalar equivariance law.
There is no condition on an arbitrary representative at the origin. -/
def sectionSpace (N:ℕ):Submodule ℂ (NZ→ℂ) where
  carrier:={g | ∃f:C4→ℂ,Punctured N f ∧ ∀v:NZ,f v.val=g v}
  zero_mem':=⟨0,⟨differentiableOn_const _,by simp⟩,fun _=>rfl⟩
  add_mem':=by
    rintro g h ⟨f,F,fg⟩ ⟨q,Q,qh⟩;refine ⟨f+q,⟨F.1.add Q.1,?_⟩,fun v=>congrArg₂ (·+·) (fg v) (qh v)⟩
    intro a v ha hv;simp only [Pi.add_apply,F.2 _ _ ha hv,Q.2 _ _ ha hv,mul_add]
  smul_mem':=by
    rintro c g ⟨f,F,fg⟩;refine ⟨fun x=>c*f x,⟨differentiableOn_const _ |>.mul F.1,?_⟩,fun v=>congrArg (c*·) (fg v)⟩
    intro a v ha hv;simp only [F.2 _ _ ha hv];ring
def realization (N:ℕ):homogeneousSubmodule (Fin 4) ℂ N→ₗ[ℂ]sectionSpace N where
  toFun p:=⟨fun v=>eval v.val p.val,⟨fun x=>eval x p.val,⟨(polynomial_holomorphic _).differentiableOn,fun a x _ _=>p.property.eval_smul a x⟩,fun _=>rfl⟩⟩
  map_add' p q:=by apply Subtype.ext;funext v;exact (eval v.val).map_add _ _
  map_smul' c p:=by apply Subtype.ext;funext v;change eval v.val (c • p.val)=c*eval v.val p.val;rw [MvPolynomial.smul_eq_C_mul,map_mul,eval_C]
theorem realization_bijective (N:ℕ):Function.Bijective (realization N):=by
  constructor
  · intro p q e
    have F:Punctured N (fun x=>eval x p.val):=⟨(polynomial_holomorphic _).differentiableOn,fun a x _ _=>p.property.eval_smul a x⟩
    apply (classification F).unique (fun _ _=>rfl);intro x hx;exact (congrArg (fun z:sectionSpace N=>z.val ⟨x,hx⟩) e).symm
  · rintro ⟨g,f,F,fg⟩
    obtain ⟨p,hp,_⟩:=classification F
    exact ⟨p,Subtype.ext (funext (fun v=>(hp v.val v.property).trans (fg v)))⟩
def equivalence (N:ℕ):homogeneousSubmodule (Fin 4) ℂ N≃ₗ[ℂ]sectionSpace N:=LinearEquiv.ofBijective _ (realization_bijective N)
theorem complete_match {k N:ℕ} [NeZero k] (v:TypeIIAScales.Data k N):
    DibaryonBerryFlux.chern v=N ∧ Module.finrank ℂ (sectionSpace N)=(N+3).choose 3 ∧
      Module.finrank ℂ (sectionSpace N)=Module.finrank ℂ (DibaryonDeterminant.sector N):=by
  rw [←(equivalence N).finrank_eq,ABJM.four_variable_homogeneous_rank,DibaryonDeterminant.degeneracy];exact ⟨DibaryonBerryFlux.chern_number v,rfl,rfl⟩
end AdS4CFT3.DibaryonSections
#print axioms AdS4CFT3.DibaryonSections.classification
#print axioms AdS4CFT3.DibaryonSections.equivalence
#print axioms AdS4CFT3.DibaryonSections.complete_match
