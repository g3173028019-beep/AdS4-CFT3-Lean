import AdS4CFT3.D4GoldstinoExternal
/-! The actual real bulk Killing fields split into two independent complex
external-doublet×internal-triplet data. On tangential and normal
bivector components the genuine kappa projector selects conjugate external
complex structures. The physical (+) quotient can realize any of its
six complex amplitudes independently of the compensable (−) data. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoDoublet
open D4FermionClifford D4KillingBivectors D4GoldstinoProfiles D4GoldstinoExternal D4GoldstinoRestriction
def rep (o:Bool) (e:Fin 2):State:=Fin.ofNat 32 (2*e.val+16*o.toNat)
def atExt (a:Four ℂ) (e:Fin 2):ℂ:=a e.castSucc.castSucc
theorem at_rep (a:Four ℂ) (o:Bool) (e:Fin 2):ext a (rep o e)=atExt a e:=by
 cases o <;> fin_cases e <;> rfl
theorem normal_rep : ∀o e,(bits (rep o e)).getLsbD 4=o:=by decide
def generate (a:Four Z):GlobalKillingSpinors.Field:=fun _ _ i=>biv (a i) (-bar (a i))
def data (ψ:GlobalKillingSpinors.Field):Four Z:=fun i=>A (ψ 0 LensKillingSpinors.base i)
theorem actual (L:ℝ) (k:ℕ) [NeZero k] (hk:2<k) (ψ:GlobalKillingSpinors.Field):
 GlobalKillingSpinors.ProductKilling L k 0 ψ ↔ generate (data ψ)=ψ:=by
 constructor
 · intro h;obtain ⟨a,H⟩:=(bulk_sources L k hk ψ).1 h
   have E:data ψ=a:=by funext i;simp only [data,H,(inverse _ _).1]
   rw [E];funext p s i;exact (H p s i).symm
 · intro h;apply (bulk_sources L k hk ψ).2;exact ⟨data ψ,fun p s i=>congrFun (congrFun (congrFun h.symm p) s) i⟩
theorem recovered (a:Four Z):data (generate a)=a:=by funext i;exact (inverse _ _).1
def extract (ψ:GlobalKillingSpinors.Field):Two Z × Two Z:=(chosen 1 (data ψ),chosen (-1) (data ψ))
theorem independent_sources (L:ℝ) (k:ℕ) [NeZero k] (hk:2<k) (p m:Two Z):
 ∃!ψ:GlobalKillingSpinors.Field,GlobalKillingSpinors.ProductKilling L k 0 ψ ∧ extract ψ=(p,m):=by
 let ψ:=generate (join p m);refine ⟨ψ,⟨?_,?_⟩,?_⟩
 · apply (actual _ _ hk _).2;rw [show data ψ=join p m from recovered _]
 · change (chosen 1 (data (generate _)),chosen (-1) (data (generate _)))=_
   rw [recovered];exact Prod.ext (independent p m).1 (independent p m).2
 · intro y h;have I:chosen 1 (data y)=p:=congrArg Prod.fst h.2
   have J:chosen (-1) (data y)=m:=congrArg Prod.snd h.2
   have e:=exhaust (data y);rw [I,J] at e
   change y=generate (join p m);rw [e];exact ((actual _ _ hk _).1 h.1).symm
theorem high_select (sign:ℂ) (hs:sign^2=1) (a:Four Z) (r s:Z) (e:Fin 2):
 tt (biv ((chosen sign a) e) (-bar ((chosen sign a) e))) r s=
 projector sign (ext (fun i=>tt (biv (a i) (-bar (a i))) r s)) (rep false e):=by
 rw [proj_row,at_rep,at_rep,normal_rep]
 simp only [tangential]
 rcases (sq_eq_one_iff).mp hs with rfl | rfl <;> fin_cases e <;>
  simp [atExt,spatial,chosen,bar,dot,Fin.sum_univ_three,D4FermionRR.eig,smul_eq_mul,Complex.star_def,Complex.conj_I] <;> ring
theorem low_select (sign:ℂ) (a:Four Z) (r:Z) (e:Fin 2):
 tn (biv ((chosen sign a) e) (-bar ((chosen sign a) e))) r=
 projector sign (ext (fun i=>tn (biv (a i) (-bar (a i))) r)) (rep true e):=by
 rw [proj_row,at_rep,at_rep,normal_rep]
 simp only [normal];fin_cases e <;>
  simp [atExt,spatial,chosen,bar,dot,Fin.sum_univ_three,D4FermionRR.eig,smul_eq_mul,Complex.star_def,Complex.conj_I] <;> ring
end AdS4CFT3.D4GoldstinoDoublet
#print axioms AdS4CFT3.D4GoldstinoDoublet.independent_sources
#print axioms AdS4CFT3.D4GoldstinoDoublet.high_select
