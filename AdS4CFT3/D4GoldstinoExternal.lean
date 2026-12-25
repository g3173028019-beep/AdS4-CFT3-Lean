import AdS4CFT3.D4GoldstinoRestriction
/-! The external doublet is obtained by the actual 4d Γ₁₂₃, not by
identifying spaces of equal dimension. Its real matrix from the bulk
Majorana frame is intertwined with the explicit D4 Pauli frame; thus
κ=−Γ₁₂₃Γ₈₉ selects conjugate complex eigenspaces on the two ambient
bivector triplets. Both signs carry independent doublet×triplet data. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoExternal
open D4FermionClifford D4GoldstinoProfiles D4KillingBivectors
abbrev Four (X:Type*) := Fin 4→X
abbrev Two (X:Type*) := Fin 2→X
def spatial {V:Type*} [Neg V] (a:Four V):Four V:=![-a 3,a 2,-a 1,a 0]
theorem underlying (a:Four ℂ) (i:Fin 4):
 (∑j,((GravitinoClifford.word [0,2,3] i j:ℤ):ℂ)*a j)=spatial a i:=by
 fin_cases i <;> norm_num [spatial,GravitinoClifford.word,GravitinoClifford.target,GravitinoClifford.coefficient,
   GravitinoClifford.flip,GravitinoClifford.sign,Fin.sum_univ_four]
def extSlot (s:State):Fin 4:=Fin.ofNat 4 s.val
def ext (a:Four ℂ):Spin:=fun s=>(![a 0,-a 3,a 1,-a 2]:Four ℂ) (extSlot s)
def xyz:=word [1,2,3]
theorem row_data : ∀s,
 phaseAt xyz s=(![0,2,2,0]:Fin 4→Fin 4) (extSlot s) ∧
 extSlot (atState xyz s)=(![1,0,3,2]:Fin 4→Fin 4) (extSlot s) ∧
 (bits (atState xyz s)).getLsbD 4=(bits s).getLsbD 4 := by decide
theorem intertwines (a:Four ℂ):act xyz (ext a)=ext (spatial a):=by
 funext s;change unitPhase _*(_:Four ℂ) (extSlot (atState xyz s))=_
 rw [(row_data s).1,(row_data s).2.1];unfold ext
 generalize extSlot s=j;fin_cases j <;> simp [spatial,unitPhase]
theorem kappa_row (a:Four ℂ) (s:State):act kap (ext a) s=
  -(D4FermionRR.eig ((bits s).getLsbD 4))*ext (spatial a) s:=by
 have K:kap=shift 2 (comp xyz k3):=by decide
 rw [K,act_neg,act_comp,LinearMap.neg_apply,Module.End.mul_apply,kahler_rows.2.2]
 change -(unitPhase (phaseAt xyz s)* (act (bivRow 4) (ext a) (atState xyz s)))=_
 rw [D4FermionRR.biv_apply,show ((4:Fin 5):ℕ)=4 from rfl,(row_data s).2.2]
 have e:=congrFun (intertwines a) s
 change unitPhase (phaseAt xyz s)*ext a (atState xyz s)=_ at e
 rw [←e];unfold D4FermionRR.eig;ring
def chosen {V:Type*} [AddCommGroup V] [Module ℂ V] (k:ℂ) (x:Four V):Two V:=
 ![(1/2:ℂ) • (x 0-(Complex.I*k) • x 3),(1/2:ℂ) • (x 1+(Complex.I*k) • x 2)]
def join {V:Type*} [AddCommGroup V] [Module ℂ V] (p m:Two V):Four V:=
 ![p 0+m 0,p 1+m 1,(-Complex.I) • (p 1-m 1),Complex.I • (p 0-m 0)]
private theorem pm {V:Type*} [AddCommGroup V] [Module ℂ V] (x y:V):
 (1/2:ℂ) • (x+y+((1:ℂ)) • (x-y))=x ∧ (1/2:ℂ) • (x+y-((1:ℂ)) • (x-y))=y:=by
 constructor <;> module
theorem independent {V:Type*} [AddCommGroup V] [Module ℂ V] (p m:Two V):
   chosen 1 (join p m)=p ∧ chosen (-1) (join p m)=m:=by
 constructor <;> funext i <;> fin_cases i <;>
  norm_num [chosen,join,smul_smul,Complex.I_mul_I,neg_smul,smul_neg] <;> module
theorem exhaust {V:Type*} [AddCommGroup V] [Module ℂ V] (x:Four V):
   join (chosen 1 x) (chosen (-1) x)=x:=by
 funext i;fin_cases i <;> norm_num [join,chosen,mul_comm,neg_smul,smul_neg] <;>
  module_nf <;> norm_num [Complex.I_sq]
theorem proj_row (a:Four ℂ) (k:ℂ) (s:State):
 projector k (ext a) s=(1/2:ℂ)*(ext a s-k*D4FermionRR.eig ((bits s).getLsbD 4)*ext (spatial a) s):=by
 change (1/2:ℂ)*(ext a s+k*act kap (ext a) s)=_
 rw [kappa_row];ring
end AdS4CFT3.D4GoldstinoExternal
#print axioms AdS4CFT3.D4GoldstinoExternal.proj_row
#print axioms AdS4CFT3.D4GoldstinoExternal.independent
