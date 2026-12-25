import AdS4CFT3.TwistedFlavorFullWeylSpectrum
import AdS4CFT3.TwistedBetheRelativeCartan
/-! # Matching the complete original Weyl support to the rank-one physical fibers
The relative topological fugacity is one. This constructs an actual
bijection, not a comparison of two formulas assumed to count the same
solutions. A zero or pole ratio is removed before forming its lift
fiber. The archive's original genus-three ordinary-Jacobian weight equals
the rank-one four-chiral residue on every remaining point. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.One
open Complex Finset Set Abelian Physical
open AdS4CFT3.RankOneBF
def point (x t:ℂ):Point 1:=Sum.elim (fun _=>x) (fun _=>t)
theorem unpack (z:Point 1):point (z (low 0)) (z (high 0))=z:=by
  funext u;cases u with
  | inl i=>fin_cases i;rfl
  | inr j=>fin_cases j;rfl

theorem one_weyl (g:Weyl 1)(z:Point 1):act g z=z:=by
  funext u;cases u with
  | inl i=>change z (low (g.1 i))=z (low i);rw [Subsingleton.elim (g.1 i) i]
  | inr i=>change z (high (g.2 i))=z (high i);rw [Subsingleton.elim (g.2 i) i]

theorem original_rows_iff (k:ℕ)(Y:Four)(z:Point 1):
    z∈fourSolutions 1 k 1 Y ↔FiniteBethe.IsRoot (scattering Y) k (z (low 0)) (z (high 0)):=by
  have L:fourRows k 1 Y z (low 0)=FiniteBethe.F (scattering Y) k (z (low 0)) (z (high 0)):=by
    simp [fourRows,low,FiniteBethe.F]
  have U:fourRows k 1 Y z (high 0)=FiniteBethe.H (scattering Y) k (z (low 0)) (z (high 0)):=by
    simp [fourRows,high,FiniteBethe.H]
  constructor
  · intro h;exact ⟨L ▸ h _,U ▸ h _⟩
  · intro h u;cases u with
    | inl i=>fin_cases i;exact L.trans h.1
    | inr i=>fin_cases i;exact U.trans h.2

theorem physical_residue {k:ℕ}{Y:Four}{z:Point 1}(s:z∈fourSolutions 1 k 1 Y):
    fourHandle k 1 Y z=residue k Y (z (low 0)) (z (high 0)):=by
  have e:Matrix.diagonal (fourRows k 1 Y z)=(1:Matrix (Cartan 1) (Cartan 1) ℂ):=by
    ext i j;by_cases b:i=j <;>simp [Matrix.diagonal_apply,Matrix.one_apply,b,s _]
  have j:(ordinaryFour k 1 Y z).det=(k:ℂ)^2:=by
    rw [ordinaryFour,e,one_mul];exact RelativeCartan.rank_one_level_squared _ _
  simp [fourHandle,j,denominator,cartanAt,vectorAt,fourMatter,residue] <;>ring

def ratioRoot (k:ℕ)(j:Fin k):ℂ:=unitRoot k^j.val
theorem root_order {k:ℕ}(hk:0<k)(j:Fin k):(ratioRoot k j)^k=1:=by
  have a:unitRoot k^k=1:=(Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one
  unfold ratioRoot;rw [←pow_mul,Nat.mul_comm,pow_mul,a,one_pow]
def regularLifts (k:ℕ)(Y:Four)(j:Fin k):Finset ℂ:=
  if reg Y (ratioRoot k j) then lifts k Y (ratioRoot k j) else ∅
def Ref (k:ℕ)(Y:Four):=Σ j:Fin k,↥(regularLifts k Y j)
noncomputable instance refFintype (k:ℕ)(Y:Four):Fintype (Ref k Y):=by unfold Ref;infer_instance

theorem lift_data {k:ℕ}(hk:0<k){Y:Four}(yn:∀j,Y j≠0)(q:Ref k Y):
    let r:=ratioRoot k q.1;let x:ℂ:=q.2.val
    reg Y r ∧ x∈lifts k Y r ∧ x≠0 ∧ FiniteBethe.IsRoot (scattering Y) k x (x*r) ∧
    residue k Y x (x*r)≠0:=by
  intro r x
  have mem:x∈regularLifts k Y q.1:=q.2.property
  have R:reg Y r:=by
    by_contra h;change x∈(if reg Y r then lifts k Y r else ∅) at mem;rw [if_neg h] at mem;exact notMem_empty _ mem
  change x∈(if reg Y r then lifts k Y r else ∅) at mem;rw [if_pos R] at mem
  obtain ⟨xn,root⟩:=(lift_equation hk yn R (root_order hk q.1)).mp mem
  have rn:r≠0:=pow_ne_zero _ (Complex.exp_ne_zero _)
  refine ⟨R,mem,xn,root,?_⟩
  rw [residue_ratio xn rn,eval_poly]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hk.ne'))) (div_ne_zero (mul_ne_zero R.2 R.1) (pow_ne_zero _ rn))

def packRef {k:ℕ}{Y:Four}(q:Ref k Y):Point 1:=point q.2.val (q.2.val*ratioRoot k q.1)
def toOrbit {k:ℕ}(hk:0<k){Y:Four}(yn:∀j,Y j≠0)(q:Ref k Y):Orbit 1 k 1 Y:=
  let root:packRef q∈fourSolutions 1 k 1 Y:=(original_rows_iff _ _ _).mpr (lift_data hk yn q).2.2.2.1
  mk (packRef q) root (by rw [physical_residue root];exact (lift_data hk yn q).2.2.2.2)

theorem chosen_eq_packed {k:ℕ}(hk:0<k){Y:Four}(yn:∀j,Y j≠0)(q:Ref k Y):
    rep (toOrbit hk yn q)=packRef q:=by
  have own:=support_self (rep (toOrbit hk yn q))
  rw [←(rep_spec (toOrbit hk yn q)).2.2] at own
  change rep (toOrbit hk yn q)∈supportOrbit (packRef q) at own
  obtain ⟨g,e⟩:=own;change act g (packRef q)=_ at e;rw [one_weyl] at e;exact e.symm

theorem original_fibres_bijective {k:ℕ}(hk:0<k){Y:Four}(yn:∀j,Y j≠0):Function.Bijective (toOrbit hk yn):=by
  constructor
  · rintro ⟨i,x⟩ ⟨j,y⟩ h
    have e:=congrArg rep h
    have E:packRef (⟨i,x⟩:Ref k Y)=packRef (⟨j,y⟩:Ref k Y):=
      (chosen_eq_packed hk yn ⟨i,x⟩).symm.trans (e.trans (chosen_eq_packed hk yn ⟨j,y⟩))
    have a:(x:ℂ)=(y:ℂ):=congrFun E (low 0)
    have r:(x:ℂ)*ratioRoot k i=(y:ℂ)*ratioRoot k j:=congrFun E (high 0)
    have n:(x:ℂ)≠0:=(lift_data hk yn (⟨i,x⟩:Ref k Y)).2.2.1
    rw [←a] at r;have eq:=mul_left_cancel₀ n r
    have ij:i=j:=Fin.ext ((Complex.isPrimitiveRoot_exp k hk.ne').pow_inj i.isLt j.isLt eq)
    subst j;congr 1;apply Subtype.ext;exact a
  · intro o
    have s:FiniteBethe.IsRoot (scattering Y) k (rep o (low 0)) (rep o (high 0)):=
      (original_rows_iff _ _ _).mp (rep_spec o).1
    obtain ⟨j,⟨rel,R,M⟩,_⟩:=enumerate hk yn s
    let q:Ref k Y:=⟨j,rep o (low 0),by unfold regularLifts ratioRoot;rw [if_pos R];exact M⟩
    refine ⟨q,?_⟩
    apply Subtype.ext
    change supportOrbit (packRef q)=o.val
    rw [(rep_spec o).2.2]
    have eq:packRef q=rep o:=by rw [←unpack (rep o)];change point _ _=point _ _;congr 1;exact rel.symm
    rw [eq]

def completeEquiv {k:ℕ}(hk:0<k){Y:Four}(yn:∀j,Y j≠0):Ref k Y≃Orbit 1 k 1 Y:=
  Equiv.ofBijective (toOrbit hk yn) (original_fibres_bijective hk yn)

theorem orbit_residue {k:ℕ}(hk:0<k){Y:Four}(yn:∀j,Y j≠0)(q:Ref k Y):
    weight (completeEquiv hk yn q)=residue k Y q.2.val (q.2.val*ratioRoot k q.1):=by
  change fourHandle k 1 Y (rep (toOrbit hk yn q))=_
  rw [physical_residue (rep_spec _).1,chosen_eq_packed];rfl

#print axioms physical_residue
#print axioms original_fibres_bijective
#print axioms orbit_residue
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.One
