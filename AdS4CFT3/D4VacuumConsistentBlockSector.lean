import AdS4CFT3.D4VacuumNonlinearStackEmbedding
import AdS4CFT3.D4VacuumNeutralMesonResponse

/-! # The block-diagonal restriction is stationary in all transverse directions

A residual color involution fixes every field of two uncoupled blocks and
simultaneously negates *every* cross-block entry, independently of rank,
source, or distance between stacks. All gauge-invariant observables are
even on this normal slice, and the ordinary normal derivative vanishes
whenever it exists. Exact block vacuum paths also glue entrywise, transporting
the actual curved (but affinely obstructed) stack velocity into any rank. -/
noncomputable section
namespace AdS4CFT3.D4VacuumConsistentBlockSector
open Matrix
open ABJM (normalizedPotential)
open D4VacuumMatterVariation (Field)
open D4VacuumNonlinearStackEmbedding (blockMat embedding together)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumEdgeTorus (Invariant cartan charge)
open D4VacuumTangentCone (HasVelocity IsVelocity)
def index {r s:ℕ} : Fin r⊕Fin s≃Fin (r+s):=finSumFinEquiv
theorem block_entry {r s:ℕ} (Y:Field r) (W:Field s) (a:Fin 4) (p q:Fin r⊕Fin s) :
    together Y W a (index p) (index q)=fromBlocks (Y a) 0 0 (W a) p q := by
  change fromBlocks (Y a) 0 0 (W a) (finSumFinEquiv.symm (finSumFinEquiv p)) (finSumFinEquiv.symm (finSumFinEquiv q))=_
  simp
def grading (r s:ℕ) (v:Fin (r+s)):Circle:=
  Sum.elim (fun _:Fin r=>(1:Circle)) (fun _:Fin s=>(-1:Circle)) (finSumFinEquiv.symm v)
theorem parity_left {r s:ℕ} (p:Fin r):grading r s (index (Sum.inl p))=1 := by simp [grading,index]
theorem parity_right {r s:ℕ} (p:Fin s):grading r s (index (Sum.inr p))= -1 := by simp [grading,index]
theorem fixed {r s:ℕ} (Y:Field r) (W:Field s) :
    transform (cartan (grading r s)) (together Y W)=together Y W := by
  funext a;ext i j;obtain ⟨p,rfl⟩:=index.surjective i;obtain ⟨q,rfl⟩:=index.surjective j
  rw [D4VacuumEdgeTorus.acts,block_entry]
  cases p <;> cases q <;> simp [charge,parity_left,parity_right]
abbrev Upper (r s:ℕ):=Fin 4→Matrix (Fin r) (Fin s) ℂ
def normal {r s:ℕ} (U:Upper r s) (V:Upper s r) :Field (r+s) :=fun a=>
  reindexStarAlgEquiv ℂ ℂ finSumFinEquiv (fromBlocks 0 (U a) (V a) 0)
theorem normal_entry {r s:ℕ} (U:Upper r s) (V:Upper s r) (a:Fin 4) (p q:Fin r⊕Fin s) :
    normal U V a (index p) (index q)=fromBlocks 0 (U a) (V a) 0 p q := by
  change fromBlocks 0 (U a) (V a) 0 (finSumFinEquiv.symm (finSumFinEquiv p)) (finSumFinEquiv.symm (finSumFinEquiv q))=_
  simp
theorem negated {r s:ℕ} (U:Upper r s) (V:Upper s r) :
    transform (cartan (grading r s)) (normal U V)= -normal U V := by
  funext a;ext i j;obtain ⟨p,rfl⟩:=index.surjective i;obtain ⟨q,rfl⟩:=index.surjective j
  simp only [D4VacuumEdgeTorus.acts,Pi.neg_apply,Matrix.neg_apply,normal_entry]
  cases p <;> cases q <;> simp [charge,parity_left,parity_right]
theorem even {r s:ℕ} {A:Type*} {O:Field (r+s)→A} (h:Invariant O) (Y:Field r) (W:Field s)
    (U:Upper r s) (V:Upper s r) (t:ℝ) :
    O (together Y W+(-t) • normal U V)=O (together Y W+t • normal U V) := by
  have e:=h (cartan (grading r s)) (together Y W+t • normal U V)
  rw [D4VacuumEdgeTorus.transform_line,fixed,negated,smul_neg,←neg_smul] at e;exact e
theorem no_tadpole {r s:ℕ} {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {O:Field (r+s)→A} (h:Invariant O) (Y:Field r) (W:Field s) (U:Upper r s) (V:Upper s r) {d:A}
    (dh:HasDerivAt (fun t:ℝ=>O (together Y W+t • normal U V)) d 0) : d=0 := by
  let f:=fun t:ℝ=>O (together Y W+t • normal U V)
  have h0:HasDerivAt f d (-(0:ℝ)):=by simpa [f] using dh
  have e:=h0.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ))
  change HasDerivAt (fun t:ℝ=>f (-t)) ((-1:ℝ) • d) 0 at e
  rw [show (fun t:ℝ=>f (-t))=f from funext (even h Y W U V),neg_one_smul] at e
  have q : d= -d:=dh.unique e
  have a:(2:ℝ) • d=0:=by rw [two_smul];nth_rw 1 [q];apply neg_add_cancel
  exact (smul_eq_zero.mp a).resolve_left (by norm_num)

theorem velocities {r s:ℕ} {f:ℝ→Field r} {g:ℝ→Field s} {Z:Field r} {W:Field s}
    (u:HasVelocity f Z) (v:HasVelocity g W) :
    HasVelocity (fun t=>together (f t) (g t)) (together Z W) := by
  intro a i j;obtain ⟨p,rfl⟩:=index.surjective i;obtain ⟨q,rfl⟩:=index.surjective j
  simp only [block_entry];cases p <;> cases q <;> first | apply u | apply v | exact hasDerivAt_const 0 0
theorem glue {r s:ℕ} {Y Z:Field r} {W T:Field s} (h:IsVelocity Y Z) (k:IsVelocity W T) :
    IsVelocity (together Y W) (together Z T) := by
  obtain ⟨f,f0,fd,fv⟩:=h;obtain ⟨g,g0,gd,gv⟩:=k
  refine ⟨fun t=>together (f t) (g t),by simp [f0,g0],velocities fd gd,?_⟩
  filter_upwards [fv,gv] with t hf hg
  rw [D4VacuumNonlinearStackEmbedding.full_action,hf,hg,zero_add]

end AdS4CFT3.D4VacuumConsistentBlockSector
#print axioms AdS4CFT3.D4VacuumConsistentBlockSector.no_tadpole
#print axioms AdS4CFT3.D4VacuumConsistentBlockSector.glue
