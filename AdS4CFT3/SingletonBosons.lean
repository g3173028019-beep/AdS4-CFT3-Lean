import AdS4CFT3.SingletonKets
import Mathlib.Analysis.Real.Sqrt
/-! Two independent bosonic Hilbert oscillators, on the finite-particle
common domain, with an arbitrary spectator label (later the fermions).
Both canonical commutators and creation/annihilation adjoints are proved. -/
noncomputable section
namespace AdS4CFT3.SingletonBosons
open SingletonKets Module
variable {F:Type*}
abbrev L (F:Type*) := ℕ×ℕ×F
abbrev E (F:Type*) := Ket (L F)
def occ (a:Bool) (x:L F) : ℕ := if a then x.2.1 else x.1
def move (a r:Bool) (x:L F) : L F :=
  if a then (x.1,if r then x.2.1+1 else x.2.1-1,x.2.2)
  else (if r then x.1+1 else x.1-1,x.2.1,x.2.2)
def amp (n:ℕ) : ℂ := ((Real.sqrt (n:ℝ)):ℂ)
def coeff (a r:Bool) (x:L F) := amp (if r then occ a x+1 else occ a x)
def ladder (a r:Bool) : Module.End ℂ (E F) := fromKet (fun x=>coeff a r x • ket (move a r x))
def num (a:Bool) : Module.End ℂ (E F) := fromKet (fun x=>(occ a x:ℂ) • ket x)
abbrev create {F:Type*} (a:Bool) : Module.End ℂ (E F) := ladder a true
abbrev annihilate {F:Type*} (a:Bool) : Module.End ℂ (E F) := ladder a false

@[simp] theorem step (a r:Bool) (x:L F) : ladder a r (ket x)=coeff a r x • ket (move a r x) := fromKet_apply _ _
@[simp] theorem num_apply (a:Bool) (x:L F) : num a (ket x)=(occ a x:ℂ) • ket x := fromKet_apply _ _
@[simp] theorem amp_zero : amp 0=0 := by simp [amp]
@[simp] theorem amp_square (n:ℕ) : amp n*amp n=(n:ℂ) := by
  unfold amp;rw [←Complex.ofReal_mul,Real.mul_self_sqrt (by positivity)];norm_num
@[simp] theorem amp_real (n:ℕ) : starRingEnd ℂ (amp n)=amp n := Complex.conj_ofReal _

@[simp] theorem occ_up (a:Bool) (x:L F) : occ a (move a true x)=occ a x+1 := by cases a <;> rfl
@[simp] theorem occ_down (a:Bool) (x:L F) : occ a (move a false x)=occ a x-1 := by cases a <;> rfl
@[simp] theorem down_up (a:Bool) (x:L F) : move a false (move a true x)=x := by rcases x with ⟨n,m,f⟩;cases a <;> rfl
theorem up_down (a:Bool) (x:L F) (h:0<occ a x) : move a true (move a false x)=x := by
  rcases x with ⟨n,m,f⟩;cases a <;> simp [occ,move] at h ⊢ <;> omega

theorem create_ann (a:Bool) : create a*annihilate a=num (F:=F) a := by
  apply op_ext;intro x
  change ladder a true (ladder a false (ket x))=_
  rw [step,map_smul,step,smul_smul,num_apply]
  by_cases h : occ a x=0
  · simp [coeff,h]
  · rw [up_down _ _ (Nat.pos_of_ne_zero h)];simp [coeff,occ_down,Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

theorem ann_create (a:Bool) : annihilate a*create a=num (F:=F) a+1 := by
  apply op_ext;intro x
  change ladder a false (ladder a true (ket x))=num a (ket x)+ket x
  rw [step,map_smul,step,smul_smul,down_up,num_apply];simp [coeff,add_smul]

theorem ccr (a:Bool) : annihilate a*create a-create a*annihilate a=(1:Module.End ℂ (E F)) := by
  rw [ann_create,create_ann];abel

theorem diff_occ (a b r:Bool) (h:a≠b) (x:L F) : occ a (move b r x)=occ a x := by
  cases a <;> cases b <;> simp_all [occ,move]
theorem diff_move (a b r s:Bool) (h:a≠b) (x:L F) : move a r (move b s x)=move b s (move a r x) := by
  cases a <;> cases b <;> simp_all [move]

theorem commute (a b r s:Bool) (h:a≠b) : ladder (F:=F) a r*ladder b s=ladder b s*ladder a r := by
  apply op_ext;intro x
  change ladder a r (ladder b s (ket x))=ladder b s (ladder a r (ket x))
  simp only [step,map_smul,smul_smul,coeff,diff_occ _ _ _ h,diff_occ _ _ _ (Ne.symm h),diff_move a b r s h]
  rw [mul_comm]

theorem adjoint [DecidableEq F] (a:Bool) : Adj (annihilate (F:=F) a) (create a) := by
  apply adj_basis;intro x y
  change pair (ladder a false (ket x)) (ket y)=pair (ket x) (ladder a true (ket y))
  simp only [step,pair_smul_left,pair_smul_right,pair_ket,coeff,if_true,Bool.false_eq_true,if_false,amp_real]
  by_cases h : x=move a true y
  · subst x;simp
  · by_cases h₀:occ a x=0
    · simp [h,h₀]
    · have hxy:move a false x≠y := fun eq=>h ((up_down a x (Nat.pos_of_ne_zero h₀)).symm.trans (congrArg (move a true) eq))
      simp [h,hxy]

end AdS4CFT3.SingletonBosons
#print axioms AdS4CFT3.SingletonBosons.ccr
#print axioms AdS4CFT3.SingletonBosons.adjoint
