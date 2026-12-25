import AdS4CFT3.SingletonUnitaryOsp
import AdS4CFT3.SingletonGround
/-! The eight fermion occupations do **not** describe eight scalar
primaries of a single ABJM singleton. Total oscillator parity splits
the dense Fock space into two invariant conjugate sectors; ordinary
fermion parity is a different operator and enters the graded coproduct. -/
noncomputable section
namespace AdS4CFT3.SingletonChirality
open SingletonKets SingletonBosons SingletonFermions SingletonQuadratures SingletonRealization SingletonParity
open SingletonUnitaryOsp OscillatorAction OscillatorEvenBracket GradedKetModel GravitinoClifford Orthosymplectic
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

def chi (x:L S) : ℂ:=(-1:ℂ)^x.1*((-1:ℂ)^x.2.1)*sg x.2.2
def grade : Operator:=fromKet (fun x=>chi x • ket x)
@[simp] theorem ket_grade (x:L S) : grade (ket x)=chi x • ket x:=fromKet_apply _ _

theorem chi_sq (x:L S) : chi x*chi x=1 := by
  have h (n:ℕ) : (-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow];simp
  calc _=((-1:ℂ)^x.1*(-1:ℂ)^x.1)*((-1:ℂ)^x.2.1*(-1:ℂ)^x.2.1)*(sg x.2.2*sg x.2.2):=by unfold chi;ring
       _=1:=by rw [h,h,sg_sq];norm_num

theorem involution : grade*grade=1 := by
  apply op_ext;intro x;change grade (grade (ket x))=ket x;simp [smul_smul,chi_sq]

theorem grade_symmetric : Adj grade grade := by
  apply adj_basis;intro x y;by_cases h:x=y <;> simp [h,chi]

private theorem moved (b r:Bool) (x:L S) :
    coeff b r x*chi (move b r x)= -(chi x*coeff b r x) := by
  rcases x with ⟨n,m,s⟩;cases b <;> cases r <;> cases n <;> cases m <;>
    simp [move,coeff,occ,chi,pow_succ] <;> ring

theorem anti_ladder (b r:Bool) : grade*ladder b r= -(ladder b r*grade) := by
  apply op_ext;intro x;change grade (ladder b r (ket x))= -(ladder b r (grade (ket x)))
  simp only [step,map_smul,ket_grade,smul_smul,moved,neg_smul]

theorem anti_ferm (a:Axis) : grade*ferm a= -(ferm a*grade) := by
  apply op_ext;rintro ⟨n,m,s⟩;change grade (ferm a (ket (n,m,s)))= -(ferm a (grade (ket (n,m,s))))
  simp only [ket_action,map_smul,ket_grade,smul_smul,chi,sg_flip];rw [←neg_smul];congr 1;ring

private def antiSpace {T:Type*} [Ring T] [Algebra ℂ T] (g:T) : Submodule ℂ T where
  carrier:={x | g*x= -(x*g)}
  zero_mem':=by simp
  add_mem':=by intro x y hx hy;change g*(x+y)= -((x+y)*g);rw [mul_add,add_mul,hx,hy,neg_add]
  smul_mem':=by intro c x hx;change g*(c • x)= -((c • x)*g);rw [mul_smul_comm,smul_mul_assoc,hx,smul_neg]

theorem anti_u (i:Fiber) : grade*u i= -(u i*grade) := by
  have h (a r:Bool) : ladder (F:=S) a r∈antiSpace grade:=anti_ladder a r
  have hx (a:Bool) : X a∈antiSpace grade:=(antiSpace _).smul_mem _ ((antiSpace _).add_mem (h a false) (h a true))
  have diff {T:Type} [Ring T] (p x y:T) (hx:p*x= -(x*p)) (hy:p*y= -(y*p)):p*(x-y)= -((x-y)*p):=by rw [mul_sub,sub_mul,hx,hy];abel
  have hp (a:Bool) : P a∈antiSpace grade:=(antiSpace _).smul_mem _ (@diff Operator _ grade _ _ (anti_ladder a true) (anti_ladder a false))
  change u i∈antiSpace grade
  fin_cases i
  · exact hx false
  · exact hx true
  · exact hp true
  · have nn {T:Type} [Ring T] (p x:T) (e:p*x= -(x*p)) : p*(-x)= -((-x)*p) := by rw [mul_neg,neg_mul,e]
    exact @nn Operator _ grade (P false) (hp false)

theorem with_odd (Q:Odd Axis) : Commute grade (odd model Q) := by
  rw [odd_formula];apply Commute.smul_right;apply comm_weighted
  intro i a;exact anti_pair grade (u i) (ferm a) (anti_u i) (anti_ferm a)
theorem with_even (X:Internal Axis×RMat) : Commute grade (even model X) := by
  apply Commute.add_right
  · apply Commute.smul_right;apply comm_weighted;intro a b;exact anti_pair grade (ferm a) (ferm b) (anti_ferm a) (anti_ferm b)
  · apply Commute.smul_right;apply comm_weighted;intro i j;exact anti_pair grade (u i) (u j) (anti_u i) (anti_u j)

def sign (s:Bool):ℂ:=if s then -1 else 1
def sector (s:Bool):Submodule ℂ V:=Module.End.eigenspace grade (sign s)
theorem mem_iff (s:Bool) (x:V) : x∈sector s↔grade x=sign s • x:=Module.End.mem_eigenspace_iff

private theorem stable (s:Bool) (X:Operator) (hx:Commute grade X) (v:V) (hv:v∈sector s) : X v∈sector s := by
  rw [mem_iff] at hv ⊢
  calc grade (X v)=X (grade v):=LinearMap.congr_fun hx.eq v
       _=sign s • X v:=by rw [hv,map_smul]

theorem invariant (s:Bool) (x:V) (hx:x∈sector s) :
    (∀ Q:Odd Axis,odd model Q x∈sector s) ∧ (∀ X:Internal Axis×RMat,even model X x∈sector s) :=
  ⟨fun Q=>stable s _ (with_odd Q) x hx,fun E=>stable s _ (with_even E) x hx⟩

theorem separated_vacua :
    ket (0,0,SingletonGround.hol)∈sector true ∧ ket (0,0,SingletonGround.anti)∈sector false := by
  constructor <;> rw [mem_iff,ket_grade] <;> congr 1
  · simp [chi,sg,sign,show ¬Even SingletonGround.hol.val.card by decide]
  · simp [chi,sg,sign,show Even SingletonGround.anti.val.card by decide]

/-- Internal directness and sum exhaust the full finite-particle
domain. These subspaces are not claimed irreducible from parity alone. -/
theorem complementary : Disjoint (sector false) (sector true) ∧ ∀ x:V,
    ∃ y∈sector false,∃ z∈sector true,x=y+z := by
  constructor
  · rw [Submodule.disjoint_def];intro x hy hz
    have e:((1:ℂ)-(-1)) • x=0:=by
      have h:(1:ℂ) • x=(-1:ℂ) • x:=((mem_iff false x).mp hy).symm.trans ((mem_iff true x).mp hz)
      rw [sub_smul,h,sub_self]
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  · intro x
    let y:V:=(1/2:ℂ) • (x+grade x)
    let z:V:=(1/2:ℂ) • (x-grade x)
    have hh:grade (grade x)=x:=LinearMap.congr_fun involution x
    refine ⟨y,?_,z,?_,?_⟩
    · rw [mem_iff];change grade ((1/2:ℂ) • (x+grade x))=(1:ℂ) • y
      rw [map_smul,map_add,hh,one_smul];congr 1;exact add_comm _ _
    · rw [mem_iff];change grade ((1/2:ℂ) • (x-grade x))=(-1:ℂ) • ((1/2:ℂ) • (x-grade x))
      rw [map_smul,map_sub,hh];module
    · dsimp [y,z];module

end AdS4CFT3.SingletonChirality
#print axioms AdS4CFT3.SingletonChirality.invariant
