import AdS4CFT3.GradedKetModel
import AdS4CFT3.SingletonGround
/-! Actual fermion parity and the constructive graded singleton object.
This is the parity that appears in the multi-constituent supercharge. -/
noncomputable section
namespace AdS4CFT3.SingletonParity
open SingletonKets SingletonBosons SingletonQuadratures SingletonFermions SingletonRealization
open OscillatorAction GradedKetModel GravitinoClifford Orthosymplectic
set_option backward.isDefEq.respectTransparency false

def sg (s:S) : ℂ:=if Even s.val.card then 1 else -1
def parity : Operator:=fromKet (fun x=>sg x.2.2 • ket x)
@[simp] theorem on_ket (x:L S) : parity (ket x)=sg x.2.2 • ket x := fromKet_apply _ _
private theorem toggle_parity : ∀ a:Axis,∀ s:S,Even (flip a s).val.card ↔ ¬Even s.val.card := by decide
@[simp] theorem sg_flip (a:Axis) (s:S) : sg (flip a s)= -sg s := by by_cases h:Even s.val.card <;> simp [sg,toggle_parity,h]
@[simp] theorem sg_sq (s:S) : sg s*sg s=1:=by by_cases h:Even s.val.card <;> simp [sg,h]
@[simp] theorem sg_conj (s:S) : starRingEnd ℂ (sg s)=sg s:=by by_cases h:Even s.val.card <;> simp [sg,h]

theorem invol : parity*parity=1 := by
  apply op_ext;intro x;change parity (parity (ket x))=ket x;simp [smul_smul]
theorem psym : Adj parity parity := by
  apply adj_basis;intro x y;by_cases h:x=y <;> simp [h]
private theorem p_bos (b r:Bool) : Commute parity (ladder (F:=S) b r) := by
  apply op_ext;rintro ⟨n,m,s⟩;change parity (ladder b r (ket (n,m,s)))=ladder b r (parity (ket (n,m,s)))
  cases b <;> cases r <;> simp [move,smul_smul,mul_comm]
theorem p_u (i:Fiber) : Commute parity (u (F:=S) i) := by
  have cx (m:Bool):Commute parity (X (F:=S) m):=((p_bos m false).add_right (p_bos m true)).smul_right h
  have cp (m:Bool):Commute parity (P (F:=S) m):=(@Commute.sub_right Operator _ _ _ _ (p_bos m true) (p_bos m false)).smul_right _
  fin_cases i
  · exact cx false
  · exact cx true
  · exact cp true
  · have hn {R:Type} [Ring R] (x y:R) (h:Commute x y):Commute x (-y):=by change x*(-y)=(-y)*x;rw [mul_neg,neg_mul,h.eq]
    exact @hn Operator _ _ _ (cp false)
theorem p_ferm (a:Axis) : parity*ferm a= -(ferm a*parity) := by
  apply op_ext;rintro ⟨n,m,s⟩;change parity (ferm a (ket (n,m,s)))= -(ferm a (parity (ket (n,m,s))))
  simp only [ket_action,map_smul,on_ket,sg_flip,smul_smul];rw [mul_neg,mul_comm,neg_smul]

private def antiSpace (T:Type*) [Ring T] [Algebra ℂ T] (g:T) : Submodule ℝ T where
  carrier:={x | g*x= -(x*g)}
  zero_mem':=by simp
  add_mem':=by intro x y hx hy;change g*(x+y)= -((x+y)*g);rw [mul_add,add_mul,hx,hy,neg_add]
  smul_mem':=by intro c x hx;change g*(c • x)= -((c • x)*g);rw [←Complex.coe_smul,mul_smul_comm,smul_mul_assoc,hx,smul_neg]

private theorem cell_anti {T:Type} [Ring T] [Algebra ℂ T] (p u g:T) (hu:Commute p u) (hg:p*g= -(g*p)) :
    p*(h • (u*g))= -((h • (u*g))*p) := by
  rw [mul_smul_comm,smul_mul_assoc,←mul_assoc,hu.eq,mul_assoc,hg,mul_neg,←mul_assoc,smul_neg]
theorem p_odd (Q:Odd Axis) : parity*OscillatorAction.odd model Q= -(OscillatorAction.odd model Q*parity) := by
  change (∑ i,∑ a,Q i a • cell model i a)∈antiSpace Operator parity
  apply Submodule.sum_mem;intro i _;apply Submodule.sum_mem;intro a _
  apply Submodule.smul_mem
  exact @cell_anti Operator _ _ parity (u i) (ferm a) (p_u i) (p_ferm a)

def graded : Model Axis (L S) where
  even:=OscillatorAction.even model
  odd:=OscillatorAction.odd model
  parity:=parity
  involution:=invol
  parity_sym:=psym
  parity_odd:=p_odd
  sym:=odd_symmetric
  square:=OscillatorBracket.square model

end AdS4CFT3.SingletonParity
#print axioms AdS4CFT3.SingletonParity.graded
