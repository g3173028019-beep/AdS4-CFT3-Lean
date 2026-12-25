import AdS4CFT3.SingletonBosons
import AdS4CFT3.AdSSymplectic
/-! Real normalized oscillator quadratures with precisely the external
AdS Majorana symplectic form used in the geometric odd bracket. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace AdS4CFT3.SingletonQuadratures
open SingletonKets SingletonBosons AdSSymplectic GravitinoClifford Module
open scoped ComplexConjugate
variable {F:Type*}
def h : ℂ := ((Real.sqrt 2)⁻¹:ℝ)
@[simp] theorem h_conj : conj h=h := Complex.conj_ofReal _
theorem h2 : h*h=1/2 := by
  have ht:=Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)
  have hn:Real.sqrt 2≠0:=by positivity
  have hs:(Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹=1/2:=by field_simp [hn];nlinarith
  unfold h;rw [←Complex.ofReal_mul,hs];norm_num

def X (a:Bool) : Module.End ℂ (E F) := h • (annihilate a + create a)
def P (a:Bool) : Module.End ℂ (E F) := (Complex.I*h) • (create a-annihilate a)

private theorem pair_conj [DecidableEq F] (x y:E F) : conj (pair x y)=pair y x := inner_conj_symm _ _
theorem adj_symm [DecidableEq F] {A B:Module.End ℂ (E F)} (hh:Adj A B) : Adj B A := by
  intro x y;have e:=congrArg conj (hh y x);simpa only [pair_conj] using e.symm
theorem adj_smul [DecidableEq F] {A B:Module.End ℂ (E F)} (hh:Adj A B) (c:ℂ) : Adj (c • A) (conj c • B) := by
  intro x y;simp [hh x y]
theorem adj_add [DecidableEq F] {A B C D:Module.End ℂ (E F)} (h₁:Adj A B) (h₂:Adj C D) : Adj (A+C) (B+D) := by
  intro x y;simp [h₁ x y,h₂ x y]
theorem adj_mul [DecidableEq F] {A B C D:Module.End ℂ (E F)} (h₁:Adj A B) (h₂:Adj C D) : Adj (A*C) (D*B) := by
  intro x y;change pair (A (C x)) y=pair x (D (B y));rw [h₁,h₂]
private theorem pair_sub_l [DecidableEq F] (x y z:E F) : pair (x-y) z=pair x z-pair y z := by simp [pair,inner_sub_left]
private theorem pair_sub_r [DecidableEq F] (x y z:E F) : pair x (y-z)=pair x y-pair x z := by simp [pair,inner_sub_right]
theorem adj_neg [DecidableEq F] {A B:Module.End ℂ (E F)} (hh:Adj A B) : Adj (-A) (-B) := by
  intro x y;change pair (-(A x)) y=pair x (-(B y))
  have he:=hh x y;simp only [pair,map_neg,inner_neg_left,inner_neg_right] at he ⊢;rw [he]
theorem adj_sub [DecidableEq F] {A B C D:Module.End ℂ (E F)} (h₁:Adj A B) (h₂:Adj C D) : Adj (A-C) (B-D) := by
  intro x y;change pair (A x-C x) y=pair x (B y-D y);rw [pair_sub_l,pair_sub_r,h₁,h₂]

theorem X_symmetric [DecidableEq F] (a:Bool) : Adj (X (F:=F) a) (X a) := by
  have hh:=adjoint (F:=F) a;simpa [X,add_comm] using adj_smul (adj_add hh (adj_symm hh)) h

theorem P_symmetric [DecidableEq F] (a:Bool) : Adj (P (F:=F) a) (P a) := by
  have hh:=adjoint (F:=F) a
  intro x y;change pair ((Complex.I*h) • (create a x-annihilate a x)) y=pair x ((Complex.I*h) • (create a y-annihilate a y))
  rw [pair_smul_left,pair_smul_right,pair_sub_l,pair_sub_r,hh x y,adj_symm hh x y]
  simp [map_mul];ring

private theorem sprod {T:Type*} [Ring T] [Algebra ℂ T] (c d:ℂ) (A B:T) :
    (c • A)*(d • B)=(c*d) • (A*B) := by rw [smul_mul_assoc,mul_smul_comm,smul_smul]

private theorem XP_identity (T:Type*) [Ring T] [Algebra ℂ T] (A B:T) (hc:A*B-B*A=1) :
    (h • (A+B))*((Complex.I*h) • (B-A))-((Complex.I*h) • (B-A))*(h • (A+B))=Complex.I • (1:T) := by
  have h₁:h*(Complex.I*h)=Complex.I/2:=by rw [mul_left_comm,h2];ring
  have h₂:Complex.I*h*h=Complex.I/2:=by rw [mul_assoc,h2];ring
  calc _=(Complex.I/2) • ((A+B)*(B-A)-(B-A)*(A+B)) := by
            rw [sprod,sprod,h₁,h₂,smul_sub]
       _=(Complex.I/2) • ((2:ℂ) • (A*B-B*A)) := by congr 1;rw [two_smul];noncomm_ring
       _=_ := by rw [hc,smul_smul];congr 1;ring

theorem X_P (a:Bool) : X a*P a-P a*X a=Complex.I • (1:Module.End ℂ (E F)) :=
  XP_identity (Module.End ℂ (E F)) _ _ (ccr a)

private theorem osc_identity (T:Type*) [Ring T] [Algebra ℂ T] (A B N:T) (h₁:A*B=N+1) (h₂:B*A=N) :
    (h • (A+B))*(h • (A+B))+((Complex.I*h) • (B-A))*((Complex.I*h) • (B-A))=(2:ℂ) • N+1 := by
  have hi:(Complex.I*h)*(Complex.I*h)= -(1/2):=by rw [mul_mul_mul_comm,←pow_two,Complex.I_sq,h2];ring
  calc _=(1/2:ℂ) • ((A+B)*(A+B)-(B-A)*(B-A)) := by
            rw [sprod,sprod,h2,hi,neg_smul,smul_sub];abel
       _=(1/2:ℂ) • ((2:ℂ) • (A*B+B*A)) := by congr 1;rw [two_smul];noncomm_ring
       _=_ := by rw [smul_smul,h₁,h₂];norm_num;module

/-- Each single oscillator has X²+P²=2N+1, including the vacuum term. -/
theorem oscillator (a:Bool) : X a*X a+P a*P a=(2:ℂ) • num (F:=F) a+1 :=
  osc_identity (Module.End ℂ (E F)) _ _ _ (ann_create a) (create_ann a)

def quadr (a r:Bool) : Module.End ℂ (E F) := if r then P a else X a

theorem diff_quadr (a b r s:Bool) (hab:a≠b) : Commute (quadr (F:=F) a r) (quadr b s) := by
  have e (x y:Bool) : Commute (ladder (F:=F) a x) (ladder b y):=SingletonBosons.commute a b x y hab
  have q (x:Bool) : Commute (ladder (F:=F) a x) (quadr b s) := by
    cases s
    · exact ((e x false).add_right (e x true)).smul_right h
    · exact (@Commute.sub_right (Module.End ℂ (E F)) _ _ _ _ (e x true) (e x false)).smul_right _
  cases r
  · exact ((q false).add_left (q true)).smul_left h
  · exact (@Commute.sub_left (Module.End ℂ (E F)) _ _ _ _ (q true) (q false)).smul_left _

def u : Fiber→Module.End ℂ (E F) := ![X false,X true,P true,-P false]

theorem u_sym [DecidableEq F] (i:Fiber) : Adj (u (F:=F) i) (u i) := by
  fin_cases i
  · exact X_symmetric _
  · exact X_symmetric _
  · exact P_symmetric _
  · exact adj_neg (P_symmetric _)

private theorem canonical_generic (T:Type*) [Ring T] [Algebra ℂ T] (x₀ x₁ y₀ y₁:T)
    (a:x₀*y₀-y₀*x₀=Complex.I • (1:T)) (b:x₁*y₁-y₁*x₁=Complex.I • (1:T))
    (e₁:x₀*x₁=x₁*x₀) (e₂:x₀*y₁=y₁*x₀) (e₃:x₁*y₀=y₀*x₁) (e₄:y₁*y₀=y₀*y₁)
    (i j:Fiber) : (![x₀,x₁,y₁,-y₀] i)*(![x₀,x₁,y₁,-y₀] j)-(![x₀,x₁,y₁,-y₀] j)*(![x₀,x₁,y₁,-y₀] i)=
      (Complex.I*(omegaZ i j:ℂ)) • (1:T) := by
  fin_cases i <;> fin_cases j <;> norm_num [omegaZ,e₁,e₂,e₃,e₄,sub_self] <;>
    first |assumption|linear_combination -a|linear_combination a|linear_combination -b|linear_combination b|abel
  all_goals first | (rw [←a];abel;done) | (rw [←b];abel;done)

theorem canonical (i j:Fiber) : u i*u j-u j*u i=(Complex.I*(omegaZ i j:ℂ)) • (1:Module.End ℂ (E F)) := by
  have e₁:X (F:=F) false*X true=X true*X false:=diff_quadr false true false false (by decide)
  have e₂:X (F:=F) false*P true=P true*X false:=diff_quadr false true false true (by decide)
  have e₃:X (F:=F) true*P false=P false*X true:=diff_quadr true false false true (by decide)
  have e₄:P (F:=F) true*P false=P false*P true:=diff_quadr true false true true (by decide)
  exact canonical_generic (Module.End ℂ (E F)) _ _ _ _ (X_P false) (X_P true) e₁ e₂ e₃ e₄ i j

end AdS4CFT3.SingletonQuadratures
#print axioms AdS4CFT3.SingletonQuadratures.canonical
#print axioms AdS4CFT3.SingletonQuadratures.oscillator
