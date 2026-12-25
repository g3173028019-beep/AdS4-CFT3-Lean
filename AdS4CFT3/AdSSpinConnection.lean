import AdS4CFT3.GravitinoClifford
import AdS4CFT3.GlobalTime

/-! Real Cl(3,2) extension of the four-component Majorana matrices on
the actual AdS quadric. For a unit timelike normal n, c(X)=-Γ(n)Γ(X)
is the effective real Lorentzian Clifford action. At the reference point
it is γ_lower(X)J, precisely the Clifford operator supplied by the electric
gravitino contraction. -/
noncomputable section
namespace AdS4CFT3.AdSSpinConnection
open GravitinoClifford Geometry FreundRubin

def sign5 (i : Fin 5) : ℤ := if i<2 then -1 else 1
def G (i : Fin 5) : ZMat := ![J,lower 1,lower 2,lower 3,lower 0] i
private theorem Zcliff : ∀ i j, G i*G j+G j*G i=(if i=j then 2*sign5 i else 0) • (1:ZMat) := by decide

theorem matmap_mul (A B : ZMat) : realMat (A*B)=realMat A*realMat B := by
  ext i j;simp [real_entries,Matrix.mul_apply]
private theorem matmap_add (A B : ZMat) : realMat (A+B)=realMat A+realMat B := by
  ext i j;simp [real_entries]
private theorem matmap_smul (a : ℤ) (A : ZMat) : realMat (a • A)=(a:ℝ) • realMat A := by
  ext i j;change ((a • A i j:ℤ):ℝ)=(a:ℝ)*((A i j:ℤ):ℝ);simp [zsmul_eq_mul]
private theorem matmap_one : realMat 1=1 := by ext i j;by_cases h:i=j <;> simp [real_entries,Matrix.one_apply,h]

private theorem Rcliff (i j : Fin 5) :
    realMat (G i)*realMat (G j)+realMat (G j)*realMat (G i) =
    (if i=j then 2*(sign5 i:ℝ) else 0) • (1:RMat) := by
  rw [←matmap_mul,←matmap_mul,←matmap_add,Zcliff,matmap_smul,matmap_one]
  by_cases h:i=j <;> simp [h]

def slash (x : Ambient) : RMat := ∑ i, x i • realMat (G i)
theorem slash_add (x y : Ambient) : slash (x+y)=slash x+slash y := by
  simp only [slash,Pi.add_apply,add_smul,Finset.sum_add_distrib]
theorem slash_smul (r : ℝ) (x : Ambient) : slash (r • x)=r • slash x := by
  simp only [slash,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
private theorem slash_prod (x y : Ambient) : slash x*slash y =
    ∑ i,∑ j, (x i*y j) • (realMat (G i)*realMat (G j)) := by
  unfold slash;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum];simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (y _) (x i)]
private theorem B_form (x y : Ambient) : ∑ i, 2*(sign5 i:ℝ)*(x i*y i)=2*B x y := by
  simp [sign5,Fin.sum_univ_succ,B];ring

theorem ambient_Clifford (x y : Ambient) :
    slash x*slash y+slash y*slash x=(2*B x y) • (1:RMat) := by
  rw [slash_prod,slash_prod];conv_lhs => rhs;rw [Finset.sum_comm]
  simp_rw [←Finset.sum_add_distrib]
  have hi (i : Fin 5) : (∑ j, ((x i*y j) • (realMat (G i)*realMat (G j))+
      (y j*x i) • (realMat (G j)*realMat (G i)))) = (2*(sign5 i:ℝ)*(x i*y i)) • (1:RMat) := by
    simp_rw [mul_comm (y _) (x i),←smul_add,Rcliff];rw [Finset.sum_eq_single i]
    · simp [smul_smul,mul_comm]
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  simp_rw [hi];rw [←Finset.sum_smul,B_form]

theorem slash_square (x : Ambient) : slash x*slash x=B x x • (1:RMat) := by
  have hh := congrArg (fun A:RMat => (1/2:ℝ) • A) (ambient_Clifford x x)
  change (1/2:ℝ) • (slash x*slash x+slash x*slash x) = (1/2:ℝ) • ((2*B x x) • (1:RMat)) at hh
  rw [←two_smul ℝ _,smul_smul,smul_smul,←mul_assoc,show (1/2:ℝ)*2=1 by norm_num,one_smul,one_mul] at hh
  exact hh

theorem normal_anti (n x : Ambient) (hx : B n x=0) : slash n*slash x=-(slash x*slash n) :=
  eq_neg_of_add_eq_zero_left (by rw [ambient_Clifford,hx];simp)

def effective (n x : Ambient) : RMat := -(slash n*slash x)
theorem effective_flux (n x : Ambient) (hx : B n x=0) : effective n x=slash x*slash n := by
  rw [effective,normal_anti n x hx,neg_neg]

theorem effective_prod (n x y : Ambient) (hn : B n n = -1) (hx : B n x=0) :
    effective n x*effective n y=slash x*slash y := by
  have hs : slash n*slash n=-(1:RMat) := by rw [slash_square,hn];simp
  rw [effective,effective,neg_mul_neg,normal_anti n x hx,neg_mul]
  calc _ = -(slash x*((slash n*slash n)*slash y)) := by simp only [mul_assoc]
       _ = _ := by rw [hs,neg_mul,one_mul,mul_neg,neg_neg]

theorem effective_clifford (n x y : Ambient) (hn : B n n = -1) (hx : B n x=0) (hy : B n y=0) :
    effective n x*effective n y+effective n y*effective n x=(2*B x y) • (1:RMat) := by
  rw [effective_prod n x y hn hx,effective_prod n y x hn hy,ambient_Clifford]

def term (L : ℝ) (n x : Ambient) : RMat := (2*L)⁻¹ • effective n x

/-- Timelike projection sign is opposite to the positive sphere normal. -/
def projected (L : ℝ) (n x y yd : Ambient) : Ambient := yd+(-(B x y/L)) • n

theorem AdS_spin_Leibniz (L : ℝ) (hL : L≠0) (n x y yd : Ambient)
    (hn : B n n = -1) (hx : B n x=0) (hy : B n y=0) :
    -(slash (L⁻¹ • x)*slash y+slash n*slash yd) +
      term L n x * effective n y - effective n y * term L n x = effective n (projected L n x y yd) := by
  have hs : slash n*slash n=-(1:RMat) := by rw [slash_square,hn];simp
  unfold term
  rw [smul_mul_assoc,mul_smul_comm,effective_prod n x y hn hx,effective_prod n y x hn hy,
    slash_smul,smul_mul_assoc]
  simp only [projected,effective,slash_add,slash_smul,mul_add,mul_smul_comm,hs]
  simp only [neg_smul,smul_neg,neg_neg]
  have h2 : L⁻¹=2*(2*L)⁻¹ := by field_simp
  have hf : (2*L)⁻¹*(2*B x y)=B x y/L := by field_simp
  have hh := congrArg (fun A:RMat => (2*L)⁻¹ • A) (ambient_Clifford x y)
  simp only [smul_add,smul_smul,hf] at hh
  rw [←hh,h2,mul_smul,two_smul];abel

/-- At n=e₀, identify the concrete external operator with the full flux
contraction for the coordinate frame (z,t,x,y). -/
def refNormal : Ambient := Pi.single 0 1
def frameIndex (i : I4) : Fin 5 := ![4,1,2,3] i

theorem reference_matches_gravitino (m : I4) :
    effective refNormal (Pi.single (frameIndex m) 1) = realMat (lower m*J) := by
  have eig (i : Fin 5) : slash (Pi.single i 1)=realMat (G i) := by
    unfold slash;rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj;simp [Pi.single_apply,hj,Ne.symm hj]
    · simp
  rw [effective_flux,refNormal,eig,eig,←matmap_mul]
  · fin_cases m <;> rfl
  · fin_cases m <;> norm_num [B,refNormal,frameIndex,Pi.single_apply,Fin.isValue]

end AdS4CFT3.AdSSpinConnection
#print axioms AdS4CFT3.AdSSpinConnection.AdS_spin_Leibniz
#print axioms AdS4CFT3.AdSSpinConnection.reference_matches_gravitino
