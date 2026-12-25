import AdS4CFT3.ElevenCurrent
import Mathlib.Tactic.NoncommRing

/-! The gamma appearing in the unified physical Majorana current satisfies
the actual eleven-dimensional Clifford relations with the product
Lorentzian metric, not just its coordinate-axis tests. -/
noncomputable section
namespace AdS4CFT3.ElevenClifford
open Geometry GravitinoClifford HopfClifford SphereSpinConnection ElevenCurrent Matrix
abbrev End := Module.End ℝ FullSpin

def L (A : RMat) : End where
  toFun := act A
  map_add' U V := by funext i;simp only [act,Pi.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' z U := by
    funext i;simp only [act,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,mul_comm]

def R (T : EndSpin) : End where
  toFun := actI T
  map_add' U V := by funext i;simp only [actI,Pi.add_apply,map_add]
  map_smul' z U := by funext i;exact (T.restrictScalars ℝ).map_smul _ _

theorem L_mul (A B : RMat) : L (A*B)=L A*L B := by
  apply LinearMap.ext;intro U;funext i
  change (∑ j,(A*B) i j • U j)=∑ j,A i j • ∑ k,B j k • U k
  simp only [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]

theorem L_add (A B : RMat) : L (A+B)=L A+L B := by
  apply LinearMap.ext;intro U;funext i
  change (∑ j,(A i j+B i j) • U j)=_
  simp only [add_smul,Finset.sum_add_distrib];rfl

theorem L_smul (z : ℝ) (A : RMat) : L (z • A)=z • L A := by
  apply LinearMap.ext;intro U;funext i
  change (∑ j,(z*A i j) • U j)=z • ∑ j,A i j • U j
  simp only [Finset.smul_sum,smul_smul]

theorem L_one : L (1:RMat)=1 := by
  apply LinearMap.ext;intro U;funext i
  change (∑ j,(1:RMat) i j • U j)=U i
  simp [Matrix.one_apply,ite_smul]

theorem L_zero : L (0:RMat)=0 := by
  apply LinearMap.ext;intro U;funext i
  change (∑ j,(0:ℝ) • U j)=0;simp

theorem R_mul (S T : EndSpin) : R (S*T)=R S*R T := rfl

theorem R_add (S T : EndSpin) : R (S+T)=R S+R T := rfl

theorem R_smul (z : ℝ) (T : EndSpin) : R ((z:ℂ) • T)=z • R T := by
  apply LinearMap.ext;intro U;funext i
  change (z:ℂ) • T (U i)=z • T (U i)
  rw [Complex.coe_smul]

theorem R_one : R (1:EndSpin)=1 := rfl

theorem commuteLR (T : EndSpin) (A : RMat) : R T*L A=L A*R T := by
  apply LinearMap.ext;intro U;funext i
  change (T.restrictScalars ℝ) (∑ j,A i j • U j)=∑ j,A i j • (T.restrictScalars ℝ) (U j)
  simp only [map_sum,map_smul]

def gamma (n : Ambient) (m : Vec) (x : Ambient) (y : Vec) : End :=
 L (AdSSpinConnection.slash x)+L (AdSSpinConnection.slash n)*R (intrinsic m y)

theorem gamma_apply (n : Ambient) (m : Vec) (x : Ambient) (y : Vec) (V : FullSpin) :
    gamma n m x y V=ElevenCurrent.gamma n m x y V := rfl

private theorem expand (X Y N E F : End) (c₁ : E*Y=Y*E) (c₂ : E*N=N*E)
    (c₃ : F*X=X*F) (c₄ : F*N=N*F) :
    (X+N*E)*(Y+N*F)+(Y+N*F)*(X+N*E)=
      (X*Y+Y*X)+(X*N+N*X)*F+(Y*N+N*Y)*E+(N*N)*(E*F+F*E) := by
  calc _=X*Y+(X*N)*F+N*(E*Y)+N*(E*N)*F + Y*X+(Y*N)*E+N*(F*X)+N*(F*N)*E := by noncomm_ring
       _=_ := by rw [c₁,c₂,c₃,c₄];noncomm_ring

/-- Signature (10,1) product CAR at every choice of the two unit normals
and arbitrary pair of physical tangent vectors, with mixed terms canceled
by the oriented external volume. -/
theorem product_Clifford (n : Ambient) (hn : B n n= -1) (m : Vec) (hm : dot m m=1)
    (x x' : Ambient) (hx : B n x=0) (hx' : B n x'=0)
    (y y' : Vec) (hy : dot m y=0) (hy' : dot m y'=0) :
    gamma n m x y*gamma n m x' y'+gamma n m x' y'*gamma n m x y=
      (2*(B x x'+dot y y')) • (1:End) := by
  have zero (z : Ambient) (hz : B n z=0) :
      L (AdSSpinConnection.slash z)*L (AdSSpinConnection.slash n)+
      L (AdSSpinConnection.slash n)*L (AdSSpinConnection.slash z)=0 := by
    rw [←L_mul,←L_mul,←L_add,AdSSpinConnection.ambient_Clifford,Geometry.B_symmetric z n,hz,mul_zero,zero_smul,L_zero]
  unfold gamma
  rw [expand _ _ _ _ _ (commuteLR _ _) (commuteLR _ _) (commuteLR _ _) (commuteLR _ _),
    zero x hx,zero x' hx',zero_mul,zero_mul,add_zero,add_zero,
    ←R_mul,←R_mul,←R_add,intrinsic_anticommutator m y y' hm hy hy',
    ←L_mul,←L_mul,←L_add,AdSSpinConnection.ambient_Clifford,L_smul,L_one,
    ←L_mul,AdSSpinConnection.slash_square,hn,L_smul,L_one]
  rw [show -(2*(dot y y':ℂ))=((- (2*dot y y'):ℝ):ℂ) by push_cast;rfl,R_smul,R_one,
    smul_mul_assoc,one_mul,smul_smul,←add_smul]
  congr 1;ring

end AdS4CFT3.ElevenClifford
#print axioms AdS4CFT3.ElevenClifford.product_Clifford
