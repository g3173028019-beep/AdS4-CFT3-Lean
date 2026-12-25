import AdS4CFT3.InternalKillingBracket

/-! A single eleven-dimensional Majorana vector bilinear, not
independent choices of current on the two factors. The physical gamma
is Γ_A(X)⊗1+Γ_A(n)⊗c_m(Y); Γ_A(n) is the oriented tangent volume
already recovered from the metric/flux frames at every point. The
relative normalization of orbital angular vector fields is fixed by R=2L. -/
noncomputable section
namespace AdS4CFT3.ElevenCurrent
open Geometry GravitinoClifford HopfClifford FockSpinMetric SphereSpinConnection
open AdSSymplectic KillingSuperalgebra AdSKillingCurrent InternalKillingBracket Orthosymplectic Matrix
abbrev FullSpin := Fiber→Spinor
def act (M : RMat) (V : FullSpin) (i : Fiber) : Spinor := ∑ j,M i j • V j
def actI (T : EndSpin) (V : FullSpin) (i : Fiber) := T (V i)
def gamma (n : Ambient) (m : Vec) (x : Ambient) (y : Vec) (V : FullSpin) : FullSpin :=
  act (AdSSpinConnection.slash x) V+act (AdSSpinConnection.slash n) (actI (intrinsic m y) V)
def form (M : RMat) (U V : FullSpin) : ℝ := ∑ i,∑ j,M i j*h (U i) (V j)
def conjugation (n : Ambient) : RMat := -(Ω*AdSSpinConnection.slash n)
def majorana (n : Ambient) := form (conjugation n)
def current (n : Ambient) (m : Vec) (x : Ambient) (y : Vec) (U V : FullSpin) :=
  (majorana n U (gamma n m x y V)+majorana n V (gamma n m x y U))/2

private theorem self_omega_Z : ∀ i:Fin 5, (AdSSpinConnection.G i).transpose*omegaZ=omegaZ*AdSSpinConnection.G i := by decide

theorem sympl_self (x : Ambient) : (AdSSpinConnection.slash x).transpose*Ω=Ω*AdSSpinConnection.slash x := by
  have h (i : Fin 5) : (realMat (AdSSpinConnection.G i)).transpose*Ω=Ω*(realMat (AdSSpinConnection.G i)) := by
    change realMat (AdSSpinConnection.G i).transpose*realMat omegaZ=realMat omegaZ*realMat (AdSSpinConnection.G i)
    rw [←AdSSpinConnection.matmap_mul,←AdSSpinConnection.matmap_mul,self_omega_Z]
  simp only [AdSSpinConnection.slash,Matrix.transpose_sum,Matrix.transpose_smul,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,h]

theorem conjugation_skew (n : Ambient) : (conjugation n).transpose= -conjugation n := by
  simp only [conjugation,Matrix.transpose_neg,Matrix.transpose_mul,omega_skew,Matrix.mul_neg,neg_neg,sympl_self]

private theorem form_add (M : RMat) (U V W : FullSpin) : form M U (V+W)=form M U V+form M U W := by
  simp only [form,Pi.add_apply,hadd,mul_add,Finset.sum_add_distrib]

theorem form_act (M A : RMat) (U V : FullSpin) : form M U (act A V)=form (M*A) U V := by
  unfold form;simp only [act,hsum,hsmul,Finset.mul_sum,Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _;rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl;intro _ _);ring

theorem clifford_split (n : Ambient) (hn : B n n= -1) (m : Vec) (x : Ambient) (y : Vec) (U V : FullSpin) :
    majorana n U (gamma n m x y V) =
      form (Ω*AdSSpinConnection.effective n x) U V+form Ω U (actI (intrinsic m y) V) := by
  have hex : conjugation n*AdSSpinConnection.slash x=Ω*AdSSpinConnection.effective n x := by
    simp only [conjugation,AdSSpinConnection.effective,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  have hin : conjugation n*AdSSpinConnection.slash n=Ω := by
    simp only [conjugation,Matrix.neg_mul,Matrix.mul_assoc,AdSSpinConnection.slash_square,hn,neg_one_smul,
      Matrix.mul_neg,Matrix.mul_one,neg_neg]
  rw [majorana,gamma,form_add,form_act,form_act,hex,hin]

variable {k : ℕ} {q : ℤ}
def parameter (Q : Odd (Label k q)) (i : Fiber) : Spinor := (rowSpin Q i).val

theorem external_coordinates (M : RMat) (Q P : Odd (Label k q)) :
    form M (parameter Q) (parameter P)=∑ a,column Q a ⬝ᵥ (M *ᵥ column P a) := by
  have hm (i j : Fiber) : h (parameter Q i) (parameter P j)= ∑ a,Q i a*P j a := by
    have e:=metric_coords k q (rowSpin Q i) (rowSpin P j)
    simpa only [parameter,h,rowSpin,LinearEquiv.apply_symm_apply] using e.symm
  simp only [form,hm,Finset.mul_sum,column,dotProduct,Matrix.mulVec]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  conv_rhs => rw [Finset.sum_comm]
  repeat' (apply Finset.sum_congr rfl;intro _ _);ring

theorem internal_symmetric (m y : Vec) (ht : dot m y=0) (U V : FullSpin) :
    form Ω V (actI (intrinsic m y) U)=form Ω U (actI (intrinsic m y) V) := by
  unfold form;rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  have ho : Ω j i= -Ω i j := congrFun (congrFun omega_skew i) j
  rw [ho];change (-Ω i j)*h (V j) (intrinsic m y (U i))=_
  rw [clifford_skew _ _ ht];simp only [actI];ring

private theorem internal_metric (m y : Vec) (ht : dot m y=0) (Q P : Odd (Label k q)) :
    form Ω (parameter Q) (actI (intrinsic m y) (parameter P))=2*dot (physical Q P m) y := by
  rw [physical_metric _ _ _ _ ht];simp only [Finset.mul_sum,form,actI,parameter]
  repeat' (apply Finset.sum_congr rfl;intro _ _);ring

private theorem external_metric (n x : Ambient) (ht : B n x=0) (Q P : Odd (Label k q)) :
    (form (Ω*AdSSpinConnection.effective n x) (parameter Q) (parameter P)+
     form (Ω*AdSSpinConnection.effective n x) (parameter P) (parameter Q))/2=
       B (AdSKillingCurrent.generator (ad Q P) n) x := by
  rw [external_coordinates,external_coordinates,all_geometric_current Q P n x ht]
  simp only [diracPair,←Finset.sum_add_distrib,Finset.sum_div]

/-- Both orbital components of the osp odd-odd bracket, measured
in the physical tangent frames for radii L and R, are precisely
*one* eleven-dimensional Majorana Dirac current up to the common
choice of supercharge normalization L. -/
theorem physical_Majorana_current (L R : ℝ) (hR : R=2*L)
    (n x : Ambient) (hn : B n n= -1) (hx : B n x=0) (m y : Vec) (hy : dot m y=0)
    (Q P : Odd (Label k q)) :
    L*B (AdSKillingCurrent.generator (ad Q P) n) x + R*dot (physical Q P m) y=
      L*current n m x y (parameter Q) (parameter P) := by
  rw [current,clifford_split n hn,clifford_split n hn,internal_symmetric m y hy (parameter Q) (parameter P),
    internal_metric m y hy,←external_metric n x hx,hR];ring

end AdS4CFT3.ElevenCurrent
#print axioms AdS4CFT3.ElevenCurrent.physical_Majorana_current
