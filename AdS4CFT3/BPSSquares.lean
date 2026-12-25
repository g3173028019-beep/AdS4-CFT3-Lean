import AdS4CFT3.BulkKillingAlgebra
/-! Four explicit real supercharges in each orthonormal internal 2-plane.
Their *computed* self-anticommutators are twice H±J±R, with independent
signs. Half-angles are fixed by the concrete AdS Clifford generators.
These are algebra identities before any positivity representation is chosen.
See also F. A. Dolan, arXiv:0811.2740, for the distinct full multiplet
classification; the present statement does not assume that classification. -/
noncomputable section
namespace AdS4CFT3.BPSSquares
open GravitinoClifford AdSSpinConnection AdSSymplectic AdSKillingCurrent Orthosymplectic Matrix

def signZ (b : Bool) : ℤ := if b then -1 else 1
def sig (b : Bool) : ℝ := (signZ b:ℤ)
def chargeZ (b s : Bool) : Matrix Fiber (Fin 2) ℤ :=
  if b then !![0,0;1,0;0,-signZ s;0,0]
  else !![1,0;0,0;0,0;0,signZ s]
def planeZ : Matrix (Fin 2) (Fin 2) ℤ := !![0,1;-1,0]
def angularZ : ZMat := G 2*G 4

private theorem integer_anticommutators : ∀ b s : Bool,
    -((chargeZ b s).transpose*omegaZ*chargeZ b s+(chargeZ b s).transpose*omegaZ*chargeZ b s)=
      (2*signZ s) • planeZ ∧
    -(chargeZ b s*(chargeZ b s).transpose+chargeZ b s*(chargeZ b s).transpose)*omegaZ=
      -omegaZ+signZ b • angularZ := by decide

def asR {I J : Type*} (X : Matrix I J ℤ) : Matrix I J ℝ := X.map (Int.castRingHom ℝ)
private theorem cast_mul {I J K : Type*} [Fintype J] (X : Matrix I J ℤ) (Y : Matrix J K ℤ) :
    asR (X*Y)=asR X*asR Y := by ext i j;simp [asR,Matrix.mul_apply]
private theorem cast_add {I J : Type*} (X Y : Matrix I J ℤ) : asR (X+Y)=asR X+asR Y := by ext i j;simp [asR]
private theorem cast_neg {I J : Type*} (X : Matrix I J ℤ) : asR (-X)= -asR X := by ext i j;simp [asR]
private theorem cast_smul {I J : Type*} (s : ℤ) (X : Matrix I J ℤ) : asR (s • X)=(s:ℝ) • asR X := by
  ext i j;simp [asR,zsmul_eq_mul,smul_eq_mul]
private theorem cast_trans {I J : Type*} (X : Matrix I J ℤ) : asR X.transpose=(asR X).transpose := rfl

def prototype (b s : Bool) : Odd (Fin 2) := asR (chargeZ b s)
def energy : RMat := (-1/2:ℝ) • Ω
def angular : RMat := (1/2:ℝ) • realMat angularZ
def plane : Internal (Fin 2) := asR planeZ

theorem base (b s : Bool) :
    ri (prototype b s) (prototype b s)=(2*sig s) • plane ∧
    ad (prototype b s) (prototype b s)=(2:ℝ) • (energy+sig b • angular) := by
  have h:=(integer_anticommutators b s)
  have hr:=congrArg asR h.1;have hd:=congrArg asR h.2
  simp only [cast_neg,cast_add,cast_mul,cast_trans,cast_smul,Int.cast_mul,Int.cast_ofNat] at hr hd
  constructor
  · exact hr
  · change -(asR (chargeZ b s)*(asR (chargeZ b s)).transpose+asR (chargeZ b s)*(asR (chargeZ b s)).transpose)*asR omegaZ=_
    rw [hd];ext i j
    simp only [energy,angular,sig,Ω,Matrix.add_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul,
      show asR angularZ=realMat angularZ by rfl,show asR omegaZ=realMat omegaZ by rfl];ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Frame (ι : Type*) := Matrix (Fin 2) ι ℝ
def planeCharge (F : Frame ι) : Internal ι := F.transpose*plane*F
def charge (F : Frame ι) (b s : Bool) : Odd ι := prototype b s*F
def H : Internal ι × RMat := (0,energy)
def J : Internal ι × RMat := (0,angular)
def R (F : Frame ι) : Internal ι × RMat := (planeCharge F,0)

private theorem pull_pair (U : Odd (Fin 2)) (F : Frame ι) :
    ri (U*F) (U*F)=F.transpose*ri U U*F := by
  simp only [ri,Matrix.transpose_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

private theorem outer_pair (U : Odd (Fin 2)) (F : Frame ι) (hF : F*F.transpose=1) : ad (U*F) (U*F)=ad U U := by
  have he : U*F*(U*F).transpose=U*U.transpose := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc F,hF,Matrix.one_mul]
  simp only [ad,he]

/-- In *every* orthonormal internal 2-plane, the independent signs give
the full Cartan family of necessary positive-energy inequalities. -/
theorem four_squares (F : Frame ι) (hF : F*F.transpose=1) (b s : Bool) :
    (ri (charge F b s) (charge F b s),ad (charge F b s) (charge F b s))=
      (2:ℝ) • (H+sig b • J+sig s • R F) := by
  apply Prod.ext
  · change ri (prototype b s*F) (prototype b s*F)=2 • ((0:Internal ι)+sig b • 0+sig s • planeCharge F)
    rw [pull_pair,(base b s).1,Matrix.mul_smul,Matrix.smul_mul,smul_zero,zero_add,zero_add,smul_smul];rfl
  · change ad (prototype b s*F) (prototype b s*F)=2 • (energy+sig b • angular+sig s • (0:RMat))
    rw [outer_pair _ _ hF,(base b s).2,smul_zero,add_zero]

/-- For these conventions the compact energy is the negative oriented
(0,1)-timelike-plane rotor, and J the (2,4)-spatial rotor. -/
theorem clifford_normalization :
    energy=(-1/2:ℝ) • (realMat (G 0)*realMat (G 1)) ∧
    angular=(1/2:ℝ) • (realMat (G 2)*realMat (G 4)) := by
  have h : omegaZ=G 0*G 1 := by decide
  simp only [energy,angular,Ω,h,angularZ,matmap_mul,and_self]
end AdS4CFT3.BPSSquares
#print axioms AdS4CFT3.BPSSquares.four_squares
