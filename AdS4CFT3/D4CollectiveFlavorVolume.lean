import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # The determinant twist in the flavor Hodge intertwiner

The dual of an exterior two-form has no canonical meaning without
the volume orientation. The complex-linear volume map obeys a
determinant-twisted contragredient law, not a unitary/Hermitian
star law. We identify its six signed minors by the four-volume
determinant and deduce its intrinsic transformation under every
invertible flavor matrix, over any commutative coefficient ring. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveFlavorVolume
open Matrix
abbrev F := Fin 4
variable {R : Type*} [CommRing R]
abbrev V (R : Type*) := F→R
abbrev End (R : Type*) := Matrix F F R

def minor (x a : V R) (i j : F) := x i*a j-x j*a i

def dualWedge (x a : V R) : End R := Matrix.of ![
  ![0,minor x a 2 3,-minor x a 1 3,minor x a 1 2],
  ![-minor x a 2 3,0,minor x a 0 3,-minor x a 0 2],
  ![minor x a 1 3,-minor x a 0 3,0,minor x a 0 1],
  ![-minor x a 1 2,minor x a 0 2,-minor x a 0 1,0]]

def rows (x a u v : V R) : End R := Matrix.of ![x,a,u,v]
def volume (x a u v : V R) : R := (rows x a u v).det
def pairing (b : End R) (u v : V R) := u ⬝ᵥ b *ᵥ v

/-- The six complementary minors have the orientation of the ordered
basis 0123. Establish the normalization before using GL(4) covariance. -/
theorem represented (x a u v : V R) :
    pairing (dualWedge x a) u v=volume x a u v := by
  rw [volume,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num [pairing,dualWedge,minor,rows,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
    Fin.succAbove,Fin.succ,Fin.castSucc,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,
    Matrix.of_apply] <;> ring

theorem represented_injective : Function.Injective (pairing (R:=R)) := by
  intro a b h
  apply Matrix.ext; intro i j
  let u : V R := Pi.single i 1
  let v : V R := Pi.single j 1
  have e := congrFun (congrFun h u) v
  simpa only [pairing,u,v,single_one_dotProduct,Matrix.mulVec_single_one,
    Matrix.col_apply] using e

theorem rows_transform (g : End R) (x a u v : V R) :
    rows (g*ᵥx) (g*ᵥa) (g*ᵥu) (g*ᵥv)=rows x a u v*g.transpose := by
  apply Matrix.ext; intro i j
  fin_cases i <;> simp [rows,Matrix.mul_apply,Matrix.mulVec,dotProduct,mul_comm]

theorem volume_transform (g : End R) (x a u v : V R) :
    volume (g*ᵥx) (g*ᵥa) (g*ᵥu) (g*ᵥv)=g.det*volume x a u v := by
  rw [volume,rows_transform,Matrix.det_mul,Matrix.det_transpose,volume,mul_comm]

theorem pair_conjugate (g b : End R) (u v : V R) :
    pairing (g.transpose*b*g) u v=pairing b (g*ᵥu) (g*ᵥv) := by
  change u ⬝ᵥ (g.transpose*b*g)*ᵥv = (g*ᵥu) ⬝ᵥ b*ᵥ(g*ᵥv)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem pair_scale (c : R) (b : End R) (u v : V R) :
    pairing (c • b) u v = c*pairing b u v := by
  simp only [pairing,Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul]

/-- A right inverse is sufficient for the polynomial identity. In
the SL(4) physical subgroup the determinant twist disappears. -/
theorem natural {g h : End R} (e : g*h=1) (x a : V R) :
    dualWedge (g*ᵥx) (g*ᵥa)=g.det • (h.transpose*dualWedge x a*h) := by
  apply represented_injective; funext u v
  rw [pair_scale,pair_conjugate,represented,represented]
  have inv (z : V R) : g*ᵥ(h*ᵥz)=z := by rw [Matrix.mulVec_mulVec,e,Matrix.one_mulVec]
  simpa only [inv] using volume_transform g x a (h*ᵥu) (h*ᵥv)

theorem determinant_one {g h : End R} (e : g*h=1) (unit : g.det=1) (x a : V R) :
    dualWedge (g*ᵥx) (g*ᵥa)=h.transpose*dualWedge x a*h := by
  rw [natural e,unit,one_smul]

theorem skew (x a : V R) : (dualWedge x a).transpose= -dualWedge x a := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [dualWedge]

theorem radial_annihilation (x a : V R) : dualWedge x a*ᵥx=0 := by
  funext i; fin_cases i <;>
    simp [dualWedge,minor,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem tangent_annihilation (x a : V R) : dualWedge x a*ᵥa=0 := by
  funext i; fin_cases i <;>
    simp [dualWedge,minor,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

/-- Metric-free volume dualization commutes with every coefficient
base change, in particular polynomial evaluation at a moving point. -/
theorem map {S : Type*} [CommRing S] (φ : R →+* S) (x a : V R) :
    (dualWedge x a).map φ=dualWedge (fun i=>φ (x i)) (fun i=>φ (a i)) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [dualWedge,minor]

end AdS4CFT3.D4CollectiveFlavorVolume
#print axioms AdS4CFT3.D4CollectiveFlavorVolume.represented
#print axioms AdS4CFT3.D4CollectiveFlavorVolume.determinant_one
