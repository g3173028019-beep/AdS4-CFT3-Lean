import AdS4CFT3.D4FluxActualTensorHighestHopfCharacter

/-! # Actual null coframe coordinates on polynomial-valued tensor slots

The fixed complex null covector basis and its genuine dual
coordinate functionals induce inverse transforms on every
polynomial-valued vector. Two applications give the actual
tensor-coordinate transform. This is independent of trace,
harmonicity and transversality; they will be imposed by actual
commuting projectors on this coordinate basis. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorNullCoordinates
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT (Field VecField)
open D4FluxActualNullCoframeTransform (Coframe realCov nullCov nullCobasis nullCobasis_apply)
open MvPolynomial

def dual (i a:Axis):ℂ:=nullCobasis.repr (realCov a) i
theorem realCov_eval (a b:Axis):realCov a b=if a=b then 1 else 0:=by
  simp [realCov,D4FluxActualAmbientExteriorForms.basis,Pi.single_apply,eq_comm]
theorem dual_null (i j:Axis):
    (∑a:Axis,dual i a*nullCov j a)=if i=j then 1 else 0:=by
  have E:∑a:Axis,nullCov j a • realCov a=nullCov j:=
    D4FluxActualTensorHighestHopfCharacter.coframe_reconstruct _
  have F:=congrArg (nullCobasis.coord i) E
  rw [map_sum] at F
  simp only [map_smul,smul_eq_mul,Module.Basis.coord_apply] at F
  have H:nullCobasis.repr (nullCov j) i=if j=i then 1 else 0:=by
    rw [←nullCobasis_apply,Module.Basis.repr_self_apply]
  rw [H] at F
  calc
    _=∑a:Axis,nullCov j a*nullCobasis.repr (realCov a) i:=by
      apply Finset.sum_congr rfl;intro a _
      simp only [dual,mul_comm]
    _=_:=by simpa only [eq_comm] using F
theorem null_dual (a b:Axis):
    (∑i:Axis,nullCov i a*dual i b)=if a=b then 1 else 0:=by
  have E:=nullCobasis.sum_repr (realCov b)
  have F:=congrArg (fun v:Coframe=>v a) E
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,nullCobasis_apply] at F
  calc
    _=∑i:Axis,nullCobasis.repr (realCov b) i*nullCov i a:=by
      exact Finset.sum_congr rfl (fun i _=>mul_comm _ _)
    _=realCov b a:=F
    _=_:=by simp [realCov_eval,eq_comm]
def VRead (v:VecField) (i:Axis):P:=∑a:Axis,C (dual i a)*v a
def VWrite (w:VecField) (a:Axis):P:=∑i:Axis,C (nullCov i a)*w i
theorem VRead_write (w:VecField):VRead (VWrite w)=w:=by
  funext i
  simp only [VRead,VWrite,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=∑j:Axis,C (∑a:Axis,dual i a*nullCov j a)*w j:=by
      apply Finset.sum_congr rfl;intro j _
      simp only [map_sum,Finset.sum_mul,map_mul,mul_assoc]
    _=w i:=by
      simp only [dual_null]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ h;simp [Ne.symm h]
      · simp
theorem VWrite_read (v:VecField):VWrite (VRead v)=v:=by
  funext a
  simp only [VWrite,VRead,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _=∑b:Axis,C (∑i:Axis,nullCov i a*dual i b)*v b:=by
      apply Finset.sum_congr rfl;intro b _
      simp only [map_sum,Finset.sum_mul,map_mul,mul_assoc]
    _=v a:=by
      simp only [null_dual]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ h;simp [Ne.symm h]
      · simp
def vCoordinates:VecField≃ₗ[ℂ]VecField where
  toFun:=VRead
  invFun:=VWrite
  left_inv:=VWrite_read
  right_inv:=VRead_write
  map_add' v w:=by
    funext i
    simp [VRead,mul_add,Finset.sum_add_distrib]
  map_smul' a v:=by
    funext i
    simp [VRead,mul_smul_comm,←Finset.smul_sum]

def readLeft (T:Field):Field:=fun ij=>VRead (fun a=>T (a,ij.2)) ij.1
def writeLeft (T:Field):Field:=fun ij=>VWrite (fun a=>T (a,ij.2)) ij.1
def readRight (T:Field):Field:=fun ij=>VRead (fun a=>T (ij.1,a)) ij.2
def writeRight (T:Field):Field:=fun ij=>VWrite (fun a=>T (ij.1,a)) ij.2
theorem left_read_write (T:Field):readLeft (writeLeft T)=T:=by
  funext ij
  rcases ij with ⟨i,j⟩
  exact congrFun (VRead_write (fun a=>T (a,j))) i
theorem left_write_read (T:Field):writeLeft (readLeft T)=T:=by
  funext ij
  rcases ij with ⟨i,j⟩
  exact congrFun (VWrite_read (fun a=>T (a,j))) i
theorem right_read_write (T:Field):readRight (writeRight T)=T:=by
  funext ij
  rcases ij with ⟨i,j⟩
  exact congrFun (VRead_write (fun a=>T (i,a))) j
theorem right_write_read (T:Field):writeRight (readRight T)=T:=by
  funext ij
  rcases ij with ⟨i,j⟩
  exact congrFun (VWrite_read (fun a=>T (i,a))) j
def read (T:Field):Field:=readLeft (readRight T)
def write (T:Field):Field:=writeRight (writeLeft T)
theorem read_write (T:Field):read (write T)=T:=by
  simp only [read,write,right_read_write,left_read_write]
theorem write_read (T:Field):write (read T)=T:=by
  simp only [read,write,left_write_read,right_write_read]
theorem read_formula (T:Field) (i j:Axis):
    read T (i,j)=∑a:Axis,∑b:Axis,C (dual i a*dual j b)*T (a,b):=by
  simp only [read,readLeft,readRight,VRead,map_mul,Finset.mul_sum,mul_assoc]
theorem write_formula (T:Field) (a b:Axis):
    write T (a,b)=∑i:Axis,∑j:Axis,C (nullCov i a*nullCov j b)*T (i,j):=by
  simp only [write,writeLeft,writeRight,VWrite,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _
  ring
theorem read_sym {T:Field} (h:∀i j:Axis,T (i,j)=T (j,i)):
    ∀i j:Axis,read T (i,j)=read T (j,i):=by
  intro i j
  rw [read_formula,read_formula,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro b _
  apply Finset.sum_congr rfl;intro a _
  rw [h a b,mul_comm (dual i a)]
theorem write_sym {T:Field} (h:∀i j:Axis,T (i,j)=T (j,i)):
    ∀i j:Axis,write T (i,j)=write T (j,i):=by
  intro i j
  rw [write_formula,write_formula,Finset.sum_comm]
  apply Finset.sum_congr rfl;intro b _
  apply Finset.sum_congr rfl;intro a _
  rw [h a b,mul_comm (nullCov a i)]
end D4FluxActualTensorNullCoordinates
#print axioms AdS4CFT3.D4FluxActualTensorNullCoordinates.read_write
