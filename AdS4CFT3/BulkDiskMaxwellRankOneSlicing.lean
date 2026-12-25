import AdS4CFT3.BulkDiskMaxwellMode
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Analytic.Constructions

/-!
# The exact shape operator of homogeneous current-polarized FG slices

Let P^μ_ν=j^μ j_ν, P²=(j²)P, with timelike/spacelike/null j all
allowed. The mixed induced metric is M=(1+aλ)I+bλP,
λ=ε zⁿ. Its inverse and the radial extrinsic curvature
K=(1/L)I−[nλ/(2L)] M⁻¹(aI+bP) are computed without dividing by
j². The null (nilpotent) sector is therefore not lost. The radial
coordinate is the proper u with z=exp(−u/L).
-/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.BulkDiskModular.Maxwell.FGSlice

def currentUp (j : Mode) (i : Fin 3) : ℝ := ![j.e,j.jx,j.jy] i
def currentDown (j : Mode) (i : Fin 3) : ℝ := ![-j.e,j.jx,j.jy] i
def projector (j : Mode) (i k : Fin 3) := currentUp j i*currentDown j k
def identity (i k : Fin 3) : ℝ := if i=k then 1 else 0
def matrix (j : Mode) (a b : ℝ) (i k : Fin 3) := a*identity i k+b*projector j i k

theorem contraction (j : Mode) : (∑i:Fin 3,currentDown j i*currentUp j i)=fluxSquare j := by
  simp [Fin.sum_univ_three,currentUp,currentDown,fluxSquare]; ring

theorem projector_square (j : Mode) (i k : Fin 3) :
    (∑l:Fin 3,projector j i l*projector j l k)=fluxSquare j*projector j i k := by
  unfold projector
  calc _ = currentUp j i*(∑l:Fin 3,currentDown j l*currentUp j l)*currentDown j k := by
          rw [Finset.mul_sum,Finset.sum_mul]; apply Finset.sum_congr rfl; intro l _; ring
       _ = _ := by rw [contraction]; ring

theorem matrix_product (j : Mode) (a b c d : ℝ) (i k : Fin 3) :
    (∑l:Fin 3,matrix j a b i l*matrix j c d l k)=
      matrix j (a*c) (a*d+b*c+fluxSquare j*b*d) i k := by
  have E : (∑l:Fin 3,identity i l*identity l k)=identity i k := by simp [identity]
  have P : (∑l:Fin 3,identity i l*projector j l k)=projector j i k := by simp [identity,ite_mul]
  have Q : (∑l:Fin 3,projector j i l*identity l k)=projector j i k := by simp [identity,mul_ite]
  calc _ = a*c*(∑l:Fin 3,identity i l*identity l k)+a*d*(∑l:Fin 3,identity i l*projector j l k)+
        b*c*(∑l:Fin 3,projector j i l*identity l k)+b*d*(∑l:Fin 3,projector j i l*projector j l k) := by
          simp only [Finset.mul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro l _; unfold matrix; ring
       _ = _ := by rw [E,P,Q,projector_square]; unfold matrix; ring

def A (a x : ℝ) := 1+a*x
def B (s a b x : ℝ) := 1+(a+b*s)*x
def kI (L n a x : ℝ) := 1/L-(n/(2*L))*(x*a/A a x)
def kP (L n s a b x : ℝ) := -(n/(2*L))*(x*b/(A a x*B s a b x))
def trK (L n s a b x : ℝ) := 3*kI L n a x+s*kP L n s a b x

theorem actual_inverse (j : Mode) {a b x : ℝ} (U : A a x≠0) (V : B (fluxSquare j) a b x≠0) (i k : Fin 3) :
    (∑l:Fin 3,matrix j (1/A a x) (-b*x/(A a x*B (fluxSquare j) a b x)) i l*
      matrix j (A a x) (b*x) l k)=identity i k := by
  rw [matrix_product]
  have EI : 1/A a x*A a x=1:=by field_simp
  have EP : 1/A a x*(b*x)+(-b*x/(A a x*B (fluxSquare j) a b x))*A a x+
      fluxSquare j*(-b*x/(A a x*B (fluxSquare j) a b x))*(b*x)=0 := by
    field_simp [U,V]; unfold A B; ring
  rw [EI,EP]; simp [matrix]

theorem actual_shape (j : Mode) {a b x : ℝ} (U : A a x≠0) (V : B (fluxSquare j) a b x≠0)
    (L n : ℝ) (i k : Fin 3) :
    (1/L)*identity i k-(n*x/(2*L))*(∑l:Fin 3,matrix j (1/A a x) (-b*x/(A a x*B (fluxSquare j) a b x)) i l*
      matrix j a b l k)=matrix j (kI L n a x) (kP L n (fluxSquare j) a b x) i k := by
  rw [matrix_product]; unfold matrix kI kP
  have E : 1/A a x*b+(-b*x/(A a x*B (fluxSquare j) a b x))*a+fluxSquare j*(-b*x/(A a x*B (fluxSquare j) a b x))*b=
      b/(A a x*B (fluxSquare j) a b x) := by field_simp [U,V]; simp only [A,B]; ring
  rw [E]; ring

theorem trace (j : Mode) (a b : ℝ) : (∑i:Fin 3,matrix j a b i i)=3*a+fluxSquare j*b := by
  simp [Fin.sum_univ_three,matrix,identity,projector,currentUp,currentDown,fluxSquare]; ring

theorem radial_parameter (L ε n u : ℝ) :
    HasDerivAt (fun v:ℝ=>ε*exp (-n*v/L)) ((-n/L)*(ε*exp (-n*u/L))) u := by
  apply (((((hasDerivAt_id' u).const_mul (-n)).div_const L).exp).const_mul ε).congr_deriv; ring

theorem shape_jets (L n s a b : ℝ) :
    HasDerivAt (kI L n a) (-(n/(2*L))*a) 0 ∧ HasDerivAt (kP L n s a b) (-(n/(2*L))*b) 0 := by
  have I:=hasDerivAt_id' (0:ℝ)
  have Q:=((I.const_mul a).const_add 1)
  have S:=((I.const_mul (a+b*s)).const_add 1)
  constructor
  · apply (((((I.mul_const a).fun_div Q (by norm_num)).const_mul (n/(2*L)))).const_sub (1/L)).congr_deriv
    simp
  · apply ((((I.mul_const b).fun_div (Q.fun_mul S) (by norm_num)).const_mul (-(n/(2*L))))).congr_deriv
    simp

theorem shape_smooth (L n s a b : ℝ) :
    ContDiffAt ℝ 2 (kI L n a) 0 ∧ ContDiffAt ℝ 2 (kP L n s a b) 0 := by
  constructor
  · unfold kI A; fun_prop (disch:=norm_num)
  · unfold kP A B; fun_prop (disch:=norm_num)

#print axioms actual_inverse
#print axioms actual_shape
#print axioms shape_jets
end AdS4CFT3.BulkDiskModular.Maxwell.FGSlice
