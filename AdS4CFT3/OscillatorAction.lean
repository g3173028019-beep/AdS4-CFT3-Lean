import AdS4CFT3.SingletonQuadratures
import AdS4CFT3.BPSSquares
import Mathlib.LinearAlgebra.Matrix.StdBasis
/-! The normalized boson–fermion oscillator formula for osp(N|4).
Elementary anticommutators are computed from CCR/CAR; the matrices of
the two even observables are the same ri/ad as in the bulk geometry. -/
noncomputable section
namespace AdS4CFT3.OscillatorAction
open Orthosymplectic AdSSymplectic GravitinoClifford SingletonQuadratures Matrix Module
variable {ι T:Type*} [Fintype ι] [DecidableEq ι] [Ring T] [Algebra ℂ T]

structure Data (ι T:Type*) [Ring T] [Algebra ℂ T] where
  u : Fiber→T
  g : ι→T
  ccr : ∀ i j,u i*u j-u j*u i=(Complex.I*(omegaZ i j:ℂ)) • (1:T)
  sq : ∀ a,g a*g a=1
  anti : ∀ a b,a≠b→g b*g a= -(g a*g b)
  cross : ∀ i a,Commute (u i) (g a)

def cell (D:Data ι T) (i:Fiber) (a:ι) : T := h • (D.u i*D.g a)

def bpair (D:Data ι T) (i j:Fiber) : T := (1/2:ℂ) • (D.u i*D.u j+D.u j*D.u i)
def fpair (D:Data ι T) (a b:ι) : T := (-Complex.I/4) • (D.g a*D.g b-D.g b*D.g a)

private theorem reordered (D:Data ι T) (i j:Fiber) (a b:ι) :
    (D.u i*D.g a)*(D.u j*D.g b)=(D.u i*D.u j)*(D.g a*D.g b) := by
  rw [mul_assoc,←mul_assoc (D.g a),(D.cross j a).eq.symm, mul_assoc,mul_assoc]

/-- The elementary *real* charges are symmetric in the Hilbert model;
here their anticommutator is already an exact identity in the algebra. -/
theorem cell_anticommutator (D:Data ι T) (i j:Fiber) (a b:ι) :
    cell D i a*cell D j b+cell D j b*cell D i a=
      (if a=b then bpair D i j else 0)-(omegaZ i j:ℂ) • fpair D a b := by
  simp only [cell,smul_mul_assoc,mul_smul_comm,smul_smul,h2,reordered,←smul_add]
  by_cases hh:a=b
  · subst b;simp [D.sq,bpair,fpair]
  · rw [if_neg hh,zero_sub,D.anti a b hh]
    calc _=(1/2:ℂ) • ((D.u i*D.u j-D.u j*D.u i)*(D.g a*D.g b)) := by rw [sub_mul,mul_neg,sub_eq_add_neg]
         _=((1/2:ℂ)*(Complex.I*(omegaZ i j:ℂ))) • (D.g a*D.g b) := by rw [D.ccr,smul_mul_assoc,one_mul,smul_smul]
         _=_ := by
           unfold fpair;rw [D.anti a b hh,sub_neg_eq_add,←two_smul ℂ,smul_smul,smul_smul,←neg_smul]
           congr 1;ring

/-- Real-linear expansion in the displayed coefficient matrix. -/
def weighted {I J:Type*} [Fintype I] [Fintype J] (A:I→J→T) : Matrix I J ℝ→ₗ[ℝ]T where
  toFun M:=∑ i,∑ j,M i j • A i j
  map_add' M N:=by simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' s M:=by simp only [Matrix.smul_apply,smul_smul,Finset.smul_sum,RingHom.id_apply,smul_eq_mul]

@[simp] theorem weighted_single {I J:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A:I→J→T) (i:I) (j:J) (c:ℝ) : weighted A (Matrix.single i j c)=c • A i j := by
  change (∑ k,∑ l,Matrix.single i j c k l • A k l)=_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.single_apply,ite_smul,Finset.sum_ite_eq]
  · intro k _ hk;simp [Matrix.single_apply,Ne.symm hk]
  · simp

def odd (D:Data ι T) : Odd ι→ₗ[ℝ]T := weighted (cell D)

def even (D:Data ι T) : (Internal ι×RMat)→ₗ[ℝ]T where
  toFun M:=(-Complex.I/4) • weighted (fun a b=>D.g a*D.g b) M.1+
    (1/2:ℂ) • weighted (fun i j=>D.u i*D.u j) (M.2*Ω)
  map_add' M N:=by simp only [Prod.fst_add,Prod.snd_add,Matrix.add_mul,map_add,smul_add];abel
  map_smul' r M:=by simp only [Prod.smul_fst,Prod.smul_snd,Matrix.smul_mul,map_smul,smul_add,RingHom.id_apply];
                    rw [smul_comm (-Complex.I/4),smul_comm (1/2:ℂ)]

def unitOdd (i:Fiber) (a:ι) : Odd ι := Matrix.single i a 1
@[simp] theorem odd_unit (D:Data ι T) (i:Fiber) (a:ι) : odd D (unitOdd i a)=cell D i a := by simp [odd,unitOdd]

private theorem radial_unit (i j:Fiber) (a b:ι) :
    ad (unitOdd i a) (unitOdd j b)*Ω= if a=b then Matrix.single i j 1+Matrix.single j i 1 else 0 := by
  simp only [ad,Matrix.neg_mul,Matrix.mul_assoc,omega_square,Matrix.mul_neg,Matrix.mul_one,neg_neg,unitOdd,Matrix.transpose_single]
  by_cases h:a=b
  · subst b;simp
  · have hf : Matrix.single i a (1:ℝ) * Matrix.single b j (1:ℝ)=0 := Matrix.single_mul_single_of_ne (1:ℝ) i a b h 1
    have hg : Matrix.single j b (1:ℝ) * Matrix.single a i (1:ℝ)=0 := Matrix.single_mul_single_of_ne (1:ℝ) j b a (Ne.symm h) 1
    rw [hf,hg,zero_add,if_neg h]

theorem unit_anticommutator (D:Data ι T) (i j:Fiber) (a b:ι) :
    even D (ri (unitOdd i a) (unitOdd j b),ad (unitOdd i a) (unitOdd j b))=
      odd D (unitOdd i a)*odd D (unitOdd j b)+odd D (unitOdd j b)*odd D (unitOdd i a) := by
  rw [odd_unit,odd_unit,cell_anticommutator]
  change (-Complex.I/4) • weighted (fun a b=>D.g a*D.g b) (ri (unitOdd i a) (unitOdd j b))+(1/2:ℂ) • weighted (fun i j=>D.u i*D.u j) (ad (unitOdd i a) (unitOdd j b)*Ω)=_
  rw [radial_unit];simp only [ri,unitOdd,Matrix.transpose_single,Matrix.single_mul_mul_single,one_mul,mul_one,map_neg,map_add,weighted_single]
  have e:Ω j i= -(Ω i j):=congrFun (congrFun omega_skew i) j
  have c:((Ω i j:ℝ):ℂ)=(omegaZ i j:ℂ):=by change (((omegaZ i j:ℤ):ℝ):ℂ)=_;simp
  rw [e];simp only [←Complex.coe_smul,Complex.ofReal_neg,c,neg_smul,smul_neg,smul_sub,fpair,bpair]
  split_ifs <;> simp [map_add,weighted_single,one_smul,smul_add,smul_smul] <;> module

end AdS4CFT3.OscillatorAction
#print axioms AdS4CFT3.OscillatorAction.unit_anticommutator
