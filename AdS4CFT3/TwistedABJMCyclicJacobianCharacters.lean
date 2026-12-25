import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic
/-! # Exact character decomposition of a finite cyclic tangent matrix
The cover tangent entries may be completely different on different
sheets and may have either sign. Only translation in the sheet label
is used. An actual Vandermonde change of basis is nonsingular, so a
zero of any transverse mode kills the original determinant. Nothing
is divided by a transverse determinant. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Matrix Complex
variable {d:ℕ}[NeZero d]{ω:ℂ}{J:Type*}[Fintype J]

def charValue (ω:ℂ)(s n:Fin d):ℂ:=(ω^s.val)^n.val

theorem char_adds (h:IsPrimitiveRoot ω d)(s t n:Fin d):
    charValue ω (s+t) n=charValue ω s n*charValue ω t n:=by
  have e(k:ℕ):ω^(k%d)=ω^k:=by rw [h.eq_orderOf,pow_mod_orderOf]
  simp only [charValue,Fin.val_add,e,pow_add,mul_pow]

def cyclicTangent (B:Fin d→Matrix J J ℂ):Matrix (J×Fin d) (J×Fin d) ℂ:=
  Matrix.of fun p q=>B (q.2-p.2) p.1 q.1
def characterMode (ω:ℂ)(B:Fin d→Matrix J J ℂ)(n:Fin d):Matrix J J ℂ:=
  Matrix.of fun i j=>∑s:Fin d,B s i j*charValue ω s n
def colorFourier (ω:ℂ)(J:Type*)[Fintype J]:Matrix (J×Fin d) (J×Fin d) ℂ:=
  Matrix.of fun p q=>if p.1=q.1 then charValue ω p.2 q.2 else 0

theorem mode_convolution (h:IsPrimitiveRoot ω d)(a:Fin d→ℂ)(s n:Fin d):
    (∑t:Fin d,a (t-s)*charValue ω t n)=charValue ω s n*∑t:Fin d,a t*charValue ω t n:=by
  let f(t:Fin d):ℂ:=a (t-s)*charValue ω t n
  have e:=Equiv.sum_comp (Equiv.addLeft s) f
  change (∑t:Fin d,a (s+t-s)*charValue ω (s+t) n)=_ at e
  change (∑t:Fin d,f t)=_
  rw [←e,Finset.mul_sum];apply sum_congr rfl;intro t _
  rw [add_sub_cancel_left,char_adds h];ring

theorem left_fourier_entries (B:Fin d→Matrix J J ℂ)(i j:J)(s n:Fin d):
    (cyclicTangent B*colorFourier (d:=d) ω J) (i,s) (j,n)=∑t:Fin d,B (t-s) i j*charValue ω t n:=by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single j]
  · simp [cyclicTangent,colorFourier]
  · intro z _ ne;apply sum_eq_zero;intro t _;simp [colorFourier,ne]
  · simp

theorem right_fourier_entries (B:Fin d→Matrix J J ℂ)(i j:J)(s n:Fin d):
    (colorFourier (d:=d) ω J*Matrix.blockDiagonal (characterMode ω B)) (i,s) (j,n)=
      charValue ω s n*∑t:Fin d,B t i j*charValue ω t n:=by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single i]
  · rw [sum_eq_single n]
    · simp [colorFourier,Matrix.blockDiagonal_apply,characterMode]
    · intro t _ ne;simp [Matrix.blockDiagonal_apply,ne]
    · simp
  · intro z _ ne;apply sum_eq_zero;intro t _;simp [colorFourier,Ne.symm ne]
  · simp

theorem Fourier_intertwines_actual_matrix (h:IsPrimitiveRoot ω d)(B:Fin d→Matrix J J ℂ):
    cyclicTangent B*colorFourier (d:=d) ω J=colorFourier (d:=d) ω J*Matrix.blockDiagonal (characterMode ω B):=by
  ext i j;rcases i with ⟨i,s⟩;rcases j with ⟨j,n⟩;rw [left_fourier_entries,right_fourier_entries]
  exact mode_convolution h (fun t=>B t i j) s n

theorem Fourier_det_nz (h:IsPrimitiveRoot ω d):(colorFourier (d:=d) ω J).det≠0:=by
  let F:=Matrix.vandermonde (R:=ℂ) (fun s:Fin d=>ω^s.val)
  let e:=Equiv.prodComm J (Fin d)
  have eq:colorFourier (d:=d) ω J=(Matrix.blockDiagonal (fun _:J=>F)).submatrix e e:=by
    ext p q;simp only [colorFourier,Matrix.of_apply,Matrix.submatrix_apply,Matrix.blockDiagonal_apply,
      e,Equiv.prodComm_apply,F,Matrix.vandermonde_apply,charValue]
    rfl
  rw [eq,Matrix.det_submatrix_equiv_self,Matrix.det_blockDiagonal]
  apply Finset.prod_ne_zero_iff.mpr;intro i _
  apply Matrix.det_vandermonde_ne_zero_iff.mpr;intro a b eq
  exact Fin.ext (h.pow_inj a.isLt b.isLt eq)

theorem entire_character_determinant (h:IsPrimitiveRoot ω d)(B:Fin d→Matrix J J ℂ):
    (cyclicTangent B).det=∏n:Fin d,(characterMode ω B n).det:=by
  have e:=congrArg Matrix.det (Fourier_intertwines_actual_matrix h B)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_blockDiagonal,mul_comm (colorFourier (d:=d) ω J).det] at e
  exact (mul_left_inj' (Fourier_det_nz h)).mp e

theorem transverse_zero_is_genuine (h:IsPrimitiveRoot ω d)(B:Fin d→Matrix J J ℂ):
    (cyclicTangent B).det≠0↔∀n:Fin d,(characterMode ω B n).det≠0:=by
  simp only [entire_character_determinant h,Finset.prod_ne_zero_iff,mem_univ,true_implies]

#print axioms Fourier_intertwines_actual_matrix
#print axioms entire_character_determinant
end AdS4CFT3.Twisted.CyclicSector
