import AdS4CFT3.D4VacuumCSTransgression
import AdS4CFT3.D4FluxTwoOccupiedGauge
import Mathlib.Data.Matrix.Basis

/-! # A physical nonabelian triangle vertex of the two occupied-node vectors

Use three anti-Hermitian color links on three independent components
of a local spacetime coframe. Unlike a cyclic product of three
unconstrained complex matrix units, this evaluates the real gauge
potential and includes its reversed orientation. The opposite ABJM
Chern--Simons levels then fix the coefficient for each choice of the
diagonalized vector branch on each link. This local vertex in the
action is off shell; a three-harmonic on-shell amplitude is different. -/
noncomputable section
namespace AdS4CFT3.D4FluxCSColorTriangle
open Matrix Complex
open ABJM (ColorMatrix)
open D4VacuumCSTransgression (One cubicCS cs triple alternating)
open D4FluxTwoOccupiedGauge (Pair boost)
def link {N:ℕ} (i j:Fin N) (x:ℂ):ColorMatrix N:=single i j x-single j i (star x)
theorem real_link {N:ℕ} (i j:Fin N) (x:ℂ):star (link i j x)= -link i j x := by
  simp [link,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_single]
/-- Closed oriented trace and its opposite use Hermitian-conjugate
    edge amplitudes, not two independently specifiable orientations. -/
theorem words {N:ℕ} {i j k:Fin N} (ij:i≠j) (jk:j≠k) (ik:i≠k) (x y z:ℂ):
    triple (link i j x) (link j k y) (link i k z)= -(x*y*star z) ∧
    triple (link i j x) (link i k z) (link j k y)= star x*star y*z := by
  constructor <;>
    simp [triple,link,sub_mul,mul_sub,ij,jk,ik,Ne.symm ij,Ne.symm jk,Ne.symm ik] <;>ring
def gauge {N:ℕ} (i j k:Fin N) (x y z:ℂ):One N:=![link i j x,link j k y,link i k z]
def oriented (x y z:ℂ):ℂ:=x*y*star z+star x*star y*z
theorem twice_real (x y z:ℂ):oriented x y z=2*((x*y*star z).re:ℂ) := by
  have h:=Complex.add_conj (x*y*star z)
  simpa [oriented,Complex.star_def,Complex.ofReal_mul,mul_comm,mul_left_comm,mul_assoc] using h
theorem density {N:ℕ} {i j k:Fin N} (ij:i≠j) (jk:j≠k) (ik:i≠k) (x y z:ℂ):
    (2/3:ℂ)*cubicCS (gauge i j k x y z)= -2*oriented x y z := by
  have t:=words ij jk ik x y z
  rw [D4VacuumCSTransgression.cubic_single,D4VacuumCSTransgression.alt_words]
  change (2/3:ℂ)*(3*(triple (link i j x) (link j k y) (link i k z)-
    triple (link i j x) (link i k z) (link j k y)))=_
  rw [t.1,t.2];unfold oriented;ring
inductive Branch | plus | minus deriving DecidableEq
def polarized (s:Branch) (x:ℂ):Pair:=match s with | .plus=>(x,0) | .minus=>(0,x)
def left (a b:ℝ) (s:Branch):ℝ:=match s with | .plus=>a | .minus=>b
def right (a b:ℝ) (s:Branch):ℝ:=match s with | .plus=>b | .minus=>a
theorem split (a b:ℝ) (s:Branch) (x:ℂ):boost a b (polarized s x)=
    ((left a b s:ℂ)*x,(right a b s:ℂ)*x) := by cases s <;>simp [left,right,polarized,boost]
def coefficient (a b c:ℝ) (s t u:Branch):ℝ:=
  left a b s*left b c t*left a c u-right a b s*right b c t*right a c u
def vertex {N:ℕ} (i j k:Fin N) (a b c:ℝ) (s t u:Branch) (x y z:ℂ):ℂ:=
  let R:=boost a b (polarized s x)
  let S:=boost b c (polarized t y)
  let T:=boost a c (polarized u z)
  (2/3:ℂ)*(cubicCS (gauge i j k R.1 S.1 T.1)-cubicCS (gauge i j k R.2 S.2 T.2))
theorem polarized_cs {N:ℕ} {i j k:Fin N} (ij:i≠j) (jk:j≠k) (ik:i≠k)
    (a b c:ℝ) (s t u:Branch) (x y z:ℂ):
    vertex i j k a b c s t u x y z= -2*(coefficient a b c s t u:ℂ)*oriented x y z := by
  unfold vertex;rw [split,split,split,mul_sub,density ij jk ik,density ij jk ik]
  simp only [coefficient,oriented,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_sub,Complex.ofReal_mul];ring
open Branch
theorem six_nontrivial (a b c:ℝ) :
    coefficient a b c plus plus plus=b*(a^2-c^2) ∧
    coefficient a b c plus minus plus=c*(a^2-b^2) ∧
    coefficient a b c minus plus plus=a*(b^2-c^2) ∧
    coefficient a b c minus minus minus= -b*(a^2-c^2) ∧
    coefficient a b c minus plus minus= -c*(a^2-b^2) ∧
    coefficient a b c plus minus minus= -a*(b^2-c^2) := by
  simp only [coefficient,left,right];exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩
theorem zeros {a b c:ℝ} (h:a>b) (g:b>c) (f:c>0) (s t u:Branch):
    coefficient a b c s t u=0 ↔ s=t ∧ t≠u := by
  have ab:a^2-b^2>0:=by nlinarith
  have ac:a^2-c^2>0:=by nlinarith
  have bc:b^2-c^2>0:=by nlinarith
  have ap:a>0:=by linarith
  have bp:b>0:=by linarith
  obtain ⟨A,B,C,D,E,F⟩:=six_nontrivial a b c
  have z₁:coefficient a b c plus plus minus=0:=by unfold coefficient;dsimp [left,right];ring
  have z₂:coefficient a b c minus minus plus=0:=by unfold coefficient;dsimp [left,right];ring
  cases s <;>cases t <;>cases u <;>
    simp [A,B,C,D,E,F,z₁,z₂,ne_of_gt ap,ne_of_gt bp,ne_of_gt f,ne_of_gt ab,ne_of_gt bc,ne_of_gt ac]

end AdS4CFT3.D4FluxCSColorTriangle
#print axioms AdS4CFT3.D4FluxCSColorTriangle.polarized_cs
#print axioms AdS4CFT3.D4FluxCSColorTriangle.zeros
