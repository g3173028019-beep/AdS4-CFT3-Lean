import AdS4CFT3.MonopoleLandau
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Localized single-weight chiral Hessians on S²×S¹, at the BPS locus
D₀=0.  We take the quadratic localization complex as the physics input,
not its evaluated determinant.  The round scalar/chiral spectra are
derived from true horizontal derivatives and the unpaired power from
the full weak kernel. BZ (2015), arXiv:1504.03698 §2.2.4 and App. A. -/
noncomputable section
namespace AdS4CFT3.TwistedMonopoleHessian
open MonopoleSquare MonopoleLandau MonopoleIndex MonopoleEdgeSpan
open scoped BigOperators Matrix ComplexConjugate
/-- Scalar effective flux b=ρ(m)−r; p=b+1 for the twisted spinor. -/
def scalarNum (b:ℤ) (n:ℕ):ℝ:=(((2*(n:ℝ)+1)*b.natAbs-b)+2*n*(n+1))/2
theorem scalar_formula (b:ℤ) (n:ℕ):(num (rise b n) (fall b n):ℝ)=scalarNum b n:=by
  cases b <;>simp [num,rise,fall,scalarNum] <;>push_cast <;>ring
theorem scalar_multiplicity (b:ℤ) (n:ℕ):Module.finrank ℂ (MonopoleSquare.eig b (scalarNum b n))=2*n+b.natAbs+1:=by
  rw [←scalar_formula,←weight b n]
  have e:=exact_block (rise b n) (fall b n)
  rw [weight] at e
  rw [weight,e,rank]
  have d:=degree b n;unfold copies at d;omega
theorem nonzero_matched (p:ℤ) (n:ℕ):
    MonopoleSquare.eig (p-1) ((level p n)^2)=block (rise p n+(fall p n+1)) (row (rise p n) (fall p n+1)) ∧
    Module.finrank ℂ (MonopoleDiracSpectrum.eig p (level p n))=copies p n:=by
  refine ⟨?_,(signed_rank p n).1⟩
  have e:=exact_block (rise p n) (fall p n+1)
  rw [show (rise p n:ℤ)-(fall p n+1:ℕ)=p-1 by have h:=weight p n;omega,
      show (num (rise p n) (fall p n+1):ℝ)=(level p n)^2 by rw [square];simp [num]] at e
  exact e

def bos (h:ℂ) (v:ℝ):ℂ:=h*conj h+(v:ℂ)^2
def ferm (h:ℂ) (v:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=!![conj h,-(v:ℂ);v,h]
theorem pair_det (h:ℂ) (v:ℝ):(ferm h v).det=bos h v:=by
  rw [ferm,Matrix.det_fin_two_of,bos];ring
theorem bos_ne {h:ℂ} (v:ℝ) (hn:h≠0):bos h v≠0:=by
  unfold bos;rw [Complex.mul_conj]
  have hp:0<Complex.normSq h+v^2:=add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr hn) (sq_nonneg _)
  exact_mod_cast hp.ne'
/-- Reduced angular mode counts, with the two independent chiral zero sectors.
h is the complex circle eigenvalue. The sign of p is not discarded. -/
def bosCut (S:Finset ℕ) (p:ℤ) (R:ℝ) (h:ℂ):ℂ:=(h*conj h)^(mPlus p)*
    ∏n∈S,(bos h (level p n/R))^(copies p n)
def fermCut (S:Finset ℕ) (p:ℤ) (R:ℝ) (h:ℂ):ℂ:=(conj h)^(mPlus p)*h^(mMinus p)*
    ∏n∈S,((ferm h (level p n/R)).det)^(copies p n)
theorem cutoff_ratio (S:Finset ℕ) (p:ℤ) (R:ℝ) {h:ℂ} (hn:h≠0):
    fermCut S p R h/bosCut S p R h=h^(-p):=by
  have z:∏n∈S,(bos h (level p n/R))^(copies p n)≠0:=
    Finset.prod_ne_zero_iff.mpr (fun n _=>pow_ne_zero _ (bos_ne _ hn))
  have zz:conj h≠0:=by simpa using hn
  rw [fermCut,bosCut];simp_rw [pair_det]
  rw [mul_div_mul_right _ _ z,mul_pow]
  have hi:-(p:ℤ)=(mMinus p:ℤ)-mPlus p:=by linarith [chiral_index p]
  rw [hi,zpow_sub₀ hn,zpow_natCast,zpow_natCast];field_simp [hn,zz] <;>ring
end AdS4CFT3.TwistedMonopoleHessian
#print axioms AdS4CFT3.TwistedMonopoleHessian.nonzero_matched
#print axioms AdS4CFT3.TwistedMonopoleHessian.cutoff_ratio
