import AdS4CFT3.D4FluxActualCartanFockMismatchCount
import AdS4CFT3.D4FluxActualCartanHarmonicSpinRank

/-! # Closed genuine harmonic Weyl Cartan multiplicity by mismatch parity

The true harmonic spin rank is the sum over eight genuine
scalar components. Group that actual finite sum by the
number h of Fock bits mismatching the sign of q. The finite
Weyl count is 1,6,1 at h=0,2,4 for matching chirality, and
4,4 at h=1,3 for opposite chirality. This evaluates the
actual component rank formula as a short signed-parity
binomial combination.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanMismatchHarmonicSum
open D4FluxActualCartanFockMismatchCount (positivePattern referenceChirality mismatch baseDegree actual_shifted_minimum mismatch_bound exact_fock_mismatch)
open D4FluxActualCartanSpinScalarComponents (allOdd shiftedOrbit)
open D4FluxActualCartanScalarShellCount (admissible)
open D4FluxActualCartanHarmonicSpinRank (scalarMultiplicity harmonicMultiplicity)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000

def scalarFromMinimum (n A:ℕ):ℕ:=
  if A≤n∧(n-A)%2=0 then ((n-A)/2+2).choose 2 else 0

theorem shifted_scalar_minimum (q:Fin 4→ℤ) (Q:allOdd q) (c:Bool) (s:Ket) (n:ℕ):
    scalarMultiplicity n (shiftedOrbit q c s)=scalarFromMinimum n (baseDegree q+mismatch (positivePattern q) c s):=by
  change scalarFromMinimum n (D4FluxActualCartanOrbitalOccupations.absWeight (shiftedOrbit q c s))=_
  rw [actual_shifted_minimum q Q c s]

theorem finite_mismatch_sum (w:Fin 4→Bool) (c:Bool) (F:ℕ→ℕ):
    (∑s:Ket,F (mismatch w c s))=
      if c=referenceChirality w then F 0+6*F 2+F 4 else 4*F 1+4*F 3:=by
  let g:Ket→Fin 5:=fun s=>⟨mismatch w c s,by have H:=mismatch_bound w c s;omega⟩
  have E:∑s:Ket,F (mismatch w c s)=∑h:Fin 5,∑s∈(Finset.univ:Finset Ket).filter (fun s=>g s=h),F h.val:=by
    exact (Finset.sum_fiberwise' Finset.univ g (fun h=>F h.val)).symm
  rw [E]
  have W(h:Fin 5):
      (∑s∈(Finset.univ:Finset Ket).filter (fun s=>g s=h),F h.val)=
        ((Finset.univ:Finset Ket).filter (fun s=>mismatch w c s=h.val)).card*F h.val:=by
    rw [Finset.sum_const,nsmul_eq_mul]
    congr 1
  simp only [W,exact_fock_mismatch]
  by_cases C:c=referenceChirality w
  · simp [C,Fin.sum_univ_succ,show (4:ℕ).choose 2=6 by decide,add_assoc]
  · simp [C,Fin.sum_univ_succ]

def harmonicFromMinimum (n A:ℕ) (matching:Bool):ℕ:=
  if matching then scalarFromMinimum n A+6*scalarFromMinimum n (A+2)+scalarFromMinimum n (A+4)
  else 4*scalarFromMinimum n (A+1)+4*scalarFromMinimum n (A+3)

theorem exact_harmonic_minimum (q:Fin 4→ℤ) (Q:allOdd q) (c:Bool) (n:ℕ):
    harmonicMultiplicity c n q=harmonicFromMinimum n (baseDegree q)
      (decide (c=referenceChirality (positivePattern q))):=by
  rw [harmonicMultiplicity,if_pos Q]
  simp only [shifted_scalar_minimum q Q c]
  rw [finite_mismatch_sum (positivePattern q) c (fun h=>scalarFromMinimum n (baseDegree q+h))]
  unfold harmonicFromMinimum
  by_cases C:c=referenceChirality (positivePattern q) <;>simp [C]

end D4FluxActualCartanMismatchHarmonicSum
#print axioms AdS4CFT3.D4FluxActualCartanMismatchHarmonicSum.exact_harmonic_minimum
