import AdS4CFT3.D4FluxActualHolomorphicPureFockFischerNorm

/-! # Exact neutral Killing-polarization Haar average

For the six actual neutral even-Weyl occupation kets (the standard
nontrivial-lens Killing polarizations), every complex null axis is
Clifford-active for exactly three of the six kets. The total active
occupation summed over these kets is therefore exactly three times
the scalar degree. Applying the genuine polarization-specific
complex holomorphic Fischer fractions proves that the collective
mean positive fraction is N/(2N+6). This is a consequence of the
actual complex selection and actual neutral Fock states, not a
real-gradient formula applied to an individual charged mode.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualNeutralKillingPolarizationAverage
open D4FluxActualHolomorphicPureFockFischerNorm (whole positive ratio whole_norm actual_positive_norm)
open D4FluxActualPureFockDiagonalSlashGradient (activeDegree)
open D4FluxActualPureFockDiracSelection (enabled)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxActualScalarNullBidegreeCount (split)
open D4FluxActualComplexRadiusMomentRecurrence (radialMoment)
open D4FluxActualRealScalarSpinGradientNorm (fieldPair)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
set_option backward.isDefEq.respectTransparency false

def neutralKets:Finset Ket:=Finset.univ.filter (fun s=>fockWeight false s=0)
theorem neutral_card:neutralKets.card=6:=by decide
theorem exact_active_count:∀i:Axis,
    (∑s∈neutralKets,if enabled false s i=true then (1:ℕ) else 0)=3:=by decide

theorem sum_active_occupation (e:Axis→₀ℕ):
    (∑s∈neutralKets,activeDegree false s e)=3*e.degree:=by
  unfold activeDegree
  rw [Finset.sum_comm, Finsupp.degree_eq_sum]
  calc
    _=∑i:Axis,e i*(∑s∈neutralKets,if enabled false s i=true then (1:ℕ) else 0):=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      by_cases H:enabled false s i=true <;>simp [H]
    _=_:=by
      simp only [exact_active_count,Finset.sum_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact mul_comm _ _

theorem sum_input_norm (e:Axis→₀ℕ) (H:(split e).2=0):
    (∑s∈neutralKets,fieldPair (whole false s e) (whole false s e))=
      6*radialMoment (split e).1:=by
  simp only [whole_norm false _ e H,Finset.sum_const,neutral_card,nsmul_eq_mul]
  norm_num

theorem sum_positive_norm (e:Axis→₀ℕ) (n:ℕ) (H:(split e).2=0) (E:e.degree=n+1):
    (∑s∈neutralKets,fieldPair (positive false s e n) (positive false s e n))=
      (3*(e.degree:ℂ)/((e.degree:ℂ)+3))*radialMoment (split e).1:=by
  calc
    _=∑s∈neutralKets,(activeDegree false s e:ℂ)/((e.degree:ℂ)+3)*radialMoment (split e).1:=by
      apply Finset.sum_congr rfl
      intro s _
      rw [actual_positive_norm false s e n H E,ratio,whole_norm false s e H]
    _=_:=by
      rw [←Finset.sum_mul,←Finset.sum_div,←Nat.cast_sum,sum_active_occupation]
      push_cast
      ring

theorem genuine_neutral_averaged_fraction (e:Axis→₀ℕ) (n:ℕ)
    (H:(split e).2=0) (E:e.degree=n+1):
    (∑s∈neutralKets,fieldPair (positive false s e n) (positive false s e n))=
      ((e.degree:ℂ)/(2*((e.degree:ℂ)+3)))*
        (∑s∈neutralKets,fieldPair (whole false s e) (whole false s e)):=by
  rw [sum_positive_norm e n H E,sum_input_norm e H]
  have NZ:(e.degree:ℂ)+3≠0:=by exact_mod_cast (by omega:e.degree+3≠0)
  field_simp [NZ] <;>ring

end D4FluxActualNeutralKillingPolarizationAverage
#print axioms AdS4CFT3.D4FluxActualNeutralKillingPolarizationAverage.genuine_neutral_averaged_fraction
