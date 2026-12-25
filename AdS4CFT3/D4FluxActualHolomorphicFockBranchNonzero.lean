import AdS4CFT3.D4FluxActualHolomorphicFockPhysicalFischer
import AdS4CFT3.D4FluxActualHighestSpinHopfEdge

/-! # Exact nonvanishing of each physical complex polarized branch

The proved Haar fractions complement one another. Since active
occupation A is between zero and total holomorphic degree N, the
negative ordinary branch of every nonzero literal holomorphic
scalar × pure ket is always nonzero; the normal positive branch
is nonzero exactly when A>0. The actual geometric lens condition
selects the input and both branch maps together. The completely
occupied ket annihilates every positive null direction, whereas
the empty ket activates every one. These are genuine exact
polarization-specific physical angular selection statements.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHolomorphicFockBranchNonzero
open D4FluxActualHolomorphicFockPhysicalFischer (harmonicSource continuousHaar_pair genuine_lens_split_norm)
open D4FluxActualHolomorphicPureFockFischerNorm (whole whole_norm ratio)
open D4FluxActualPureFockDiagonalSlashGradient (activeDegree active_le_degree)
open D4FluxActualPureFockDiracSelection (enabled)
open D4FluxActualHighestSpinHopfEdge (topKet top_enabled)
open D4FluxActualHolomorphicNullDerivativeNorm (negative_exponent_zero)
open D4FluxActualHolomorphicHaarGram (probability_angular_gram angular_diagonal moment_pos)
open D4FluxActualHaarCoordinateGram (area)
open D4FluxActualScalarNullBidegreeCount (split)
open D4FluxActualNullCoframeTransform (positive)
open D4FluxActualOrdinaryHaarRankFromFischer (continuousHaar)
open D4FluxActualOrdinaryHaarDeckRank (positiveDeckRep negativeDeckRep)
open D4FluxActualMonogenicDeckFischerRank (upperProject lowerProject)
open D4FluxActualFermionCentralCharacter (fockWeight)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open D4FluxEightCliffordChiralRealization (Ket)
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000

abbrev Ex:=Axis→₀ℕ

theorem ordinary_input_Haar_nonzero (b:Bool) (s:Ket) (e:Ex) (H:(split e).2=0):
    inner ℂ (continuousHaar (whole b s e)) (continuousHaar (whole b s e))≠0:=by
  rw [continuousHaar_pair,whole_norm b s e H]
  intro Z
  have E:=probability_angular_gram (split e).1 (split e).1
  rw [if_pos rfl,angular_diagonal,Z,zero_div] at E
  have N:(D4FluxActualHolomorphicHaarGram.moment (split e).1:ℂ)≠0:=by
    exact_mod_cast (moment_pos (split e).1).ne'
  exact N E.symm

theorem ratio_zero_iff (b:Bool) (s:Ket) (e:Ex):
    ratio b s e=0↔activeDegree b s e=0:=by
  unfold ratio
  have NZ:(e.degree:ℂ)+3≠0:=by exact_mod_cast (by omega:e.degree+3≠0)
  rw [div_eq_zero_iff,or_iff_left NZ,Nat.cast_eq_zero]

theorem ratio_ne_one (b:Bool) (s:Ket) (e:Ex):ratio b s e≠1:=by
  intro H
  have NZ:(e.degree:ℂ)+3≠0:=by exact_mod_cast (by omega:e.degree+3≠0)
  have W:((activeDegree b s e:ℂ))=(1:ℂ)*((e.degree:ℂ)+3):=
    (div_eq_iff NZ).mp H
  rw [one_mul] at W
  have D:activeDegree b s e=e.degree+3:=by exact_mod_cast W
  have E:=active_le_degree b s e
  omega

theorem positive_zero_exact (b:Bool) (s:Ket) (e:Ex) (n k:ℕ)
    (hk:0<k) (m:ℤ) (H:(split e).2=0) (N:e.degree=n+1)
    (Q:(k:ℤ)∣(e.degree:ℤ)+fockWeight b s-m):
    positiveDeckRep b n k m (lowerProject b n k hk m (harmonicSource b s e n k hk m H N Q))=0↔
      activeDegree b s e=0:=by
  let z:=harmonicSource b s e n k hk m H N Q
  let v:=positiveDeckRep b n k m (lowerProject b n k hk m z)
  change v=0↔_
  have E:=genuine_lens_split_norm b s e n k hk m H N Q
  have T:inner ℂ v v=ratio b s e*inner ℂ
      (continuousHaar (whole b s e)) (continuousHaar (whole b s e)):=E.1
  constructor
  · intro F
    rw [F,inner_zero_left] at T
    exact (ratio_zero_iff b s e).mp ((mul_eq_zero.mp T.symm).resolve_right (ordinary_input_Haar_nonzero b s e H))
  · intro F
    rw [(ratio_zero_iff b s e).mpr F,zero_mul] at T
    exact inner_self_eq_zero.mp T

theorem negative_always_nonzero (b:Bool) (s:Ket) (e:Ex) (n k:ℕ)
    (hk:0<k) (m:ℤ) (H:(split e).2=0) (N:e.degree=n+1)
    (Q:(k:ℤ)∣(e.degree:ℤ)+fockWeight b s-m):
    negativeDeckRep b (n+1) k m (upperProject b n k hk m (harmonicSource b s e n k hk m H N Q))≠0:=by
  let z:=harmonicSource b s e n k hk m H N Q
  let u:=negativeDeckRep b (n+1) k m (upperProject b n k hk m z)
  change u≠0
  intro F
  have E:=genuine_lens_split_norm b s e n k hk m H N Q
  have T:inner ℂ u u=(1-ratio b s e)*inner ℂ
      (continuousHaar (whole b s e)) (continuousHaar (whole b s e)):=E.2.1
  rw [F,inner_zero_left] at T
  have Z:1-ratio b s e=0:=(mul_eq_zero.mp T.symm).resolve_right (ordinary_input_Haar_nonzero b s e H)
  exact ratio_ne_one b s e (sub_eq_zero.mp Z).symm

theorem full_ket_active_zero (e:Ex) (H:(split e).2=0):activeDegree false topKet e=0:=by
  unfold activeDegree
  apply Finset.sum_eq_zero
  intro i _
  by_cases E:enabled false topKet i=true
  · rw [if_pos E]
    exact negative_exponent_zero e H i ((top_enabled i).mp E)
  · simp [E]

theorem empty_ket_positive : ∀i:Axis,enabled false (0:Ket) i=true↔positive i=true:=by decide

theorem empty_ket_active_all (e:Ex) (H:(split e).2=0):activeDegree false (0:Ket) e=e.degree:=by
  rw [activeDegree,Finsupp.degree_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases E:enabled false (0:Ket) i=true
  · rw [if_pos E]
  · rw [if_neg E]
    exact (negative_exponent_zero e H i (Bool.eq_false_iff.mpr (fun J=>E ((empty_ket_positive i).mpr J)))).symm

end D4FluxActualHolomorphicFockBranchNonzero
#print axioms AdS4CFT3.D4FluxActualHolomorphicFockBranchNonzero.positive_zero_exact
#print axioms AdS4CFT3.D4FluxActualHolomorphicFockBranchNonzero.negative_always_nonzero
