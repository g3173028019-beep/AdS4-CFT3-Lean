import AdS4CFT3.D4FluxHalfBPSCurrentStressDictionary
import AdS4CFT3.D4FluxTopologicalCurrentExchange

/-! # Energy versus integer magnetic charge in the *unit-normalized* scalar OPE

In the ordinary polarized BPS sector use the absolute graviphoton
coefficient from mixed metric/flux reduction and the standard Einstein
stress coefficient 3L²/(π³G). These give C_T=(3k²/2) C_J at tree
level in the stated separated-point conventions. Combining both genuine
finite-sphere Ward integrals with the finite-rank BPS energy relation
gives 3λ_J²=8λ_T², including the uncharged vacuum. The numbers refer
to the specified vector and tensor structures and do not identify the
operators or the two superconformal multiplets. -/
noncomputable section
namespace AdS4CFT3.D4FluxProtectedCurrentStressExchange
open Real Gravity
open D4FluxHopfCurrentNormalization (CJ totalInv)
open D4FluxTopologicalCurrentExchange (normalized)
open D4FluxHalfBPSFermiSea (GNO boxes fill delta RCharge)
open D4FluxHalfBPSCurrentStressDictionary (ChargeWard DilationWard)
def CT (L G:ℝ):ℝ:=3*L^2/(π^3*G)
theorem relative (R G:ℝ) (k:ℕ) (K:0<k):
    CT (R/2) G=(3*(k:ℝ)^2/2)*CJ (totalInv G R k) :=by
  rw [CT,CJ,D4FluxHopfCurrentNormalization.total]
  have kn:(k:ℝ)≠0:=by positivity
  by_cases g:G=0
  · simp [g]
  · field_simp [pi_ne_zero,kn,g] <;>ring
theorem absolute {k N:ℕ} {R ell:ℝ} (K:0<k) (U:0<R) (E:0<ell)
    (F:(6/R)*(R^7*unitLensVolume k)=(2*π*ell)^6*N):
    CT (R/2) (reducedNewton ell R k)=2*sqrt (2*(k:ℝ)*(N:ℝ)^3)/π^3 :=by
  rw [relative _ _ k K,(D4FluxHopfCurrentNormalization.two_point K U E F).1]
  have h:(k:ℝ)≠0:=by positivity
  field_simp [pi_ne_zero,h] <;>ring
theorem stress_squared (Δ a C T:ℝ) (c:0<C) (t:0<T) (H:a= -3*Δ*C/(8*π)):
    normalized a C T^2=9*Δ^2/(64*π^2*T) :=by
  rw [H,normalized,div_pow,mul_pow,sq_sqrt t.le];field_simp [c.ne',t.ne',pi_ne_zero] <;>ring
theorem common_normalization {k:ℕ} (K:0<k) (R G j a C:ℝ) (U:0<R) (P:0<G) (S:0<C)
    (W:a= -3*(k:ℝ)*j/4):
    3*normalized j C (CJ (totalInv G R k))^2=8*normalized a C (CT (R/2) G)^2 :=by
  let J:=CJ (totalInv G R k);let T:=CT (R/2) G
  have h:0<J:=by
    unfold J CJ;rw [D4FluxHopfCurrentNormalization.total];positivity
  have e:T=(3*(k:ℝ)^2/2)*J:=relative R G k K
  have t:0<T:=by rw [e];positivity
  change 3*normalized j C J^2=8*normalized a C T^2
  simp only [normalized,div_pow,mul_pow,sq_sqrt h.le,sq_sqrt t.le]
  rw [W,e];have kn:(k:ℝ)≠0:=by positivity
  field_simp [h.ne',S.ne',kn];ring
/-- This is a conditional statement only in the ordinary AdS/CFT
dictionary sense: the measured boundary amplitudes obey conservation
and the finite-rank polarized state has the already computed dimension. -/
theorem finite_rank {rank:ℕ} (k:ℕ) [NeZero k] (m:GNO rank) (R G d r j a C:ℝ)
    (U:0<R) (P:0<G) (S:0<C) (small:0<r) (inside:r<d)
    (J:ChargeWard d r (delta k (fill m)) j C
      (D4FluxTopologicalCurrentDictionary.unitCharge k (RCharge k m):ℝ))
    (T:DilationWard d r (delta k (fill m)) a C):
    3*normalized j C (CJ (totalInv G R k))^2=8*normalized a C (CT (R/2) G)^2 :=by
  have h:=(D4FluxHalfBPSCurrentStressDictionary.finite_rank k m d r j a C small inside).mp ⟨J,T⟩
  exact common_normalization (NeZero.pos k) R G j a C U P S h.2
end AdS4CFT3.D4FluxProtectedCurrentStressExchange
#print axioms AdS4CFT3.D4FluxProtectedCurrentStressExchange.finite_rank
