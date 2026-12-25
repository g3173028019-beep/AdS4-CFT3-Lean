import AdS4CFT3.CP2FormComplete
import AdS4CFT3.D4GaugeModes
import AdS4CFT3.DibaryonNormalSpectrum
/-! Unrefined positive-frequency single-particle shell counts for the
leading D4 probe on CP². The gauge Gauss law and helicity splitting are
included, as are the three AdS polarizations and the two real fields of
the internal normal line. Collective zero modes are excluded (not
counted as oscillators); no claim about fermions or finite-N shortening. -/
noncomputable section
namespace AdS4CFT3.D4BosonicCharacter
open CP2FormBand
def sdim (m:ℕ):ℕ:=Module.finrank ℂ (H m m)
def pdim (j:ℕ):ℕ:=Module.finrank ℂ (H j (j+3))
def photon:ℕ→ℕ
| 0=>0
| 1=>0
| 2=>sdim 1+pdim 0
| j+3=>sdim (j+2)+pdim (j+1)+pdim j
theorem photon_count (j:ℕ):photon (j+2)=3*(j+1)*(j+2)*(j+3):=by
 cases j with
 | zero=>have D:=CP2FormCount.primitive 0
         rw [show photon 2=sdim 1+pdim 0 by rfl,sdim,CP2FormCount.neutral,pdim];omega
 | succ n=>
  change sdim (n+2)+pdim (n+1)+pdim n=_
  rw [sdim,CP2FormCount.neutral]
  have A:=CP2FormCount.primitive n;have B:=CP2FormCount.primitive (n+1)
  unfold pdim
  nlinarith only [A,B]
def ndim (j:ℕ):ℕ:=ProjectiveSectionBasis.mult 2 1 j
def internal:ℕ→ℕ
| 0=>0
| 1=>ndim 1
| 2=>ndim 2
| j+3=>ndim (j+3)+ndim j
theorem internal_count (m:ℕ):internal (m+1)=2*(m+1)^3+13*(m+1):=by
 rcases m with _|m
 · change ndim 1=15
   have H:=DibaryonNormalSpectrum.dimension 1;change 2*ndim 1=30 at H;omega
 rcases m with _|j
 · change ndim 2=42
   have H:=DibaryonNormalSpectrum.dimension 2;change 2*ndim 2=84 at H;omega
 · change ndim (j+3)+ndim j=_
   have D:=DibaryonNormalSpectrum.dimension (j+3);have E:=DibaryonNormalSpectrum.dimension j
   unfold ndim;nlinarith only [D,E]
def positive:ℕ→ℕ
| 0=>0
| m+1=>3*(m+1)^3+internal (m+1)+photon (m+1)
theorem bosons (m:ℕ):positive (m+1)=(m+1)*(8*(m+1)^2+10):=by
 rw [positive,internal_count];cases m with
 | zero=>decide
 | succ j=>rw [show j+1+1=j+2 by omega,photon_count];ring
theorem choose3 (n:ℕ):6*((n+3).choose 3)=(n+1)*(n+2)*(n+3):=by
 have H:=Nat.ascFactorial_eq_factorial_mul_choose n 3
 simpa [Nat.ascFactorial,Nat.factorial,mul_assoc,mul_comm,mul_left_comm] using H.symm
theorem photon_character {x:ℂ} (hx:‖x‖<1):
 HasSum (fun n:ℕ=>(photon (n+2):ℂ)*x^(n+2)) (18*x^2/(1-x)^4):=by
 have H:HasSum (fun n:ℕ=>((n+3).choose 3:ℂ)*x^n) (1/(1-x)^4):=hasSum_choose_mul_geometric_of_norm_lt_one 3 hx
 convert H.mul_left (18*x^2) using 1
 · funext n;rw [photon_count,pow_add]
   have S:=congrArg (fun q:ℕ=>(q:ℂ)) (choose3 n);push_cast at S ⊢
   linear_combination -3*x^2*x^n*S
 · ring
end AdS4CFT3.D4BosonicCharacter
#print axioms AdS4CFT3.D4BosonicCharacter.photon_character
#print axioms AdS4CFT3.D4BosonicCharacter.bosons
