import AdS4CFT3.MellinInversionTower
/-! # Infinite protected (A,+) one-loop tower from the R|R⁴ cut
The physical source and all kernel normalizations are fixed independently of any
OPE values. Above the Regge threshold the answer is an exact pair of rational
numbers for every even ℓ≥4, not an interpolation through selected spins. -/
namespace AdS4CFT3.MellinProtectedTower
open Real MeasureTheory MellinInversionZeta MellinInversionTower MellinTwistFourOPE
open MellinInversionIntegral (p q)
open MellinProtectedLoop (scale)
noncomputable section
def pref (n:ℕ):ℚ:=196608*(2*(n:ℚ)+1)*n.factorial*(2*n+1).factorial/
  (4^(n+2)*hf n*hf (n+1)^2)
/-- Normalization of Caron–Huot inversion in this protected channel, n=ℓ+2. -/
def invNorm (n:ℕ):ℝ:=12*(2*(n:ℝ)+1)*Gamma ((n:ℝ)+1)^4/
  (Gamma ((n:ℝ)+1/2)^2*Gamma (((n+1:ℕ):ℝ)+1/2)^2)
/-- Lightcone block normalization times the Euler integral normalization. -/
def kerNorm (n:ℕ):ℝ:=Gamma ((n:ℝ)+1/2)/(4^(n+2)*sqrt π*n.factorial)*
  (Gamma (((2*n+1:ℕ):ℝ)+1)/Gamma ((n:ℝ)+1)^2)
theorem hf_pos (n:ℕ):0<(hf n:ℝ):=by unfold hf;push_cast;positivity
theorem norm (n:ℕ):16384*invNorm n*kerNorm n=(pref n:ℝ)/π^2:=by
  unfold invNorm kerNorm pref
  rw [Gamma_nat_eq_factorial n,Gamma_nat_eq_factorial (2*n+1),halfG n,halfG (n+1)]
  push_cast
  have ss:=sq_sqrt pi_nonneg;have sp:=sqrt_pos.mpr pi_pos
  generalize ev:sqrt π=y at ss sp ⊢
  rw [←ss];field_simp [sp.ne',(hf_pos n).ne',(hf_pos (n+1)).ne',Nat.factorial_ne_zero]
  <;>ring
/-- The normalized protected integral, with a signed or scaled physical crossed cut. -/
def invert (n:ℕ)(D:ℝ→ℝ):ℝ:=invNorm n*∫z,(kerNorm n*block n z)/z*D z ∂mu
theorem measure {d n:ℕ}(p q:Fin d→ℚ)(hn:d<n)(D:ℝ→ℝ)
    (hD:∀x,0<x→D (MellinInversionCrossed.zz x)=cut p q x):
    invert n (fun z=>16384*scale*D z)=scale*(((pref n*aa n p q:ℚ):ℝ)/π^2+((pref n*bb n q:ℚ):ℝ)):=by
  have lin (z:ℝ):kerNorm n*block n z/z*(16384*scale*D z)=(kerNorm n*16384*scale)*(block n z/z*D z):=by ring
  unfold invert;simp_rw [lin];rw [integral_const_mul,physical p q hn D hD]
  rw [show invNorm n*(kerNorm n*16384*scale*((aa n p q:ℝ)+(bb n q:ℝ)*π^2))=
      (16384*invNorm n*kerNorm n)*((aa n p q:ℝ)+(bb n q:ℝ)*π^2)*scale by ring,norm]
  push_cast;field_simp [pi_ne_zero] <;>ring
def A (j:ℕ):ℚ:=pref (j+2)*aa (j+2) p q
def B (j:ℕ):ℚ:=pref (j+2)*bb (j+2) q
def OPE (j:ℕ):ℝ:=invert (j+2) MellinProtectedLoop.crossedDD
theorem all_spins (j:ℕ)(hj:4≤j):OPE j=scale*((A j:ℝ)/π^2+(B j:ℝ)):=by
  apply measure (n:=j+2) p q (by omega) MellinInversionCrossed.crossed
  intro x hx;exact MellinInversionCrossed.cut_eq hx
set_option maxRecDepth 32000 in
set_option maxHeartbeats 10000000 in
theorem first_three:A 4=22291954008064/4357815 ∧ B 4=1561306511441920/6298655363 ∧
    A 6=134548337402576896/91307341125 ∧ B 6=4503599627370496/70838914575 ∧
    A 8=627660909829603459072/776192885292825 ∧ B 8=28094823569823874678784/926148283850061415:=by decide +kernel
#print axioms all_spins
#print axioms first_three
end
end AdS4CFT3.MellinProtectedTower
