import AdS4CFT3.MellinAllBPSOriginalMRVQuadratic
import AdS4CFT3.MellinAllChargeMRVPositiveJacobi
/-!
# Absolute scalar multiplying both physical MRV zeros

The phase of each allowed KK supermultiplet's signed angular
projection cancels its original cubic phase. Its remaining
normalization is explicit for all radial m. The first pole has
strictly positive prefactor for every N>0; radial gate signs
beyond this first pole remain meaningful and are not discarded.
-/
namespace AdS4CFT3.MellinAllBPSMRVAbsoluteHead
open Real Finset
open MellinAllBPSExchangeSupport (Weights transmits high gap gate)
open MellinAllBPSExchangeResidue (kt ku scale radial ends total um)
open MellinAllBPSChannelKinematics (degree crossedCoefficient)
open MellinBPSAllColorFactorials (level arithmetic)
open MellinAllBPSOriginalMRVQuadratic (all_poles strength)
open MellinAllChargeMRVPositiveJacobi (mass signed residual)
open MellinAllChargeMRVQuadratic (rad)
noncomputable section

def scalar (N:ℝ) (k:Weights) (p m:ℕ):ℝ:=
  scale N k*radial k p m/ends k p*((1+(p:ℝ))/((ku k/2).factorial:ℝ))*
    (4*rad (level k p) (ku k/2) (kt k/2)*
      (mass (level k p) (ku k/2) (kt k/2):ℝ))

theorem actual {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0)
    (N:ℝ) (m:ℕ) (t u:ℝ):
    (∑j∈range (degree k+1),crossedCoefficient N k p m 0 j t u)=
      scalar N k p m*(um k u)*(um k u-2):=by
  rw [all_poles ok ev];unfold scalar strength
  have H: (-1:ℝ)^(level k p)*
      (MellinAllChargeMRVSignedMoments.D (((kt k/2:ℕ):ℚ)+1) (level k p+ku k/2) (level k p):ℝ)=
      (mass (level k p) (ku k/2) (kt k/2):ℝ):=by
    exact_mod_cast signed (level k p) (ku k/2) (kt k/2)
  linear_combination (norm:=ring)
    (scale N k*radial k p m/ends k p*((1+(p:ℝ))/((ku k/2).factorial:ℝ))*
     (4*rad (level k p) (ku k/2) (kt k/2))*um k u*(um k u-2))*H

theorem radial_first {k:Weights} {p:ℕ} (ok:transmits k p):0<radial k p 0:=by
  have L:=ok.2.1;unfold high at L
  have A:(p:ℝ)+2≤(k.a:ℝ)+k.b:=by exact_mod_cast (show p+2≤k.a+k.b by omega)
  have B:(p:ℝ)+2≤(k.c:ℝ)+k.d:=by exact_mod_cast (show p+2≤k.c+k.d by omega)
  unfold radial gate gap
  simp only [Nat.cast_zero,sub_zero,Nat.factorial_zero,Nat.cast_one,one_mul,add_zero]
  positivity [Gamma_pos_of_pos (show 0<((k.a:ℝ)+k.b-p)/4 by linarith),
    Gamma_pos_of_pos (show 0<((k.c:ℝ)+k.d-p)/4 by linarith),
    Gamma_pos_of_pos (show 0<((p:ℝ)+3)/2 by positivity)]

theorem positive_ends {k:Weights} {p:ℕ} (ok:transmits k p):0<ends k p:=by
  have L:=ok.2.1;unfold high at L
  have A:(p:ℝ)+2≤(k.a:ℝ)+k.b:=by exact_mod_cast (show p+2≤k.a+k.b by omega)
  have B:(p:ℝ)+2≤(k.c:ℝ)+k.d:=by exact_mod_cast (show p+2≤k.c+k.d by omega)
  unfold ends
  positivity [Gamma_pos_of_pos (show 0<((k.a:ℝ)+k.b-p+2)/4 by linarith),
    Gamma_pos_of_pos (show 0<((k.c:ℝ)+k.d-p+2)/4 by linarith),
    Gamma_pos_of_pos (show 0<((k.a:ℝ)+k.b+p+4)/4 by positivity),
    Gamma_pos_of_pos (show 0<((k.c:ℝ)+k.d+p+4)/4 by positivity)]

theorem positive_scale {N:ℝ} (h:0<N) (k:Weights):0<scale N k:=by unfold scale;positivity

theorem first {N:ℝ} (hN:0<N) {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0):
    0<scalar N k p 0:=by
  have H:0<level k p:=by have:1≤level k p:=(arithmetic ok ev).2.2.2.2.2.2.1;omega
  unfold scalar
  exact mul_pos (mul_pos (div_pos (mul_pos (positive_scale hN k) (radial_first ok))
    (positive_ends ok)) (by positivity)) (residual H _ _)

#print axioms actual
#print axioms first
end
end AdS4CFT3.MellinAllBPSMRVAbsoluteHead
