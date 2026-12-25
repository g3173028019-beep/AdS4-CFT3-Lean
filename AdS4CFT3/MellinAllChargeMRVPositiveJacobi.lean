import AdS4CFT3.MellinAllChargeMRVQuadratic
import AdS4CFT3.MellinOddKKPrimaryAngularNormalization
/-!
# Remove the genuine phase in the Jacobi-projected first-pole tensor

The underlying angular summands alternate. Nevertheless, the
successful MRV projection coefficient is positive after the phase
(-1)^r from the actual three-point normalization is included.
Positivity is asserted for the resulting common scalar, not for
the sign-indefinite unprojected weights or the higher-radial pole.
-/
namespace AdS4CFT3.MellinAllChargeMRVPositiveJacobi
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinAllChargeMRVSignedMoments (D original)
open MellinOddKKBarnesNewtonCoordinates (opposite)
open MellinAllChargeMRVQuadratic (rad P)
noncomputable section

def mass (r gu gt:ℕ):ℚ:=((r+gu).choose r:ℚ)*poch ((gt:ℚ)+1+r) gu

theorem signed (r gu gt:ℕ):
    (-1:ℚ)^r*D ((gt:ℚ)+1) (r+gu) r=mass r gu gt:=by
  rw [original];unfold opposite mass
  rw [show r+gu-r=gu by omega]
  have H:(-1:ℚ)^r*(-1)^r=1:=by rw [←mul_pow];norm_num
  linear_combination (norm:=ring) (((r+gu).choose r:ℚ)*poch ((gt:ℚ)+1+r) gu)*H

theorem mass_pos (r gu gt:ℕ):0<mass r gu gt:=by
  unfold mass
  exact mul_pos (by exact_mod_cast Nat.choose_pos (show r≤r+gu by omega))
    (positive (by positivity) gu)

theorem rad_pos {r:ℕ} (R:0<r) (gu gt:ℕ):0<rad r gu gt:=by
  have rr:0<(r:ℝ):=by exact_mod_cast R
  unfold rad P;positivity

theorem residual {r:ℕ} (R:0<r) (gu gt:ℕ):
    0<4*rad r gu gt*(mass r gu gt:ℝ):=by
  exact mul_pos (mul_pos (by norm_num) (rad_pos R gu gt)) (by exact_mod_cast mass_pos r gu gt)

#print axioms signed
#print axioms residual
end
end AdS4CFT3.MellinAllChargeMRVPositiveJacobi
