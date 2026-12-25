import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularMasterPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalFullResponseMatrix
/-!
# Actual full extremal longitudinal and transverse matrices
on the nonzero-frequency causal domain

These are not abstract analytic coefficients chosen
independently of physical reconstruction. Both longitudinal
Robin masters and transverse Dirichlet masters of the actual
original coupled equations are identified through uniqueness
with the analytic annular solution. All fixed-source energy,
charge, momentum and current responses inherit these values.
-/
noncomputable section
set_option maxHeartbeats 350000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
open Polar Polar.Extremal
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def extAnnularR {K:ℝ} (K0:0<K) (ν:ℝ) (s:ℂ):Readout:=
  Longitudinal.response 3 (K:ℂ) (ν:ℂ) (rootP 3 K:ℂ) (rootM 3 K:ℂ)
    (extPolarAnnularGreen K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).1 s)
    (extPolarAnnularGreen K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).2 s)

def extAnnularYY (K:ℝ) (s:ℂ):ℂ:=
  extResponseYY K (extAxialAnnularGreen K (rootP 3 K) s) (extAxialAnnularGreen K (rootM 3 K) s)
def extAnnularYA (K m:ℝ) (s:ℂ):ℂ:=
  extResponseYA K m (extAxialAnnularGreen K (rootP 3 K) s) (extAxialAnnularGreen K (rootM 3 K) s)
def extAnnularAA (K:ℝ) (s:ℂ):ℂ:=
  extResponseAA K (extAxialAnnularGreen K (rootP 3 K) s) (extAxialAnnularGreen K (rootM 3 K) s)

theorem actual_extremal_annular_longitudinal {K ν:ℝ} {s:ℂ}
    (K0:0<K) (ν0:ν≠0) (S:s∈closedPuncturedRight)
    (h z:ℂ) (M:MetricSources) (P:NormalCoefficients) (ψ ψd v vd:ℝ→ℂ)
    (I:InvariantPair 3 K (rootP 3 K) (rootM 3 K) s ψ ψd v vd)
    (U:CoupledUV 3 K ν s h z M P ψ ψd v vd):
    extremalEnergyReadout M P=(extAnnularR K0 ν s).energy h z ∧
      extremalChargeReadout K ν M P=(extAnnularR K0 ν s).charge h z-3/(2*(ν:ℂ)*(K:ℂ))*h:=by
  obtain ⟨x,y,⟨Y,D,A,J,X⟩,⟨Z,Q,B,L,W⟩,E⟩:=actual_extremal_longitudinal_matrix K0 ν0 S.1 (by simpa using S.2)
  have xp:=actual_polar_annular_value K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).1 S A J
  have ym:=actual_polar_annular_value K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).2 S B L
  rw [X] at xp
  rw [W] at ym
  have F:=E h z M P ψ ψd v vd I U
  unfold extAnnularR
  rwa [xp,ym] at F

theorem actual_extremal_annular_transverse {K m:ℝ} {s:ℂ}
    (K0:0<K) (charge:m^2=4*3*K) (S:s∈closedPuncturedRight)
    (Y DY A DA:ℝ→ℂ) (B:MixedEF 3 K m s Y DY A DA):
    canonical s Y DY=extAnnularYY K s*Y 0+extAnnularYA K m s*A 0∧
      canonical s A DA=extAnnularYA K m s*Y 0+extAnnularAA K s*A 0:=by
  obtain ⟨p,d,⟨P,DP,AP,J,X⟩,⟨M,DM,AM,L,W⟩,E⟩:=ext_axial_actual_response_matrix K0 charge S.1 (by simpa using S.2)
  have xp:=actual_axial_annular_value K0.le (roots (by norm_num:0≤(3:ℝ)) K0.le).1 S AP J
  have dm:=actual_axial_annular_value K0.le (roots (by norm_num:0≤(3:ℝ)) K0.le).2 S AM L
  rw [←X] at xp
  rw [←W] at dm
  have F:=E Y DY A DA B
  unfold extAnnularYY extAnnularYA extAnnularAA
  rwa [xp,dm] at F

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
