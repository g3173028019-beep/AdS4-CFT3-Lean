import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedSpectrum
/-!
# Full physical global longitudinal matrix with the common factor removed

For arbitrary positive subextremal charge and physical K>0,
the two independently normalized actual Robin traces generate
all four longitudinal density entries by the existing exact
trace-row inversion. On the causal domain this matches the
original true ingoing response, including both algebraically
special points wherever applicable. On the half-strip all
entries are meromorphic with no undeclared branch choices.
-/
noncomputable section
set_option maxHeartbeats 165000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def normalizedDensities (a K ν:ℝ) (ha:0≤a) (hot:a<3) (s:ℂ):Readout:=
  AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
    (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)
    (-normalizedPolarResponse a K (rootP a K) ha hot s)
    (-normalizedPolarResponse a K (rootM a K) ha hot s)

def normalizedMatrixDomain (a K:ℝ) (ha:0≤a) (hot:a<3):Set ℂ:={s|
  s∈incomingOpenHalfStrip a∧normalizedPolarSource a K (rootP a K) ha hot s≠0∧
    normalizedPolarSource a K (rootM a K) ha hot s≠0}

theorem normalized_density_causal {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈closedRight) (ν:ℝ):
    normalizedDensities a K ν ha.le hot s=Polar.densityResponse ha.le hot K0 S ν:=by
  obtain ⟨rp,rm⟩:=roots ha.le K0.le
  have P:normalizedPolarResponse a K (rootP a K) ha.le hot s=Polar.response ha.le hot K0 rp S:=
    (normalized_polar_causal ha hot K0 rp S).2
  have M:normalizedPolarResponse a K (rootM a K) ha.le hot s=Polar.response ha.le hot K0 rm S:=
    (normalized_polar_causal ha hot K0 rm S).2
  have X:-normalizedPolarResponse a K (rootP a K) ha.le hot s=polarPlus ha.le hot K0 S:=by
    rw [P]
    change -(-polarPlus ha.le hot K0 S)=_
    rw [neg_neg]
  have Y:-normalizedPolarResponse a K (rootM a K) ha.le hot s=polarMinus ha.le hot K0 S:=by
    rw [M]
    change -(-polarMinus ha.le hot K0 S)=_
    rw [neg_neg]
  exact congrArg₂ (AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.response
    (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ)) X Y

theorem normalized_matrix_domain_causal {a K:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    {s:ℂ} (S:s∈closedRight):s∈normalizedMatrixDomain a K ha.le hot:=by
  obtain ⟨rp,rm⟩:=roots ha.le K0.le
  have G:s∈incomingOpenHalfStrip a:=by
    change -hotKappa a/4 < s.re
    have P:=frob_kappa_pos hot
    have Q:0 ≤ s.re:=S
    linarith
  exact ⟨G,(normalized_polar_causal ha hot K0 rp S).1,(normalized_polar_causal ha hot K0 rm S).1⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
