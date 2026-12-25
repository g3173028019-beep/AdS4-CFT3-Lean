import AdS4CFT3.HydroElectricRNFiniteKExtremalAnnularResponseMatrix
import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkScaledPhysicalGraph
/-!
# Actual all-angle extremal analytic response graph

The annular retarded master curves are the coefficient
functions of the exact physical dyonic response. The
longitudinal and transverse strictly positive-real electric
diagonals are derived from the true covariant flux and
guarantee the Hodge source determinant everywhere away
from the zero-frequency extremal threshold.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
open Polar Polar.Extremal ExtremalAxial DyonicBulk
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal

def annularR (F:ExtremePhysicalFamily) (s:ℂ):Readout:=extAnnularR F.Kpos F.μ s
def annularYY (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=extAnnularYY F.K s
def annularYA (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=extAnnularYA F.K ((F.μ*F.q)*(2*F.μ)) s
def annularAA (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=extAnnularAA F.K s

def annularL (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=longitudinalL s (annularR F s)
def annularU (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=annularAA F s/(-s)
def annularV (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=longitudinalV (F.μ*F.q) F.μ s (annularR F s)
def annularZ (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=scaledMetricCurrent F.μ (F.μ*F.q) (annularYA F s)
def annularW (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=longitudinalW (F.μ*F.q) (annularR F s)
def annularT (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=longitudinalT (annularR F s)
def annularM (F:ExtremePhysicalFamily):ℂ→ℂ:=annularYY F
def annularN (F:ExtremePhysicalFamily) (s:ℂ):ℂ:=2*annularYA F s/(-s)

lemma annular_charge_mass (F:ExtremePhysicalFamily):((F.μ*F.q)*(2*F.μ))^2=4*3*F.K:=by
  unfold ExtremePhysicalFamily.K
  rw [mul_pow,show (2*F.μ)^2=12 by nlinarith [F.μsq]]
  ring

theorem actual_annular_diagonal_positive (F:ExtremePhysicalFamily) {s:ℂ}
    (S:s∈closedPuncturedRight):0<(annularL F s).re∧0<(annularU F s).re:=by
  have s0:s≠0:=by simpa using S.2
  obtain ⟨ψ,ψd,v,vd,I,B,Lp⟩:=F.actual_longitudinal_admittance_positive S.1 s0
  have H:(F.normalFromPair s zeroLabMetric (unitLabElectric F) ψ v).a_t=(annularR F s).densityElectric:=by
    have J:=(actual_extremal_annular_longitudinal F.Kpos F.μ0.ne' S 0 1 zeroLabMetric _ ψ ψd v vd I B).2
    simpa [extremalChargeReadout,zeroLabMetric,Readout.charge,annularR] using J
  rw [H] at Lp
  obtain ⟨Y,D,A,DA,P,y0,a0,_⟩:=extremal_complete_mixed_dirichlet F.Kpos (annular_charge_mass F) S.1 s0 0 1
  have Up:=actual_extremal_transverse_positive_real F.Kpos (annular_charge_mass F) S.1 s0 P y0 a0
  have E0:canonical s A DA=annularAA F s:=by
    simpa [y0,a0,annularAA] using (actual_extremal_annular_transverse F.Kpos (annular_charge_mass F) S Y D A DA P).2
  rw [E0] at Up
  exact ⟨Lp,Up⟩

def annularDen (F:ExtremePhysicalFamily) (c b:ℝ) (s:ℂ):ℂ:=labDen (annularL F s) (annularU F s) c b
theorem annular_den_nonzero (F:ExtremePhysicalFamily) {c b:ℝ} (angle:c^2+b^2=1)
    {s:ℂ} (S:s∈closedPuncturedRight):annularDen F c b s≠0:=
  ext_lab_den_nonzero (actual_annular_diagonal_positive F S).1 (actual_annular_diagonal_positive F S).2 angle

def annularJX (F:ExtremePhysicalFamily) (c b:ℝ) (h g ex ey s:ℂ):ℂ:=
  annularL F s/annularDen F c b s*ex+labHall (annularL F s) (annularU F s) c b*ey+
    (c:ℂ)*annularV F s/annularDen F c b s*h-(b:ℂ)*annularL F s*annularZ F s/annularDen F c b s*g
def annularJY (F:ExtremePhysicalFamily) (c b:ℝ) (h g ex ey s:ℂ):ℂ:=
  annularU F s/annularDen F c b s*ey-labHall (annularL F s) (annularU F s) c b*ex+
    (b:ℂ)*annularU F s*annularV F s/annularDen F c b s*h+(c:ℂ)*annularZ F s/annularDen F c b s*g

def annularEnergy (F:ExtremePhysicalFamily) (c b:ℝ) (h g ex ey s:ℂ):ℂ:=
  (c:ℂ)*annularW F s/annularDen F c b s*ex-(b:ℂ)*annularU F s*annularW F s/annularDen F c b s*ey+
    (annularT F s-(b:ℂ)^2*annularW F s*annularU F s*annularV F s/annularDen F c b s)*h-
    (c:ℂ)*(b:ℂ)*annularW F s*annularZ F s/annularDen F c b s*g
def annularShear (F:ExtremePhysicalFamily) (c b:ℝ) (h g ex ey s:ℂ):ℂ:=
  (b:ℂ)*annularL F s*annularN F s/annularDen F c b s*ex+
    (c:ℂ)*annularN F s/annularDen F c b s*ey+
    (c:ℂ)*(b:ℂ)*annularN F s*annularV F s/annularDen F c b s*h+
    (annularM F s-(b:ℂ)^2*annularL F s*annularN F s*annularZ F s/annularDen F c b s)*g

theorem actual_annular_dyonic_bulk (F:ExtremePhysicalFamily) {s:ℂ}
    (S:s∈closedPuncturedRight) {c b:ℝ} (angle:c^2+b^2=1) (h g ex ey:ℂ):
    let L:=annularL F s
    let U:=annularU F s
    let V:=annularV F s
    let Z:=annularZ F s
    let x:=dualMetricOrigX L U V Z c b h g ex ey
    let y:=dualMetricOrigY L U V Z c b h g ex ey
    ActualScaledDyonicLabProfile F s c b (annularR F s) (annularYY F s) (annularYA F s) (annularAA F s)
      h g ex ey (annularJX F c b h g ex ey s) (annularJY F c b h g ex ey s)∧
      annularW F s*x+annularT F s*h=annularEnergy F c b h g ex ey s∧
      annularM F s*g+annularN F s*y=annularShear F c b h g ex ey s:=by
  have s0:s≠0:=by simpa using S.2
  let L:=annularL F s
  let U:=annularU F s
  let V:=annularV F s
  let Z:=annularZ F s
  let x:=dualMetricOrigX L U V Z c b h g ex ey
  let y:=dualMetricOrigY L U V Z c b h g ex ey
  have d:labDen L U c b≠0:=annular_den_nonzero F angle S
  have Long:=actual_scaled_longitudinal_of_matrix F S.1 s0
    (actual_extremal_annular_longitudinal F.Kpos F.μ0.ne' S) h x
  have Ax:=actual_scaled_transverse_of_matrix F.μ0.ne' F.μsq (mul_ne_zero F.μ0.ne' F.q0) S.1 s0
    (actual_extremal_annular_transverse F.Kpos (annular_charge_mass F) S) g y
  have H:=actual_scaled_bulk_profile_from_metric_fields F S.1 s0 angle Long Ax
  obtain ⟨X,Y,J,K,E,B⟩:=dual_metric_lab_source_graph (V:=V) (Z:=Z) (W:=annularW F s) (T:=annularT F s)
    (M:=annularM F s) (N:=annularN F s) angle d h g ex ey
  change ActualScaledDyonicLabProfile F s c b (annularR F s) (annularYY F s) (annularYA F s) (annularAA F s)
    h g ((c:ℂ)*x+(b:ℂ)*(U*y+Z*g)) ((c:ℂ)*y-(b:ℂ)*(L*x+V*h))
    ((c:ℂ)*(L*x+V*h)+(b:ℂ)*y) ((c:ℂ)*(U*y+Z*g)-(b:ℂ)*x) at H
  rw [X,Y,J,K] at H
  exact ⟨H,E,B⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
