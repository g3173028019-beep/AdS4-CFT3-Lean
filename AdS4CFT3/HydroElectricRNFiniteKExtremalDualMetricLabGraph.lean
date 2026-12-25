import AdS4CFT3.HydroElectricRNFiniteKExtremalDyonicMetricGraph
/-!
# Full two-metric-drive dyonic laboratory source map

A longitudinal invariant metric drive h and an independent
transverse invariant shear drive g source the electric
representative currents Jx=Lx+Vh, Jy=Uy+Zg. The physical
laboratory electric and Hall source transformation is solved
with both drives retained. The same strictly positive-real
determinant from the actual causal backgrounds controls
the inversion; no new zero of the denominator is assumed.
The longitudinal energy and transverse normal response rows
are obtained by exact Schur complements.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab

def dualMetricOrigX (L U V Z:ℂ) (c b:ℝ) (h g Ex Ey:ℂ):ℂ:=
  metricOrigX L U V c b h (Ex-(b:ℂ)*Z*g) Ey
def dualMetricOrigY (L U V Z:ℂ) (c b:ℝ) (h g Ex Ey:ℂ):ℂ:=
  metricOrigY L U V c b h (Ex-(b:ℂ)*Z*g) Ey

theorem dual_metric_lab_source_graph {L U V Z W T M N:ℂ} {c b:ℝ}
    (angle:c^2+b^2=1) (det:labDen L U c b≠0) (h g Ex Ey:ℂ):
    let x:=dualMetricOrigX L U V Z c b h g Ex Ey
    let y:=dualMetricOrigY L U V Z c b h g Ex Ey
    (c:ℂ)*x+(b:ℂ)*(U*y+Z*g)=Ex∧
    (c:ℂ)*y-(b:ℂ)*(L*x+V*h)=Ey∧
    (c:ℂ)*(L*x+V*h)+(b:ℂ)*y=
      L/labDen L U c b*Ex+labHall L U c b*Ey+(c:ℂ)*V/labDen L U c b*h-
        (b:ℂ)*L*Z/labDen L U c b*g∧
    (c:ℂ)*(U*y+Z*g)-(b:ℂ)*x=
      U/labDen L U c b*Ey-labHall L U c b*Ex+(b:ℂ)*U*V/labDen L U c b*h+
        (c:ℂ)*Z/labDen L U c b*g∧
    W*x+T*h=(c:ℂ)*W/labDen L U c b*Ex-(b:ℂ)*U*W/labDen L U c b*Ey+
      (T-(b:ℂ)^2*W*U*V/labDen L U c b)*h-
        (c:ℂ)*(b:ℂ)*W*Z/labDen L U c b*g∧
    M*g+N*y=(b:ℂ)*L*N/labDen L U c b*Ex+(c:ℂ)*N/labDen L U c b*Ey+
      (c:ℂ)*(b:ℂ)*N*V/labDen L U c b*h+
      (M-(b:ℂ)^2*L*N*Z/labDen L U c b)*g:=by
  have E:(c:ℂ)^2+(b:ℂ)^2=1:=by exact_mod_cast angle
  obtain ⟨a,d,jx,jy,eg⟩:=metric_lab_graph (V:=V) (W:=W) (T:=T) angle det h
    (Ex-(b:ℂ)*Z*g) Ey
  dsimp only
  unfold dualMetricOrigX dualMetricOrigY
  refine ⟨?_,d,?_,?_,?_,?_⟩
  · linear_combination (norm:=ring) a
  · rw [jx];ring
  · have U0:(c:ℂ) + (b:ℂ)*labHall L U c b=(c:ℂ)/labDen L U c b:=by
      unfold labHall
      field_simp [det]
      unfold labDen
      linear_combination (norm:=ring) (c:ℂ)*E
    have H:(c:ℂ)*(U*metricOrigY L U V c b h (Ex-(b:ℂ)*Z*g) Ey+Z*g)-
        (b:ℂ)*metricOrigX L U V c b h (Ex-(b:ℂ)*Z*g) Ey=
        ((c:ℂ)*U*metricOrigY L U V c b h (Ex-(b:ℂ)*Z*g) Ey-
          (b:ℂ)*metricOrigX L U V c b h (Ex-(b:ℂ)*Z*g) Ey)+(c:ℂ)*Z*g:=by ring
    rw [H,jy]
    linear_combination (norm:=ring) Z*g*U0
  · rw [eg];ring
  · unfold metricOrigY
    field_simp [det]
    ring

theorem dual_metric_lab_unique {L U V Z:ℂ} {c b:ℝ} (det:labDen L U c b≠0)
    (h g Ex Ey x y:ℂ)
    (X:(c:ℂ)*x+(b:ℂ)*(U*y+Z*g)=Ex)
    (Y:(c:ℂ)*y-(b:ℂ)*(L*x+V*h)=Ey):
    x=dualMetricOrigX L U V Z c b h g Ex Ey∧
      y=dualMetricOrigY L U V Z c b h g Ex Ey:=by
  unfold dualMetricOrigX dualMetricOrigY metricOrigX metricOrigY
  constructor <;>apply (eq_div_iff det).mpr <;>unfold labDen
  · linear_combination (norm:=ring) (c:ℂ)*X-(b:ℂ)*U*Y
  · linear_combination (norm:=ring) (b:ℂ)*L*X+(c:ℂ)*Y

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalLab
