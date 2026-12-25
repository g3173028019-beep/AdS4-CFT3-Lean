import AdS4CFT3.HydroElectricRNThermoelectricSourcedWave
/-!
# Geometric realization and momentum readout with a nonzero thermal source

A time-only cutoff metric shift generates no intrinsic curvature,
even if its frequency is nonzero: an explicit spatial translation and
monotone change of time turn the induced metric into flat Minkowski
space. The normalizable part of the shift determines the true mixed
stress; its constant part disappears from the radial canonical momentum.
-/
noncomputable section
set_option maxHeartbeats 280000
open Real Filter Set Matrix MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric

def spacelike (r:ℝ) (B:ℝ→ℝ) (t:ℝ):ℝ:=∫x in (0:ℝ)..t,B x/r^2
def proper (r U:ℝ) (B:ℝ→ℝ) (t:ℝ):ℝ:=∫x in (0:ℝ)..t,Real.sqrt (U+(B x)^2/r^2)
def spatialJac (r U c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![Real.sqrt (U+c^2/r^2),0;c/r^2,1]

theorem nonsingular_source_chart {r U:ℝ} (rp:0<r) (up:0<U) {B:ℝ→ℝ} (c:Continuous B):
    StrictMono (proper r U B) ∧ ∀t,HasDerivAt (spacelike r B) (B t/r^2) t ∧
      HasDerivAt (proper r U B) (Real.sqrt (U+(B t)^2/r^2)) t :=by
  have G:Continuous (fun t=>Real.sqrt (U+(B t)^2/r^2)):=by fun_prop
  have D (t:ℝ):HasDerivAt (proper r U B) (Real.sqrt (U+(B t)^2/r^2)) t:=
    intervalIntegral.integral_hasDerivAt_right (G.intervalIntegrable ..)
      G.aestronglyMeasurable.stronglyMeasurableAtFilter G.continuousAt
  have C:=c.div_const (r^2)
  refine ⟨strictMono_of_deriv_pos (fun t=>by rw [(D t).deriv];positivity),fun t=>⟨?_,D t⟩⟩
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable ..)
    C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt

theorem induced_is_flat {r U:ℝ} (rp:0<r) (up:0<U) (c:ℝ):
    (spatialJac r U c).transpose*!![(-1:ℝ),0;0,r^2]*spatialJac r U c=
      !![-U,c;c,r^2] :=by
  have t:0≤U+c^2/r^2:=by positivity
  have sq:=Real.sq_sqrt t
  unfold spatialJac
  generalize hs:Real.sqrt (U+c^2/r^2)=s at sq ⊢
  ext i j;fin_cases i <;>fin_cases j <;>
    norm_num [spatialJac,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] <;>
    field_simp [rp.ne'] at sq ⊢ <;>nlinarith only [sq]

theorem sourced_brown_york {a r:ℝ} (an:0≤a) (hot:a<3) (hr:1<r) (ρ ω:ℝ) (c v:ℂ):
    complexProjection a (metric an hot ρ ω c v) r=c*stress an hot ρ ω r:=by
  have D:=((DC.gravD an hot ρ ω (1/r)).const_mul c).add_const v
  have R:HasDerivAt (metric an hot ρ ω c v) (c*((ρ*(1/r)^2:ℝ):ℂ)*DC.psi an hot ω (1/r)) (1/r):=by
    apply D.congr_deriv;ring
  rw [complex_readout hot hr R,momentum_at_radius an hot hr]
  have rp:0<r:=lt_trans zero_lt_one hr
  have fp:=Tensor.black_positive hot (u:=1/r) ⟨(one_div_pos.mpr rp).le,(div_lt_one rp).mpr hr⟩
  have n:((Real.sqrt (Tensor.black a (1/r)):ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos fp).ne'
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne',n] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
