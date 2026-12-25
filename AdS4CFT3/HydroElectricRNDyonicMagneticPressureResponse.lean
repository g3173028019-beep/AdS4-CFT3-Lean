import AdS4CFT3.HydroElectricRNDyonicMagneticSusceptibility
/-!
# Gibbs pressure and magnetic derivatives in the grand-canonical state

The equilibrium stress is not the generating function for magnetic
response. Only the grand pressure differentiated at fixed *boundary*
T,μ returns M. Its second derivative is the negative susceptibility
computed with the horizon allowed to move.
-/
noncomputable section
set_option maxHeartbeats 310000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium

def grandPressure (t μ b:ℝ):ℝ:=let h:=horizon t μ b;pressure h (μ*h) b
def grandStress (t μ b:ℝ):ℝ:=let h:=horizon t μ b;stress h (μ*h) b
def grandM (t μ b:ℝ):ℝ:=magnetization (horizon t μ b) b

theorem pressure_generates_magnetization {t:ℝ} (tp:0<t) (μ b:ℝ):
    HasDerivAt (grandPressure t μ) (grandM t μ b) b:=by
  let H:=horizon t μ
  have p (y:ℝ):0<H y:=(horizon_spec tp μ y).1
  have d:=horizon_magnetic_deriv tp μ b
  have G:=gibbs_duhem (h:=H) (n:=fun y=>μ*H y) (b:=fun y=>y) d (d.const_mul μ) (hasDerivAt_id' b) (p b)
  have T:(fun y=>temperature (H y) (μ*H y) y)=fun _=>t:=by
    funext y;rw [←(chart_matches (p y) μ y).1];exact (horizon_spec tp μ y).2
  have M:(fun y=>chemical (H y) (μ*H y))=fun _=>μ:=by
    funext y;exact (chart_matches (p y) μ y).2
  dsimp only at G
  rw [T,M,deriv_const,deriv_const,mul_zero,mul_zero,add_zero,zero_add,mul_one] at G
  exact G

theorem pressure_hessian {t:ℝ} (tp:0<t) (μ b:ℝ):
    deriv (deriv (grandPressure t μ)) b=magneticSusceptibility (horizon t μ b) μ b ∧
      deriv (deriv (grandPressure t μ)) b<0:=by
  have d:deriv (grandPressure t μ)=grandM t μ:=funext fun y=>(pressure_generates_magnetization tp μ y).deriv
  have K:=strictly_diamagnetic tp μ b
  rw [d];exact ⟨K.1.deriv,K.1.deriv ▸ K.2⟩

theorem responses_at_fixed_sources {t:ℝ} (tp:0<t) (μ b:ℝ):
    let h:=horizon t μ b
    HasDerivAt (fun y=>μ*horizon t μ y) (μ*b/(2*h^3*slope μ b h)) b ∧
    HasDerivAt (fun y=>entropy (horizon t μ y)) (4*Real.pi*b/(h^2*slope μ b h)) b:=by
  let h:=horizon t μ b;have hp:0<h:=(horizon_spec tp μ b).1
  have d:=horizon_magnetic_deriv tp μ b;have s:0<slope μ b h:=(show (0:ℝ)<3 by norm_num).trans_le (slope_lower hp μ b)
  refine ⟨(d.const_mul μ).congr_deriv (by ring),?_⟩
  apply ((d.fun_pow 2).const_mul (4*Real.pi)).congr_deriv
  dsimp [h] at s hp ⊢;field_simp [hp.ne',s.ne'] <;>ring

theorem stress_pressure_split {t:ℝ} (tp:0<t) (μ b:ℝ):
    grandStress t μ b=grandPressure t μ b-grandM t μ b*b:=by
  exact (grand_and_mechanical (horizon_spec tp μ b).1 (μ*horizon t μ b) b).2.1

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
