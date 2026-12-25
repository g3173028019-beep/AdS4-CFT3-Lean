import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusBanachChart
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-!
# True norm-to-uniform radial path limits

The uniform convergence theorem for derivatives is used on the
original physical real radial interval, not merely on pointwise
frequency values. For any compact nondegenerate subinterval,
norm convergence of continuous paths supplies uniform convergence
after clamped evaluation. This is the precise analytic input for
taking a removable Darboux zero through the bulk ODE.
-/
noncomputable section
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius

def intervalPathAt {l r:ℝ} (R:l≤r) (p:C(Icc l r,ℂ)) (u:ℝ):ℂ:=p (projIcc l r R u)

lemma interval_path_continuous {l r:ℝ} (R:l≤r) (p:C(Icc l r,ℂ)):
    Continuous (intervalPathAt R p):=p.continuous.comp continuous_projIcc

lemma interval_path_at {l r:ℝ} (R:l≤r) (p:C(Icc l r,ℂ)) {u:ℝ} (U:u∈Icc l r):
    intervalPathAt R p u=p ⟨u,U⟩:=by unfold intervalPathAt;rw [projIcc_of_mem _ U]

theorem interval_path_uniform {l r:ℝ} (R:l≤r) {ι:Type*} {L:Filter ι}
    {f:ι→C(Icc l r,ℂ)} {g:C(Icc l r,ℂ)} (F:Tendsto f L (𝓝 g)):
    TendstoUniformly (fun n=>intervalPathAt R (f n)) (intervalPathAt R g) L:=by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε eps
  filter_upwards [Metric.tendsto_nhds.mp F ε eps] with n N
  intro u
  unfold intervalPathAt
  rw [dist_eq_norm]
  change ‖(g-f n) (projIcc l r R u)‖<ε
  apply (ContinuousMap.norm_coe_le_norm _ _).trans_lt
  rwa [←dist_eq_norm,dist_comm]

def fullPathAt (p:FullRadial) (u:ℝ):ℂ:=intervalPathAt zero_le_one p u
lemma full_path_at (p:FullRadial) {u:ℝ} (U:u∈Icc (0:ℝ) 1):
    fullPathAt p u=p ⟨u,U⟩:=interval_path_at zero_le_one p U

theorem full_path_uniform {ι:Type*} {L:Filter ι} {f:ι→FullRadial} {g:FullRadial}
    (F:Tendsto f L (𝓝 g)):
    TendstoUniformly (fun n=>fullPathAt (f n)) (fullPathAt g) L:=
  interval_path_uniform zero_le_one F

lemma full_path_tendsto_point {ι:Type*} {L:Filter ι} {f:ι→FullRadial} {g:FullRadial}
    (F:Tendsto f L (𝓝 g)) (u:ℝ):
    Tendsto (fun n=>fullPathAt (f n) u) L (𝓝 (fullPathAt g u)):=
  ((ContinuousMap.evalCLM ℂ (M:=ℂ) (projIcc (0:ℝ) 1 zero_le_one u)).continuous.tendsto _).comp F

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
