import AdS4CFT3.HydroElectricRNScalarExactRicci
/-!
# The expanding charged scalar representative satisfies the original field equations

Contract the actual Eddington--Finkelstein inverse metric with the electric
field strength, compute its stress, and compare every spacetime component
with the complete coordinate Ricci tensor. The radial electric flux density
is constant in both independent coordinates. This exact Weyl expansion is
not a driven Vaidya solution and requires no injected mass, charge or dust.
-/
noncomputable section
set_option maxHeartbeats 410000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
open AdS4CFT3.Graviton

def maxQuadratic (B S E:ℝ) (i j:I):ℝ:=
  ∑k,∑l,strength E i k*inverse B S k l*strength E j l

theorem contract_em (B S E:ℝ) (i j:I):
    maxQuadratic B S E i j=(if i=1 ∧ j=1 then B*E^2 else if pair i j 0 1 then -E^2 else 0) := by
  fin_cases i <;>fin_cases j <;>norm_num [maxQuadratic,inverse,strength,pair,Fin.sum_univ_four] <;>ring

def invariantF (B S E:ℝ):ℝ:=∑i,∑j,inverse B S i j*maxQuadratic B S E i j

theorem f_squared (B S E:ℝ):invariantF B S E= -2*E^2:=by
  norm_num [invariantF,contract_em,pair,inverse,Fin.sum_univ_four];ring

def matter (B S E:ℝ) (i j:I):ℝ:=(maxQuadratic B S E i j-restMetric B S i j*invariantF B S E/4)/2

theorem cosmological_electric (B S E:ℝ) (i j:I):
    equilibriumRicci B S E i j+3*restMetric B S i j=matter B S E i j := by
  unfold matter;rw [f_squared,contract_em]
  fin_cases i <;>fin_cases j <;>norm_num [equilibriumRicci,restMetric,planar,pair] <;>ring

/-- Full Einstein--Maxwell equation with Λ=−3. No "on shell" field or
externally supplied differential equation appears as an assumption. -/
theorem actual_einstein_maxwell {r:ℝ} (rp:0<r) (m n w t:ℝ) (i j:I):
    let S:=scale w t*r;let B:=black m n w t r;let E:=charge n w t/r^2
    ricci m n w t r i j+3*restMetric B S i j=matter B S E i j := by
  dsimp only;rw [on_shell_curvature rp];exact cosmological_electric .. 

def flux (B S E:ℝ) (i j:I):ℝ:=
    Real.sqrt (-(restMetric B S).det)*∑k,∑l,inverse B S i k*inverse B S j l*strength E k l

theorem metric_det (B S:ℝ):(restMetric B S).det= -S^4:=by
  rw [Matrix.det_succ_row_zero]
  norm_num [restMetric,Matrix.det_fin_three,Fin.sum_univ_four,Matrix.submatrix_apply,Fin.succAbove];ring

theorem flux_rows {r:ℝ} (rp:0<r) (m n w t:ℝ) (i j:I):
    flux (black m n w t r) (scale w t*r) (charge n w t/r^2) i j=
      (if i=0 ∧ j=1 then -n else if i=1 ∧ j=0 then n else 0) := by
  let S:=scale w t*r
  unfold flux;rw [metric_det,neg_neg,show (scale w t*r)^4=((scale w t*r)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  fin_cases i <;>fin_cases j <;>norm_num [inverse,strength,Fin.sum_univ_four,charge] <;>
    field_simp [rp.ne',(scale_pos w t).ne'] <;>ring

theorem source_free_maxwell {r:ℝ} (rp:0<r) (m n w t:ℝ) (j:I):
    deriv (fun x=>flux (black m n w t x) (scale w t*x) (charge n w t/x^2) 0 j) r+
    deriv (fun s=>flux (black m n w s r) (scale w s*r) (charge n w s/r^2) 1 j) t=0 := by
  have R:HasDerivAt (fun x=>flux (black m n w t x) (scale w t*x) (charge n w t/x^2) 0 j) 0 r:=by
    apply (hasDerivAt_const r (if (0:I)=0 ∧ j=1 then -n else if (0:I)=1 ∧ j=0 then n else 0)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds rp] with x hx;exact flux_rows hx m n w t 0 j
  have T:HasDerivAt (fun s=>flux (black m n w s r) (scale w s*r) (charge n w s/r^2) 1 j) 0 t:=by
    apply (hasDerivAt_const t (if (1:I)=0 ∧ j=1 then -n else if (1:I)=1 ∧ j=0 then n else 0)).congr_of_eventuallyEq
    filter_upwards with s;exact flux_rows rp m n w s 1 j
  rw [R.deriv,T.deriv,zero_add]

end AdS4CFT3.Planar.Hydro.FluidGravity.Scalar.Exact
