import AdS4CFT3.HydroElectricRNEquilibriumCutoff
import AdS4CFT3.HydroElectricRNMaxwellConstraint
/-!
# Full boosted stress from the CFT₃ Brown--York limit

This is the covariant rest-plus-projector computation. The inverse induced
metric, its extrinsic curvature, and both counterterm eigenvalues are
contracted before the boundary limit. No boundary ideal stress is supplied.
-/
noncomputable section
set_option maxHeartbeats 240000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Equilibrium.Boost
open Constraint.Maxwell

/-- Mixed-index isotropic tensor a δ^μ_ν + c u^μ u_ν. -/
def mixed (a c:ℝ) (u:Bd→ℝ) (i j:Bd):ℝ := (if i=j then a else 0)+c*u i*down u j

theorem dotleft (a c:ℝ) (u v:Bd→ℝ) (i:Bd) :
    (∑k,mixed a c u i k*v k)=a*v i+c*u i*(∑k,down u k*v k) := by
  simp only [mixed,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,mul_assoc,←Finset.mul_sum]

theorem dotright (b d:ℝ) {u:Bd→ℝ} (unit:normU u= -1) (j:Bd) :
    (∑k,down u k*mixed b d u k j)=(b-d)*down u j := by
  calc
    _=(∑k,if k=j then b*down u j else 0)+(d*down u j)*normU u := by
      unfold normU;rw [Finset.mul_sum,←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro k _
      unfold mixed;by_cases h:k=j
      · subst k;simp;ring
      · simp [h];ring
    _=_:=by simp [unit];ring

theorem multiplication (a c b d:ℝ) {u:Bd→ℝ} (unit:normU u= -1) (i j:Bd) :
    (∑k,mixed a c u i k*mixed b d u k j)=mixed (a*b) (a*d+c*b-c*d) u i j := by
  rw [dotleft,dotright b d unit];unfold mixed;split_ifs <;>ring

theorem trace (a c:ℝ) {u:Bd→ℝ} (unit:normU u= -1) :
    (∑i,mixed a c u i i)=3*a-c := by
  simp only [mixed,ite_true,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
  change (∑_i:Bd,a)+c*normU u=3*a-c
  rw [unit,Fin.sum_univ_three];ring

def induced (r U:ℝ) (u:Bd→ℝ) := mixed (r^2) (r^2-U) u
def inverse (r U:ℝ) (u:Bd→ℝ) := mixed (1/r^2) (1/r^2-1/U) u
def radial (r P:ℝ) (u:Bd→ℝ) :=mixed (2*r) (2*r-P) u

theorem actual_inverse {r U:ℝ} (rn:r≠0) (un:U≠0) {u:Bd→ℝ} (unit:normU u= -1) (i j:Bd) :
    (∑k,inverse r U u i k*induced r U u k j)=(if i=j then 1 else 0) := by
  unfold inverse induced;rw [multiplication _ _ _ _ unit]
  unfold mixed;split_ifs <;>field_simp [rn,un] <;>ring

theorem induced_derivative {U:ℝ→ℝ} {r P:ℝ} (D:HasDerivAt U P r) (u:Bd→ℝ) (i j:Bd) :
    HasDerivAt (fun t=>induced t (U t) u i j) (radial r P u i j) r := by
  unfold induced radial mixed;by_cases h:i=j
  · simp only [h,ite_true]
    apply (((hasDerivAt_id' r).fun_pow 2).fun_add (((((hasDerivAt_id' r).fun_pow 2).fun_sub D).mul_const (u j)).mul_const (down u j))).congr_deriv
    ring
  · simp only [if_neg h,zero_add]
    apply (((((hasDerivAt_id' r).fun_pow 2).fun_sub D).mul_const (u i)).mul_const (down u j)).congr_deriv;ring

def K (r U P:ℝ) (u:Bd→ℝ) (i j:Bd) := Real.sqrt U/2*∑k,inverse r U u i k*radial r P u k j

theorem extrinsic {r U:ℝ} (rn:r≠0) (up:0<U) (P:ℝ) {u:Bd→ℝ} (unit:normU u= -1) (i j:Bd) :
    K r U P u i j=mixed (Real.sqrt U/r) (Real.sqrt U/r-P/(2*Real.sqrt U)) u i j := by
  have s:=Real.sq_sqrt up.le;have pos:=Real.sqrt_pos_of_pos up
  unfold K inverse radial;rw [multiplication _ _ _ _ unit];unfold mixed
  split_ifs <;> field_simp [rn,up.ne',pos.ne'] <;> linear_combination (norm:=ring) -P*r^2*u i*down u j*s

def cutoffStress (m n z:ℝ) (u:Bd→ℝ) (i j:Bd) :=
  let a:=kSpace m n z;let b:=kTime m n z
  let Kc:=mixed a (a-b) u
  (-2:ℝ)/z^3*(Kc i j-(if i=j then (∑k,Kc k k)-2 else 0))

theorem cutoff_rows (m n z:ℝ) {u:Bd→ℝ} (unit:normU u= -1) (i j:Bd) :
    cutoffStress m n z u i j=mixed (pressure m n z) (energy m n z+pressure m n z) u i j := by
  dsimp only [cutoffStress];rw [trace _ _ unit];unfold mixed pressure energy traceK
  split_ifs <;>ring

theorem boundary_stress (m n:ℝ) {u:Bd→ℝ} (unit:normU u= -1) (i j:Bd) :
    Tendsto (fun z=>cutoffStress m n z u i j) (𝓝[>] (0:ℝ)) (𝓝 (mixed m (3*m) u i j)) := by
  have h:=cutoff_limit m n
  have A:Tendsto (fun z=>if i=j then pressure m n z else 0) (𝓝[>] (0:ℝ)) (𝓝 (if i=j then m else 0)):=by
    split_ifs;exact h.2;exact tendsto_const_nhds
  have E:2*m+m=3*m:=by ring
  have D:=A.add (((h.1.add h.2).mul_const (u i)).mul_const (down u j))
  rw [E] at D;apply D.congr';filter_upwards with z;exact (cutoff_rows m n z unit i j).symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Equilibrium.Boost
