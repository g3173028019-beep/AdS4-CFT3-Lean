import AdS4CFT3.HydroElectricRNMaxwellConstraint
import AdS4CFT3.HydroElectricRNRadialMatterWard
import AdS4CFT3.HydroElectricRNStandardTensorEinstein
/-!
# Ideal charged CFT Ward equations if and only if the normal bulk constraints vanish

At a rest point, the derivatives in the divergence of the normalized ideal
stress tensor are true jet derivatives, with nonzero acceleration, independent
density/pressure gradients, arbitrary planar velocity gradients and applied
electric field. Their equivalence to the bulk constraints holds at *any*
exterior cutoff, not only in a formal conformal-boundary limit.
-/
noncomputable section
set_option maxHeartbeats 270000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Dictionary
open AdS4CFT3.Graviton Maxwell

def rest (i:Bd):ℝ := if i=0 then 1 else 0
def localRate (a b:ℝ) (i:Bd):ℝ := if i=0 then 0 else if i=1 then a else b

@[simp] theorem rest_value (a b:ℝ) (i:Bd):unitVelocity (0*a) (0*b) i=rest i := by
  fin_cases i <;> norm_num [unitVelocity,rest]

theorem normalized_derivative (ax ay:ℝ) (i:Bd) :
    HasDerivAt (fun s:ℝ=>unitVelocity (s*ax) (s*ay) i) (localRate ax ay i) 0 := by
  fin_cases i
  · exact velocity_time_deriv ax ay
  · simpa [unitVelocity,localRate] using (hasDerivAt_id' (0:ℝ)).mul_const ax
  · simpa [unitVelocity,localRate] using (hasDerivAt_id' (0:ℝ)).mul_const ay

/-- Ideal normalized stress, p=m and ε=2m in 16πG=1 units. -/
def localStress (m dm ax ay:ℝ) (i j:Bd) (s:ℝ) :=
  let u:=unitVelocity (s*ax) (s*ay)
  (m+s*dm)*(3*u i*u j+(if i=j then eps i else 0))

def idealTangent (m dm ax ay:ℝ) (i j:Bd) :=
  dm*(3*rest i*rest j+(if i=j then eps i else 0))+
  3*m*(localRate ax ay i*rest j+rest i*localRate ax ay j)

theorem stress_derivative (m dm ax ay:ℝ) (i j:Bd) :
    HasDerivAt (localStress m dm ax ay i j) (idealTangent m dm ax ay i j) 0 := by
  have N:HasDerivAt (fun s:ℝ=>m+s*dm) dm 0:=AdS4CFT3.Renyi.Shape.Tensor.lin _ _
  have X:=((normalized_derivative ax ay i).const_mul 3).fun_mul (normalized_derivative ax ay j)
  apply (N.fun_mul (X.add_const (if i=j then eps i else 0))).congr_deriv
  have zero (k:Bd):unitVelocity 0 0 k=rest k:=by simpa only [zero_mul] using rest_value 1 1 k
  unfold idealTangent;simp only [zero_mul,add_zero,zero];ring

def divergence (m:ℝ) (d:Data) (j:Bd) :=
  deriv (localStress m (d.mass 1) (d.vel 1 2) (d.vel 1 3) 0 j) 0+
  deriv (localStress m (d.mass 2) (d.vel 2 2) (d.vel 2 3) 1 j) 0+
  deriv (localStress m (d.mass 3) (d.vel 3 2) (d.vel 3 3) 2 j) 0

theorem ward_rows (m n Ex Ey:ℝ) (d:Data) :
    divergence m d 0=energyLaw m d ∧ divergence m d 1-n*Ex=momentumLaw m n Ex d ∧
    divergence m d 2-n*Ey=3*m*d.vel 1 3+d.mass 3-n*Ey := by
  unfold divergence;simp only [(stress_derivative ..).deriv]
  norm_num [idealTangent,energyLaw,momentumLaw,rest,eps,localRate,expansion] <;> ring

def maxwellDivergence (r U n:ℝ) (d:Data) :=
  deriv (localCurrent r U n (d.charge 1) (d.vel 1 2) (d.vel 1 3) 0) 0+
  deriv (localCurrent r U n (d.charge 2) (d.vel 2 2) (d.vel 2 3) 1) 0+
  deriv (localCurrent r U n (d.charge 3) (d.vel 3 2) (d.vel 3 3) 2) 0

theorem constraint_ward_iff {r m n:ℝ} (rn:r≠0) (un:lapse m n r≠0) (B Ex Ey mag:ℝ) (d:Data) :
    (maxwellDivergence r (lapse m n r) n d=0 ∧ deriv (Matter.origin r m n B Ex Ey mag d 1) 0=0 ∧
      deriv (Matter.origin r m n B Ex Ey mag d 2) 0=0 ∧ deriv (Matter.origin r m n B Ex Ey mag d 3) 0=0) ↔
    (chargeLaw n d=0 ∧ divergence m d 0=0 ∧ divergence m d 1=n*Ex ∧ divergence m d 2=n*Ey) := by
  have R:=Matter.three_constraints rn un B Ex Ey mag d
  have b:=ward_rows m n Ex Ey d
  rw [show maxwellDivergence r (lapse m n r) n d=chargeLaw n d from normal_constraint rn _ _ _,
    R.1.deriv,R.2.1.deriv,R.2.2.deriv]
  constructor
  · rintro ⟨c,t,x,y⟩;rw [c,mul_zero,sub_zero] at t
    exact ⟨c,by linarith only [t,b.1],by linarith only [x,b.2.1],by linarith only [y,b.2.2]⟩
  · rintro ⟨c,t,x,y⟩;refine ⟨c,?_,?_,?_⟩
    · rw [c,mul_zero,sub_zero,←b.1,t,zero_div]
    · linarith only [x,b.2.1]
    · linarith only [y,b.2.2]

/-- The cutoff hypotheses follow from the actual subextremal two-parameter
equation of state, not an independent positivity assumption on the lapse. -/
theorem rn_lapse {r:ℝ} (rn:r≠0) (q h:ℝ) :
    lapse ((1+q^2)*h^3) (2*q*h^2) r=Equation.background (q^2) h r := by
  unfold lapse Equation.background Tensor.black;field_simp [rn];ring

theorem physical_cutoff {r q h:ℝ} (rp:0<h) (hr:h<r) (hot:q^2<3) :
    0<lapse ((1+q^2)*h^3) (2*q*h^2) r := by
  rw [rn_lapse (rp.trans hr).ne'];exact Equation.exterior_positive hot rp hr

end AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Dictionary
