import AdS4CFT3.TwistedFlavorHandleLocalObservables
/-!
# Exact microscopic criterion for the predicted selected handle coefficient

At leading order no Jacobian determinant, diagonal logarithm, macroscopic
tightness, or continuum quadrature remains to be identified. The necessary
and sufficient residual below is a mean of *off-diagonal original disk*
rows. A cancellation-free, stronger sufficient test is L¹ convergence of
the two row quadratures. The convergence of this last microscopic error
is not an assumption of the rank-exponent theorem and is not claimed here.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Set Finset Filter FlavorCertificate Independent Baryonic Chamber Chamber.Homotopy
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def observedDiskRow {n:ℕ} (p:Region) (k:ℕ) (w:Point n) (i:Fin n) : ℝ :=
  diskPressureRow p w i/Real.sqrt n+|(k:ℝ)*position w i+diskForceRow p w i/Real.sqrt n|

def signedRowDefect {n:ℕ} (p:Region) (η:ℝ) (k:ℕ) (w:Point n) : ℝ :=
  (∑i,(observedDiskRow p k w i-profilePressure p η k (position w i)))/(n:ℝ)

def localQuadratureError {n:ℕ} (p:Region) (η:ℝ) (k:ℕ) (w:Point n) : ℝ :=
  let D:=sortedD p η
  (∑i,(|diskPressureRow p w i/Real.sqrt n-tangentPressure p η k (position w i)|+
    |diskForceRow p w i/Real.sqrt n-tangentForce D k (position w i)|))/(n:ℝ)

theorem force_pressure_row_budget {N:ℕ} (p:Region) (η:ℝ) (k:ℕ) (w:Point N) (i:Fin N) :
    |observedDiskRow p k w i-profilePressure p η k (position w i)|≤
       |diskPressureRow p w i/Real.sqrt N-tangentPressure p η k (position w i)|+
       |diskForceRow p w i/Real.sqrt N-tangentForce (sortedD p η) k (position w i)| := by
  let P:=diskPressureRow p w i/Real.sqrt N;let F:=diskForceRow p w i/Real.sqrt N
  let u:=tangentPressure p η k (position w i);let v:=tangentForce (sortedD p η) k (position w i)
  let x:=(k:ℝ)*position w i
  rw [pressure_from_tangent_rows]
  change |P+|x+F|-(u+|x+v|)|≤|P-u|+|F-v|
  have a:abs (abs (x+F)-abs (x+v))≤|F-v|:=by simpa only [add_sub_add_left_eq_sub] using abs_abs_sub_abs_le_abs_sub (x+F) (x+v)
  rw [show P+|x+F|-(u+|x+v|)=(P-u)+(|x+F|-|x+v|) by ring]
  exact (abs_add_le ..).trans (add_le_add_right a _)

theorem signed_defect_budget {n:ℕ} (p:Region) (η:ℝ) (k:ℕ) (w:Point n) :
    |signedRowDefect p η k w|≤localQuadratureError p η k w := by
  unfold signedRowDefect localQuadratureError;dsimp only
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n (α:=ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n (α:=ℝ))
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (s:=univ) (fun i _=>force_pressure_row_budget p η k w i)

theorem finite_signed_defect {n k:ℕ} (hk:0<k) {p:Region} {η:ℝ} {w:Point n}
    (S:State p (levelTime k hk) η w) :
    signedRowDefect p η k w=(absoluteSelfForce p w+diskPairSum p w)/sizeScale n-
      empirical (position w) (profilePressure p η k) := by
  unfold signedRowDefect observedDiskRow
  simp only [←original_absolute_row hk S,sum_sub_distrib,sum_add_distrib,←sum_div]
  dsimp only [empirical,absoluteSelfForce,diskPairSum,diskPressureRow,sizeScale]
  ring

/-- This is an unconditional convergence statement about the original
physical roots, not an implication from an unspecified continuum limit.
The explicit finite residual need not have a limit. -/
theorem original_coefficient_minus_row_defect {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>Real.log ‖physicalHandle k p η (w n)‖/sizeScale n-signedRowDefect p η k (w n))
      atTop (𝓝 (predictedHandleCoefficient (sortedD p η) k)) := by
  have e:=genuine_short_handle_law hk ha hb h w S
  have mac:=genuine_unclipped_handle_sampler hk ha hb h w S
  have both:=e.add mac
  rw [zero_add] at both
  apply both.congr;intro n
  rw [finite_signed_defect hk (S n)];ring

/-- Sharp equivalence. This is the *signed mean* criterion and can allow
the two microscopic substitutions to compensate. -/
theorem original_coefficient_iff_local_rows {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>Real.log ‖physicalHandle k p η (w n)‖/sizeScale n)
      atTop (𝓝 (predictedHandleCoefficient (sortedD p η) k)) ↔
    Tendsto (fun n=>signedRowDefect p η k (w n)) atTop (𝓝 0) := by
  have exact_part:=original_coefficient_minus_row_defect hk ha hb h w S
  constructor
  · intro limit
    simpa only [sub_sub_cancel,sub_self] using limit.sub exact_part
  · intro limit
    simpa only [sub_add_cancel,add_zero] using exact_part.add limit

/-- Non-canceling sufficient condition: the signed chiral row and the
positive handle-pressure row both converge in mean absolute error to
twice their *proved* radial masses times the physical local density. -/
theorem original_coefficient_of_two_disk_quadratures {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (w:∀n,Point n)
    (S:∀n,State p (levelTime k hk) η (w n))
    (rows:Tendsto (fun n=>localQuadratureError p η k (w n)) atTop (𝓝 0)) :
    Tendsto (fun n=>Real.log ‖physicalHandle k p η (w n)‖/sizeScale n)
      atTop (𝓝 (predictedHandleCoefficient (sortedD p η) k)) := by
  apply (original_coefficient_iff_local_rows hk ha hb h w S).mpr
  apply squeeze_zero_norm' _ rows;filter_upwards with n
  rw [Real.norm_eq_abs];exact signed_defect_budget p η k (w n)

#print axioms original_coefficient_iff_local_rows
#print axioms original_coefficient_of_two_disk_quadratures
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
