import AdS4CFT3.DiskQESDipoleBranches
import AdS4CFT3.DiskQESAngularSources

/-!
# Exceptional dipole Green response to an actual distributed force

The n=1 Jacobi equation is not obtained by substituting n=1 into
the singular ±n normalization. The genuine reduction-of-order
basis with unit flux jump gives a different Green inversion, valid
for split-weighted actual sources (and thus compact-interior
continuous leading sources). The physical current obeys the
correct dipole Jacobi equation pointwise on the entire interior.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole
open AnnularRT

def fromRim (j : ℝ→ℝ) (t : ℝ) := ∫x in (0:ℝ)..t,rimMode x*j x
def toAxis (j : ℝ→ℝ) (t : ℝ) := ∫x in t..1,axisMode x*j x
def response (j : ℝ→ℝ) (t : ℝ) := -axisMode t*fromRim j t-rimMode t*toAxis j t
def responseSlope (j : ℝ→ℝ) (t : ℝ) := -axisSlope t*fromRim j t-rimSlope t*toAxis j t
def responseFlux (j : ℝ→ℝ) (t : ℝ) := -axisFlux t*fromRim j t-rimFlux t*toAxis j t

structure SplitDipoleSource (j : ℝ→ℝ) : Prop where
  interiorContinuous : ContinuousOn j (Ioo 0 1)
  rimIntegral : ∀t∈Ioo (0:ℝ) 1,IntervalIntegrable (fun s=>rimMode s*j s) volume 0 t
  axisIntegral : ∀t∈Ioo (0:ℝ) 1,IntervalIntegrable (fun s=>axisMode s*j s) volume t 1

theorem compact_dipole_products {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Continuous (fun t=>rimMode t*j t) ∧ Continuous (fun t=>axisMode t*j t) :=
  ⟨Angular.supported_product J (fun _ T=>(rim_deriv ⟨T.1.le,T.2⟩).continuousAt),
   Angular.supported_product J (fun _ T=>(axis_deriv ⟨T.1.le,T.2⟩).continuousAt)⟩

theorem compact_dipole_is_split {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    SplitDipoleSource j := by
  obtain ⟨A,B⟩:=compact_dipole_products J
  exact ⟨J.continuous.continuousOn,fun t _=>A.intervalIntegrable _ _,fun t _=>B.intervalIntegrable _ _⟩

theorem split_dipole_coef_d {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fromRim j) (rimMode t*j t) t ∧ HasDerivAt (toAxis j) (-(axisMode t*j t)) t := by
  have A (x:ℝ) (X:x∈Ioo (0:ℝ) 1):ContinuousAt (fun x=>rimMode x*j x) x :=
    (rim_deriv ⟨X.1.le,X.2⟩).continuousAt.mul (S.interiorContinuous.continuousAt (Ioo_mem_nhds X.1 X.2))
  have B (x:ℝ) (X:x∈Ioo (0:ℝ) 1):ContinuousAt (fun x=>axisMode x*j x) x :=
    (axis_deriv ⟨X.1.le,X.2⟩).continuousAt.mul (S.interiorContinuous.continuousAt (Ioo_mem_nhds X.1 X.2))
  exact ⟨intervalIntegral.integral_hasDerivAt_right (S.rimIntegral t T)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo A t T) (A t T),
    intervalIntegral.integral_hasDerivAt_left (S.axisIntegral t T)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo B t T) (B t T)⟩

theorem dipole_response_deriv {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (response j) (responseSlope j t) t := by
  obtain ⟨A,B⟩:=split_dipole_coef_d S T
  apply (((axis_deriv ⟨T.1.le,T.2⟩).neg.fun_mul A).fun_sub ((rim_deriv ⟨T.1.le,T.2⟩).fun_mul B)).congr_deriv
  unfold responseSlope;simp only [Pi.neg_apply];ring

theorem dipole_response_current {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    radialWeight t*deriv (response j) t=responseFlux j t := by
  rw [(dipole_response_deriv S T).deriv]
  unfold responseSlope responseFlux
  rw [←axis_current T,←rim_current T];ring

theorem dipole_response_flux_d {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (responseFlux j) (angularWeight t*response j t+j t) t := by
  obtain ⟨A,B⟩:=split_dipole_coef_d S T
  apply (((axis_equation T).neg.fun_mul A).fun_sub ((rim_equation T).fun_mul B)).congr_deriv
  unfold response;simp only [Pi.neg_apply];linear_combination (j t)*normalized_W T

theorem actual_weighted_dipole_equation {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (fun x=>radialWeight x*deriv (response j) x)
      (angularWeight t*response j t+j t) t := by
  apply (dipole_response_flux_d S T).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X using dipole_response_current S X

theorem dipole_green_below {t x : ℝ} (H : x≤t):green t x= -rimMode x*axisMode t := by
  simp [green,min_eq_right H,max_eq_left H]

theorem dipole_green_above {t x : ℝ} (H : t≤x):green t x= -rimMode t*axisMode x := by
  simp [green,min_eq_left H,max_eq_right H]

theorem actual_dipole_weighted_convolution {j : ℝ→ℝ} (S : SplitDipoleSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    IntervalIntegrable (fun x=>green t x*j x) volume 0 1 ∧
      (∫x in (0:ℝ)..1,green t x*j x)=response j t := by
  let F:=fun x=>green t x*j x
  let A:=fun x=> -axisMode t*(rimMode x*j x)
  let B:=fun x=> -rimMode t*(axisMode x*j x)
  have E (x:ℝ) (X:x≤t):F x=A x:=by unfold F A;rw [dipole_green_below X];ring
  have G (x:ℝ) (X:t≤x):F x=B x:=by unfold F B;rw [dipole_green_above X];ring
  have Aint:IntervalIntegrable A volume 0 t:=(S.rimIntegral t T).const_mul _
  have Bint:IntervalIntegrable B volume t 1:=(S.axisIntegral t T).const_mul _
  have L:IntervalIntegrable F volume 0 t:=Aint.congr_uIoo (fun x X=>by
    rw [uIoo_of_le T.1.le] at X;exact (E x X.2.le).symm)
  have R:IntervalIntegrable F volume t 1:=Bint.congr_uIoo (fun x X=>by
    rw [uIoo_of_le T.2.le] at X;exact (G x X.1.le).symm)
  refine ⟨L.trans R,?_⟩
  change (∫x in (0:ℝ)..1,F x)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals L R,
    intervalIntegral.integral_congr_Ioo_of_le T.1.le (g:=A) (fun x X=>E x X.2.le),
    intervalIntegral.integral_congr_Ioo_of_le T.2.le (g:=B) (fun x X=>G x X.1.le)]
  unfold A B response fromRim toAxis
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];ring

#print axioms actual_weighted_dipole_equation
#print axioms actual_dipole_weighted_convolution
end AdS4CFT3.DiskQES.Dipole
