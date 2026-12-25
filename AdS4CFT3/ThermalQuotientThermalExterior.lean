import AdS4CFT3.ThermalQuotientThermalAmplitude
import AdS4CFT3.ThermalQuotientHairFullEinstein
/-! Exterior regularity at the prescribed physical temperature, not just
a local-in-the-radial-coordinate perturbation. Transfer all 16 Einstein
components to the new fixed-boundary branch via the general certificate. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter AdS4CFT3.Graviton
open scoped Topology
noncomputable section
lemma qSquare_at_zero:Tendsto (fun a:ℝ=>a^2) (𝓝 0) (𝓝 0):=by simpa[Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).tendsto
def qThermalK (g γ s:ℝ):QProfile:=qFreeK g γ (qFixedC g γ s) (qFixedW g γ s)
lemma qThermalK_cont (g γ:ℝ):ContinuousAt (qThermalK g γ) 0:=by
  obtain ⟨d,D⟩:=qFixedW_strict g γ;obtain ⟨c,C⟩:=qFixedC_strict g γ
  have J:=qSection_smooth g γ (qFixedY g γ 0)
  have B:ContDiffAt ℝ 1 (qCSection g γ) (qFixedW g γ 0):=qShapeC_smooth contDiffAt_fst J.1 J.2.1 rfl
  have K:ContinuousAt (qKSection g γ) (qFixedW g γ 0):=J.2.2.continuousAt
  have K1:=K.comp D.continuousAt;have B1:=B.continuousAt.comp D.continuousAt
  exact K1.add ((C.hasDerivAt.continuousAt.sub B1).smul continuousAt_const)
lemma qThermalK_small (g γ:ℝ):∀ᶠ s:ℝ in 𝓝 0,|s| *‖qThermalK g γ s‖<1:=by
  have T:ContinuousAt (fun s:ℝ=>|s| *‖qThermalK g γ s‖) 0:=continuousAt_id.abs.mul (qThermalK_cont g γ).norm
  exact T.eventually_lt continuousAt_const (by simp)
lemma qPositive_black_of_flux {R u:ℝ}(A:0<R)(U:0<u)(m:ℝ)(P:0<qAreaP (qShapeShift R) u-2*u*m):0<qBlack (R/sqrt u) (qVacMass R+R^3*m):=by
  have V:=Real.sqrt_pos.mpr U
  have Q:=qSchwarzschild_weight A U;change sqrt u*qBlack (R/sqrt u) (qVacMass R)/R^2=qAreaP (qShapeShift R) u at Q
  have D:qBlack (R/sqrt u) (qVacMass R+R^3*m)=qBlack (R/sqrt u) (qVacMass R)-2*R^2*sqrt u*m:=by unfold qBlack;field_simp[A.ne',V.ne'] <;> ring
  have J:sqrt u*qBlack (R/sqrt u) (qVacMass R+R^3*m)/R^2=qAreaP (qShapeShift R) u-2*u*m:=by rw[D,←Q];field_simp[A.ne'];linear_combination (-2*R^2*m)*(Real.sq_sqrt U.le)
  rw[←J] at P;exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right (pow_pos A 2)).mp P) V.le
theorem fixed_thermal_areal (g γ:ℝ):∀ᶠ a:ℝ in 𝓝 0,
    let R:=qFixedR g γ (a^2);let v:=qFixedField g γ a;let m:=qAreaMass g γ (qShapeShift R) v
    QArealExterior g γ R (qPhysM R m) (qPull R (qSolvedLapse γ v)) (qPull R v):=by
  filter_upwards[qSquare_at_zero.eventually (fixed_boundary_integral g γ),qSquare_at_zero.eventually (fixed_boundary_shape g γ),qSquare_at_zero.eventually (qThermalK_small g γ)] with a Y T S
  let s:=a^2;let c:=qFixedC g γ s;let y:=qFixedY g γ s;let w:QSD:=(s,y);let R:=qFixedR g γ s;let v:=qFixedField g γ a
  have A:0<R:=Real.exp_pos _;have V:=qFromRatio_seed (qHairH_reg a y.1)
  apply qArealData_of_compact g γ A V (fun u U=>(qFromRatio_jet (qHairH_reg a y.1) ⟨U.1,U.2.le⟩).differentiableAt) (fun u U=>qHairField_diff2 a y.1 U)
  · intro u U;apply qPositive_black_of_flux A U.1
    have B:=qFree_Kmetric g γ a c Y U;let e:QInterval:=⟨u,Ioo_subset_Icc_self U⟩
    rw[show qShapeShift R=s*c from T];change 0<qAreaP (s*c) u-2*u*qAreaMass g γ (s*c) v u
    change qAreaP (s*c) u-2*u*qAreaMass g γ (s*c) v u=(1+s*qFreeK g γ c w e)*qP u at B
    rw[B];apply mul_pos _ (mul_pos (sub_pos.mpr U.2) (Real.rpow_pos_of_pos U.1 _))
    have H:|s*qFreeK g γ c w e|<1:=by rw[abs_mul];exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((qFreeK g γ c w).norm_coe_le_norm e) (abs_nonneg _)) S
    change 0<1+s*qFreeK g γ c w e;linarith[(abs_lt.mp H).1]
  · intro u U;rw[show qShapeShift R=s*c from T];exact free_radius_KG g γ a c Y U
theorem prescribed_thermal_four_dimensional {g γ:ℝ}(G:0≤g)(Y:0<γ):∀ᶠ d:ℝ in 𝓝[>]0,
    let a:=qThermAmplitude G Y d;let R:=qFixedR g γ (a^2);let v:=qFixedField g γ a;let m:=qAreaMass g γ (qShapeShift R) v;let φ:=qPull R v
    0<a ∧ Tendsto (qConeReading g γ R v) (𝓝[<](1:ℝ)) (𝓝 (2-d)) ∧
    ∃F:I→Field,(∀x η,eval F x η=qArealGrid g γ (qPhysM R m) (qPull R (qSolvedLapse γ v)) φ (R+x) η) ∧
    ∀x η,0<x→∀i j:I,qActualRic F x η i j=(-3+2*γ*qPotential g (φ (R+x)))*(if i=j then (eval F x η i).v else 0)+(if i=0 ∧ j=0 then 2*γ*(deriv φ (R+x))^2 else 0):=by
  have L:=qThermAmplitude_limit G Y
  filter_upwards[L.eventually self_mem_nhdsWithin,(L.mono_right nhdsWithin_le_nhds).eventually (fixed_thermal_areal g γ),exact_prescribed_temperature G Y] with d A E T
  have C:=fixed_thermal_cone g γ (qThermAmplitude G Y d);rw[T] at C
  exact ⟨A,C,qEinsteinField E,qEinsteinField_jet E,exact_chart_einstein E⟩
#print axioms prescribed_thermal_four_dimensional
end
end AdS4CFT3.Scalar.Thermal
