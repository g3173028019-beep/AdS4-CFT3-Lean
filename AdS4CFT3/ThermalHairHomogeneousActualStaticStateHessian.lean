import AdS4CFT3.ThermalHairHomogeneousActualStaticMetricReality
import AdS4CFT3.ThermalHairHomogeneousStaticThermalStateHessian
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalSusceptibility

/-!
# Actual finite-hair static physical state Hessian and its sign criterion

After proving that both independently constructed
temperature/BF columns are real, the physical
entropy/vev state response is an ordinary symmetric
two-by-two real matrix. The area entropy normalization
σ=Vol/(G k), scalar work normalization N=γVol/(4πG)
and actual radial reciprocity yield the required
cross-coefficient symmetry. Positive quadratic
response holds exactly when the fixed-entropy scalar
slope and the physical canonical determinant have the
proper signs. This characterizes the linear static
thermodynamic quadratic form, not all-mode dynamics
or a nonlinear local minimum without a genuine chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency

namespace StaticMetricBasis
variable {P:PhysicalWeylProblem} (M:StaticMetricBasis P)
def realStateResponse (k d₀ l p₀ κ vol G:ℝ):RealStaticStateResponse:=
  let C:=M.thermalSourceMatrix k d₀ l p₀ κ
  ⟨C.tA.re,C.tJ.re,C.jA.re,C.jJ.re,C.αA.re,C.αJ.re,vol/(G*k),P.g*staticThermalEnergyScale vol G⟩

theorem actual_real_thermal_columns {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (κ:ℝ):
    let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
    C.tA.im=0∧C.tJ.im=0∧C.jA.im=0∧C.jJ.im=0∧C.αA.im=0∧C.αJ.im=0:=by
  obtain ⟨a,b,c,d,ha,hJ⟩:=M.actual_static_basis_real A B T
  have H:conj (M.ρa P.R)=M.ρa P.R:=Complex.conj_eq_iff_im.mpr ha
  have J:conj (M.ρJ P.R)=M.ρJ P.R:=Complex.conj_eq_iff_im.mpr hJ
  refine ⟨?_,?_,?_,?_,a,c⟩
  · apply Complex.conj_eq_iff_im.mp
    unfold thermalSourceMatrix temperatureScalar actualMovingGravityVariation
    simp only [map_add,map_sub,map_mul,map_div₀,Complex.conj_ofReal,map_ofNat,map_zero,map_one]
    rw [H]
  · apply Complex.conj_eq_iff_im.mp
    unfold thermalSourceMatrix temperatureThermal actualMovingGravityVariation
    simp only [map_add,map_sub,map_mul,map_div₀,Complex.conj_ofReal,map_ofNat,map_zero,map_one]
    rw [J]
  · change ((κ:ℂ)*M.boundary.αa-M.boundary.βa).im=0
    simp [Complex.sub_im,Complex.mul_im,a,b]
  · change ((κ:ℂ)*M.boundary.αJ-M.boundary.βJ).im=0
    simp [Complex.sub_im,Complex.mul_im,c,d]

theorem actual_real_state_reciprocity
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (gn:G≠0):
    let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
    H.σ*H.ta=H.N*(H.αa*H.jJ-H.αJ*H.ja):=by
  let C:=M.thermalSourceMatrix A.k d₀ l p₀ κ
  obtain ⟨ta,tJ,ja,jJ,αa,αJ⟩:=M.actual_real_thermal_columns A B T κ
  change C.αA.im=0 at αa
  change C.αJ.im=0 at αJ
  change C.jA.im=0 at ja
  change C.jJ.im=0 at jJ
  have E:=M.actual_temperature_scalar_reciprocity A B T κ
  have F:=congrArg Complex.re E
  change C.tA.re=((P.g:ℂ)*((staticHawkingTemperature A.k:ℝ):ℂ)*
      (C.αA*C.jJ-C.αJ*C.jA)).re at F
  simp only [←Complex.ofReal_mul,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
     αa,αJ,ja,jJ,mul_zero,zero_mul,sub_zero] at F
  change (vol/(G*A.k))*C.tA.re=
    (P.g*staticThermalEnergyScale vol G)*(C.αA.re*C.jJ.re-C.αJ.re*C.jA.re)
  rw [F]
  unfold staticHawkingTemperature staticThermalEnergyScale
  field_simp [gn,T.gravity.ne',Real.pi_ne_zero] <;> ring

theorem actual_static_state_positive_sign_iff
    {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    (κ vol G:ℝ) (vp:0<vol) (gp:0<G) (an:M.boundary.αa.re≠0):
    let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
    (∀S α:ℝ,S≠0∨α≠0→0<H.quadratic S α)↔
      0<H.ja/H.αa∧0< -H.det/H.αa:=by
  let H:=M.realStateResponse A.k d₀ l p₀ κ vol G
  have sn:0<H.σ:=div_pos vp (mul_pos gp T.gravity)
  have Np:0<H.N:=mul_pos B.gpos (div_pos vp (mul_pos (mul_pos (by norm_num) Real.pi_pos) gp))
  have E:=H.actual_state_positive_iff_signs sn.ne' an (M.actual_real_state_reciprocity A B T κ vol G gp.ne')
  have e1:0<H.N*H.ja/H.αa↔0<H.ja/H.αa:=by
    rw [mul_div_assoc,mul_pos_iff]
    simp [Np,Np.not_gt]
  have e2:0< -H.N*H.det/(H.σ*H.αa)↔0< -H.det/H.αa:=by
    have e: -H.N*H.det/(H.σ*H.αa)=(H.N/H.σ)*(-H.det/H.αa):=by
      field_simp [sn.ne',an] <;> ring
    rw [e,mul_pos_iff]
    simp [div_pos Np sn,(div_pos Np sn).not_gt]
  exact E.trans (and_congr e1 e2)

end StaticMetricBasis

#print axioms StaticMetricBasis.actual_real_state_reciprocity
#print axioms StaticMetricBasis.actual_static_state_positive_sign_iff
end AdS4CFT3.Scalar.Thermal.Homogeneous
