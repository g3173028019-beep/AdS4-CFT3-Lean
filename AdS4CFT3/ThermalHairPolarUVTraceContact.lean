import AdS4CFT3.ThermalHairPolarUVWardSource
import AdS4CFT3.ThermalHairPolarSpectralCondition

/-!
# Logarithmic BF trace contact at quadratic order in background and wave

The finite scalar part of the Hamiltonian trace is not zero at the BF
bound. Besides the two source-times-response terms it contains the local
source-source term, and the calculation controls the log-enhanced normal
remainders of *both* the equilibrium and the fluctuation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Real Set Filter Hamilton
open scoped Topology

def virial (L X Y U W : ℂ) := Y*W-(3/2)*(X*W+Y*U)+3*X*U/L
def anomaly (γ : ℝ) (A B a b : ℂ) := 2*(γ:ℂ)*(A*a+(3/2)*(B*a+A*b))

theorem virial_subtraction {L : ℂ} (n : L≠0) (X Y U W A a : ℂ) :
    virial L X Y U W=Y*W+
      (3/2)*((X-L*A)*a+A*(U-L*a))+3*(X-L*A)*(U-L*a)/L-
      (3/2)*((X/L)*(L*(W-a))+(L*(Y-A))*(U/L)) := by
  unfold virial;field_simp [n] <;> ring

theorem virial_limit {μ : ℝ} (p : 0<μ) {v u : ℝ→ℂ} {A B a b : ℂ}
    (H : StrongBF μ v A B) (U : StrongBF μ u a b) :
    Tendsto (fun r=>virial (qCutScaleLog μ r:ℂ) (weighted v r) (physicalNormal v r) (weighted u r) (physicalNormal u r))
      atTop (𝓝 (A*a+(3/2)*(B*a+A*b))) := by
  have i:=qBFLog_toTop p
  have inv:Tendsto (fun r=>(qCutScaleLog μ r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp i)
  have T0:=(H.normal_value p).mul (U.normal_value p)
  have T1:=((H.response.mul_const a).add (U.response.const_mul A)).const_mul (3/2:ℂ)
  have T2:=(((H.response.const_mul 3).mul U.response).mul inv)
  have T3:=(((H.normalized p).mul U.slope).add (H.slope.mul (U.normalized p))).const_mul (3/2:ℂ)
  apply (show Tendsto (fun r=>physicalNormal v r*physicalNormal u r+
      (3/2)*((weighted v r-(qCutScaleLog μ r:ℂ)*A)*a+A*(weighted u r-(qCutScaleLog μ r:ℂ)*a))+
      3*(weighted v r-(qCutScaleLog μ r:ℂ)*A)*(weighted u r-(qCutScaleLog μ r:ℂ)*a)/(qCutScaleLog μ r:ℂ)-
      (3/2)*((weighted v r/(qCutScaleLog μ r:ℂ))*((qCutScaleLog μ r:ℂ)*(physicalNormal u r-a))+
      ((qCutScaleLog μ r:ℂ)*(physicalNormal v r-A))*(weighted u r/(qCutScaleLog μ r:ℂ)))) atTop
      (𝓝 (A*a+(3/2)*(B*a+A*b))) by
    simpa only [div_eq_mul_inv,mul_zero,zero_mul,add_zero,sub_zero] using ((T0.add T1).add T2).sub T3).congr'
  filter_upwards [i.eventually (eventually_ne_atTop 0)] with r n
  exact (virial_subtraction (Complex.ofReal_ne_zero.mpr n) ..).symm

theorem StrongBF.radius_normal {μ : ℝ} (p : 0<μ) {v : ℝ→ℂ} {a b : ℂ} (U : StrongBF μ v a b) :
    Tendsto (fun r : ℝ=>(r:ℂ)^2*deriv v r) atTop (𝓝 0) := by
  have i:Tendsto (fun r : ℝ=>((r^(1/2:ℝ):ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_inv,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)))
  apply (show Tendsto (fun r : ℝ=>((r^(1/2:ℝ):ℝ):ℂ)⁻¹*physicalNormal v r-(3/2)*((r:ℂ)*v r)) atTop (𝓝 0) by
    simpa only [zero_mul,mul_zero,sub_zero] using (i.mul (U.normal_value p)).sub ((U.radius_field p).const_mul (3/2:ℂ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r er
  unfold physicalNormal;rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add er,Real.rpow_one];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos er (1/2:ℝ)).ne'] <;> ring

theorem background_strong_complex {R μ : ℝ} {φ : ℝ→ℝ} {q : QBFTrace} (V : QBFScalarTraceAt μ φ q)
    (P : ∀r,R<r → DifferentiableAt ℝ φ r) : StrongBF μ (fun r=>(φ r:ℂ)) q.source q.response := by
  constructor
  · apply ((Complex.continuous_ofReal.tendsto q.response).comp V.response).congr'
    filter_upwards with r;dsimp [weighted,qBFScaledX];push_cast;ring
  · apply (show Tendsto (fun r : ℝ=>((qCutScaleLog μ r*(qBFScaledY φ r-q.source):ℝ):ℂ)) atTop (𝓝 0) by
      simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp V.slope).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    have j:=((P r e).hasDerivAt.ofReal_comp).deriv
    dsimp [qBFScaledY,qBFScaledX,physicalNormal];rw [j];push_cast;ring

def traceMatter (g γ μ : ℝ) (D S φ : ℝ→ℝ) (u : ℝ→ℂ) (r : ℝ) :=
  (r:ℂ)^3*(2*(γ:ℂ)*(((S r:ℂ)/(D r:ℂ))*((deriv φ r:ℝ):ℂ)*deriv u r-
    (qPotentialD g (φ r):ℂ)*u r)+3*(matterCounterSlope γ μ φ r:ℂ)*u r)

theorem true_trace_matter {g γ R μ : ℝ} {D S φ : ℝ→ℝ} (F : Rates D S φ)
    (O : Tendsto (fun r : ℝ=>S r/D r-r^2) atTop (𝓝 (-1))) (P : ∀r,R<r → DifferentiableAt ℝ φ r) (p : 0<μ)
    {q : QBFTrace} (V : QBFScalarTraceAt μ φ q) {u : ℝ→ℂ} {a b : ℂ} (U : StrongBF μ u a b) :
    Tendsto (traceMatter g γ μ D S φ u) atTop (𝓝 (anomaly γ q.source q.response a b)) := by
  let v:=fun r=>(φ r:ℂ)
  have B:=background_strong_complex V P
  have n:Tendsto (fun r : ℝ=>(r:ℂ)^2*((deriv φ r:ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,pow_two,mul_assoc,Complex.ofReal_mul,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp F.normalFast
  have o:Tendsto (fun r : ℝ=>(S r:ℂ)/(D r:ℂ)-(r:ℂ)^2) atTop (𝓝 (-1)):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (-1:ℝ)).comp O
  have i:=FirstJet.inverseRadius.value
  have v1:Tendsto (fun r : ℝ=>(r:ℂ)*(φ r:ℂ)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp F.scalarFast
  have G:=(((o.mul n).mul (U.radius_normal p)).mul i)
  have quart:=(((v1.pow 3).mul (U.radius_field p)).mul i)
  let VQ:=fun r=>virial (qCutScaleLog μ r:ℂ) (weighted v r) (physicalNormal v r) (weighted u r) (physicalNormal u r)
  let GQ:=fun r : ℝ=>(((S r:ℂ)/(D r:ℂ)-(r:ℂ)^2)*((r:ℂ)^2*((deriv φ r:ℝ):ℂ)))*((r:ℂ)^2*deriv u r)*(r:ℂ)⁻¹
  let TQ:=fun r : ℝ=>((r:ℂ)*(φ r:ℂ))^3*((r:ℂ)*u r)*(r:ℂ)⁻¹
  have G0:Tendsto GQ atTop (𝓝 0):=by simpa only [mul_zero,zero_mul] using G
  have T0:Tendsto TQ atTop (𝓝 0):=by simpa only [mul_zero,zero_mul] using quart
  have V0:Tendsto VQ atTop (𝓝 ((q.source:ℂ)*a+(3/2)*((q.response:ℂ)*a+(q.source:ℂ)*b))):=virial_limit p B U
  have TOT:=(((V0.add G0).sub (T0.const_mul (g:ℂ))).const_mul (2*(γ:ℂ)))
  simp only [mul_zero,add_zero,sub_zero] at TOT
  apply TOT.congr'
  filter_upwards [eventually_gt_atTop (max R 0),(qBFLog_toTop p).eventually (eventually_ne_atTop 0)] with r er l
  have rp:= (le_max_right R 0).trans_lt er
  have js:deriv v r=((deriv φ r:ℝ):ℂ):=((P r ((le_max_left ..).trans_lt er)).hasDerivAt.ofReal_comp).deriv
  have ps:((r^(3/2:ℝ):ℝ):ℂ)^2=(r:ℂ)^3:=by exact_mod_cast qBFPowerSquare rp
  dsimp only [GQ,TQ,VQ,virial,physicalNormal,weighted,traceMatter];rw [js]
  dsimp only [v,qPotentialD,matterCounterSlope];push_cast
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr l]
  ring_nf;rw [ps] <;> ring

#print axioms true_trace_matter
end AdS4CFT3.Scalar.Thermal.Polar.UV
