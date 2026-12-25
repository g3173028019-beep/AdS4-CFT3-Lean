import AdS4CFT3.ThermalHairHomogeneousPhysicalFluxEndpoints
import AdS4CFT3.ThermalHairHomogeneousDeformedPotentialBound
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exact homogeneous BF Euler system with the actual backreaction deformation

Use the physical BF variables X=sqrt(r) psi and
N=r sqrt(r) eta/S + X/2. The actual optical master implies

    r X' = N,
    r N' = A N + B X,

    A = 2-r S'/S,
    B = r²/S² (z² + U_deformed).

The coefficient B contains the actual critical cancellation proved
from the same compactified finite-hair geometry. A and B are of order
r^-2, not merely vanishing. Subtracting the resonant logarithmic
primitive L N from X gives a genuine integrable full two-row system
for the BF slope and finite response, without requiring a separately
constructed nonzero static reference solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def homogeneousBFDrift (P:PhysicalWeylProblem) (r:ℝ):ℝ:=
  let q:=physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r
  (-E q/P.s r+P.g*r^2*(P.p r)^2)

def homogeneousBFMassRow (P:PhysicalWeylProblem) (z:ℂ) (r:ℝ):ℂ:=
  (r:ℂ)^2/(P.s r:ℂ)^2*(z^2+(actualHomogeneousDeformedPotential P r:ℂ))

theorem actual_homogeneous_euler_drift_readout (B:WeylBackground P) {r:ℝ} (hr:P.R<r):
    (homogeneousBFDrift P r:ℂ)=2-(r:ℂ)*deriv (realLift P.s) r/(P.s r:ℂ):=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (B.exterior.radius.trans hr).ne'
  have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
  rw [(B.geom.speed r hr).deriv]
  unfold homogeneousBFDrift physicalPath physicalData E ellR speedJet realLift
  push_cast
  field_simp [rn,sn] <;> ring

theorem actual_homogeneous_euler_mass_readout (B:WeylBackground P) {r:ℝ}
    (hr:P.R<r) (z:ℂ):
    homogeneousBFMassRow P z r=
      (r:ℂ)^2/(P.s r:ℂ)^2*(z^2+(actualHomogeneousPotential P r:ℂ))+
        (r:ℂ)*deriv (realLift P.s) r/(2*(P.s r:ℂ))-3/4:=by
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (B.exterior.radius.trans hr).ne'
  have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
  rw [homogeneousBFMassRow,actual_homogeneous_BF_deformation B hr]
  unfold realLift
  field_simp [rn,sn] <;> ring

theorem actual_homogeneous_BF_euler_rows (B:WeylBackground P)
    {z:ℂ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) ψ η)
    {r:ℝ} (hr:P.R<r):
    let X:=homogeneousBFValue ψ
    let N:=homogeneousBFNormal P.s ψ η
    HasDerivAt X (N r/(r:ℂ)) r ∧
    HasDerivAt N (((homogeneousBFDrift P r:ℂ)*N r+homogeneousBFMassRow P z r*X r)/(r:ℂ)) r:=by
  let X:=homogeneousBFValue ψ
  let N:=homogeneousBFNormal P.s ψ η
  have rp:=B.exterior.radius.trans hr
  have rn:(r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have sn:(P.s r:ℂ)≠0:=B.geom.nonzeroSpeed r hr
  have sqrtp:0<Real.sqrt r:=Real.sqrt_pos.mpr rp
  have srn:(Real.sqrt r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr sqrtp.ne'
  have sq:(Real.sqrt r:ℂ)^2=(r:ℂ):=by exact_mod_cast Real.sq_sqrt rp.le
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have S:HasDerivAt (fun t:ℝ=>(P.s t:ℂ)) (deriv (realLift P.s) r) r:=
    (B.geom.speed r hr).differentiableAt.hasDerivAt
  have sqrtJ:HasDerivAt (fun t:ℝ=>(Real.sqrt t:ℂ)) (1/(2*(Real.sqrt r:ℂ))) r:=by
    simpa only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_ofNat] using
      (Real.hasDerivAt_sqrt rp.ne').ofReal_comp
  have Xj:HasDerivAt X (N r/(r:ℂ)) r:=by
    apply (sqrtJ.fun_mul (H.field r hr)).congr_deriv
    unfold N homogeneousBFNormal homogeneousBFValue
    rw [←sq]
    field_simp [srn,sn] <;> ring
  refine ⟨Xj,?_⟩
  have A:=((I.fun_mul sqrtJ).div S sn)
  have J:HasDerivAt N _ r:=((A.fun_mul (H.normal r hr)).fun_add (Xj.div_const 2))
  apply J.congr_deriv
  rw [actual_homogeneous_euler_drift_readout B hr,actual_homogeneous_euler_mass_readout B hr z]
  unfold N homogeneousBFNormal homogeneousBFValue
  simp only [Pi.div_apply]
  rw [←sq]
  field_simp [srn,sn] <;> ring

theorem actual_homogeneous_euler_coefficient_bound (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (Z:ℝ) (Zp:0≤Z):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,∀z:ℂ,‖z‖≤Z→
      ‖homogeneousBFDrift P r‖≤C/r^2∧‖homogeneousBFMassRow P z r‖≤C/r^2:=by
  let q:=physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam
  have E0:Tendsto (fun r=>E (q r)) atTop (𝓝 2):=by
    have J:Continuous (fun x:Coordinates=>E (fromCoordinates P.g P.lam x)):=by
      unfold E fromCoordinates;fun_prop
    have T:=(J.tendsto (uvOrigin P.lam)).comp B.exterior.uv
    have e:E (fromCoordinates P.g P.lam (uvOrigin P.lam))=2:=by
      simp [E,fromCoordinates,uvOrigin]
    rw [e] at T
    apply T.congr'
    filter_upwards with r
    change E (fromCoordinates P.g P.lam
      (physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r))=E (q r)
    rw [physical_normalized_data]
  have F0:Tendsto (fun r=>(q r).F) atTop (𝓝 1):=by
    simpa [q,physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have P0:Tendsto (fun r=>(q r).P) atTop (𝓝 0):=by
    simpa [q,physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 3
  have A0:Tendsto (fun r=> -E (q r)/(q r).F+P.g*(q r).P^2) atTop (𝓝 (-2)):=by
    simpa using ((E0.neg.div F0 one_ne_zero).add ((P0.pow 2).const_mul P.g))
  obtain ⟨A,Ap,AB⟩:=finite_endpoint_bound A0
  obtain ⟨V,Vp,VB⟩:=actual_homogeneous_deformed_global_bound P T B
  have Fh:∀ᶠ r in atTop,(1/2:ℝ)≤(q r).F:=
    (F0.eventually (Ioi_mem_nhds (by norm_num : (1/2:ℝ)<1))).mono (fun r h=>h.le)
  obtain ⟨a,All⟩:=eventually_atTop.mp ((AB.and Fh).and (eventually_gt_atTop (max P.R 1)))
  have ah:max P.R 1<a:=(All a le_rfl).2
  let C:=max A (4*(Z^2+V))
  refine ⟨C,a,Ap.trans (le_max_left _ _),ah,?_⟩
  intro r ar z hz
  obtain ⟨⟨ab,fb⟩,rr⟩:=All r ar
  have rp:0<r:=zero_lt_one.trans ((le_max_right P.R 1).trans_lt rr)
  have hr:P.R<r:=(le_max_left P.R 1).trans_lt rr
  have fp:0<(q r).F:=(by norm_num : (0:ℝ)<1/2).trans_le fb
  have rn:r≠0:=rp.ne'
  have sn:P.s r≠0:=(T.speed r hr).ne'
  have fq:(q r).F=P.s r/r^2:=rfl
  have drift:homogeneousBFDrift P r=(-E (q r)/(q r).F+P.g*(q r).P^2)/r^2:=by
    unfold homogeneousBFDrift q physicalPath physicalData
    field_simp [rn,sn] <;> ring
  have factor:(r:ℂ)^2/(P.s r:ℂ)^2=((1/(q r).F^2/r^2:ℝ):ℂ):=by
    unfold q physicalPath physicalData
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr sn] <;> ring
  have invF:1/(q r).F^2≤4:=(div_le_iff₀ (sq_pos_of_pos fp)).mpr (by nlinarith [sq_nonneg ((q r).F-1/2)])
  have zm:‖z^2+(actualHomogeneousDeformedPotential P r:ℂ)‖≤Z^2+V:=by
    apply (norm_add_le _ _).trans
    rw [norm_pow,Complex.norm_real]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hz 2) (VB r hr)
  constructor
  · rw [drift,norm_div,Real.norm_of_nonneg (sq_nonneg r)]
    exact div_le_div_of_nonneg_right (ab.trans (le_max_left _ _)) (sq_nonneg r)
  · rw [homogeneousBFMassRow,factor,norm_mul,Complex.norm_real,Real.norm_of_nonneg
      (div_nonneg (div_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg r))]
    calc
      _ ≤ (4/r^2)*(Z^2+V):=
        mul_le_mul (div_le_div_of_nonneg_right invF (sq_nonneg r)) zm (norm_nonneg _) (by positivity)
      _ = (4*(Z^2+V))/r^2:=by ring
      _ ≤ C/r^2:=div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg r)

#print axioms actual_homogeneous_BF_euler_rows
end AdS4CFT3.Scalar.Thermal.Homogeneous
