import AdS4CFT3.ThermalHairShearWarpedEinstein
import AdS4CFT3.ThermalHairShearHyperbolicOrbit

/-!
# The Palatini axial curl in the actual (t,r) metric

For g_tt=−DS and g_rr=D/S the angular warp is r² and the base
volume is D. Raising both indices of the orbit exterior derivative
gives D r⁴ F^{tr}=W. The lower-index curl divergence occurring in
δRic_ai yields exactly −S W′ and −z W/S. Therefore the previously
solved invariant orbit system is the curvature-derived Einstein
equation, not merely a formally similar second-order radial problem.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.AxialGeometry
open Shear
open Set Filter
open scoped Topology

/-- The background ΓΓ correction from both warp connections in
Ric_ij vanishes at n=2, after, not before, contraction. -/
def angularGG (r : ℝ) (dr : V1) (i j : I) :=
  ∑ p:C,∑ l:C,(gamma r dr p p l*gamma r dr l (.inr i) (.inr j)-
    gamma r dr p (.inr j) l*gamma r dr l (.inr i) p)

theorem background_warp_contractions {r : ℝ} (hr : r≠0) (dr : V1) (i j : I) :
    angularGG r dr i j=0 := by
  simp only [angularGG,warp_gamma_eq dr hr]
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_sum_type,warpGamma,Fin.sum_univ_two,delta] <;> field_simp <;> ring

/-- The intrinsic sectional curvature is K. The only extra partial
connection derivative in the angular component is ∂_a(−r Dᵃr).
This gives exactly the background angular multiplier removed above. -/
theorem background_angular_ricci (K : ℝ) {r : ℝ} (hr : r≠0) (dr : V1) (Hess : V2) (i j : I) :
    K*delta i j-(∑ a:I,signO a*(dr a^2+r*Hess a a))*delta i j+angularGG r dr i j=
    backgroundAngular K r dr Hess*delta i j := by
  rw [background_warp_contractions hr]
  simp only [backgroundAngular,innerO,boxRadius,Fin.sum_univ_two]
  ring

/-- Sum of the two nonzero Levi-Civita trace pieces in the static orbit
chart; γᵗₜᵣ+γʳᵣᵣ is independent of the blackening slope. -/
theorem areal_volume_trace {d s : ℝ} (p : d≠0) (w : s≠0) (dp sp : ℝ) :
    (dp*s+d*sp)/(2*(d*s))+((dp*s-d*sp)/s^2)/(2*(d/s))=dp/d := by
  field_simp; ring

theorem densitized_tr {d s r : ℝ} (p : d≠0) (w : s≠0) (br dt z : ℂ) :
    (d:ℂ)*(r:ℂ)^4*(-((d:ℂ)*(s:ℂ))⁻¹)*((s:ℂ)/(d:ℂ))*(z*br-dt)=
    (r:ℂ)^4/(d:ℂ)*(dt-z*br) := by
  field_simp [Complex.ofReal_ne_zero.mpr p,Complex.ofReal_ne_zero.mpr w]; ring

/-- In the signed raised curl the connection acting on the free index
vanishes by symmetry. Lowering that index introduces g_tt/D=−S and
g_rr/D=1/S; F^{rt}=−F^{tr} supplies the radial minus sign. -/
def arealPolarization (s r m : ℝ) (z W dW bt br : ℂ) : ℂ × ℂ :=
  ((-(s:ℂ)*dW/(r:ℂ)^2+(m:ℂ)*bt)/2,
   (-z*W/((s:ℂ)*(r:ℂ)^2)+(m:ℂ)*br)/2)

theorem raised_curl_derivative {d : ℝ} (p : d≠0) (Dprime : ℝ) (W Wprime : ℂ) :
    (Wprime*(d:ℂ)-W*(Dprime:ℂ))/(d:ℂ)^2+
      ((Dprime:ℂ)/(d:ℂ))*(W/(d:ℂ))=Wprime/(d:ℂ) := by
  field_simp [Complex.ofReal_ne_zero.mpr p]; ring

theorem invariant_equations_iff {r s m : ℝ} (R : r≠0) (S : s≠0) (z W dW bt br : ℂ) :
    arealPolarization s r m z W dW bt br=(0,0) ↔
      dW=(m:ℂ)*(r:ℂ)^2/(s:ℂ)*bt ∧ z*W=(m:ℂ)*(s:ℂ)*(r:ℂ)^2*br := by
  have rn:=Complex.ofReal_ne_zero.mpr R
  have sn:=Complex.ofReal_ne_zero.mpr S
  constructor
  · intro e
    have y:=congrArg Prod.fst e; have x:=congrArg Prod.snd e
    simp only [arealPolarization,Prod.fst,Prod.snd] at y x
    constructor
    · field_simp [rn,sn] at y ⊢
      linear_combination -y
    · field_simp [rn,sn] at x ⊢
      linear_combination -x
  · rintro ⟨A,B⟩
    apply Prod.ext <;> simp only [arealPolarization,Prod.fst,Prod.snd]
    · rw [A]; field_simp [rn,sn]; ring
    · field_simp [rn,sn]
      linear_combination -B

theorem projected_einstein_vanish {R m : ℝ} {z : ℂ} {D S : ℝ→ℝ} {Bt Br W : ℝ→ℂ}
    (H : AxialOrbit R m z D S Bt Br W) (p : 0<R) (s : ∀ r,R<r → S r≠0) {r : ℝ} (e : R<r) :
    arealPolarization (S r) r m z (W r) (deriv W r) (Bt r) (Br r)=(0,0) := by
  apply (invariant_equations_iff (p.trans e).ne' (s r e) ..).mpr
  constructor
  · rw [(H.tLaw r e).deriv]
    unfold densityTime; ring
  · rw [H.rLaw r e]
    unfold densityRadial; ring

#print axioms background_angular_ricci
#print axioms projected_einstein_vanish
end AdS4CFT3.Scalar.Thermal.AxialGeometry
