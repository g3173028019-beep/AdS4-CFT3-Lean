import AdS4CFT3.HydroElectricRNFiniteKHotAxialTrueShear
/-!
# Actual finite-temperature axial covariant Einstein-Maxwell rows

Use the original physical regular EF gauge with B=nA/4,
not the separately normalized canonical electric master.
The actual two master equations imply all direct odd
Einstein rows at arbitrary 0<a<3, and Maxwell's full
metric-dependent displacement obeys its true divergence.
The result takes the very same continuous radial jets,
so is valid also for the static sector without division by s.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open Polar Polar.ComponentCompat ExtremalAxial DyonicBulk

lemma hot_axial_background_coef {a u:ℝ} {B:Background} (U:u≠0)
    (aE:B.a=(a:ℂ)) (xE:B.x=(u:ℂ)) (fE:B.f=(f a u:ℂ)) (pE:B.fp=(fp a u:ℂ)):
    axialBackgroundCoef B=0:=by
  unfold axialBackgroundCoef
  rw [aE,xE,fE,pE]
  unfold f fp
  push_cast
  field_simp [ofReal_ne_zero.mpr U]
  ring

theorem actual_hot_axial_Einstein {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ} (ha:0<a) (hk:k≠0)
    (M:MixedEF a (k^2) (k*n) s Y DY A DA) {D DD:ℝ→AxialEFComponents}
    (J:ClosedAxialJets (hotAxialPhysicalEF a k n s Y DY A) D DD)
    {u:ℝ} (U:u∈Ioo 0 1) {B:Background} (aE:B.a=(a:ℂ)) (xE:B.x=(u:ℂ))
    (fE:B.f=(f a u:ℂ)) (pE:B.fp=(fp a u:ℂ)):
    ∀i j:Fin 4,axialOddEinstein B s (I*(k:ℂ)) (hotAxialPhysicalEF a k n s Y DY A u) (D u) (DD u) i j=0:=by
  let e:=hotAxialPhysicalEF a k n s Y DY A u
  let d:=D u
  let dd:=DD u
  obtain ⟨Z,R,YD,AD,ZD,RD,E,F⟩:=M.equation u U
  have dE:d=hotAxialSlope a k n s (Y u) (DY u) (A u) Z (DA u) u:=hot_actual_axial_slope U YD ZD AD J
  have H:d.vy-s*e.uy= -(k:ℂ)*(u:ℂ)*Y u+(n:ℂ)*(u:ℂ)^2*A u:=hot_actual_shear_identity hk M J U
  have C:dd.vy-s*d.uy= -(k:ℂ)*(Y u+(u:ℂ)*DY u)+(n:ℂ)*(2*(u:ℂ)*A u+(u:ℂ)^2*DA u):=
    hot_actual_shear_derivative hk M J U
  have BG:=hot_axial_background_coef U.1.ne' aE xE fE pE
  have a0:B.a≠0:=aE ▸ ofReal_ne_zero.mpr ha.ne'
  have x0:B.x≠0:=xE ▸ ofReal_ne_zero.mpr U.1.ne'
  have u0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have k0:(k:ℂ)≠0:=ofReal_ne_zero.mpr hk
  have G:axialEinsteinUY B s (I*(k:ℂ)) e d dd=0:=by
    rw [axial_einstein_uy_constraint B s _ e d dd BG,H,C,xE,dE]
    change 2*((n:ℂ)/4*DA u)*(u:ℂ)^2-
      (-(k:ℂ)*(Y u+(u:ℂ)*DY u)+(n:ℂ)*(2*(u:ℂ)*A u+(u:ℂ)^2*DA u))/2+
      (-(k:ℂ)*(u:ℂ)*Y u+(n:ℂ)*(u:ℂ)^2*A u)/(u:ℂ)-
      (I*(k:ℂ))^2*((Y u-(u:ℂ)*DY u)/(k:ℂ))/2=0
    rw [mul_pow,I_sq]
    field_simp [u0,k0]
    ring
  have Vrel:=axial_einstein_vy_constraint B s (I*(k:ℂ)) e d dd BG
  rw [G,mul_zero,sub_zero,H] at Vrel
  have V0:axialEinsteinVY B s (I*(k:ℂ)) e d dd=0:=by
    rw [Vrel,xE,fE]
    dsimp [e,hotAxialPhysicalEF,hotAxialVy,axialEFUy]
    rw [mul_pow,I_sq]
    field_simp [k0]
    ring
  have X:axialEinsteinZY B s (I*(k:ℂ)) e d=0:=by
    rw [axial_einstein_zy_constraint,H,dE,xE,fE,pE]
    dsimp [e,hotAxialPhysicalEF,hotAxialVy,hotAxialSlope,axialEFUy]
    unfold mixY V c0 f fp at E
    unfold f fp
    push_cast at E ⊢
    field_simp [u0,k0]
    linear_combination (norm:=ring) -I*(u:ℂ)^2*E
  exact axial_odd_all_einstein_zero B s _ e d dd a0 x0
    ((axial_einstein_vy_direct B s _ e d dd a0 x0).trans V0)
    ((axial_einstein_uy_direct B s _ e d dd a0 x0).trans G)
    ((axial_einstein_zy_direct B s _ e d dd a0 x0).trans X)

/-- Every odd Maxwell divergence row, with the actual first radial
    derivative of the densitized contravariant field. -/
theorem actual_hot_axial_Maxwell {a k n:ℝ} {s:ℂ} {Y DY A DA:ℝ→ℂ} (hk:k≠0) (charge:n^2=4*a)
    (M:MixedEF a (k^2) (k*n) s Y DY A DA) {D DD:ℝ→AxialEFComponents}
    (J:ClosedAxialJets (hotAxialPhysicalEF a k n s Y DY A) D DD) {u:ℝ} (U:u∈Ioo 0 1) (j:Fin 4):
    ∃Q:ℂ,HasDerivAt (fun v=>axialOddDensity (a:ℂ) (f a v:ℂ) s (I*(k:ℂ))
      (hotAxialPhysicalEF a k n s Y DY A v) (D v) 1 j) Q u∧
      s*axialOddDensity (a:ℂ) (f a u:ℂ) s (I*(k:ℂ)) (hotAxialPhysicalEF a k n s Y DY A u) (D u) 0 j+
      Q+I*(k:ℂ)*axialOddDensity (a:ℂ) (f a u:ℂ) s (I*(k:ℂ)) (hotAxialPhysicalEF a k n s Y DY A u) (D u) 2 j=0:=by
  let e:=hotAxialPhysicalEF a k n s Y DY A u
  let d:=D u
  obtain ⟨Z,R,YD,AD,ZD,RD,E,F⟩:=M.equation u U
  have G:HasDerivAt (fun v=>(D v).gaugeY) ((DD u).gaugeY) u:=(J.all 2).second u U
  have A':HasDerivAt (fun v=>(n:ℂ)/4*A v) (d.gaugeY) u:=(J.all 2).slope u U
  have V':HasDerivAt (hotAxialVy a k s Y DY) d.vy u:=(J.all 0).slope u U
  have fD:HasDerivAt (fun v:ℝ=>(f a v:ℂ)) (fp a u:ℂ) u:=(fp_is_deriv a u).ofReal_comp
  have H:=hot_actual_shear_identity hk M J U
  obtain ⟨gD,gDD⟩:=hot_actual_photon_jets M J U RD
  let Q:ℂ:=(fp a u:ℂ)*d.gaugeY+(f a u:ℂ)*(DD u).gaugeY-s*d.gaugeY-(a:ℂ)*d.vy
  by_cases jE:j=3
  · subst j
    refine ⟨Q,?_,?_⟩
    · have H0:=((fD.fun_mul G).fun_sub (A'.const_mul s)).fun_sub (V'.const_mul (a:ℂ))
      apply H0.congr_of_eventuallyEq
      filter_upwards [] with x
      rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,hotAxialPhysicalEF]
    · rw [axial_odd_density_components,axial_odd_density_components]
      simp only [axialOddDensityMatrix]
      norm_num
      change s*(-d.gaugeY+(a:ℂ)*e.uy)+Q+I*(k:ℂ)*(I*(k:ℂ)*e.gaugeY)=0
      have N:((n:ℂ)^2)=4*(a:ℂ):=by exact_mod_cast charge
      change d.vy-s*e.uy= _ at H
      unfold Q
      change d.gaugeY=(n:ℂ)/4*DA u at gD
      rw [gD,gDD]
      change _ + _ + I*(k:ℂ)*(I*(k:ℂ)*((n:ℂ)/4*A u))=0
      unfold mixA V at F
      push_cast at F ⊢
      linear_combination (norm:=ring) (n:ℂ)/4*F-(a:ℂ)*H-
        ((k:ℂ)*(u:ℂ)*Y u/4)*N+(k:ℂ)^2*((n:ℂ)/4*A u)*I_sq
  · refine ⟨0,?_,?_⟩
    · apply (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [] with v
      rw [axial_odd_density_components]
      simp [axialOddDensityMatrix,jE]
    · rw [axial_odd_density_components,axial_odd_density_components]
      simp [axialOddDensityMatrix,jE]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
