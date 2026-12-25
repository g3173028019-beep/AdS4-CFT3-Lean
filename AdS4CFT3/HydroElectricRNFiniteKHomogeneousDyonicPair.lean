import AdS4CFT3.HydroElectricRNFiniteKHomogeneousOpticalClosedJets
/-!
# Actual homogeneous two-polarization F/J and zero-momentum Hodge potential

The genuine Cartesian vector gauge is h_vx,h_vy and A_x,A_y,
without any division by k. The full electric displacement
includes both inverse-metric charge contacts. The actual
radial F/J derivatives, Maxwell and Bianchi rows follow from
the independent physical k=0 optical masters. At nonzero
frequency the rotated local potential is recovered by
s^{-1} contraction with the temporal index instead of k^{-1}.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.ComponentCompat.Homogeneous ExtremalAxial HotAxial DyonicBulk

def homogeneousXYMetric (x y:AxialEFComponents):EFMetricTangent:=⟨0,0,x.vy,y.vy,0,0,0,0,0,0⟩
def homogeneousXYPair (a f s:ℂ) (x dx y dy:AxialEFComponents):Pair:=
  ⟨⟨0,s*x.gaugeY,s*y.gaugeY,0,-dy.gaugeY,dx.gaugeY⟩,
    ⟨0,-dx.gaugeY,-dy.gaugeY,0,s*y.gaugeY+a*y.vy-f*dy.gaugeY,
      -a*x.vy-s*x.gaugeY+f*dx.gaugeY⟩⟩
def homogeneousXYPairD (a f fp s:ℂ) (x dx ddx y dy ddy:AxialEFComponents):Pair:=
  ⟨⟨0,s*dx.gaugeY,s*dy.gaugeY,0,-ddy.gaugeY,ddx.gaugeY⟩,
    ⟨0,-ddx.gaugeY,-ddy.gaugeY,0,s*dy.gaugeY+a*dy.vy-fp*dy.gaugeY-f*ddy.gaugeY,
      -a*dx.vy-s*dx.gaugeY+fp*dx.gaugeY+f*ddx.gaugeY⟩⟩
lemma homogeneous_density_exact (a f s:ℂ) (x dx y dy:AxialEFComponents):
    let Q:=homogeneousXYPair a f s x dx y dy
    Q.J=actualDensityTangent f a 0 (homogeneousXYMetric x y) Q.F:=by
  unfold homogeneousXYPair actualDensityTangent
  dsimp only
  rw [actual_charge_density_metric,Hodge_coeffs]
  simp only [homogeneousXYMetric,electricMetricDensity,magneticMetricDensity,chargeMetricFactor,lin]
  congr 1 <;>ring

def homogeneousOpticalPair (a:ℝ) (s Bx By:ℂ) (Lx Dx Ly Dy:ℝ→ℂ) (u:ℝ):Pair:=
  homogeneousXYPair (a:ℂ) (f a u:ℂ) s (homogeneousV Lx Bx u) (homogeneousVD Lx Dx u)
    (homogeneousV Ly By u) (homogeneousVD Ly Dy u)
def homogeneousOpticalPairD (a:ℝ) (s Bx By:ℂ) (Lx Dx Ly Dy:ℝ→ℂ) (u:ℝ):Pair:=
  homogeneousXYPairD (a:ℂ) (f a u:ℂ) (fp a u:ℂ) s (homogeneousV Lx Bx u) (homogeneousVD Lx Dx u)
    (homogeneousVDD a s Lx Dx u) (homogeneousV Ly By u) (homogeneousVD Ly Dy u) (homogeneousVDD a s Ly Dy u)

theorem actual_homogeneous_pair_derivatives {a:ℝ} {s:ℂ} (ha:0≤a) (h3:a≤3) (S:0≤s.re) (s0:s≠0)
    {Lx Dx Ly Dy:ℝ→ℂ} (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy) (Bx By:ℂ)
    {u:ℝ} (U:u∈Ioo 0 1):
    ActualPairDeriv (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy)
      (homogeneousOpticalPairD a s Bx By Lx Dx Ly Dy) u:=by
  have PX:=actual_homogeneous_optical_closed_jet ha h3 S s0 X Bx
  have PY:=actual_homogeneous_optical_closed_jet ha h3 S s0 Y By
  have fD:HasDerivAt (fun x:ℝ=>(f a x:ℂ)) (fp a u:ℂ) u:=(fp_is_deriv a u).ofReal_comp
  have XD:HasDerivAt Lx (Dx u) u:=(PX.all 2).slope u U
  have YD:HasDerivAt Ly (Dy u) u:=(PY.all 2).slope u U
  have XD2:HasDerivAt Dx (homogeneousOpticalAccel a s Lx Dx u) u:=(PX.all 2).second u U
  have YD2:HasDerivAt Dy (homogeneousOpticalAccel a s Ly Dy u) u:=(PY.all 2).second u U
  have XB:HasDerivAt (vectorB Lx Bx) (vectorBd Lx u) u:=(PX.all 0).slope u U
  have YB:HasDerivAt (vectorB Ly By) (vectorBd Ly u) u:=(PY.all 0).slope u U
  refine ⟨⟨hasDerivAt_const _ _,XD.const_mul s,YD.const_mul s,hasDerivAt_const _ _,YD2.neg,XD2⟩,
    ⟨hasDerivAt_const _ _,XD2.neg,YD2.neg,hasDerivAt_const _ _,?_,?_⟩⟩
  · apply (((YD.const_mul s).fun_add (YB.const_mul (a:ℂ))).fun_sub (fD.fun_mul YD2)).congr_deriv
    simp [homogeneousOpticalPairD,homogeneousXYPairD,homogeneousVD,homogeneousVDD];ring
  · exact (((XB.const_mul (-(a:ℂ))).fun_sub (XD.const_mul s)).fun_add (fD.fun_mul XD2)).congr_deriv (by
      simp [homogeneousOpticalPairD,homogeneousXYPairD,homogeneousV,homogeneousVD,homogeneousVDD];ring)

theorem actual_homogeneous_pair_maxwell {a:ℝ} {s:ℂ} (ha:0≤a) (h3:a≤3) (S:0≤s.re) (s0:s≠0)
    {Lx Dx Ly Dy:ℝ→ℂ} (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy) (Bx By:ℂ):
    ActualMaxwellBianchiOn s 0 (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy)
      (homogeneousOpticalPairD a s Bx By Lx Dx Ly Dy):=by
  refine ⟨fun u U=>actual_homogeneous_pair_derivatives ha h3 S s0 X Y Bx By U,?_,?_⟩
  · intro u U i
    have lx:=homogeneous_optical_equation ha h3 S s0 X U
    have ly:=homogeneous_optical_equation ha h3 S s0 Y U
    fin_cases i <;>simp [divMode,entry,homogeneousOpticalPair,homogeneousOpticalPairD,homogeneousXYPair,
      homogeneousXYPairD,homogeneousV,homogeneousVD,homogeneousVDD,vectorBd]
    · linear_combination (norm:=ring) lx
    · linear_combination (norm:=ring) ly
  · intro u U
    constructor <;>simp [homogeneousOpticalPair,homogeneousOpticalPairD,homogeneousXYPair,homogeneousXYPairD,
      homogeneousV,homogeneousVD,homogeneousVDD] <;>ring

def homogeneousModePotential (s:ℂ) (F:Two):ModePotential:=⟨0,F.vu/s,F.vx/s,F.vy/s⟩
lemma homogeneous_potential_D {s:ℂ} {P D:ℝ→Two} {u:ℝ} (A:ActualTwoDeriv P D u):
    ActualPotentialDeriv (fun x=>homogeneousModePotential s (P x)) (fun x=>homogeneousModePotential s (D x)) u:=
  ⟨hasDerivAt_const u 0,A.vu.div_const s,A.vx.div_const s,A.vy.div_const s⟩
lemma homogeneous_local_field {s:ℂ} (s0:s≠0) {F D:Two} (B:BianchiMode s 0 F D):
    fieldOfModePotential s 0 (homogeneousModePotential s F) (homogeneousModePotential s D)=F:=by
  have b:F.xy=0:=by
    apply (mul_eq_zero.mp ?_).resolve_left s0
    simpa using B.vzy
  have p:D.vx=s*F.ux:=by have e:=B.vuz;linear_combination (norm:=ring) -e
  have q:D.vy= -s*F.yu:=by linear_combination (norm:=ring) -B.vuy
  unfold fieldOfModePotential homogeneousModePotential
  rw [p,q]
  cases F
  cases D
  dsimp only at b p q ⊢
  congr 1
  all_goals first | (simpa [b]) | (field_simp [s0] <;>ring)

theorem actual_homogeneous_rotated_potential {s:ℂ} (s0:s≠0) {C CD:ℝ→Pair}
    (A:ActualMaxwellBianchiOn s 0 C CD) (c b:ℂ):
    let P:=fun u=>rotate c b (C u)
    let PD:=fun u=>rotate c b (CD u)
    ActualMaxwellBianchiOn s 0 P PD∧∀u∈Ioo (0:ℝ) 1,
      ActualPotentialDeriv (fun x=>homogeneousModePotential s (P x).F) (fun x=>homogeneousModePotential s (PD x).F) u∧
      fieldOfModePotential s 0 (homogeneousModePotential s (P u).F) (homogeneousModePotential s (PD u).F)=(P u).F:=by
  let M:=actual_bulk_Maxwell_rotate A c b
  exact ⟨M,fun u U=>⟨homogeneous_potential_D (M.deriv u U).F,homogeneous_local_field s0 (M.Bianchi u U)⟩⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
