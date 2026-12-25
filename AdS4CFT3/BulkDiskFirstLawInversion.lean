import AdS4CFT3.BulkDiskHomogeneousGaussLaw

/-!
# All disk first laws are equivalent to the radial Einstein constraint

The observable derivative uses the actual UV-subtracted metric area;
the vacuum ball boost is contracted with independent proper matter
energy T_nn on the three-dimensional wedge slice. In the homogeneous
time-symmetric sector, equality of the modular first laws on all
radii gives the pointwise Hamiltonian-constraint density back by
inverting the ball kernel. This is not a reconstruction of all
components of Einstein's equations from one sector.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace AdS4CFT3.BulkDiskModular

def boundedFG (R : ℝ) (h : ℝ→ℝ) (t : ℝ) := R^3*t*h (R*t)
def entropicArea (L G R : ℝ) (h : ℝ→ℝ) (η : ℝ) := 2*π*L^2/(4*G)*responseArea (boundedFG R h) η
def localKillingLapse (L R z ρ : ℝ) := L/z*(π/R*(R^2-z^2-ρ^2))
def modularRaw (L R : ℝ) (c : ℝ→ℝ) := 2*π*∫z in (0:ℝ)..R,
  ∫ρ in (0:ℝ)..crossRadius R z,sliceVolume L z ρ*localKillingLapse L R z ρ*(z^4*c z)

theorem actual_lapse {L R z : ℝ} (lp : 0<L) (Z : 0<z) (ρ : ℝ) :
    boost R (v4 0 ρ 0 z)=localKillingLapse L R z ρ • futureNormal L z := by
  rw [center_time]; ext i; fin_cases i <;> simp [localKillingLapse,futureNormal,v4] <;>
    field_simp [lp.ne',Z.ne'] <;> ring

theorem raw_energy (L : ℝ) {R : ℝ} (rp : 0<R) (c : ℝ→ℝ) :
    modularRaw L R c=modularFromSource L R c := by
  have E : (∫z in (0:ℝ)..R,∫ρ in (0:ℝ)..crossRadius R z,sliceVolume L z ρ*localKillingLapse L R z ρ*(z^4*c z))=
      (π*L^4/(4*R))*ballTransform c R := by
    unfold ballTransform; rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_uIoo; intro z T; rw [uIoo_of_le rp.le] at T
    have Z := T.1
    have radial : (∫ρ in (0:ℝ)..crossRadius R z,sliceVolume L z ρ*localKillingLapse L R z ρ*(z^4*c z))=
        π*L^4/R*c z*(∫ρ in (0:ℝ)..crossRadius R z,ρ*(R^2-z^2-ρ^2)) := by
      rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro ρ _
      unfold sliceVolume localKillingLapse; dsimp; field_simp [Z.ne',rp.ne'] <;> ring
    have B : 0≤R^2-z^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr T.2.le) (show 0≤R+z by linarith [T.1])]
    dsimp only []; rw [radial,transverse_integral B]; ring
  unfold modularRaw modularFromSource energyPref; rw [E]; ring

theorem FG_response_identity {h : ℝ→ℝ} (H : NormalizableFG h) {R : ℝ} (rp : 0<R) :
    responseValue (boundedFG R h)=1/(2*R)*(∫z in (0:ℝ)..R,areaWeight R z*h z) := by
  let F:=fun z=>areaWeight R z*h z
  have I:=intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) F R
  simp only [smul_eq_mul,mul_zero,mul_one] at I
  change responseValue (boundedFG R h)=1/(2*R)*(∫z in (0:ℝ)..R,F z)
  rw [←I]; unfold responseValue
  rw [←mul_assoc,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro t _; dsimp [F,areaWeight,boundedFG]; field_simp [rp.ne'] <;> ring

theorem true_metric_moment {L G R : ℝ} (rp : 0<R) {h : ℝ→ℝ} (H : NormalizableFG h) :
    HasDerivAt (entropicArea L G R h) (metricMoment L G R h) 0 := by
  have C : Continuous (boundedFG R h) := by have HC:=H.metric_cont; unfold boundedFG; fun_prop
  apply ((actual_response C).const_mul (2*π*L^2/(4*G))).congr_deriv
  rw [FG_response_identity H rp]; unfold metricMoment; ring

def DiskBalance (L G R : ℝ) (h c : ℝ→ℝ) : Prop :=
  HasDerivAt (entropicArea L G R h) (boundaryModular R (CFTDensity L G (h 0))-modularRaw L R c) 0

theorem constraint_implies_first_law {L G : ℝ} (lp : 0<L) (gp : 0<G)
    {h c : ℝ→ℝ} (H : NormalizableFG h) (Einstein : EqOn c (fgMatter L G h) (Ioi 0))
    {R : ℝ} (rp : 0<R) : DiskBalance L G R h c := by
  have same : ballTransform c R=ballTransform (fgMatter L G h) R := by
    apply intervalIntegral.integral_congr_uIoo; intro z Z; rw [uIoo_of_le rp.le] at Z
    dsimp only []; rw [Einstein Z.1]
  apply (true_metric_moment (L:=L) (G:=G) rp H).congr_deriv
  rw [raw_energy L rp]; unfold modularFromSource; rw [same]
  have K:=bulk_flux_formula H lp gp rp; unfold modularFromSource at K; linarith only [K]

theorem recover_constraint_on_window {L G a b : ℝ} (lp : 0<L) (gp : 0<G) (a0 : 0≤a)
    {h c : ℝ→ℝ} (H : NormalizableFG h) (C : RadialDensity c)
    (laws : ∀R∈Ioo a b,DiskBalance L G R h c) : EqOn c (fgMatter L G h) (Ioo a b) := by
  have eq : EqOn (ballTransform c) (ballTransform (fgMatter L G h)) (Ioo a b) := by
    intro r S; have rp:=a0.trans_lt S.1
    have actual:=true_metric_moment (L:=L) (G:=G) rp H
    have eq:=actual.unique (laws r S)
    rw [raw_energy L rp] at eq
    have K:=bulk_flux_formula H lp gp rp
    have K' : energyPref L r*ballTransform c r=energyPref L r*ballTransform (fgMatter L G h) r := by
      unfold modularFromSource at eq K; linarith only [eq,K]
    have p : 0<energyPref L r := by unfold energyPref; positivity
    exact (mul_right_inj' p.ne').mp K'
  exact fun r S=>all_balls_injective C (matter_regular H L G) a0 S eq

theorem all_disks_iff_local {L G : ℝ} (lp : 0<L) (gp : 0<G)
    {h c : ℝ→ℝ} (H : NormalizableFG h) (C : RadialDensity c) :
    (∀R>0,DiskBalance L G R h c) ↔ EqOn c (fgMatter L G h) (Ioi 0) := by
  constructor
  · intro laws r R
    exact recover_constraint_on_window (a:=(0:ℝ)) (b:=r+1) lp gp le_rfl H C (fun s S=>laws s S.1) ⟨R,by linarith⟩
  · exact fun ein _ R=>constraint_implies_first_law lp gp H ein R

#print axioms raw_energy
#print axioms all_disks_iff_local
end AdS4CFT3.BulkDiskModular
