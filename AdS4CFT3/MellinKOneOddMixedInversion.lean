import AdS4CFT3.MellinKOneEulerOrthogonality
import AdS4CFT3.MellinKOneOddMixedSpectrum
import Mathlib.MeasureTheory.Function.JacobianOneDim
/-!
# Physical k=1 Lorentzian inversion of the original odd mixed cuts

Restore the z̄ coordinate, actual Euler lightcone block, source scales
and supermultiplet mixing. Apart from taking the published resummed
source expressions and inversion map as physics input, the odd sector
is derived throughout. The legacy all-spin Euler/Rodrigues result and
its long import chain are not used as hypotheses.
-/
namespace AdS4CFT3.MellinKOneOddMixedInversion
open Real MeasureTheory Set Filter
open MellinOddKKHalfResolvent (unit ray)
open MellinOddKKHalfSpinProjection (shadow polynomial)
open MellinKOneOddMixedSources (Channel degree monoms slice coordinate)
open MellinKOneEulerResolvent (euler)
open MellinKOneOddMixedSpectrum (pref longNorm plusOdd semishortRhs semishortOdd gammaOdd)
noncomputable section

def block (n:ℕ) (z:ℝ) : ℝ :=
  z^n*∫t,t^n*(1-t)^n/(1-z+z*t)^(n+1) ∂unit

theorem coordinate_jacobian (f:ℝ→ℝ) :
    (∫ z,f z ∂unit)=∫x,(coordinate x)^2*f (coordinate x) ∂ray:=by
  have image:coordinate '' Ioi 0=Ioo 0 1:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have pos:0<x:=hx
      constructor
      · unfold coordinate;positivity
      · unfold coordinate;rw [div_lt_one (by positivity)];linarith
    · rintro ⟨hp,hl⟩
      refine ⟨1/z-1,?_,?_⟩
      · change 0<1/z-1
        rw [sub_pos,lt_div_iff₀ hp];linarith
      · unfold coordinate;field_simp;ring
  have D:=integral_image_eq_integral_abs_deriv_smul
    (f:=coordinate) (f':=fun x=> -(coordinate x)^2) measurableSet_Ioi
    (fun x (hx:x∈Ioi (0:ℝ))=>by
      have pos:0<x:=hx
      have e:=((hasDerivAt_id x).const_add 1).inv (by change 1+x≠0;positivity)
      apply HasDerivAt.hasDerivWithinAt
      convert! e using 1
      · funext y;simp [coordinate,Pi.inv_apply]
      · simp [coordinate,div_eq_mul_inv])
    (by intro x hx y hy eqn;simpa [coordinate] using eqn) f
  rw [image] at D
  unfold unit ray
  rw [D]
  apply integral_congr_ae
  filter_upwards with x
  simp [abs_of_nonneg (sq_nonneg (coordinate x)),smul_eq_mul]

theorem block_transformed (n:ℕ) {x:ℝ} (hx:0<x):
    coordinate x*block n (coordinate x)=euler n x:=by
  unfold block euler
  rw [←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have T:0<t:=ht.1
  have z:0<coordinate x:=by unfold coordinate;positivity
  have pole:1-coordinate x+coordinate x*t=coordinate x*(x+t):=by
    unfold coordinate;field_simp;ring
  rw [pole,mul_pow,pow_succ (coordinate x) n]
  field_simp <;> ring

def rawIntegral (s:Channel) (n:ℕ) : ℝ := ∫z,block n z/z*slice s z ∂unit

theorem raw_odd (s:Channel) (n:ℕ) (reg:degree s+1≤n):
    rawIntegral s n=6*(MellinKOneOddMixedSources.scale s:ℝ)*π^2*
      (shadow n (monoms s):ℝ):=by
  let C:ℝ:=(MellinKOneOddMixedSources.scale s:ℝ)
  have transform:rawIntegral s n=(9*C*π)*
      (∫x,euler n x*(sqrt x*polynomial (monoms s) x) ∂ray):=by
    unfold rawIntegral
    rw [coordinate_jacobian,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have pos:0<x:=hx
    have z:0<coordinate x:=by unfold coordinate;positivity
    rw [MellinKOneOddMixedSources.transformed s pos,←block_transformed n pos]
    dsimp [C]
    field_simp [z.ne'] <;> ring
  rw [transform,(MellinOddKKHalfSpinProjection.cut (monoms s) reg
    (MellinKOneEulerOrthogonality.actual_kernel n)).2]
  dsimp [C];ring

/-- The CH normalization in the [0040] z channel, with its separately
known OPE convention, makes the odd physical answer positive. -/
def protectedOdd (j:ℕ):ℝ:=(pref (j+2):ℝ)/(16384*π^2)*rawIntegral .plus (j+2)
def orientedRhs (j:ℕ):ℝ:= -((pref (j+2):ℝ)/(16384*π^2)*rawIntegral .semishort (j+2))
def anomalousOdd (j:ℕ):ℝ:=(longNorm j:ℝ)/((-1536)*π^2)*rawIntegral .anomalous (j+2)

theorem plus_actual (j:ℕ) (physical:4≤j) : protectedOdd j=(plusOdd j:ℝ):=by
  unfold protectedOdd plusOdd
  rw [raw_odd _ _ (by change 5≤j+2;omega)]
  norm_num [MellinKOneOddMixedSources.scale]
  field_simp [Real.pi_ne_zero] <;> ring

theorem oriented_actual (j:ℕ) (physical:5≤j) : orientedRhs j=(semishortRhs j:ℝ):=by
  unfold orientedRhs semishortRhs
  rw [raw_odd _ _ (by change 6≤j+2;omega)]
  norm_num [MellinKOneOddMixedSources.scale]
  field_simp [Real.pi_ne_zero] <;> ring

def semishortPhysical (j:ℕ):ℝ:=
  (orientedRhs j-(MellinKOneOddMixedSpectrum.left j:ℝ)*protectedOdd (j-1)-
    (3/4)*protectedOdd (j+1))/(MellinKOneOddMixedSpectrum.mid j:ℝ)
theorem semishort_actual (j:ℕ) (physical:5≤j) :
    semishortPhysical j=(semishortOdd j:ℝ):=by
  unfold semishortPhysical semishortOdd
  rw [oriented_actual j physical,plus_actual _ (by omega),plus_actual _ (by omega)]
  push_cast <;> rfl

theorem gamma_actual (j:ℕ) (physical:6≤j) : anomalousOdd j=(gammaOdd j:ℝ):=by
  unfold anomalousOdd gammaOdd
  rw [raw_odd _ _ (by change 7≤j+2;omega)]
  norm_num [MellinKOneOddMixedSources.scale]
  field_simp [Real.pi_ne_zero] <;> ring

theorem three_direct_inversions :
    protectedOdd 4=9367839068651520/6298655363 ∧
    semishortPhysical 5=1688849860263936/72177105 ∧
    anomalousOdd 6= -663932318515200/2956811:=by
  rw [plus_actual 4 (by decide),semishort_actual 5 (by decide),gamma_actual 6 (by decide),
    MellinKOneOddMixedSpectrum.odd_measurements.1,MellinKOneOddMixedSpectrum.odd_measurements.2.1,
    MellinKOneOddMixedSpectrum.odd_measurements.2.2]
  norm_num
#print axioms raw_odd
#print axioms three_direct_inversions
end
end AdS4CFT3.MellinKOneOddMixedInversion
