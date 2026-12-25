import AdS4CFT3.DiskQESAngularRadialNonlocalProfile

/-!
# Concrete positive radial rank-one nonlocal state-source response
F[v](t)=F0(t)+λ P(t)∫P(s)v(s)ds is a truly nonlocal
prescribed source. Its actual source Lipschitz constant
on the physical height chart is λ‖P‖₂²; smallness
ε(‖F0‖₂+2λ‖P‖₂²)<1/2 ensures every intermediate
source is safely subcritical and the genuine nonlinear
area-response map is contracting.  No pointwise state
slope bound or fake local-force identification is used.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

structure SmallRadialNonlocalState (eps l : ℝ) (F0 P : ℝ→ℝ) : Prop where
  baseL2 : MemLp F0 2 RadialChartMeasure
  baseMeasurable : Measurable F0
  baseContinuous : ∀t∈Ioo (0:ℝ) 1,ContinuousAt F0 t
  profileL2 : MemLp P 2 RadialChartMeasure
  profileMeasurable : Measurable P
  profileContinuous : ∀t∈Ioo (0:ℝ) 1,ContinuousAt P t
  epsPos : 0<eps
  lambdaNonneg : 0≤l
  small : eps*(radialAffineSourceNorm F0+2*l*(radialAffineSourceNorm P)^2)<1/2

def radialNonlocalSource (F0 P : ℝ→ℝ) (l : ℝ) (v : RadialClosedHeight) (t : ℝ):ℝ :=
  F0 t+(l*radialProfileMoment P v)*P t

theorem radial_nonlocal_source_memLp {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P) (v : RadialClosedHeight):
    MemLp (radialNonlocalSource F0 P l v) 2 RadialChartMeasure :=
  S.baseL2.add (radial_source_scaled_memLp S.profileL2 _)

theorem radial_nonlocal_source_norm_bound {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P) (v : RadialClosedHeight):
    radialAffineSourceNorm (radialNonlocalSource F0 P l v)≤
      radialAffineSourceNorm F0+l*(radialAffineSourceNorm P)^2*‖v‖ := by
  have A:=radial_source_norm_triangle S.baseL2 (radial_source_scaled_memLp S.profileL2 (l*radialProfileMoment P v))
  change radialAffineSourceNorm (radialNonlocalSource F0 P l v)≤_ at A
  rw [radial_source_norm_scaled S.profileL2,abs_mul,abs_of_nonneg S.lambdaNonneg] at A
  have B:=radial_profile_moment_bound S.profileL2 v
  have C:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B S.lambdaNonneg) (radial_affine_source_norm_nonneg P)
  have D:l*(radialAffineSourceNorm P*‖v‖)*radialAffineSourceNorm P=
      l*(radialAffineSourceNorm P)^2*‖v‖:=by ring
  rw [D] at C
  exact A.trans (add_le_add_right C _)

theorem radial_nonlocal_source_difference_norm {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P) (v w : RadialClosedHeight):
    radialAffineSourceNorm (radialNonlocalSource F0 P l v-radialNonlocalSource F0 P l w)≤
      l*(radialAffineSourceNorm P)^2*‖v-w‖ := by
  have A:radialNonlocalSource F0 P l v-radialNonlocalSource F0 P l w=
      fun t=>(l*radialProfileMoment P (v-w))*P t:=by
    funext t
    rw [←radial_profile_moment_difference S.profileL2]
    unfold radialNonlocalSource
    simp only [Pi.sub_apply]
    ring
  rw [A,radial_source_norm_scaled S.profileL2,abs_mul,abs_of_nonneg S.lambdaNonneg]
  have B:=radial_profile_moment_bound S.profileL2 (v-w)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left B S.lambdaNonneg)
    (radial_affine_source_norm_nonneg P)).trans_eq (by ring)

theorem radial_nonlocal_source_half_small {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P) (v : RadialHeightBall):
    eps*radialAffineSourceNorm (radialNonlocalSource F0 P l v.1)<1/2 := by
  have A:=radial_nonlocal_source_norm_bound S v.1
  have B:=mul_le_mul_of_nonneg_left v.2 (mul_nonneg S.lambdaNonneg (sq_nonneg (radialAffineSourceNorm P)))
  have E:l*(radialAffineSourceNorm P)^2*2=2*l*(radialAffineSourceNorm P)^2:=by ring
  rw [E] at B
  exact (mul_le_mul_of_nonneg_left (A.trans (add_le_add_right B _)) S.epsPos.le).trans_lt S.small

theorem radial_nonlocal_source_contraction_factor {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):4*eps*(l*(radialAffineSourceNorm P)^2)<1 := by
  have A:=mul_nonneg S.epsPos.le (radial_affine_source_norm_nonneg F0)
  nlinarith only [S.small,A]

theorem radial_nonlocal_source_small_response {eps l : ℝ} {F0 P : ℝ→ℝ}
    (S : SmallRadialNonlocalState eps l F0 P):
    SmallRadialStateResponse eps (l*(radialAffineSourceNorm P)^2) (radialNonlocalSource F0 P l) :=
  ⟨S.epsPos,mul_nonneg S.lambdaNonneg (sq_nonneg _),radial_nonlocal_source_contraction_factor S,
    fun v=>radial_nonlocal_source_memLp S v.1,
    fun v=>S.baseMeasurable.add (measurable_const.mul S.profileMeasurable),
    fun v t T=>(S.baseContinuous t T).add (continuousAt_const.mul (S.profileContinuous t T)),
    fun v=>(radial_nonlocal_source_half_small S v).le,
    fun v w=>radial_nonlocal_source_difference_norm S v.1 w.1⟩

#print axioms radial_nonlocal_source_norm_bound
#print axioms radial_nonlocal_source_small_response
end AdS4CFT3.DiskQES.Angular
