import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarLocalJets
import AdS4CFT3.HydroElectricRNFiniteKHotAxialHigherCore
/-!
# Continuation of the true polar second derivative using analytic tip data
The loc analytic polar extension identifies the actual
second derivative in a punctured horizon interval.
The nonsingular bulk equation identifies it everywhere
else. Filling the actual limit at x=0 yields a genuine
continuous second jet on the whole radial interval, with
no Re(s) restriction.
-/
noncomputable section
set_option maxHeartbeats 150000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar ComponentCompat

lemma local_fill_continuous {raw loc:ℝ→ℂ} {r:ℝ} (r0:0<r)
    (C:ContinuousOn raw (Ioc 0 1)) (A:ContinuousAt loc 0) (E:EqOn raw loc (Ioo 0 r)):
    ContinuousOn (fun x=>if x=0 then loc 0 else raw x) (Icc 0 1):=by
  apply HotAxial.light_fill_continuous C
  apply (A.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds r0)] with x X H
  exact (E ⟨X,H⟩).symm

lemma local_fill_eqOn {raw loc:ℝ→ℂ} {r:ℝ} (E:EqOn raw loc (Ioo 0 r)):
    EqOn (fun x=>if x=0 then loc 0 else raw x) loc (Ico 0 r):=by
  intro x X
  rcases X.1.eq_or_lt with H|H
  · subst x;simp
  · change (if x=0 then loc 0 else raw x)=loc x
    rw [if_neg H.ne']
    exact E ⟨H,X.2⟩

def continuedPolarSecond (a K c:ℝ) (s:ℂ) (Y D g:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then iteratedDeriv 2 g 0 else lightAccelOf a K c s Y D x

lemma polar_light_accel_continuous {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    {s:ℂ} {Y D:ℝ→ℂ} (B:Regular a K c s Y D):
    ContinuousOn (lightAccelOf a K c s Y D) (Ioc 0 1):=by
  have H:MapsTo (fun x:ℝ=>1-x) (Ioc 0 1) (Ico 0 1):=by
    intro x X;exact ⟨by linarith [X.2],by linarith [X.1]⟩
  have Fc:ContinuousOn (fun u:ℝ=>(f a u:ℂ)) (Ico 0 1):=
    fun u _=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
  have Pc:ContinuousOn (fun u:ℝ=>(fp a u:ℂ)-2*s) (Ico 0 1):=by unfold fp;fun_prop
  have Lc:ContinuousOn (fun u:ℝ=>(potential a K c u:ℂ)) (Ico 0 1):=by
    intro u U
    have E:=denom_positive ha hot.le K0 rt (Ico_subset_Icc_self U)
    exact (potential_differentiable (a:=a) (E.1.trans_le E.2).ne').ofReal_comp.continuousAt.continuousWithinAt
  have C:ContinuousOn (masterAccel a K c s Y D) (Ico 0 1):=
    ((Lc.mul (B.fieldC.mono Ico_subset_Icc_self)).sub (Pc.mul (B.slopeC.mono Ico_subset_Icc_self))).div
      Fc (fun u U=>ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1,U.2⟩).ne')
  exact C.comp (continuous_const.sub continuous_id).continuousOn H

theorem actual_continued_polar_second {a K c r:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} {Y D g:ℝ→ℂ} (B:Regular a K c s Y D)
    (r0:0<r) (r1:r<1)
    (L:EqOn (lightSlopeOf D) (iteratedDeriv 1 g) (Ico 0 r))
    (J:∀x∈Icc 0 r,∀n:ℕ,AnalyticAt ℝ (iteratedDeriv n g) x∧
      HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n+1) g x) x):
    let z:=continuedPolarSecond a K c s Y D g
    ContinuousOn z (Icc 0 1)∧
    (∀x∈Ioo (0:ℝ) 1,HasDerivAt (lightSlopeOf D) (z x) x)∧
    EqOn z (iteratedDeriv 2 g) (Ico 0 r)∧
    (∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*z x+lightB a s x*lightSlopeOf D x=loadP a K c x*lightFieldOf Y x):=by
  let z:=continuedPolarSecond a K c s Y D g
  have Q:∀x∈Ioo (0:ℝ) 1,HasDerivAt (lightSlopeOf D) (z x) x:=by
    intro x X
    unfold z continuedPolarSecond
    rw [if_neg X.1.ne']
    exact lightSlopeD ha hot B X
  have E:EqOn (lightAccelOf a K c s Y D) (iteratedDeriv 2 g) (Ioo 0 r):=by
    intro x X
    have A:=lightSlopeD ha hot B (show x∈Ioo 0 1 from ⟨X.1,X.2.trans r1⟩)
    have V:HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g x) x:=(J x (Ioo_subset_Icc_self X) 1).2
    have F:lightSlopeOf D=ᶠ[𝓝 x] iteratedDeriv 1 g:=by
      filter_upwards [Ioo_mem_nhds X.1 X.2] with u U
      exact L ⟨U.1.le,U.2⟩
    exact (A.congr_of_eventuallyEq F.symm).unique V
  have A2:ContinuousAt (iteratedDeriv 2 g) 0:=(J 0 ⟨le_rfl,r0.le⟩ 2).1.continuousAt
  refine ⟨local_fill_continuous r0 (polar_light_accel_continuous ha hot K0 rt B) A2 E,Q,
    local_fill_eqOn E,?_⟩
  intro x X
  unfold continuedPolarSecond
  rw [if_neg X.1.ne']
  exact lightMasterEquation ha hot B X

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
