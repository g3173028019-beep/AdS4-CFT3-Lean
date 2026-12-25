import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarContinueThird
/-!
# Genuine fourth polar light derivative across the future horizon
The twice differentiated physical equation fixes the
actual fourth derivative on the nonsingular exterior.
Matching to fourth derivatives of the analytic horizon
extension fills the endpoint continuously, even for
strictly damped quasinormal frequencies. This is the
regularity order required by physical EF metric C² jets.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar ComponentCompat

def continuedPolarFourth (a K c:ℝ) (s:ℂ) (Y Q Z W g:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then iteratedDeriv 4 g 0 else lightFourthRaw a K c s Y Q Z W x

theorem actual_continued_polar_fourth {a K c r:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} {Y D g:ℝ→ℂ} (B:Regular a K c s Y D)
    (r0:0<r) (r1:r<1)
    (L:EqOn (lightSlopeOf D) (iteratedDeriv 1 g) (Ico 0 r))
    (J:∀x∈Icc 0 r,∀n:ℕ,AnalyticAt ℝ (iteratedDeriv n g) x∧
      HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n+1) g x) x):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=continuedPolarSecond a K c s Y D g
    let w:=continuedPolarThird a K c s y q z g
    let t:=continuedPolarFourth a K c s y q z w g
    LightFourthRegular a K c s y q z w t∧
      EqOn z (iteratedDeriv 2 g) (Ico 0 r)∧EqOn w (iteratedDeriv 3 g) (Ico 0 r)∧
      EqOn t (iteratedDeriv 4 g) (Ico 0 r):=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=continuedPolarSecond a K c s Y D g
  let w:=continuedPolarThird a K c s y q z g
  let t:=continuedPolarFourth a K c s y q z w g
  obtain ⟨R,ZL,WL⟩:=actual_continued_polar_third ha hot K0 rt B r0 r1 L J
  have TD:∀x∈Ioo (0:ℝ) 1,HasDerivAt w (lightFourthRaw a K c s y q z w x) x:=by
    intro x X
    apply lightFourthRaw_D ha hot K0 rt X (R.yD x X) (R.qD x X) (R.zD x X) ?_ (R.thirdEquation x X)
    filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
    unfold continuedPolarThird
    exact if_neg V.1.ne'
  have TL:EqOn (lightFourthRaw a K c s y q z w) (iteratedDeriv 4 g) (Ioo 0 r):=by
    intro x X
    have A:=TD x ⟨X.1,X.2.trans r1⟩
    have Q:HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g x) x:=(J x (Ioo_subset_Icc_self X) 3).2
    have F:w=ᶠ[𝓝 x] iteratedDeriv 3 g:=by
      filter_upwards [Ioo_mem_nhds X.1 X.2] with u U
      exact WL ⟨U.1.le,U.2⟩
    exact (A.congr_of_eventuallyEq F.symm).unique Q
  have Tc:=lightFourthRaw_cont (s:=s) ha hot K0 rt R.yC R.qC R.zC R.wC
  have A4:ContinuousAt (iteratedDeriv 4 g) 0:=(J 0 ⟨le_rfl,r0.le⟩ 4).1.continuousAt
  have C:ContinuousOn t (Icc 0 1):=local_fill_continuous r0 Tc A4 TL
  have D:∀x∈Ioo (0:ℝ) 1,HasDerivAt w (t x) x:=by
    intro x X
    unfold t continuedPolarFourth
    rw [if_neg X.1.ne']
    exact TD x X
  have F:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*t x+higherB a s 2 x*w x=lightFourthSource a K c y q z x:=by
    intro x X
    unfold t continuedPolarFourth
    rw [if_neg X.1.ne']
    unfold lightFourthRaw
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring
  exact ⟨⟨R,C,D,F⟩,ZL,WL,local_fill_eqOn TL⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
