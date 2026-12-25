import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarContinueSecond
/-!
# Actual polar third derivative from noncausal analytic horizon germ
Differentiate the true regular second radial equation on
the nonsingular exterior. The analytic germ identifies
the resulting third derivative on the punctured inner
interval and fixes its genuine continuous horizon limit.
Unlike the original causal higher-comparison theorem,
this applies to every continued analytic horizon mode.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar ComponentCompat

def continuedPolarThird (a K c:ℝ) (s:ℂ) (Y Q Z g:ℝ→ℂ) (x:ℝ):ℂ:=
  if x=0 then iteratedDeriv 3 g 0 else lightThirdRaw a K c s Y Q Z x

theorem actual_continued_polar_third {a K c r:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} {Y D g:ℝ→ℂ} (B:Regular a K c s Y D)
    (r0:0<r) (r1:r<1)
    (L:EqOn (lightSlopeOf D) (iteratedDeriv 1 g) (Ico 0 r))
    (J:∀x∈Icc 0 r,∀n:ℕ,AnalyticAt ℝ (iteratedDeriv n g) x∧
      HasDerivAt (iteratedDeriv n g) (iteratedDeriv (n+1) g x) x):
    let y:=lightFieldOf Y
    let q:=lightSlopeOf D
    let z:=continuedPolarSecond a K c s Y D g
    let w:=continuedPolarThird a K c s y q z g
    LightThirdRegular a K c s y q z w∧EqOn z (iteratedDeriv 2 g) (Ico 0 r)∧
      EqOn w (iteratedDeriv 3 g) (Ico 0 r):=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let z:=continuedPolarSecond a K c s Y D g
  let w:=continuedPolarThird a K c s y q z g
  obtain ⟨Zc,Qd,ZL,E⟩:=actual_continued_polar_second ha hot K0 rt B r0 r1 L J
  have Yc:=lightFieldC B
  have Qc:=lightSlopeC B
  have Yd:∀x∈Ioo (0:ℝ) 1,HasDerivAt y (q x) x:=fun x X=>lightFieldD B X
  have WD:∀x∈Ioo (0:ℝ) 1,HasDerivAt z (lightThirdRaw a K c s y q z x) x:=by
    intro x X
    apply lightThirdRaw_D ha hot K0 rt X (Yd x X) (Qd x X) ?_ (E x X)
    filter_upwards [Ioo_mem_nhds X.1 X.2] with v V
    have F:=E v V
    apply (eq_div_iff (p_nonzero ha hot ⟨V.1,V.2.le⟩)).mpr
    linear_combination (norm:=ring) F
  have WL:EqOn (lightThirdRaw a K c s y q z) (iteratedDeriv 3 g) (Ioo 0 r):=by
    intro x X
    have A:=WD x ⟨X.1,X.2.trans r1⟩
    have Q:HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x:=(J x (Ioo_subset_Icc_self X) 2).2
    have F:z=ᶠ[𝓝 x] iteratedDeriv 2 g:=by
      filter_upwards [Ioo_mem_nhds X.1 X.2] with u U
      exact ZL ⟨U.1.le,U.2⟩
    exact (A.congr_of_eventuallyEq F.symm).unique Q
  have Wc:=lightThirdRaw_cont (s:=s) ha hot K0 rt Yc Qc Zc
  have A3:ContinuousAt (iteratedDeriv 3 g) 0:=(J 0 ⟨le_rfl,r0.le⟩ 3).1.continuousAt
  have C:ContinuousOn w (Icc 0 1):=local_fill_continuous r0 Wc A3 WL
  have D:∀x∈Ioo (0:ℝ) 1,HasDerivAt z (w x) x:=by
    intro x X
    unfold w continuedPolarThird
    rw [if_neg X.1.ne']
    exact WD x X
  have F:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*w x+higherB a s 1 x*z x=lightThirdSource a K c y q x:=by
    intro x X
    unfold w continuedPolarThird
    rw [if_neg X.1.ne']
    unfold lightThirdRaw
    field_simp [p_nonzero ha hot ⟨X.1,X.2.le⟩] <;>ring
  exact ⟨⟨Yc,Qc,Zc,C,Yd,Qd,D,E,F⟩,ZL,local_fill_eqOn WL⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
