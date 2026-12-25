import AdS4CFT3.HydroElectricRNFiniteKPolarHorizonGenericFirst
import AdS4CFT3.HydroElectricRNFiniteKPolarComponentShearConstraint
/-!
# Actual continuous second EF radial derivative for both polar masters

In the physical nonextremal RN exterior the master potential is a
smooth rational function with a positive denominator through the
future horizon. For any strong regular polar solution, the
oscillatory second-weight comparison therefore supplies its true
second derivative and continuous extension to the closed exterior.
This does not require analyticity of the solution or a Frobenius
series; it includes the static and undamped real Fourier axes.
-/
noncomputable section
set_option maxHeartbeats 600000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

def masterAccel (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  ((potential a K c u:ℂ)*Y u-((fp a u:ℂ)-2*s)*D u)/(f a u:ℂ)

lemma masterAccel_actual {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (R:Regular a K c s Y D) {u:ℝ} (U:u∈Ioo 0 1):
    HasDerivAt D (masterAccel a K c s Y D u) u:=by
  obtain ⟨Z,_,d,E⟩:=R.equation u U
  have n:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  apply d.congr_deriv
  unfold masterAccel
  apply (eq_div_iff n).mpr
  linear_combination (norm:=ring) E

lemma potential_differentiable {a K c u:ℝ} (H:denom K c u≠0):
    HasDerivAt (potential a K c)
      ((-c*fppRN a u*denom K c u-(K^2-c*fp a u)*c)/(denom K c u)^2+
        2*c^2*(fp a u*denom K c u-2*c*f a u)/(denom K c u)^3) u:=by
  have D:=denomD K c u
  have F:=fp_is_deriv a u
  have Fp:=fppRN_deriv a u
  have E:=(((hasDerivAt_const u (K^2)).sub (Fp.const_mul c)).fun_div D H |>.add
    (((F.fun_div (D.fun_pow 2) (pow_ne_zero 2 H))).const_mul (2*c^2)))
  apply (E.congr_of_eventuallyEq ?_).congr_deriv
  · simp only [Pi.sub_apply]
    field_simp [H]
    ring
  · filter_upwards [] with x
    unfold potential
    simp only [Pi.add_apply,Pi.sub_apply]
    ring

def lightLoadSlope (a K c:ℝ):ℂ:=
  -(((-c*fppRN a 1*denom K c 1-(K^2-c*fp a 1)*c)/(denom K c 1)^2+
    2*c^2*(fp a 1*denom K c 1-2*c*f a 1)/(denom K c 1)^3):ℝ)

def lightReverse (u:ℝ):ℝ:=1-u

lemma reverseD (x:ℝ):HasDerivAt lightReverse (-1) x:=
  ((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)

lemma lightLoadD0 {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c):
    HasDerivAt (loadP a K c) (lightLoadSlope a K c) 0:=by
  have n:(denom K c 1)≠0:=
    let H:=denom_positive ha hot.le K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)
    (H.1.trans_le H.2).ne'
  have H:=potential_differentiable (a:=a) n
  have R:HasDerivAt lightReverse (-1) 0:=reverseD 0
  have Z:lightReverse 0=1:=by simp [lightReverse]
  rw [←Z] at H
  have h:=H.comp 0 R
  apply h.ofReal_comp.congr_deriv
  unfold lightLoadSlope
  rw [Z]
  push_cast
  ring

lemma lightB_D0 (a:ℝ) (s:ℂ):
    HasDerivAt (lightB a s) (fppRN a 1:ℂ) 0:=by
  have F:=fppRN_deriv a 1
  have R:HasDerivAt lightReverse (-1) 0:=reverseD 0
  have Z:lightReverse 0=1:=by simp [lightReverse]
  rw [←Z] at F
  have H:=F.comp 0 R
  apply (H.ofReal_comp.neg.add_const (2*s)).congr_deriv
  rw [Z]
  push_cast
  ring

def lightFieldOf (Y:ℝ→ℂ) (x:ℝ):ℂ:=Y (1-x)
def lightSlopeOf (D:ℝ→ℂ) (x:ℝ):ℂ:= -D (1-x)
def lightAccelOf (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (x:ℝ):ℂ:=
  masterAccel a K c s Y D (1-x)

lemma lightFieldC {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (R:Regular a K c s Y D):
    ContinuousOn (lightFieldOf Y) (Icc 0 1):=
  R.fieldC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps
lemma lightSlopeC {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (R:Regular a K c s Y D):
    ContinuousOn (lightSlopeOf D) (Icc 0 1):=
  (R.slopeC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps).neg

lemma lightFieldD {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ} (R:Regular a K c s Y D)
    {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (lightFieldOf Y) (lightSlopeOf D x) x:=by
  obtain ⟨Z,y,d,E⟩:=R.equation (1-x) (reverse_chart_open X)
  apply (y.scomp x (reverseD x)).congr_deriv
  simp [lightSlopeOf,Complex.real_smul]

lemma lightSlopeD {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (R:Regular a K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    HasDerivAt (lightSlopeOf D) (lightAccelOf a K c s Y D x) x:=by
  have H:=masterAccel_actual ha hot R (reverse_chart_open X)
  apply ((H.scomp x (reverseD x)).neg).congr_deriv
  simp [lightAccelOf,Complex.real_smul]

lemma lightMasterEquation {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (R:Regular a K c s Y D) {x:ℝ} (X:x∈Ioo 0 1):
    (p a x:ℂ)*lightAccelOf a K c s Y D x+
      lightB a s x*lightSlopeOf D x=loadP a K c x*lightFieldOf Y x:=by
  have n:(f a (1-x):ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot (reverse_chart ⟨X.1,X.2.le⟩)).ne'
  unfold p lightAccelOf lightB lightSlopeOf loadP lightFieldOf masterAccel
  field_simp [n]
  ring

def lightSecondValue (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ):ℂ:=
  (lightLoadSlope a K c*Y 1-(loadP a K c 0-(fppRN a 1:ℂ))*D 1)/
    (2*(tipK a:ℂ)+2*s)

/-- Exact second derivative limit for the true polar EF master. -/
theorem lightSecondLimit {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (R:Regular a K c s Y D):
    Tendsto (fun x=>(lightSlopeOf D x-lightSlopeOf D 0)/(x:ℂ))
      (𝓝[>](0:ℝ)) (𝓝 (lightSecondValue a K c s Y D)) ∧
    Tendsto (lightAccelOf a K c s Y D) (𝓝[>](0:ℝ)) (𝓝 (lightSecondValue a K c s Y D)):=by
  let Q:=lightSlopeOf D
  let X:=lightFieldOf Y
  let G:=fun x=>loadP a K c x*X x
  have QC:ContinuousOn Q (Ico 0 1):=(lightSlopeC R).mono Ico_subset_Icc_self
  have XC:ContinuousOn X (Ico 0 1):=(lightFieldC R).mono Ico_subset_Icc_self
  have GC:ContinuousOn G (Ico 0 1):=((load_continuous ha hot K0 rt).mono Ico_subset_Icc_self).mul XC
  have DX:HasDerivWithinAt X (Q 0) (Ici 0) 0:=
    boundary_derivative XC QC (fun x U=>lightFieldD R U)
  have DQ:∀x∈Ioo (0:ℝ) 1,HasDerivAt Q (lightAccelOf a K c s Y D x) x:=
    fun x U=>lightSlopeD ha hot R U
  have E:∀x∈Ioo (0:ℝ) 1,(p a x:ℂ)*lightAccelOf a K c s Y D x+lightB a s x*Q x=G x:=
    fun x U=>lightMasterEquation ha hot R U
  have B0:=generic_light_first ha hot causal QC GC DQ E
  have dL:HasDerivWithinAt (fun x=>G x-lightB a s x*Q 0)
    (lightLoadSlope a K c*Y 1-(loadP a K c 0-(fppRN a 1:ℂ))*D 1) (Ici 0) 0:=by
    apply ((((lightLoadD0 ha hot K0 rt).hasDerivWithinAt).mul DX).sub
      (((lightB_D0 a s).hasDerivWithinAt).mul_const (Q 0))).congr_deriv
    simp [X,Q,lightFieldOf,lightSlopeOf]
    ring
  exact horizon_second_comparison ha hot causal QC DQ E B0 dL

lemma reverse_tendsto_right:
    Tendsto lightReverse (𝓝[<](1:ℝ)) (𝓝[>](0:ℝ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have R:ContinuousAt lightReverse 1:=(reverseD 1).continuousAt
    simpa [lightReverse] using R.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with x X
    exact sub_pos.mpr (show x<1 from X)

theorem master_horizon_second_limit {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (R:Regular a K c s Y D):
    Tendsto (masterAccel a K c s Y D) (𝓝[<](1:ℝ)) (𝓝 (lightSecondValue a K c s Y D)):=by
  have H:=(lightSecondLimit ha hot K0 rt causal R).2.comp reverse_tendsto_right
  apply H.congr'
  filter_upwards [] with u
  change masterAccel a K c s Y D (1-(1-u))=_
  rw [show 1-(1-u)=u by ring]

/-- The second derivative is a true ordinary interior derivative
with a continuous closed-exterior extension. -/
structure RegularSecond (a K c:ℝ) (s:ℂ) (Y D Z:ℝ→ℂ):Prop where
  regular:Regular a K c s Y D
  accelC:ContinuousOn Z (Icc 0 1)
  accelD:∀u∈Ioo (0:ℝ) 1,HasDerivAt D (Z u) u

def filledAccel (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ) (u:ℝ):ℂ:=
  if u=1 then lightSecondValue a K c s Y D else masterAccel a K c s Y D u

theorem regular_second {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (R:Regular a K c s Y D):
    RegularSecond a K c s Y D (filledAccel a K c s Y D):=by
  refine ⟨R,?_,?_⟩
  · have C:ContinuousOn (masterAccel a K c s Y D) (Ico 0 1):=by
      have P:ContinuousOn (fun u=>(potential a K c u:ℂ)) (Ico 0 1):=by
        intro u U
        have n:(denom K c u)≠0:=
          let h:=denom_positive ha hot.le K0 rt ⟨U.1,U.2.le⟩
          (h.1.trans_le h.2).ne'
        exact (potential_differentiable (a:=a) n).ofReal_comp.continuousAt.continuousWithinAt
      have fC:ContinuousOn (fun u=>(f a u:ℂ)) (Ico 0 1):=
        fun u U=>(fp_is_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
      have fpC:ContinuousOn (fun u=>(fp a u:ℂ)) (Ico 0 1):=
        fun u U=>(fppRN_deriv a u).ofReal_comp.continuousAt.continuousWithinAt
      exact ((P.mul (R.fieldC.mono Ico_subset_Icc_self)).sub
        ((fpC.sub continuousOn_const).mul (R.slopeC.mono Ico_subset_Icc_self))).div fC
          (fun u U=>ofReal_ne_zero.mpr (exterior_positive ha hot U).ne')
    intro u U
    rcases U.2.eq_or_lt with e|e
    · subst u
      have H:=master_horizon_second_limit ha hot K0 rt causal R
      have Z:ContinuousWithinAt (filledAccel a K c s Y D) (Iic 1) 1:=by
        apply continuousWithinAt_Iio_iff_Iic.mp
        change Tendsto (filledAccel a K c s Y D) (𝓝[<](1:ℝ)) (𝓝 (filledAccel a K c s Y D 1))
        rw [filledAccel,if_pos rfl]
        apply H.congr'
        filter_upwards [self_mem_nhdsWithin] with x (X:x<1)
        exact (if_neg X.ne).symm
      exact Z.mono Icc_subset_Iic_self
    · have N:Ico (0:ℝ) 1∈𝓝[Icc (0:ℝ) 1] u:=by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds e),self_mem_nhdsWithin] with x X Y
        exact ⟨Y.1,X⟩
      have E:filledAccel a K c s Y D=ᶠ[𝓝[Icc (0:ℝ) 1]u] masterAccel a K c s Y D:=by
        filter_upwards [N] with x X
        exact if_neg X.2.ne
      exact (C u ⟨U.1,e⟩).mono_of_mem_nhdsWithin N |>.congr_of_eventuallyEq E (if_neg e.ne)
  · intro u U
    rw [filledAccel,if_neg U.2.ne]
    exact masterAccel_actual ha hot R U

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
