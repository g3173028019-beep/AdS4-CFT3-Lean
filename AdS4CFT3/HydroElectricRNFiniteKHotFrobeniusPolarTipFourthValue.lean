import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarTipMatching
/-!
# Exact fourth horizon value from the differentiated actual polar equation
At the future horizon, the fourth radial equation has
one-sided derivatives because the continued field has a
true analytic local extension. Differentiating this
closed equation at x=0 yields the coefficient 4κ+2s
multiplying the actual fourth derivative, and fixes the
same canonical tip value as the earlier causal theorem.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar ComponentCompat

theorem continued_light_fourth_value {a K c r:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (S:s∈frobDisk a) (r0:0<r)
    {y q z w t g:ℝ→ℂ}
    (R:LightFourthRegular a K c s y q z w t)
    (TL:EqOn t (iteratedDeriv 4 g) (Ico 0 r))
    (G:HasDerivAt (iteratedDeriv 4 g) (iteratedDeriv 5 g 0) 0):
    t 0=lightFourthValue a K c s y q z w:=by
  let L:=lightFourthSource a K c y q z
  let F:=fun x=>(p a x:ℂ)*t x+higherB a s 2 x*w x
  have T0:HasDerivWithinAt t (iteratedDeriv 5 g 0) (Ici 0) 0:=by
    apply G.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds r0)] with x X H
    exact TL ⟨X,H⟩
  have Y0:=boundary_derivative (R.third.yC.mono Ico_subset_Icc_self)
    (R.third.qC.mono Ico_subset_Icc_self) R.third.yD
  have Q0:=boundary_derivative (R.third.qC.mono Ico_subset_Icc_self)
    (R.third.zC.mono Ico_subset_Icc_self) R.third.qD
  have Z0:=boundary_derivative (R.third.zC.mono Ico_subset_Icc_self)
    (R.third.wC.mono Ico_subset_Icc_self) R.third.zD
  have W0:=boundary_derivative (R.third.wC.mono Ico_subset_Icc_self)
    (R.tC.mono Ico_subset_Icc_self) R.wD
  have L0:HasDerivWithinAt (loadP a K c) (lightLoadD a K c 0) (Ici 0) 0:=
    (light_load_D ha hot K0 rt (by norm_num)).hasDerivWithinAt
  have LD0:HasDerivWithinAt (lightLoadD a K c) (lightLoadDD a K c 0) (Ici 0) 0:=
    (light_load_DD ha hot K0 rt (by norm_num)).hasDerivWithinAt
  have LDD0:HasDerivWithinAt (lightLoadDD a K c) (lightLoadDDD a K c 0) (Ici 0) 0:=
    (light_load_DDD ha hot K0 rt (by norm_num)).hasDerivWithinAt
  have LDiff:HasDerivWithinAt L
      (lightLoadDDD a K c 0*y 0+(3*lightLoadDD a K c 0-24*(a:ℂ))*q 0+
        (3*lightLoadD a K c 0-4*lightPddd a 0)*z 0+(loadP a K c 0-3*lightPdd a 0)*w 0)
      (Ici 0) 0:=by
    apply (((LDD0.mul Y0).add (((LD0.const_mul 2).sub (lightPddd_D a 0).hasDerivWithinAt).mul Q0)).add
      ((L0.sub ((lightPdd_D a 0).hasDerivWithinAt.const_mul 3)).mul Z0)).congr_deriv
    simp only [Pi.sub_apply]
    ring
  have P0:(p a 0:ℂ)=0:=by simp [p,f]
  have Pd:HasDerivAt (fun x:ℝ=>(p a x:ℂ)) (tipK a:ℂ) 0:=by
    apply ((pD a 0).ofReal_comp).congr_deriv
    unfold fp tipK
    push_cast
    ring
  have B0:higherB a s 2 0=3*(tipK a:ℂ)+2*s:=by
    unfold higherB;rw [lightB0,lightB0];norm_num <;>ring
  have GF:HasDerivWithinAt F
      ((4*(tipK a:ℂ)+2*s)*t 0+3*lightPdd a 0*w 0) (Ici 0) 0:=by
    apply (Pd.hasDerivWithinAt.mul T0 |>.add ((higherB_D a s 2 0).hasDerivWithinAt.mul W0)).congr_deriv
    rw [P0,B0]
    push_cast
    ring
  have Pc:ContinuousOn (fun x=>(p a x:ℂ)) (Icc 0 1):=fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt
  have Bc:ContinuousOn (higherB a s 2) (Icc 0 1):=fun x _=>(higherB_D a s 2 x).continuousAt.continuousWithinAt
  have Lc:=load_continuous ha hot K0 rt
  have Ld:ContinuousOn (lightLoadD a K c) (Icc 0 1):=
    fun x X=>(light_load_DD ha hot K0 rt X).continuousAt.continuousWithinAt
  have Ldd:ContinuousOn (lightLoadDD a K c) (Icc 0 1):=
    fun x X=>(light_load_DDD ha hot K0 rt X).continuousAt.continuousWithinAt
  have Pdc:ContinuousOn (lightPdd a) (Icc 0 1):=fun x _=>(lightPdd_D a x).continuousAt.continuousWithinAt
  have Pddc:ContinuousOn (lightPddd a) (Icc 0 1):=fun x _=>(lightPddd_D a x).continuousAt.continuousWithinAt
  have LC:ContinuousOn L (Icc 0 1):=
    ((Ldd.mul R.third.yC).add (((Ld.const_mul 2).sub Pddc).mul R.third.qC)).add
      ((Lc.sub (Pdc.const_mul 3)).mul R.third.zC)
  have FC:ContinuousOn F (Icc 0 1):=(Pc.mul R.tC).add (Bc.mul R.third.wC)
  have E0:F 0=L 0:=sub_eq_zero.mp (left_zero_of_open (FC.sub LC)
    (fun x X=>sub_eq_zero.mpr (R.fourthEquation x X)))
  have E:F=ᶠ[𝓝[Ici (0:ℝ)] 0]L:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with x X H
    change 0≤x at X
    rcases X.eq_or_lt with U|U
    · subst x;exact E0
    · exact R.fourthEquation x ⟨U,H⟩
  have D1:=GF.derivWithin (uniqueDiffWithinAt_Ici 0)
  have D2:=(LDiff.congr_of_eventuallyEq E E0).derivWithin (uniqueDiffWithinAt_Ici 0)
  have EQ:=D1.symm.trans D2
  have N:4*(tipK a:ℂ)+2*s≠0:=by
    simpa only [Nat.cast_ofNat] using continued_tip_den_nonzero hot S (n:=4) (by norm_num)
  unfold lightFourthValue
  apply (eq_div_iff N).mpr
  linear_combination (norm:=ring) EQ

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
