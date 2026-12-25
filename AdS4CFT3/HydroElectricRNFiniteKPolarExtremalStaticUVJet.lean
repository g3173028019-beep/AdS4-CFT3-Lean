import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticUnique
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalCoupledUV
/-!
# True static extremal UV slope and open regular master jet

The static admissibility condition is expressed in canonical
momentum, not in ordinary tip slope. At the nonsingular AdS
boundary f(0)=1, however, that momentum has precisely the
actual ordinary one-sided slope. On the open exterior the
same momentum equation supplies the exact second derivative.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def staticUVSlope (D P:ℝ→ℂ) (u:ℝ):ℂ:=if u=0 then P 0 else D u

lemma static_slope_uv_limit {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P):
    Tendsto D (𝓝[>](0:ℝ)) (𝓝 (P 0)):=by
  have F:Tendsto (fun u:ℝ=>(f 3 u:ℂ)) (𝓝[>](0:ℝ)) (𝓝 1):=by
    simpa [f] using (fp_is_deriv 3 0).ofReal_comp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))
  have T:=A.uvP.div F one_ne_zero
  simp only [div_one] at T
  apply T.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
  exact (((eq_div_iff (ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne')).mpr
    (by rw [A.wave.momentum u U];ring))).symm

lemma static_master_second {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P) {u:ℝ} (U:u∈Ioo 0 1):
    ∃Z:ℂ,HasDerivAt D Z u ∧
      (f 3 u:ℂ)*Z+((fp 3 u:ℂ)-2*(0:ℂ))*D u-(potential 3 K c u:ℂ)*Y u=0:=by
  let Z:=((potential 3 K c u:ℂ)*Y u-(fp 3 u:ℂ)*D u)/(f 3 u:ℂ)
  have n:(f 3 u:ℂ)≠0:=ofReal_ne_zero.mpr (ext_f_pos ⟨U.1.le,U.2⟩).ne'
  have E:D=ᶠ[𝓝 u] fun x=>P x/(f 3 x:ℂ):=by
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact (eq_div_iff (ofReal_ne_zero.mpr (ext_f_pos ⟨X.1.le,X.2⟩).ne')).mpr
      (by rw [A.wave.momentum x X];ring)
  have h:HasDerivAt D Z u:=by
    apply (((A.wave.equation u U).fun_div (fp_is_deriv 3 u).ofReal_comp n).congr_of_eventuallyEq E).congr_deriv
    rw [A.wave.momentum u U]
    unfold Z
    simp
    field_simp [n] <;>ring
  exact ⟨Z,h,by unfold Z;field_simp [n] <;>ring⟩

theorem static_actual_uv_derivative {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P):
    HasDerivWithinAt Y (P 0) (Ici 0) 0:=by
  have C:ContinuousWithinAt Y (Ici 0) 0:=continuousWithinAt_Ioi_iff_Ici.mp A.uvY
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s:=Ioo (0:ℝ) 1)
    (fun x X=>(A.wave.field x X).differentiableAt.differentiableWithinAt)
    (C.mono (fun x X=>X.1.le)) (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num))
  apply (static_slope_uv_limit A).congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
  exact (A.wave.field x X).deriv.symm

lemma staticUVSlope_deriv {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P) {u:ℝ} (U:u∈Ioo 0 1):
    ∃Z:ℂ,HasDerivAt Y (staticUVSlope D P u) u ∧HasDerivAt (staticUVSlope D P) Z u ∧
      (f 3 u:ℂ)*Z+((fp 3 u:ℂ)-2*(0:ℂ))*staticUVSlope D P u-(potential 3 K c u:ℂ)*Y u=0:=by
  obtain ⟨Z,h,Zeq⟩:=static_master_second A U
  refine ⟨Z,?_,?_,?_⟩
  · simpa only [staticUVSlope,if_neg U.1.ne'] using A.wave.field u U
  · apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds U.1 U.2] with x X
    exact if_neg X.1.ne'
  · simpa only [staticUVSlope,if_neg U.1.ne'] using Zeq

lemma static_master_continuous {K c:ℝ} {Y D P:ℝ→ℂ}
    (A:StaticOuterRegular K c Y D P):
    ContinuousOn Y (Ico 0 1) ∧ ContinuousOn (staticUVSlope D P) (Ico 0 1):=by
  constructor
  · intro u U
    rcases U.1.eq_or_lt with h|h
    · subst u
      exact (continuousWithinAt_Ioi_iff_Ici.mp A.uvY).mono Ico_subset_Ici_self
    · exact (A.wave.field u ⟨h,U.2⟩).continuousAt.continuousWithinAt
  · intro u U
    rcases U.1.eq_or_lt with h|h
    · subst u
      have T:Tendsto (staticUVSlope D P) (𝓝[>](0:ℝ)) (𝓝 (staticUVSlope D P 0)):=by
        rw [show staticUVSlope D P 0=P 0 by simp [staticUVSlope]]
        apply (static_slope_uv_limit A).congr'
        filter_upwards [self_mem_nhdsWithin] with x X
        exact (if_neg (show 0<x from X).ne').symm
      exact (continuousWithinAt_Ioi_iff_Ici.mp T).mono Ico_subset_Ici_self
    · obtain ⟨Z,_,D,_⟩:=staticUVSlope_deriv A ⟨h,U.2⟩
      exact D.continuousAt.continuousWithinAt

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
