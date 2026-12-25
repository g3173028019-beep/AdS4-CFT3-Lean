import AdS4CFT3.HydroElectricRNFiniteKDyonicPotentialLimits
import AdS4CFT3.HydroElectricRNFiniteKDyonicLabPassivity
/-!
# Zero-frequency reactive residues at fixed nonzero momentum

The physical magnetic laboratory conductivity expressed in
electric fields has a singular transverse 1/s term at fixed
k≠0. This is the static magnetic potential response, not a
new pole of the regular laboratory source graph. The longitudinal
admittance vanishes linearly, the transverse admittance times s
has a finite static value, and the Hall entry has a finite limit.
These exact leading coefficients are derived from the actual
analytic potential-coordinate curves and the proven nonzero
static denominator.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab

def LabFamily.dynamicLong (F:LabFamily) (s:ℂ):ℂ:= -s*F.l s/F.det s
def LabFamily.dynamicTrans (F:LabFamily) (s:ℂ):ℂ:=F.u s/(-s)/F.det s
def LabFamily.dynamicHall (F:LabFamily) (s:ℂ):ℂ:=
  (F.C:ℂ)*(F.S:ℂ)*(1-F.l s*F.u s)/F.det s

def puncturedCausal:Set ℂ:=closedRight{0}

lemma LabFamily.determinant_closed (F:LabFamily):ContinuousOn F.det closedRight:=by
  obtain ⟨L,U,_,_,_⟩:=F.coeff_closed
  unfold LabFamily.det den
  exact ((L.const_mul ((F.S:ℂ)^2)).mul U).const_add ((F.C:ℂ)^2)

lemma LabFamily.static_l (F:LabFamily):F.l 0=staticL F.ha F.hot F.hk F.μ:=
  (F.actual_coefficients (show (0:ℂ)∈closedRight by simp [closedRight])).1
lemma LabFamily.static_u (F:LabFamily):F.u 0=staticU F.ha F.hot F.hk:=
  (F.actual_coefficients (show (0:ℂ)∈closedRight by simp [closedRight])).2.1

lemma punctured_mem : (puncturedCausal: Set ℂ)∈𝓝[puncturedCausal](0:ℂ):=self_mem_nhdsWithin

lemma LabFamily.coeff_limits_zero (F:LabFamily):
    Tendsto F.l (𝓝[puncturedCausal](0:ℂ)) (𝓝 (F.l 0)) ∧
    Tendsto F.u (𝓝[puncturedCausal](0:ℂ)) (𝓝 (F.u 0)) ∧
    Tendsto F.det (𝓝[puncturedCausal](0:ℂ)) (𝓝 (F.det 0)):=by
  have z:(0:ℂ)∈closedRight:=by simp [closedRight]
  obtain ⟨L,U,_,_,_⟩:=F.coeff_closed
  have D:=F.determinant_closed
  have e:puncturedCausal⊆closedRight:=diff_subset
  exact ⟨(L 0 z).tendsto.mono_left (nhdsWithin_mono _ e),
    (U 0 z).tendsto.mono_left (nhdsWithin_mono _ e),
    (D 0 z).tendsto.mono_left (nhdsWithin_mono _ e)⟩

theorem LabFamily.actual_dynamic_entries (F:LabFamily) {s:ℂ} (H:s∈puncturedCausal):
    F.dynamicLong s=(causalL F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1 F.μ)/
      den (causalL F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1 F.μ) (causalU F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1) F.C F.S ∧
    F.dynamicTrans s=(causalU F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1)/
      den (causalL F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1 F.μ) (causalU F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1) F.C F.S ∧
    F.dynamicHall s=Hall (causalL F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1 F.μ)
      (causalU F.ha F.hot (sq_pos_of_ne_zero F.hk) H.1) F.C F.S:=by
  have sn:s≠0:=H.2
  obtain ⟨l,u,_,_,_⟩:=F.actual_coefficients H.1
  obtain ⟨L,U,_,_,_⟩:=exact_conversion (μ:=F.μ) F.ha F.hot F.hk H.1
  have d:=exact_den_cancellation (μ:=F.μ) (C:=F.C) (S:=F.S) F.ha F.hot F.hk H.1 sn
  refine ⟨?_,?_,?_⟩
  · unfold LabFamily.dynamicLong LabFamily.det;rw [l,u,d,L]
  · unfold LabFamily.dynamicTrans LabFamily.det;rw [l,u,d,U]
  · unfold LabFamily.dynamicHall LabFamily.det Hall;rw [l,u,d,L,U]
    field_simp [sn]

theorem LabFamily.longitudinal_zero (F:LabFamily):
    Tendsto (F.dynamicLong) (𝓝[puncturedCausal](0:ℂ)) (𝓝 0):=by
  obtain ⟨L,U,D⟩:=F.coeff_limits_zero
  have T: Tendsto (fun s:ℂ=> -s) (𝓝[puncturedCausal](0:ℂ)) (𝓝 0):=by
    simpa only [neg_zero] using tendsto_id.neg.mono_left (nhdsWithin_le_nhds (s:=puncturedCausal) (a:=(0:ℂ)))
  simpa [LabFamily.dynamicLong,zero_mul,zero_div] using (T.mul L).div D (F.det_ne (by simp [closedRight]))

theorem LabFamily.longitudinal_static_slope (F:LabFamily):
    Tendsto (fun s=>F.dynamicLong s/s) (𝓝[puncturedCausal](0:ℂ)) (𝓝 (-F.l 0/F.det 0)):=by
  obtain ⟨L,_,D⟩:=F.coeff_limits_zero
  have T:=L.neg.div D (F.det_ne (by simp [closedRight]))
  apply T.congr'
  filter_upwards [punctured_mem] with s S
  have sn:s≠0:=S.2
  unfold LabFamily.dynamicLong
  field_simp [sn,F.det_ne S.1] <;>ring

theorem LabFamily.transverse_static_residue (F:LabFamily):
    Tendsto (fun s=>s*F.dynamicTrans s) (𝓝[puncturedCausal](0:ℂ)) (𝓝 (-F.u 0/F.det 0)):=by
  obtain ⟨_,U,D⟩:=F.coeff_limits_zero
  have T:=U.neg.div D (F.det_ne (by simp [closedRight]))
  apply T.congr'
  filter_upwards [punctured_mem] with s S
  have sn:s≠0:=S.2
  unfold LabFamily.dynamicTrans
  field_simp [sn,F.det_ne S.1] <;>ring

theorem LabFamily.static_hall_limit (F:LabFamily):
    Tendsto F.dynamicHall (𝓝[puncturedCausal](0:ℂ)) (𝓝 (F.dynamicHall 0)):=by
  obtain ⟨L,U,D⟩:=F.coeff_limits_zero
  have T:=(((L.mul U).neg.const_add 1).const_mul ((F.C:ℂ)*(F.S:ℂ))).div D (F.det_ne (by simp [closedRight]))
  simpa [LabFamily.dynamicHall,sub_eq_add_neg] using T

theorem LabFamily.positive_reactive_coefficients (F:LabFamily):
    0<(-F.l 0/F.det 0).re ∧ 0<(-F.u 0/F.det 0).re ∧
      (-F.l 0/F.det 0).im=0 ∧ (-F.u 0/F.det 0).im=0:=by
  have l:=static_density_negative F.ha F.hot F.hk F.μ
  have u:=static_transverse_negative F.ha F.hot F.hk
  have d:=static_den_positive F.ha F.hot F.hk F.μ F.angle
  have det:F.det 0=den (staticL F.ha F.hot F.hk F.μ) (staticU F.ha F.hot F.hk) F.C F.S:=by
    unfold LabFamily.det;rw [F.static_l,F.static_u]
  rw [F.static_l,F.static_u,det]
  let D:=den (staticL F.ha F.hot F.hk F.μ) (staticU F.ha F.hot F.hk) F.C F.S
  have e:D=(D.re:ℂ):=by apply Complex.ext <;>simp [D,d.2]
  change 0<(-staticL F.ha F.hot F.hk F.μ/D).re ∧
    0<(-staticU F.ha F.hot F.hk/D).re ∧ (-staticL F.ha F.hot F.hk F.μ/D).im=0 ∧
      (-staticU F.ha F.hot F.hk/D).im=0
  rw [e]
  simp only [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.neg_re,Complex.neg_im,l.2,u.2,neg_zero,zero_div]
  exact ⟨div_pos (neg_pos.mpr l.1) d.1,div_pos (neg_pos.mpr u.1) d.1,rfl,rfl⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicLab
