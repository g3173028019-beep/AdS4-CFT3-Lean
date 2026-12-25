import AdS4CFT3.HydroElectricRNShearDarbouxEndpoints
/-!
# Physical shear as an actual normalized compact Robin master

Both compact endpoints come from radial limits of the same bulk field.
The charge-dependent potential is precisely the K=0, m=3(1+a) member
of the already controlled regular RN master family.
-/
noncomputable section
set_option maxHeartbeats 390000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
open AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet

def close (g₀ g₁:ℂ) (G:ℝ→ℂ) (z:ℝ):ℂ:=if z=0 then g₀ else if z=1 then g₁ else G (1/z)
theorem close_inside {z:ℝ} (h:z∈Ioo (0:ℝ) 1) (G:ℝ→ℂ) (b t:ℂ):
    close b t G z=G (1/z):=by simp only [close,if_neg h.1.ne',if_neg h.2.ne]
theorem close_near {z:ℝ} (h:z∈Ioo (0:ℝ) 1) (G:ℝ→ℂ) (b t:ℂ):
    close b t G=ᶠ[𝓝 z]fun x=>G (1/x):=by
  filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx using close_inside hx G b t

theorem close_continuity {G:ℝ→ℂ} {b t:ℂ} (co:ContinuousOn G (Ioi 1))
    (UV:Tendsto G atTop (𝓝 b)) (IR:Tendsto G (𝓝[>]1) (𝓝 t)):
    ContinuousOn (close b t G) (Icc (0:ℝ) 1):=by
  intro z hz;rcases hz.1.eq_or_lt with h|lo
  · subst z
    have C:ContinuousWithinAt (close b t G) (Ioi 0) 0:=by
      change Tendsto _ _ (𝓝 (close b t G 0));simp only [close,if_pos rfl]
      have X:Tendsto (fun u:ℝ=>1/u) (𝓝[>]0) atTop:=by simpa only [one_div] using (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
      apply (UV.comp X).congr';filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu using (close_inside hu G b t).symm
    exact (continuousWithinAt_Ioi_iff_Ici.mp C).mono (fun _ h=>h.1)
  · rcases hz.2.lt_or_eq with hi|rfl
    · have c:ContinuousAt (fun x=>G (1/x)) z:=(co.continuousAt (Ioi_mem_nhds (inverse_domain lo hi))).comp (inverse_jet lo).continuousAt
      exact (c.congr_of_eventuallyEq (close_near ⟨lo,hi⟩ G b t)).continuousWithinAt
    · have C:ContinuousWithinAt (close b t G) (Iio 1) 1:=by
        change Tendsto _ _ (𝓝 (close b t G 1));rw [show close b t G 1=t by simp [close]]
        apply (IR.comp inverse_horizon).congr'
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu using (close_inside hu G b t).symm
      exact (continuousWithinAt_Iio_iff_Iic.mp C).mono (fun _ h=>h.2)

def master {a:ℝ} (hot:a<3) (s:ℂ):ℝ→ℂ:=close (m0 hot s) 1 (m hot s)
def current {a:ℝ} (hot:a<3) (s:ℂ):ℝ→ℂ:=close (n0 hot s) 0 (n hot s)

theorem compact_jets {a u:ℝ} (hot:a<3) (hu:u∈Ioo (0:ℝ) 1) {s:ℂ} (hp:0≤s.re) (nz:s≠0):
    HasDerivAt (master hot s) (current hot s u/(Intrinsic.lapse a u:ℂ)) u ∧
    HasDerivAt (current hot s) (2*s/(Intrinsic.lapse a u:ℂ)*current hot s u+
      Radial.val (Radial.drive a 0 (3*(1+a))) u*master hot s u) u:=by
  let r:ℝ:=1/u
  have rr:1<r:=inverse_domain hu.1 hu.2
  have geom:speed a r=r^2*Intrinsic.lapse a u:=by
    simpa only [r,one_div_one_div,Tensor.black,Intrinsic.lapse] using (speed_geometry (one_div_pos.mpr hu.1) a).1
  have un:=Complex.ofReal_ne_zero.mpr hu.1.ne'
  have fn:=Complex.ofReal_ne_zero.mpr (Intrinsic.lapse_positive hot hu).ne'
  have G:=regularized_system hot hp nz rr
  have coeff:Radial.val (Radial.drive a 0 (3*(1+a))) u= -3*(1+(a:ℂ))*(u:ℂ)+4*(a:ℂ)*(u:ℂ)^2:=by
    simp [Radial.val,Radial.drive]
  refine ⟨((G.1.scomp u (inverse_jet hu.1)).congr_of_eventuallyEq (close_near hu _ _ _)).congr_deriv ?_,
    ((G.2.scomp u (inverse_jet hu.1)).congr_of_eventuallyEq (close_near hu _ _ _)).congr_deriv ?_⟩
  · unfold current;rw [close_inside hu];simp only [Complex.real_smul,geom,r];push_cast
    field_simp [un,fn] <;>ring
  · unfold current master;rw [close_inside hu,close_inside hu,coeff];unfold partnerPotential radialLoad
    simp only [Complex.real_smul,geom,r];push_cast
    field_simp [un,fn] <;>ring

theorem physical_master {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (hp:0≤s.re) (nz:s≠0):
    Intrinsic.IsWave a 0 (3*(1+a)) s (master hot s) (current hot s):=by
  obtain ⟨_,B,C⟩:=end_data an hot hp nz
  have H:=true_horizon_data hot hp nz
  refine ⟨close_continuity (fun r rr=>(regularized_system hot hp nz rr).1.continuousAt.continuousWithinAt) B H.1,
    close_continuity (fun r rr=>(regularized_system hot hp nz rr).2.continuousAt.continuousWithinAt) C H.2,
    by simp [master,close],by simp [current,close],fun _ hu=>(compact_jets hot hu hp nz).1,fun _ hu=>(compact_jets hot hu hp nz).2⟩

theorem physical_trace {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (hp:0≤s.re) (nz:s≠0):
    current hot s 0/master hot s 0=vacuumSubtracted hot s/s^2:=by
  simp [current,master,close,n0,(end_data an hot hp nz).1]

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV.Darboux
