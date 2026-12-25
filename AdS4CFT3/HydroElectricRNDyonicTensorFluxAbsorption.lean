import AdS4CFT3.HydroElectricRNDyonicTensorCausalRigidity
/-!
# Spectral absorption from the full finite-field shear boundary problem

On the real-frequency axis z=iω the radial energy is exactly constant.
A real intrinsic counterterm times the *cutoff strain* contributes zero
to its flux, even when that counterterm diverges at the AdS boundary.
This gives the spectral density of any actual regular ingoing solution
directly from its horizon amplitude. No retarded frequency expansion,
zero-field substitution, or normal-mode exclusion is used.
-/
noncomputable section
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy

def axis (ω:ℝ):ℂ:=(ω:ℂ)*I
def wedge (x y:ℂ):ℝ:=x.re*y.im-x.im*y.re
def cut (h n b ω:ℝ) (C:ℝ→ℝ) (H:ℝ→ℂ) (r:ℝ):ℂ:=
  flux h n b (axis ω) H r-(C r:ℂ)*H r

theorem axis_energy (ω:ℝ) (H F:ℂ):dot (axis ω*H) F=ω*wedge H F:=by
  simp [axis,dot,wedge,Complex.mul_re,Complex.mul_im];ring

theorem local_counter (ω c:ℝ) (H F:ℂ):
    dot (axis ω*H) (F-(c:ℂ)*H)=dot (axis ω*H) F:=by
  rw [axis_energy,axis_energy];congr 1
  simp only [wedge,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im];ring

theorem constant_radial {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) (ω:ℝ)
    (S:shell h n b (axis ω) H) {r y:ℝ} (r0:h<r) (y0:h<y):
    energy h n b (axis ω) H r=energy h n b (axis ω) H y:=by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi _ _ r0 y0
  · intro x hx;exact (energy_deriv hp hx S).differentiableAt.differentiableWithinAt
  · intro x hx;rw [(energy_deriv hp hx S).deriv];simp [axis]

theorem cutoff_identity {h n b r:ℝ} {H:ℝ→ℂ} (hp:0<h) (hr:h<r) (ω:ℝ)
    (S:shell h n b (axis ω) H) (reg:ingoing h H) (C:ℝ→ℝ):
    dot (axis ω*H r) (cut h n b ω C H r)= -h^2*Complex.normSq (axis ω*H h):=by
  have same:∀ᶠy in 𝓝[>] h,energy h n b (axis ω) H r=energy h n b (axis ω) H y:=by
    filter_upwards [self_mem_nhdsWithin] with y hy using constant_radial hp ω S hr hy
  have lim:Tendsto (energy h n b (axis ω) H) (𝓝[>]h) (𝓝 (energy h n b (axis ω) H r)):=
    tendsto_const_nhds.congr' same
  unfold cut;rw [local_counter];exact tendsto_nhds_unique lim (horizon_energy hp _ reg)

theorem spectral_identity {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) {ω:ℝ} (non:ω≠0)
    (S:shell h n b (axis ω) H) (reg:ingoing h H) (C:ℝ→ℝ) (src out:ℂ)
    (UV:Tendsto H atTop (𝓝 src)) (G:Tendsto (cut h n b ω C H) atTop (𝓝 out)):
    -wedge src out/ω=h^2*Complex.normSq (H h):=by
  have upper:=dot_limit (UV.const_mul (axis ω)) G
  have eq:∀ᶠr in (atTop:Filter ℝ),-(h^2)*Complex.normSq (axis ω*H h)=
      dot (axis ω*H r) (cut h n b ω C H r):=by
    filter_upwards [eventually_gt_atTop h] with r hr using (cutoff_identity hp hr ω S reg C).symm
  have B:=tendsto_nhds_unique upper (tendsto_const_nhds.congr' eq)
  rw [axis_energy] at B
  have A:Complex.normSq (axis ω*H h)=ω^2*Complex.normSq (H h):=by
    simp [axis,Complex.normSq_mul,pow_two]
  rw [A] at B
  apply (div_eq_iff non).mpr;linear_combination (norm:=field_simp [non] <;>ring) -B/ω

/-- At a real nonzero frequency, a nonzero horizon strain means strict
absorption. It does not follow merely from nonzero magnetic induction. -/
theorem measured_positive {h n b:ℝ} {H:ℝ→ℂ} (hp:0<h) {ω:ℝ} (non:ω≠0)
    (S:shell h n b (axis ω) H) (reg:ingoing h H) (C:ℝ→ℝ) (src out:ℂ)
    (UV:Tendsto H atTop (𝓝 src)) (G:Tendsto (cut h n b ω C H) atTop (𝓝 out)):
    0< -wedge src out/ω ↔ H h≠0:=by
  rw [spectral_identity hp non S reg C src out UV G,
    mul_pos_iff_of_pos_left (sq_pos_of_pos hp),Complex.normSq_pos]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
