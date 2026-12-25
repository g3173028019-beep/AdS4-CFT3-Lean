import AdS4CFT3.M2HolomorphicMassChamber
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-! # Boundary of the true one-M2 complex mass chamber
Merely losing an absolute integral majorant at |Im m|=1 is not enough
to prove a physical singularity. Here the exact rank-one continuation,
whose normalization comes from the original two-node CS partition,
shows directly that Z((1−h)i,0) has a nonzero 1/h coefficient. This
rules out even a continuous extension of this slice. No analogous
claim about arbitrary rank, or a pole of all correlators, is made. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.MassGas.TwoSource
open Oscillatory QuantumGas Mirror Real Set Filter

def approachMassWall (h:ℝ):ℂ:=((1-h:ℝ):ℂ)*Complex.I

theorem inward_mass_in_strip {h:ℝ}(hp:0<h)(hi:h<1):approachMassWall h∈physicalOpenStrip:=by
  simp only [physicalOpenStrip,Set.mem_setOf_eq,approachMassWall,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.ofReal_im,Complex.I_re,zero_mul,add_zero,mul_one]
  rwa [abs_of_pos (sub_pos.mpr hi),sub_lt_self_iff]

theorem true_one_particle_wall_value {k:ℕ}(hk:0<k){h:ℝ}(hp:0<h)(hi:h<1):
    massTubeMoment k 1 0 0 (approachMassWall h) 0=
      ((4*(k:ℝ)*sin ((π/2)*h):ℝ):ℂ)⁻¹:=by
  have e:=exact_one_M2_open_tube hk (approachMassWall h,0)
    ⟨inward_mass_in_strip hp hi,(by simp [physicalOpenStrip])⟩
  have v:(π:ℂ)*approachMassWall h/2=(((π/2-(π/2)*h:ℝ):ℂ)*Complex.I):=by
    unfold approachMassWall;push_cast;ring
  simpa only [rankOneHolomorphicDen,v,Complex.cosh_mul_I,←Complex.ofReal_cos,Real.cos_pi_div_two_sub,
    mul_zero,zero_div,Complex.cosh_zero,mul_one,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_natCast] using e

private theorem approach_inside:∀ᶠh:ℝ in 𝓝[>] 0,0<h ∧ h<1:=by
  have pos:∀ᶠh:ℝ in 𝓝[>] 0,0<h:=self_mem_nhdsWithin
  exact pos.and ((gt_mem_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds)

/-- h times the physical partition has the nonzero limit 1/(2πk).
For the complex coordinate Z(a,0) at a=i, this corresponds to the
ordinary residue 1/(2πik). -/
theorem finite_nonzero_normal_wall_coefficient {k:ℕ}(hk:0<k):
    Tendsto (fun h:ℝ=>(h:ℂ)*massTubeMoment k 1 0 0 (approachMassWall h) 0)
      (𝓝[>] 0) (𝓝 (((2*π*(k:ℝ):ℝ):ℂ)⁻¹)):=by
  let v:ℝ:=π/2
  let model(h:ℝ):ℂ:=((4*(k:ℝ)*v*sinc (v*h):ℝ):ℂ)⁻¹
  have vp:0<v:=by dsimp [v];positivity
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have D:ContinuousAt model 0:=by
    unfold model
    apply ContinuousAt.inv₀
    · fun_prop
    · rw [mul_zero,sinc_zero,mul_one];exact Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (by norm_num:(0:ℝ)<4) kp) vp).ne'
  have lim:Tendsto model (𝓝[>] 0) (𝓝 (model 0)):=D.continuousWithinAt
  have zero:model 0=(((2*π*(k:ℝ):ℝ):ℂ)⁻¹):=by simp only [model,mul_zero,sinc_zero,mul_one];dsimp [v];congr 2;ring
  rw [zero] at lim;apply lim.congr'
  filter_upwards [approach_inside] with h H
  dsimp only [model];rw [true_one_particle_wall_value hk H.1 H.2,sinc_of_ne_zero (mul_ne_zero vp.ne' H.1.ne')]
  have angle:0<v*h:=mul_pos vp H.1
  have angle':v*h<π:=by dsimp [v] at *;nlinarith [mul_lt_mul_of_pos_left H.2 pi_pos]
  have nz:sin (v*h)≠0:=(sin_pos_of_pos_of_lt_pi angle angle').ne'
  dsimp only [v] at *
  push_cast;field_simp [H.1.ne',hk.ne',pi_pos.ne',nz] <;>ring

theorem no_continuous_extension_at_first_wall {k:ℕ}(hk:0<k):
    ¬∃F:ℂ→ℂ,ContinuousAt F Complex.I ∧
      ∀z∈physicalOpenStrip,F z=massTubeMoment k 1 0 0 z 0:=by
  rintro ⟨F,hF,eq⟩
  have a:Tendsto approachMassWall (𝓝[>] (0:ℝ)) (𝓝 Complex.I):=by
    have c:Continuous approachMassWall:=by unfold approachMassWall;fun_prop
    simpa [approachMassWall] using (c.continuousAt.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have h:Tendsto (fun h:ℝ=>(h:ℂ)) (𝓝[>] 0) (𝓝 (0:ℂ)):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  have van:Tendsto (fun h:ℝ=>(h:ℂ)*F (approachMassWall h)) (𝓝[>] 0) (𝓝 0):=by
    simpa only [zero_mul,Function.comp_apply] using h.mul (hF.tendsto.comp a)
  have wrong:Tendsto (fun h:ℝ=>(h:ℂ)*massTubeMoment k 1 0 0 (approachMassWall h) 0) (𝓝[>] 0) (𝓝 0):=by
    apply van.congr';filter_upwards [approach_inside] with t ht
    rw [eq _ (inward_mass_in_strip ht.1 ht.2)]
  have impossible:=tendsto_nhds_unique (finite_nonzero_normal_wall_coefficient hk) wrong
  exact (inv_ne_zero (by exact_mod_cast (mul_pos (mul_pos (by norm_num) pi_pos) (show 0<(k:ℝ) from by exact_mod_cast hk)).ne')) impossible

#print axioms finite_nonzero_normal_wall_coefficient
#print axioms no_continuous_extension_at_first_wall
end AdS4CFT3.MassGas.TwoSource
