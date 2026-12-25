import AdS4CFT3.HydroElectricRNDyonicTensorRenormalizedStress
import AdS4CFT3.HydroElectricRNDyonicRealTensorSpectrum
/-!
# Intrinsic cutoff stress and the finite EF source conversion

The curvature counterterm on a cutoff surface uses the *induced strain*
H(r), not its asymptotic source s. Their O(r⁻¹) difference is harmless
for the leading divergence, but yields a finite z³s in d=3. Thus the
physical strain-normalized momentum is A+z³s when the cubic EF coefficient
is −A/3. In vacuum the cubic EF residual can vanish while the physical
vacuum stress is z³s. On the real frequency axis the induced counterterm
is real and the conserved horizon flux applies directly to this answer.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open UV

def intrinsic (h n b:ℝ) (z:ℂ) (H:ℝ→ℂ) (r:ℝ):ℂ:=
  flux h n b z H r-z^2*(r:ℂ)*H r

theorem linear_boundary {z s A:ℂ} {H:ℝ→ℂ}
    (R:Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-s*(1-z*(r⁻¹:ℝ)))) atTop (𝓝 (-A/3))):
    Tendsto (fun r:ℝ=>(r:ℂ)*(H r-s)) atTop (𝓝 (-(z*s))):=by
  have i:Tendsto (fun r:ℝ=>((r⁻¹:ℝ):ℂ)) atTop (𝓝 (0:ℂ)):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero : Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)))
  have P:=(R.mul (i.pow 2)).sub_const (z*s)
  simp only [show (0:ℂ)^2=0 by norm_num,mul_zero,zero_sub] at P
  apply P.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr hr.ne'] <;>ring

theorem measured_conversion {h n b:ℝ} {z s A:ℂ} {H:ℝ→ℂ}
    (P:Tendsto (fun r:ℝ=>flux h n b z H r-z^2*s*r) atTop (𝓝 A))
    (R:Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-s*(1-z*(r⁻¹:ℝ)))) atTop (𝓝 (-A/3))):
    Tendsto (intrinsic h n b z H) atTop (𝓝 (A+z^3*s)):=by
  have linear:=linear_boundary R
  have L:=P.sub (linear.const_mul (z^2))
  rw [show A-z^2* -(z*s)=A+z^3*s by ring] at L
  apply L.congr'
  exact Eventually.of_forall (fun r=>by dsimp [intrinsic];ring)

theorem intrinsic_dictionary {h n b:ℝ} {z s:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H)
    (uv:Tendsto H atTop (𝓝 s)):
    ∃G:ℂ,Tendsto (intrinsic h n b z H) atTop (𝓝 G) ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-s*(1-z*(r⁻¹:ℝ)))) atTop (𝓝 ((z^3*s-G)/3)):=by
  obtain ⟨A,P,_,R⟩:=renormalized_stress hp S uv
  refine ⟨A+z^3*s,measured_conversion P R,?_⟩
  rw [show (z^3*s-(A+z^3*s))/3= -A/3 by ring];exact R

theorem intrinsic_real (h n b ω:ℝ) (H:ℝ→ℂ):
    cut h n b ω (fun r:ℝ=> -ω^2*r) H=intrinsic h n b (axis ω) H:=by
  funext r;unfold intrinsic cut axis
  have a:((ω:ℂ)*Complex.I)^2= -((ω:ℂ)^2):=by rw [mul_pow,Complex.I_sq];ring
  rw [a];push_cast;ring

theorem actual_absorption {h n b ω:ℝ} {s:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (w:ω≠0) (S:shell h n b (axis ω) H) (I:ingoing h H) (L:Tendsto H atTop (𝓝 s)) (nz:s≠0):
    ∃G:ℂ,Tendsto (intrinsic h n b (axis ω) H) atTop (𝓝 G) ∧0< -wedge s G/ω ∧
      Tendsto (fun r:ℝ=>(r:ℂ)^3*(H r-s*(1-axis ω*(r⁻¹:ℝ)))) atTop (𝓝 (((axis ω)^3*s-G)/3)):=by
  obtain ⟨G,T,C⟩:=intrinsic_dictionary hp S L
  refine ⟨G,T,strict_absorption hp hot w S I (fun r=> -ω^2*r) G s L ?_ nz,C⟩
  rw [intrinsic_real];exact T

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
