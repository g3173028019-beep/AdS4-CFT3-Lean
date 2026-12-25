import AdS4CFT3.HydroElectricRNDyonicTensorUVPowerBounds
import AdS4CFT3.HydroElectricRNDyonicTensorUVPhase
/-!
# A zero-source tensor necessarily decays faster than r⁻²

The dressed shear momentum couples to rH, and the field derivative
couples back to r⁻⁴J. Starting only from H→0 gives three genuine
asymptotic gains. After the second step use r⁻²=O(r⁻³ᐟ²) to avoid
the logarithmic borderline, obtaining H=O(r⁻⁵ᐟ²) and J′=O(r⁻³ᐟ²).
This does not posit the normalizable r⁻³ branch as a boundary ansatz.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV

def Jprime (h n b:ℝ) (z:ℂ) (H:ℝ→ℂ) (r:ℝ):ℂ:=2*z*r*weight h n b z r*H r

theorem geometric_controls (h n b:ℝ) (z:ℂ) (H:ℝ→ℂ):
    (∀e:ℝ,Envelope H e→Envelope (Jprime h n b z H) (1+e)) ∧
    (∀e:ℝ,Envelope (J h n b z H) e→Envelope (deriv H) (-4+e)):=by
  have w:Tendsto (fun r=>‖weight h n b z r‖) atTop (𝓝 1):=by simpa using (weight_one h n b z).norm
  constructor
  · intro e B;apply B.weighted (C:=4*‖z‖+1) (by positivity)
    filter_upwards [w.eventually_lt_const (by norm_num : (1:ℝ)<2),eventually_gt_atTop (0:ℝ)] with r wr rp
    unfold Jprime
    simp only [norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,Real.rpow_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg z) rp.le) (sub_nonneg.mpr wr.le),rp.le]
  · intro e B;apply B.weighted (C:=4) (by norm_num)
    filter_upwards [eventually_regular h n b,
      w.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with r R W
    let U:=black h n b r
    have up:0<U:=lt_trans (div_pos (sq_pos_of_pos R.1) (by norm_num)) R.2.2
    have bp:0<black h n b r:=up
    have rp:0<r:=R.1
    have Ubound:r^2/2<U:=R.2.2
    have den:0<‖weight h n b z r‖*r^2*U:=by positivity
    have j:deriv H r=J h n b z H r/(weight h n b z r*(r:ℂ)^2*(black h n b r:ℂ)):=by
      unfold J;field_simp [show weight h n b z r≠0 from Complex.exp_ne_zero _,Complex.ofReal_ne_zero.mpr bp.ne',Complex.ofReal_ne_zero.mpr rp.ne']
    rw [j,norm_div];simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,abs_of_pos bp]
    change ‖J h n b z H r‖/(‖weight h n b z r‖*r^2*U)≤4*r^(-4:ℝ)*‖J h n b z H r‖
    have D:r^4≤4*(‖weight h n b z r‖*r^2*U):=by
      nlinarith only [mul_nonneg (sub_nonneg.mpr W.le) (mul_nonneg (sq_nonneg r) up.le),
        mul_nonneg (sq_nonneg r) (sub_nonneg.mpr Ubound.le)]
    rw [show (-4:ℝ)= -(4:ℝ) by norm_num,Real.rpow_neg rp.le,show (4:ℝ)=(4:ℕ) from rfl,Real.rpow_natCast]
    have V:1/(‖weight h n b z r‖*r^2*U)≤4/r^4:=
      (div_le_div_iff₀ den (pow_pos rp 4)).mpr (by simpa only [one_mul] using D)
    calc _ = ‖J h n b z H r‖*(1/(‖weight h n b z r‖*r^2*U)) := by ring
         _ ≤ ‖J h n b z H r‖*(4/r^4) := mul_le_mul_of_nonneg_left V (norm_nonneg _)
         _ = _ := by ring

theorem reciprocal_controls {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (_hp:0<h) (_S:shell h n b z H):
    (∀e:ℝ,Envelope H e→Envelope (Jprime h n b z H) (1+e)) ∧
    (∀e:ℝ,Envelope (J h n b z H) e→Envelope (deriv H) (-4+e)):=
  geometric_controls h n b z H

/-- In the source-subtracted problem dJ also has a decaying metric forcing.
The hierarchy only needs its power estimates down through e=−5/2. -/
theorem bootstrap_pair {H P G:ℝ→ℂ} (UV:Tendsto H atTop (𝓝 0))
    (jd:∀ᶠr:ℝ in atTop,HasDerivAt P (G r) r)
    (hd:∀ᶠr:ℝ in atTop,HasDerivAt H (deriv H r) r)
    (dJ:∀e:ℝ,-3≤e→Envelope H e→Envelope G (1+e))
    (dH:∀e:ℝ,Envelope P e→Envelope (deriv H) (-4+e)):
    Envelope H (-(5/2:ℝ)) ∧Envelope G (-(3/2:ℝ)):=by
  have step (e:ℝ) (hi: -2<e) (lo:e<1) (old:Envelope H e):Envelope H (e-1):=by
    have P:=primitive_growth jd (dJ e (by linarith) old) (by linarith : 0<(1+e)+1)
    have D:=dH _ P
    have out:=primitive_decay hd D (by linarith : -4+((1+e)+1)+1<0) UV
    convert out using 1 <;>ring
  have first:Envelope H (-1):=by simpa only [zero_sub] using step 0 (by norm_num) (by norm_num) (Envelope.of_zero UV)
  have second:Envelope H (-2):=by convert step (-1) (by norm_num) (by norm_num) first using 1 <;>norm_num
  have mid:Envelope H (-(3/2:ℝ)):=second.weaken (by norm_num)
  have final:Envelope H (-(5/2:ℝ)):=by convert step (-(3/2:ℝ)) (by norm_num) (by norm_num) mid using 1 <;>norm_num
  exact ⟨final,by convert dJ _ (by norm_num) final using 1 <;>norm_num⟩
theorem zero_source_decay {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H)
    (UV:Tendsto H atTop (𝓝 0)):
    Envelope H (-(5/2:ℝ)) ∧Envelope (Jprime h n b z H) (-(3/2:ℝ)):=by
  obtain ⟨dJ,dH⟩:=reciprocal_controls hp S
  have jd:∀ᶠr in (atTop:Filter ℝ),HasDerivAt (J h n b z H) (Jprime h n b z H r) r:=
    (flux_system hp S).mono (fun _ t=>t.1)
  have hd:∀ᶠr in (atTop:Filter ℝ),HasDerivAt H (deriv H r) r:=
    (eventually_gt_atTop h).mono (fun r hr=>(S r hr).1.hasDerivAt)
  exact bootstrap_pair UV jd hd (fun e _=>dJ e) dH
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy.UV
