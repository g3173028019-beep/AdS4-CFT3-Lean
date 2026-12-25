import AdS4CFT3.HydroSpectralGlobalRNEuclideanContour
import AdS4CFT3.HydroSpectralGlobalRNDispersion

/-!
# The full positive Euclidean-frequency correlator from the RN spectrum

For every x>0, the actual charged boundary BVP at real Laplace
frequency x equals a positive Stieltjes transform of its real-frequency
spectral data. This includes *all* bosonic Matsubara frequencies, not
only a long-wavelength or high-temperature expansion. Euclidean
reality also holds at the removable Darboux frequency.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

private theorem raw_arg {a : ℝ} (ha : a<3) (k m : ℝ) {s t : ℂ}
    (hs:0≤s.re) (ht:0≤t.re) (e:s=t) : master ha k m hs=master ha k m ht := by subst t; rfl

theorem euclidean_sheet_real {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kn : k≠0) (mn : m≠0)
    (d : ∀u∈Icc (0:ℝ) 1, 0<affine k m u) {x : ℝ} (xp : 0≤x) :
    (dressed ha k m (x:ℂ)).im=0 := by
  have C:=(trace_differentiable (master_analytic ha sh kn d)).continuousOn
  have h : Tendsto (fun y:ℝ=>(y:ℂ)) (𝓝[>]x) (𝓝[half](x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin (s:=Ioi x)] with y hy
    exact xp.trans (le_of_lt hy)
  have lim:=Complex.continuous_im.continuousAt.tendsto.comp ((C (x:ℂ) xp).tendsto.comp h)
  have n : ∀ᶠ y:ℝ in 𝓝[>]x, y≠ -Optical.B k m := by
    by_cases e:x= -Optical.B k m
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi x)] with y hy
      exact e ▸ (ne_of_gt hy)
    · exact (eventually_ne_nhds e).filter_mono nhdsWithin_le_nhds
  have ev : ∀ᶠ y:ℝ in 𝓝[>]x, (dressed ha k m (y:ℂ)).im=0 := by
    filter_upwards [n,self_mem_nhdsWithin (s:=Ioi x)] with y yn yp
    have p : 0≤(y:ℂ).re := xp.trans (le_of_lt yp)
    have nz : (y:ℂ)+(Optical.B k m:ℂ)≠0 := by
      intro z; apply yn; apply add_eq_zero_iff_eq_neg.mp; exact_mod_cast z
    rw [dressed,dite_eq_left p,←reduced_agreement ha sh kn mn p nz]
    have R:=(raw_arg ha k m (reflect_half p) p (Complex.conj_ofReal y)).symm.trans (reflect_master ha p k m).2.2
    have e:=congrArg Complex.im R; rw [Complex.conj_im] at e; linarith
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (ev.mono fun _ e=>e.symm))

theorem euclidean_real {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (xp : 0≤x)
    (u v : Source) : (physical ha ν u v q (x:ℂ)).im=0 := by
  have kp:=sq_pos_of_ne_zero qn
  obtain ⟨r,l⟩:=physical_sheets ap kp.le
  obtain ⟨R,L⟩:=physical_weights ap ha kp
  have opp:=roots_opposite ap kp
  have M:=euclidean_sheet_real ha r kp.ne' (left_ne_zero_of_mul opp.ne) R xp
  have N:=euclidean_sheet_real ha l kp.ne' (right_ne_zero_of_mul opp.ne) L xp
  simp only [physical,causal,Complex.sub_im,Complex.mul_im,Complex.ofReal_im,M,N,mul_zero,zero_mul,add_zero,sub_zero]

def staticSpectrum {a : ℝ} (ha : a<3) (ν : ℝ) (u v : Source) (q ω : ℝ) :=
  (boundary ha ν u v q ω).im/ω

def screen (x ω : ℝ) := ω^2/(ω^2+x^2)

def matsubara (β : ℝ) (n : ℕ) := (2*Real.pi/β)*n

theorem screen_bounds {x : ℝ} (xp : 0<x) (ω : ℝ) :
    0≤screen x ω ∧ screen x ω<1 := by
  have D:=add_pos_of_nonneg_of_pos (sq_nonneg ω) (sq_pos_of_pos xp)
  exact ⟨div_nonneg (sq_nonneg _) D.le,(div_lt_one D).mpr (lt_add_of_pos_right _ (sq_pos_of_pos xp))⟩

theorem matsubara_pos {β : ℝ} (hb : 0<β) {n : ℕ} (nn : n≠0) : 0<matsubara β n :=
  mul_pos (div_pos (mul_pos (by norm_num) Real.pi_pos) hb) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nn))

/-- The subtracted Euclidean kernel is integrable and reproduces the
entire complex value, with reality proved independently from the wave. -/
theorem positive_frequency_formula {a ν q x : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) (xp : 0<x)
    (u v : Source) :
    Integrable (fun ω:ℝ=>screen x ω*staticSpectrum ha ν u v q ω) ∧
    physical ha ν u v q (x:ℂ)=((1/Real.pi * ∫ω:ℝ,screen x ω*staticSpectrum ha ν u v q ω:ℝ):ℂ) := by
  obtain ⟨C,cn,R,H⟩:=causal_decay ap ha qn vn u v
  have axis (ω:ℝ) : (physical ha ν u v q (Rectangle.point 0 ω)).im= -(boundary ha ν u v q ω).im := by
    have e:Rectangle.point 0 ω=lap (-ω) := by unfold Rectangle.point lap; push_cast; ring
    rw [e,causal_axis ap ha qn]; exact (real_even_imag_odd ha ν u v q ω).2
  obtain ⟨I,E⟩:=euclidean_integral (causal_analytic ap ha qn u v) cn xp H axis
  have eq : ∀ᵐ ω:ℝ, ω*(boundary ha ν u v q ω).im/(ω^2+x^2)=screen x ω*staticSpectrum ha ν u v q ω := by
    filter_upwards [volume.ae_ne (0:ℝ)] with ω n
    unfold screen staticSpectrum; field_simp [n]
  refine ⟨I.congr eq,?_⟩
  rw [←integral_congr_ae eq,E]; apply Complex.ext
  · simp only [Complex.ofReal_re]; field_simp [Real.pi_ne_zero]
  · rw [euclidean_real ap ha qn xp.le,Complex.ofReal_im]

theorem all_matsubara {a ν q β : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) (hb : 0<β)
    (u v : Source) (n : ℕ) (nn : n≠0) :
    physical ha ν u v q (matsubara β n:ℂ)=
      ((1/Real.pi*∫ω:ℝ,screen (matsubara β n) ω*staticSpectrum ha ν u v q ω:ℝ):ℂ) :=
  (positive_frequency_formula ap ha qn vn (matsubara_pos hb nn) u v).2

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
