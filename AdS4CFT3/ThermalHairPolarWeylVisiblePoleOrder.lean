import Mathlib

/-!
# Visible real poles of the physical anti-Herglotz Weyl map

A meromorphic response with real values on the real axis
and nonpositive imaginary part above it has only simple
visible real poles, with positive residue in the sign
convention f=β/α. A source determinant may have higher
multiplicity with cancellation; this theorem classifies
the scalar Weyl pole itself, not the denominator.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter Complex Real
open scoped Topology

theorem approach_ray_punctured (a:ℝ) (e:ℂ) (en:e≠0):
    Tendsto (fun t:ℝ=>(a:ℂ)+e*(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (a:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  have C:Continuous (fun t:ℝ=>(a:ℂ)+e*(t:ℂ)):=by fun_prop
  refine ⟨by simpa using (C.tendsto 0).mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t h
  change (a:ℂ)+e*(t:ℂ)≠(a:ℂ)
  intro eq
  have z:e*(t:ℂ)=0:=by linear_combination eq
  exact mul_ne_zero en (Complex.ofReal_ne_zero.mpr (show 0<t from h).ne') z

theorem weyl_pole_ray_limit {f g:ℂ→ℂ} {a:ℝ} {k:ℕ}
    (G:ContinuousAt g (a:ℂ))
    (factor:∀ᶠ z in 𝓝[≠](a:ℂ),f z=g z/(z-(a:ℂ))^k)
    (e:ℂ) (en:e≠0):
    Tendsto (fun t:ℝ=>(t:ℂ)^k*f ((a:ℂ)+e*(t:ℂ))) (𝓝[>] (0:ℝ)) (𝓝 (g (a:ℂ)/e^k)):=by
  have T:=approach_ray_punctured a e en
  have gT:=G.tendsto.comp (T.mono_right nhdsWithin_le_nhds)
  apply (gT.div_const (e^k)).congr'
  filter_upwards [T.eventually factor,self_mem_nhdsWithin] with t h tp
  change g ((a:ℂ)+e*(t:ℂ))/e^k=(t:ℂ)^k*f ((a:ℂ)+e*(t:ℂ))
  rw [h,add_sub_cancel_left,mul_pow]
  have tn:(t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (show 0<t from tp).ne'
  field_simp [pow_ne_zero _ en,pow_ne_zero _ tn] <;> ring

theorem weyl_pole_ray_sign {f g:ℂ→ℂ} {a:ℝ} {k:ℕ}
    (G:ContinuousAt g (a:ℂ))
    (factor:∀ᶠ z in 𝓝[≠](a:ℂ),f z=g z/(z-(a:ℂ))^k)
    (S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(f z).im≤0)
    (e:ℂ) (ei:0<e.im):
    (g (a:ℂ)/e^k).im≤0:=by
  have en:e≠0:=by intro h;rw [h,Complex.zero_im] at ei;exact lt_irrefl _ ei
  have T:=approach_ray_punctured a e en
  have L:=Complex.continuous_im.continuousAt.tendsto.comp (weyl_pole_ray_limit G factor e en)
  apply le_of_tendsto L
  filter_upwards [T.eventually S,self_mem_nhdsWithin] with t h tp
  have t0:0<t:=tp
  have Z:0<((a:ℂ)+e*(t:ℂ)).im:=by
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_pos ei t0
  change ((t:ℂ)^k*f ((a:ℂ)+e*(t:ℂ))).im≤0
  simp only [←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg t0.le _) (h Z)

theorem weyl_pole_leading_real {f g:ℂ→ℂ} {a:ℝ} {k:ℕ}
    (G:ContinuousAt g (a:ℂ))
    (factor:∀ᶠ z in 𝓝[≠](a:ℂ),f z=g z/(z-(a:ℂ))^k)
    (R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((a:ℂ)+(t:ℂ))).im=0):
    (g (a:ℂ)).im=0:=by
  have L:=weyl_pole_ray_limit G factor 1 one_ne_zero
  have I:Tendsto (fun t:ℝ=>((t:ℂ)^k*f ((a:ℂ)+(t:ℂ))).im) (𝓝[>] (0:ℝ))
      (𝓝 (g (a:ℂ)).im):=by
    simpa only [one_mul,one_pow,div_one,Function.comp_def] using Complex.continuous_im.continuousAt.tendsto.comp L
  have Z:Tendsto (fun t:ℝ=>((t:ℂ)^k*f ((a:ℂ)+(t:ℂ))).im) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [R] with t h
    simp only [←Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,h,mul_zero,zero_mul,add_zero]
  exact tendsto_nhds_unique I Z

def poleRay (θ:ℝ):ℂ:=Complex.exp ((θ:ℂ)*Complex.I)

theorem pole_ray_upper (θ:ℝ) (hp:0<θ) (hpi:θ<Real.pi):
    0<(poleRay θ).im:=by
  unfold poleRay
  rw [Complex.exp_im]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,mul_one,zero_add,add_zero,Real.exp_zero,one_mul]
  exact Real.sin_pos_of_pos_of_lt_pi hp hpi

theorem pole_ray_first_power (k:ℕ) (kp:0<k):
    poleRay (Real.pi/(2*(k:ℝ)))^k=Complex.I:=by
  unfold poleRay
  rw [←Complex.exp_natCast_mul]
  have kn:(k:ℂ)≠0:=Nat.cast_ne_zero.mpr kp.ne'
  have E:(k:ℂ)*((↑(Real.pi/(2*(k:ℝ))):ℂ)*Complex.I)=(Real.pi:ℂ)/2*Complex.I:=by
    push_cast
    field_simp [kn] <;> ring
  rw [E,Complex.exp_pi_div_two_mul_I]

theorem pole_ray_second_power (k:ℕ) (kp:0<k):
    poleRay (3*Real.pi/(2*(k:ℝ)))^k= -Complex.I:=by
  unfold poleRay
  rw [←Complex.exp_natCast_mul]
  have kn:(k:ℂ)≠0:=Nat.cast_ne_zero.mpr kp.ne'
  have E:(k:ℂ)*((↑(3*Real.pi/(2*(k:ℝ))):ℂ)*Complex.I)=
      (Real.pi:ℂ)*Complex.I+((Real.pi:ℂ)/2)*Complex.I:=by
    push_cast
    field_simp [kn] <;> ring
  rw [E,Complex.exp_add,Complex.exp_pi_mul_I,Complex.exp_pi_div_two_mul_I,neg_one_mul]

theorem visible_weyl_pole_simple_positive {f g:ℂ→ℂ} {a:ℝ} {k:ℕ}
    (kp:0<k) (G:ContinuousAt g (a:ℂ)) (gn:g (a:ℂ)≠0)
    (factor:∀ᶠ z in 𝓝[≠](a:ℂ),f z=g z/(z-(a:ℂ))^k)
    (S:∀ᶠ z in 𝓝[≠](a:ℂ),0<z.im→(f z).im≤0)
    (R:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(f ((a:ℂ)+(t:ℂ))).im=0):
    k=1∧0<(g (a:ℂ)).re∧(g (a:ℂ)).im=0:=by
  have real:=weyl_pole_leading_real G factor R
  have hkn:0<(k:ℝ):=Nat.cast_pos.mpr kp
  have pi:=Real.pi_pos
  have k1:1≤(k:ℝ):=by exact_mod_cast kp
  have e1:0<(poleRay (Real.pi/(2*(k:ℝ)))).im:=
    pole_ray_upper _ (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
  have one:=weyl_pole_ray_sign G factor S _ e1
  rw [pole_ray_first_power k kp,Complex.div_I,Complex.neg_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    mul_one,mul_zero,add_zero] at one
  have nonneg:0≤(g (a:ℂ)).re:=neg_nonpos.mp one
  have pos:0<(g (a:ℂ)).re:=by
    by_contra! h
    apply gn
    apply Complex.ext
    · exact le_antisymm h nonneg
    · exact real
  have order:k=1:=by
    by_contra kn
    have K:2≤(k:ℝ):=by exact_mod_cast (show 2≤k by omega)
    have e2:0<(poleRay (3*Real.pi/(2*(k:ℝ)))).im:=
      pole_ray_upper _ (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by nlinarith))
    have two:=weyl_pole_ray_sign G factor S _ e2
    rw [pole_ray_second_power k kp,div_neg,Complex.div_I,neg_neg,Complex.mul_im,Complex.I_re,
      Complex.I_im,mul_one,mul_zero,add_zero] at two
    exact (not_lt_of_ge two) pos
  exact ⟨order,pos,real⟩

#print axioms visible_weyl_pole_simple_positive
end AdS4CFT3.Scalar.Thermal.Polar
