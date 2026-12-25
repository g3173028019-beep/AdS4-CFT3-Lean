import AdS4CFT3.HydroElectricRNFiniteKRegularTip
/-!
# Singular initial-value stability at a causal finite-temperature horizon

An inhomogeneous EF equation with lapse x g(x), positive g,
admits a uniform weighted energy estimate even when the second
derivative equation divides by the vanishing lapse. The horizon
amplitude is prescribed; its derivative need not agree with the
reference solution. This estimate will be applied to the actual
near-extremal RN incoming fields, not to a formal Frobenius series.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch

def energy (x:ℝ) (y v:ℂ):ℝ:=normSq y+x*normSq v

def energyRate (x G Gp W:ℝ) (s y v r:ℂ):ℝ:=
  (-1-4*s.re/G-2*x*Gp/G)*normSq v+
    2*(1+W/G)*dot y v+2/G*dot r v

lemma energyD {Y D:ℝ→ℂ} {x G Gp W:ℝ} {s r:ℂ}
    (hx:0<x) (hg:0<G)
    (A:HasDerivAt Y (D x) x)
    (B:HasDerivAt D (((W:ℂ)*Y x-((G+x*Gp:ℝ)+2*s)*D x+r)/(x*G:ℝ)) x):
    HasDerivAt (fun t=>energy t (Y t) (D t))
      (energyRate x G Gp W s (Y x) (D x) r) x:=by
  apply ((normSqD A).fun_add ((hasDerivAt_id' x).fun_mul (normSqD B))).congr_deriv
  unfold energyRate
  unfold dot
  simp only [Complex.div_re,Complex.div_im]
  simp only [normSq_apply,dot,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,ofReal_mul,pow_two] at *
  norm_num
  field_simp [hx.ne',hg.ne'] <;>ring

lemma rate_bound {x G Gp W B P L:ℝ} {s y v r:ℂ}
    (hx:0≤x) (hg:0<G) (hs:0≤s.re)
    (hb:|1+W/G|≤B) (hp:|Gp/G|≤P) (hl:|1/G|≤L) :
    energyRate x G Gp W s y v r≤
      (2*B^2+2*P)*energy x y v+2*L^2*normSq r:=by
  have B0:=le_trans (abs_nonneg _) hb
  have P0:=le_trans (abs_nonneg _) hp
  have L0:=le_trans (abs_nonneg _) hl
  have a:=dot_square (-2*(1+W/G)) y v
  have b:=dot_square (-2/G) r v
  have c:(1+W/G)^2≤B^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have d:(1/G)^2≤L^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hl 2
  have e:=mul_le_mul_of_nonneg_right c (normSq_nonneg y)
  have f:=mul_le_mul_of_nonneg_right d (normSq_nonneg r)
  have z:=mul_le_mul_of_nonneg_left (neg_abs_le (Gp/G) |>.trans' (neg_le_neg hp)) hx
  have g:=mul_le_mul_of_nonneg_right z (normSq_nonneg v)
  have q:=mul_nonneg (div_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hs) hg.le) (normSq_nonneg v)
  have j:=mul_nonneg (sq_nonneg B) (mul_nonneg hx (normSq_nonneg v))
  have k:=mul_nonneg P0 (normSq_nonneg y)
  unfold energyRate energy
  simp only [div_eq_mul_inv] at *
  nlinarith only [a,b,e,f,g,q,j,k]

/-- Uniform forced stability on the entire compact tip slab. The
coefficient C is independent of the distance to the horizon. -/
theorem forced_bound {T C E0:ℝ} {E dE:ℝ→ℝ}
    (hT:0<T) (hC:0<C) (hE0:0≤E0)
    (EC:ContinuousOn E (Icc 0 T)) (tip:E 0=0)
    (ED:∀x∈Ioo 0 T,HasDerivAt E (dE x) x)
    (rate:∀x∈Ioo 0 T,dE x≤C*E x+E0)
    {x:ℝ} (X:x∈Icc 0 T):
    E x≤(Real.exp (C*x)-1)*E0/C:=by
  let F:=fun z:ℝ=>Real.exp (-C*z)*(E z+E0/C)
  have M:AntitoneOn F (Icc 0 T):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul (EC.add continuousOn_const)
    · intro z Z;rw [interior_Icc] at Z
      exact ((((hasDerivAt_id' z).const_mul (-C)).exp).fun_mul ((ED z Z).add_const (E0/C))).differentiableAt.differentiableWithinAt
    · intro z Z;rw [interior_Icc] at Z
      have D:=(((hasDerivAt_id' z).const_mul (-C)).exp).fun_mul ((ED z Z).add_const (E0/C))
      rw [show deriv F z=_ from D.deriv]
      have eq: -C*(E z+E0/C)+dE z=dE z-C*E z-E0:=by field_simp [hC.ne'];ring
      have H:0≥dE z-C*E z-E0:=by linarith [rate z Z]
      simp only [mul_one]
      rw [show Real.exp (-C*z)*(-C)*(E z+E0/C)+Real.exp (-C*z)*dE z=
        Real.exp (-C*z)*(dE z-C*E z-E0) by rw [←eq];ring]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le H
  have H:=M (show (0:ℝ)∈Icc 0 T from ⟨le_rfl,hT.le⟩) X X.1
  have h:F 0=E0/C:=by simp [F,tip]
  rw [h] at H
  have t:=mul_le_mul_of_nonneg_left H (Real.exp_pos (C*x)).le
  have e:Real.exp (C*x)*Real.exp (-C*x)=1:=by rw [←Real.exp_add,show C*x+ -C*x=0 by ring,Real.exp_zero]
  unfold F at t;rw [←mul_assoc,e,one_mul] at t
  apply (le_div_iff₀ hC).mpr
  have hmul:=mul_le_mul_of_nonneg_right t hC.le
  have hc:E0/C*C=E0:=div_mul_cancel₀ _ hC.ne'
  rw [add_mul,mul_assoc,hc] at hmul
  nlinarith

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
