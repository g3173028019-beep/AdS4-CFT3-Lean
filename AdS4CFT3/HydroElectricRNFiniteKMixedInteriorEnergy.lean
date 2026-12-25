import AdS4CFT3.HydroElectricRNFiniteKMixedSchwarz
/-!
# Mixed shear–photon energy adapted to zero metric source

For the true electric RN transverse pair at k≠0, shift the
metric momentum only, P_Y−fY/u. The deformed potential matrix
then has entries (K,−m u;−m u,K+4a u²), with m²=4aK. Its
quadratic form is K|Y−m u A/K|²+K|A|², strictly positive.
This is the bulk estimate appropriate for the physical
Maxwell admittance at fixed vanishing invariant metric source.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def mixedEnergyFlux (a:ℝ) (s:ℂ) (Y P A Q:ℝ→ℂ) (u:ℝ):ℝ:=
  dot (s*Y u) (P u-(d a u:ℂ)*Y u)+dot (s*A u) (Q u)

def mixedEnergyDensity (a K m u:ℝ) (s y p A q:ℂ):ℝ:=
  normSq (p-(d a u:ℂ)*y)/f a u+normSq q/f a u+
  K*normSq (y-(m*u/K:ℝ)*A)+K*normSq A+
    normSq s/f a u*(normSq y+normSq A)

lemma mixedEnergy_nonneg {a K m u:ℝ} {s y p A q:ℂ}
    (F:0<f a u) (K0:0<K):
    0≤mixedEnergyDensity a K m u s y p A q:=by
  unfold mixedEnergyDensity
  positivity [normSq_nonneg (p-(d a u:ℂ)*y),normSq_nonneg q,
    normSq_nonneg (y-(m*u/K:ℝ)*A),normSq_nonneg A,normSq_nonneg s,normSq_nonneg y]

lemma mixedEnergy_strict {a K m u:ℝ} {s y p A q:ℂ}
    (F:0<f a u) (K0:0<K) (H:y≠0∨A≠0):
    0<mixedEnergyDensity a K m u s y p A q:=by
  have y0:0≤K*normSq (y-(m*u/K:ℝ)*A):=mul_nonneg K0.le (normSq_nonneg _)
  have a0:0≤K*normSq A:=mul_nonneg K0.le (normSq_nonneg _)
  have N:0<K*normSq (y-(m*u/K:ℝ)*A)+K*normSq A:=by
    by_cases e:A=0
    · have yy:=H.resolve_right (by simpa [e])
      simp only [e,mul_zero,sub_zero,normSq_zero,add_zero]
      exact mul_pos K0 (lt_of_le_of_ne (normSq_nonneg _) (fun h=>yy (normSq_eq_zero.mp h.symm)))
    · exact add_pos_of_nonneg_of_pos y0 (mul_pos K0 (lt_of_le_of_ne (normSq_nonneg _) (fun h=>e (normSq_eq_zero.mp h.symm))))
  have P:0≤normSq (p-(d a u:ℂ)*y)/f a u:=div_nonneg (normSq_nonneg _) F.le
  have Q:0≤normSq q/f a u:=div_nonneg (normSq_nonneg _) F.le
  have s0:0≤normSq s/f a u*(normSq y+normSq A):=by positivity [normSq_nonneg s,normSq_nonneg y,normSq_nonneg A]
  unfold mixedEnergyDensity
  linarith

theorem mixed_energyD {a K m u:ℝ} {s:ℂ} {Y P A Q:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (charge:m^2=4*a*K)
    (B:MixedSch a K m s Y P A Q) (U:u∈Ioo 0 1):
    HasDerivAt (mixedEnergyFlux a s Y P A Q)
      (s.re*mixedEnergyDensity a K m u s (Y u) (P u) (A u) (Q u)) u:=by
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  have dY:=B.fieldY u U
  have dA:=B.fieldA u U
  have D:= (B.momY u U).fun_sub ((dD (a:=a) U.1.ne').ofReal_comp.fun_mul dY)
  apply ((dotD (dY.const_mul s) D).fun_add (dotD (dA.const_mul s) (B.momA u U))).congr_deriv
  unfold mixedEnergyDensity dot d dd mixY mixA V c0
  simp only [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.ofReal_div,pow_two]
  push_cast
  field_simp [F.ne',U.1.ne',K0.ne']
  unfold fp
  linear_combination (norm:=ring) -s.re*(f a u)^3*u^8*K^3*((A u).re^2+(A u).im^2)*charge

end AdS4CFT3.Planar.Hydro.FiniteKStability
