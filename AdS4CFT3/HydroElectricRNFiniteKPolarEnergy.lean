import AdS4CFT3.HydroElectricRNFiniteKPolarDeformation
import AdS4CFT3.HydroElectricRNFiniteKDeformedEnergy
/-!
# Polar energy with the actual mixed holographic Robin boundary term

For the true polar master potential, the shifted momentum is
P+S Y, with S=c f/(K+c u). Its derivative pairing produces the
strictly positive density f|Y'+cY/(K+c u)|²+(K²/(K+c u)+|s|²/f)|Y|².
The unshifted Dirichlet axial energy would not match the
polar boundary problem.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar

structure Wave (a K c:ℝ) (s:ℂ) (Y D P:ℝ→ℂ):Prop where
  field : ∀u∈Ioo 0 1,HasDerivAt Y (D u) u
  momentum : ∀u∈Ioo 0 1,P u=(f a u:ℂ)*D u
  equation : ∀u∈Ioo 0 1,HasDerivAt P
    ((s^2/(f a u:ℂ)+(potential a K c u:ℂ))*Y u) u

def shiftMomentum (a K c u:ℝ) (Y P:ℂ):ℂ:=P+(S a K c u:ℂ)*Y
def density (a K c u:ℝ) (s Y D:ℂ):ℝ:=
  f a u*normSq (D+(c/denom K c u:ℝ)*Y)+
    (deformation K c u+normSq s/f a u)*normSq Y
def flux (a K c:ℝ) (s:ℂ) (Y P:ℝ→ℂ) (u:ℝ):ℝ:=
  dot (s*Y u) (shiftMomentum a K c u (Y u) (P u))
def staticFlux (a K c:ℝ) (Y P:ℝ→ℂ) (u:ℝ):ℝ:=
  dot (Y u) (shiftMomentum a K c u (Y u) (P u))

lemma density_pos {a K c u:ℝ} {s Y D:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (U:u∈Ioo 0 1) (yn:Y≠0):
    0<density a K c u s Y D:=by
  have V:=deformation_positive ha hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  have Y0:0<normSq Y:=lt_of_le_of_ne (normSq_nonneg _) (fun H=>yn (normSq_eq_zero.mp H.symm))
  unfold density
  exact add_pos_of_nonneg_of_pos (mul_nonneg F.le (normSq_nonneg _))
    (mul_pos (add_pos_of_pos_of_nonneg V (div_nonneg (normSq_nonneg _) F.le)) Y0)

lemma density_nn {a K c u:ℝ} {s Y D:ℂ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) (U:u∈Ioo 0 1):
    0≤density a K c u s Y D:=by
  have V:=deformation_positive ha hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  unfold density
  exact add_nonneg (mul_nonneg F.le (normSq_nonneg _))
    (mul_nonneg (add_nonneg V.le (div_nonneg (normSq_nonneg _) F.le)) (normSq_nonneg _))

lemma polar_energy_algebra {a K c u:ℝ} (F:f a u≠0) (C:denom K c u≠0)
    (s y v:ℂ):
    dot (s*v) ((f a u:ℂ)*v+(S a K c u:ℂ)*y)+
    dot (s*y) ((s^2/(f a u:ℂ)+(potential a K c u:ℂ))*y+
      (Sp a K c u:ℂ)*y+(S a K c u:ℂ)*v)=s.re*density a K c u s y v:=by
  unfold density potential Sp S deformation
  simp only [dot,Complex.div_re,Complex.div_im,normSq_apply,Complex.mul_re,
    Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_div,Complex.ofReal_pow,pow_two]
  field_simp [F,C] <;>ring

theorem energy_derivative {a K c u:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    (A:Wave a K c s Y D P) (U:u∈Ioo 0 1):
    HasDerivAt (flux a K c s Y P) (s.re*density a K c u s (Y u) (D u)) u:=by
  have F:=exterior_positive ha hot ⟨U.1.le,U.2⟩
  have cd:=denom_positive ha hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have C:denom K c u≠0:=(cd.1.trans_le cd.2).ne'
  have yd:=A.field u U
  have d:= (A.equation u U).fun_add ((SD (a:=a) C).ofReal_comp.fun_mul yd)
  apply (dotD (yd.const_mul s) d).congr_deriv
  rw [A.momentum u U,←polar_energy_algebra F.ne' C s (Y u) (D u)]
  congr 1;ring

theorem static_derivative {a K c u:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c)
    (A:Wave a K c 0 Y D P) (U:u∈Ioo 0 1):
    HasDerivAt (staticFlux a K c Y P) (density a K c u 0 (Y u) (D u)) u:=by
  have C:=denom_positive ha hot.le K0 rt ⟨U.1.le,U.2.le⟩
  have n:denom K c u≠0:=(C.1.trans_le C.2).ne'
  have yd:=A.field u U
  apply (dotD yd ((A.equation u U).fun_add ((SD n).ofReal_comp.fun_mul yd))).congr_deriv
  rw [A.momentum u U]
  unfold density potential Sp S deformation
  simp only [dot,Complex.zero_re,Complex.zero_im,normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.ofReal_div,pow_two]
  norm_num
  field_simp [n] <;>ring

theorem real_axis_flux {a K c u:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (S:s.re=0) (A:Wave a K c s Y D P) (U:u∈Ioo 0 1):
    HasDerivAt (fun u=>cross (Y u) (P u)) 0 u:=by
  apply (crossD (A.field u U) (A.equation u U)).congr_deriv
  rw [A.momentum u U]
  unfold cross
  simp [Complex.div_im,Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    pow_two,S]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
