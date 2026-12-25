import AdS4CFT3.HydroElectricRNFiniteKDeformedPotential
import Mathlib.Analysis.Complex.Basic
/-!
# S-deformed complex-frequency transverse radial energy

For the compact radial master equation (fψ')'=(s²/f+V)ψ,
the natural deformation uses the derivative ψ'−ψ/u. In the
Schwarzschild chart the integrated flux is
  Re(conj(s ψ) (f ψ'−f ψ/u)).
Its derivative is positive for Re s>0, even when V is negative,
because the mass term is V−f'/u. The physical retarded sign here
is Re s≥0 (s=−iω/h); this is the convention of Hor.RN.Sch.
-/
noncomputable section
open Real Set Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def dot (x y:ℂ):ℝ:=x.re*y.re+x.im*y.im
def cross (x y:ℂ):ℝ:=x.re*y.im-x.im*y.re
def d (a u:ℝ):ℝ:=f a u/u
def dd (a u:ℝ):ℝ:=fp a u/u-f a u/u^2
def shift (u:ℝ) (y v:ℂ):ℂ:=v-((u⁻¹:ℝ):ℂ)*y
def flux (a:ℝ) (s:ℂ) (Y P:ℝ→ℂ) (u:ℝ):ℝ:=
  dot (s*Y u) (P u-(d a u:ℂ)*Y u)
def zeroFlux (a:ℝ) (Y P:ℝ→ℂ) (u:ℝ):ℝ:=
  dot (Y u) (P u-(d a u:ℂ)*Y u)
def density (a K c u:ℝ) (s y v:ℂ):ℝ:=
  f a u*normSq (shift u y v)+(Vdef a K c u+normSq s/f a u)*normSq y

lemma dotD {Y P:ℝ→ℂ} {y p:ℂ} {u:ℝ}
    (A:HasDerivAt Y y u) (B:HasDerivAt P p u):
    HasDerivAt (fun v=>dot (Y v) (P v)) (dot y (P u)+dot (Y u) p) u:=by
  have yr:HasDerivAt (fun x=>(Y x).re) y.re u:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u A
  have yi:HasDerivAt (fun x=>(Y x).im) y.im u:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt u A
  have pr:HasDerivAt (fun x=>(P x).re) p.re u:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u B
  have pi:HasDerivAt (fun x=>(P x).im) p.im u:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt u B
  apply ((yr.fun_mul pr).fun_add (yi.fun_mul pi)).congr_deriv
  unfold dot;ring

lemma crossD {Y P:ℝ→ℂ} {y p:ℂ} {u:ℝ}
    (A:HasDerivAt Y y u) (B:HasDerivAt P p u):
    HasDerivAt (fun v=>cross (Y v) (P v)) (cross y (P u)+cross (Y u) p) u:=by
  have yr:HasDerivAt (fun x=>(Y x).re) y.re u:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u A
  have yi:HasDerivAt (fun x=>(Y x).im) y.im u:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt u A
  have pr:HasDerivAt (fun x=>(P x).re) p.re u:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt u B
  have pi:HasDerivAt (fun x=>(P x).im) p.im u:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt u B
  apply ((yr.fun_mul pi).fun_sub (yi.fun_mul pr)).congr_deriv
  unfold cross;ring

lemma dD {a u:ℝ} (hu:u≠0):HasDerivAt (d a) (dd a u) u:=by
  apply ((fp_is_deriv a u).fun_div (hasDerivAt_id' u) hu).congr_deriv
  unfold dd;field_simp [hu] <;> ring

/-- Real radial coefficients. The exterior strong master equation is
written in first-order form, without any division by the frequency or
any assumption of a holomorphic radial family. -/
structure Wave (a K c:ℝ) (s:ℂ) (Y D P:ℝ→ℂ):Prop where
  field : ∀u∈Ioo (0:ℝ) 1,HasDerivAt Y (D u) u
  momentum : ∀u∈Ioo (0:ℝ) 1,P u=(f a u:ℂ)*D u
  equation : ∀u∈Ioo (0:ℝ) 1,
    HasDerivAt P ((s^2*((f a u)⁻¹:ℝ)+(V a K c u:ℂ))*Y u) u

lemma density_nonneg {a K c u:ℝ} {s y v:ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (eq:rootEq a K c) (hu:u∈Ioo (0:ℝ) 1):
    0≤density a K c u s y v:=by
  have f0:=exterior_positive ha hot ⟨hu.1.le,hu.2⟩
  have v0:=positive_deformation ha hot hK eq ⟨hu.1.le,hu.2.le⟩
  unfold density
  exact add_nonneg (mul_nonneg f0.le (normSq_nonneg _))
    (mul_nonneg (add_nonneg v0.le (div_nonneg (normSq_nonneg _) f0.le)) (normSq_nonneg _))

lemma density_strict {a K c u:ℝ} {s y v:ℂ}
    (ha:0≤a) (hot:a<3) (hK:0<K) (eq:rootEq a K c) (hu:u∈Ioo (0:ℝ) 1)
    (hy:y≠0):0<density a K c u s y v:=by
  have f0:=exterior_positive ha hot ⟨hu.1.le,hu.2⟩
  have v0:=positive_deformation ha hot hK eq ⟨hu.1.le,hu.2.le⟩
  have yn:0<normSq y:=lt_of_le_of_ne (normSq_nonneg _) (fun H=>hy (normSq_eq_zero.mp H.symm))
  unfold density
  exact add_pos_of_nonneg_of_pos (mul_nonneg f0.le (normSq_nonneg _))
    (mul_pos (add_pos_of_pos_of_nonneg v0 (div_nonneg (normSq_nonneg _) f0.le)) yn)

/-- The completed square is an explicit complex algebra identity. -/
lemma completed_square {a K c u:ℝ} (fu:f a u≠0) (hu:u≠0) (s y v:ℂ):
    dot (s*v) ((f a u:ℂ)*v-(d a u:ℂ)*y)+
    dot (s*y) ((s^2*((f a u)⁻¹:ℝ)+(V a K c u:ℂ))*y-(dd a u:ℂ)*y-(d a u:ℂ)*v)
      =s.re*density a K c u s y v:=by
  have e:=effective_potential (a:=a) (K:=K) (c:=c) hu
  unfold density
  rw [←e]
  simp only [dot,shift,d,dd,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.normSq_apply,pow_two]
  field_simp [fu,hu] <;> ring

theorem actual_energyD {a K c u:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a K c s Y D P) (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (flux a s Y P) (s.re*density a K c u s (Y u) (D u)) u:=by
  have yd:=A.field u hu
  have fd:HasDerivAt (fun v=>P v-(d a v:ℂ)*Y v)
    ((s^2*((f a u)⁻¹:ℝ)+(V a K c u:ℂ))*Y u-
      ((dd a u:ℂ)*Y u+(d a u:ℂ)*D u)) u:=
    (A.equation u hu).fun_sub ((dD hu.1.ne').ofReal_comp.fun_mul yd)
  apply (dotD (yd.const_mul s) fd).congr_deriv
  rw [A.momentum u hu,←completed_square (exterior_positive ha hot ⟨hu.1.le,hu.2⟩).ne' hu.1.ne' s (Y u) (D u)]
  congr 1;ring

theorem static_energyD {a K c u:ℝ} {Y D P:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:Wave a K c 0 Y D P) (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (zeroFlux a Y P) (density a K c u 0 (Y u) (D u)) u:=by
  have yd:=A.field u hu
  apply (dotD yd ((A.equation u hu).fun_sub ((dD hu.1.ne').ofReal_comp.fun_mul yd))).congr_deriv
  have e:=effective_potential (a:=a) (K:=K) (c:=c) hu.1.ne'
  rw [A.momentum u hu]
  unfold density
  rw [←e]
  simp only [dot,shift,d,dd,Complex.zero_re,Complex.zero_im,Complex.normSq_apply,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,
    Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,pow_two]
  field_simp [hu.1.ne',(exterior_positive ha hot ⟨hu.1.le,hu.2⟩).ne'] <;> ring

theorem real_axis_fluxD {a K c u:ℝ} {s:ℂ} {Y D P:ℝ→ℂ}
    (hs:s.re=0) (A:Wave a K c s Y D P) (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (fun v=>cross (Y v) (P v)) 0 u:=by
  apply (crossD (A.field u hu) (A.equation u hu)).congr_deriv
  rw [A.momentum u hu]
  simp [cross,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,hs]
  <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability
