import AdS4CFT3.D4FluxRaritaPolynomialChirality

/-! # Degree-preserving ambient Dirac primitive by finite descending recursion

The scalar polynomial degree lowers under D. For any homogeneous
f of degree d and every r, a primitive of slashX^r f is constructed
by applying one more slashX and recursively correcting the term
slashX^(r+1) Df. The anticommutator gives a strictly nonzero
coefficient; the recursion terminates at degree zero. This supplies
the ordinary monogenic shell rank independently in the very same
ambient operator realization used for the transverse kernel. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaMonogenicPrimitive
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaPolynomialGrades
open D4FluxRaritaPolynomialChirality
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
def powX (A:Ops V):ℕ→V→V
  | 0, f =>f
  | r+1, f =>slash A (powX A r f)
def coeff (d:ℂ):ℕ→ℂ
  | 0 =>0
  | r+1 =>8+2*(d+r)-coeff d r
theorem coeff_two (d:ℂ) (r:ℕ):coeff d (r+2)=coeff d r+2:=by
  simp only [coeff,Nat.cast_succ];ring
theorem coeff_nonneg (d:ℕ) (r:ℕ):0≤(coeff (d:ℂ) r).re:=by
  induction r using Nat.strong_induction_on with
  | ind r IH =>
    cases r with
    | zero=>simp [coeff]
    | succ r=>
      cases r with
      | zero=>simp [coeff];positivity
      | succ r=>
        rw [coeff_two,Complex.add_re]
        have H:=IH r (by omega)
        norm_num;linarith
theorem coeff_positive (d:ℕ) (r:ℕ) (hr:0<r):0<(coeff (d:ℂ) r).re:=by
  cases r with
  | zero=>omega
  | succ r=>
    cases r with
    | zero=>simp [coeff];positivity
    | succ r=>
      rw [coeff_two,Complex.add_re]
      have H:=coeff_nonneg d r
      norm_num;linarith
theorem coeff_ne (d:ℕ) (r:ℕ) (hr:0<r):coeff (d:ℂ) r≠0:=by
  intro h
  have H:=coeff_positive d r hr
  rw [h,Complex.zero_re] at H
  exact lt_irrefl _ H

theorem hom_powX {A:Ops V} {d:ℂ} {f:V} (h:hom A d f) (r:ℕ):
    hom A (d+r) (powX A r f):=by
  induction r with
  | zero=>simpa [powX] using h
  | succ r IH=>
    rw [powX,show d+(r+1:ℕ)=d+(r:ℂ)+1 by push_cast;ring]
    exact hom_slash IH
theorem D_powX {A:Ops V} {d:ℂ} {f:V} (h:hom A d f) (r:ℕ):
    D A (powX A (r+1) f)=coeff d (r+1) • powX A r f+
      ((-1:ℂ)^(r+1)) • powX A (r+1) (D A f):=by
  induction r with
  | zero=>
    have H:Euler A f=d • f:=h
    simp only [powX,coeff,Nat.cast_zero,add_zero,sub_zero,slash_D,H,pow_one]
    module
  | succ r IH=>
    have H:Euler A (powX A (r+1) f)=(d+(r+1:ℕ)) • powX A (r+1) f:=hom_powX h (r+1)
    rw [show r+1+1=r+2 by omega]
    change D A (slash A (powX A (r+1) f))=_
    rw [slash_D,H,IH,map_add,map_smul,map_smul]
    change _=coeff d (r+2) • powX A (r+1) f+(-1:ℂ)^(r+2) •
      slash A (powX A (r+1) (D A f))
    rw [show slash A (powX A r f)=powX A (r+1) f by rfl]
    rw [show coeff d (r+2)=8+2*(d+(r+1:ℕ))-coeff d (r+1) by rfl,
      pow_add,pow_one]
    module

def primitive (A:Ops V):ℕ→ℕ→V→V
  | 0, r, f =>(coeff 0 (r+1))⁻¹ • powX A (r+1) f
  | d+1, r, f =>(coeff (d+1:ℕ) (r+1))⁻¹ •
      (powX A (r+1) f-((-1:ℂ)^(r+1)) • primitive A d (r+1) (D A f))
theorem primitive_hom (A:Ops V) (d r:ℕ) (f:V) (h:hom A (d:ℂ) f):
    hom A ((d:ℂ)+r+1) (primitive A d r f):=by
  induction d generalizing r f with
  | zero=>
    have H:=hom_powX h (r+1)
    simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_add] at H ⊢
    exact hom_smul H _
  | succ d IH=>
    have HD:=hom_D h
    rw [show ((d+1:ℕ):ℂ)-1=(d:ℂ) by push_cast;ring] at HD
    have H1:=hom_powX h (r+1)
    have H2:=IH (r+1) (D A f) HD
    have E:((d+1:ℕ):ℂ)+((r+1:ℕ):ℂ)=((d+1:ℕ):ℂ)+r+1:=by push_cast;ring
    have E2:(d:ℂ)+((r+1:ℕ):ℂ)+1=((d+1:ℕ):ℂ)+r+1:=by push_cast;ring
    rw [E] at H1
    rw [E2] at H2
    exact hom_smul (hom_sub H1 (hom_smul H2 _)) _
theorem primitive_D (A:Ops V) (bottom:∀f:V,hom A (-1:ℂ) f→f=0)
    (d r:ℕ) (f:V) (h:hom A (d:ℂ) f):
    D A (primitive A d r f)=powX A r f:=by
  induction d generalizing r f with
  | zero=>
    have HD:=hom_D h
    have Z:D A f=0:=bottom _ (by simpa using HD)
    have X0:∀n:ℕ,powX A n (0:V)=0:=by
      intro n;induction n with | zero=>rfl | succ n IH=>simp [powX,IH]
    rw [primitive,map_smul,D_powX h r,Z,X0,smul_zero,add_zero,smul_smul]
    simp only [Nat.cast_zero]
    have H:coeff 0 (r+1)≠0:=by simpa only [Nat.cast_zero] using coeff_ne 0 (r+1) (by omega)
    rw [inv_mul_cancel₀ H,one_smul]
  | succ d IH=>
    have HD:=hom_D h
    rw [show ((d+1:ℕ):ℂ)-1=(d:ℂ) by push_cast;ring] at HD
    rw [primitive,map_smul,map_sub,D_powX h r,map_smul,IH (r+1) _ HD,add_sub_cancel_right,
      smul_smul,inv_mul_cancel₀ (coeff_ne (d+1) (r+1) (by omega)),one_smul]
theorem onto_hom (A:Ops V) (bottom:∀f:V,hom A (-1:ℂ) f→f=0)
    (d:ℕ) (f:V) (h:hom A (d:ℂ) f):
    ∃u:V,hom A ((d:ℂ)+1) u ∧D A u=f:=by
  refine ⟨primitive A d 0 f,?_,primitive_D A bottom d 0 f h⟩
  simpa using primitive_hom A d 0 f h
end AdS4CFT3.D4FluxRaritaMonogenicPrimitive
#print axioms AdS4CFT3.D4FluxRaritaMonogenicPrimitive.onto_hom
