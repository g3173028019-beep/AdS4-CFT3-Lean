import AdS4CFT3.D4FluxRaritaCubicFischerSplit

/-! # Chirality of the true Fischer splitting and its vector preimages

The compactification uses the two eight-component semispinor
spaces, not a sixteen-dimensional unrefined spinor. A chirality
operator commutes with coordinates and derivatives and anticommutes
with every gamma matrix. The three components of a cubic-monogenic
field of chirality b have chiralities b, !b, b. The constructed
monogenic vector preimage then has precisely chirality b. These
identities are needed to obtain each signed tower's rank rather
than the sum of both towers. -/
noncomputable section
namespace AdS4CFT3.D4FluxRaritaPolynomialChirality
open D4FluxRaritaWeylCliffordAlgebra D4FluxRaritaPolynomialGrades
open D4FluxRaritaTangencyPreimages D4FluxRaritaCubicFischerSplit
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
structure Grading (A:Ops V) where
  P:V→ₗ[ℂ] V
  pX:∀i f,P (A.X i f)=A.X i (P f)
  pd:∀i f,P (A.deriv i f)=A.deriv i (P f)
  pΓ:∀i f,P (A.Γ i f)= -A.Γ i (P f)
def sign (b:Bool):ℂ:=if b then 1 else -1
theorem sign_flip (b:Bool):sign (!b)= -sign b:=by cases b <;>norm_num [sign]
def chiral {A:Ops V} (g:Grading A) (b:Bool) (f:V):Prop:=g.P f=sign b • f
theorem chiral_X {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (i:Axis):
    chiral g b (A.X i f):=by unfold chiral at *;rw [g.pX,h,map_smul]
theorem chiral_deriv {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (i:Axis):
    chiral g b (A.deriv i f):=by unfold chiral at *;rw [g.pd,h,map_smul]
theorem chiral_gamma {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (i:Axis):
    chiral g (!b) (A.Γ i f):=by unfold chiral at *;rw [g.pΓ,h,map_smul,sign_flip,neg_smul]
theorem chiral_smul {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (r:ℂ):
    chiral g b (r • f):=by unfold chiral at *;rw [map_smul,h,smul_comm]
theorem chiral_add {A:Ops V} {g:Grading A} {b:Bool} {f h:V}
    (hf:chiral g b f) (hh:chiral g b h):chiral g b (f+h):=by
  unfold chiral at *;rw [map_add,hf,hh,smul_add]
theorem chiral_sub {A:Ops V} {g:Grading A} {b:Bool} {f h:V}
    (hf:chiral g b f) (hh:chiral g b h):chiral g b (f-h):=by
  unfold chiral at *;rw [map_sub,hf,hh,smul_sub]
theorem chiral_sum {A:Ops V} {g:Grading A} {b:Bool} {I:Type*} [Fintype I] (f:I→V)
    (h:∀i,chiral g b (f i)):chiral g b (∑i,f i):=by
  unfold chiral at *;simp only [map_sum,Finset.smul_sum,h]
theorem chiral_D {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f):
    chiral g (!b) (D A f):=by
  rw [D_apply];exact chiral_sum _ fun i=>chiral_gamma (chiral_deriv h i) i
theorem chiral_slash {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f):
    chiral g (!b) (slash A f):=by
  rw [slash_apply];exact chiral_sum _ fun i=>chiral_X (chiral_gamma h i) i
theorem chiral_radius {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f):
    chiral g b (radius2 A f):=by
  rw [radius2_apply];exact chiral_sum _ fun i=>chiral_X (chiral_X h i) i
theorem C_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ):
    chiral g b (Cpart A d f):=by
  have H:=chiral_D (chiral_D h)
  rw [Bool.not_not] at H
  exact chiral_smul H _
theorem rest_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ):
    chiral g b (rest A d f):=chiral_sub h (chiral_radius (C_chiral h d))
theorem B_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ):
    chiral g (!b) (Bpart A d f):=chiral_smul (chiral_D (rest_chiral h d)) _
theorem A_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ):
    chiral g b (Apart A d f):=by
  have H:=chiral_slash (B_chiral h d)
  rw [Bool.not_not] at H
  exact chiral_sub (rest_chiral h d) H
theorem preA_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ) (i:Axis):
    chiral g b (preA A d f i):=chiral_smul (chiral_deriv h i) _
theorem preB_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ) (i:Axis):
    chiral g (!b) (preB A d f i):=
  chiral_smul (chiral_sub (chiral_gamma h i) (chiral_smul (chiral_slash (chiral_deriv h i)) _)) _
theorem preC_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ) (i:Axis):
    chiral g b (preC A d f i):=by
  have H:=chiral_slash (chiral_gamma h i)
  rw [Bool.not_not] at H
  exact chiral_smul (chiral_sub (chiral_sub (chiral_X h i) (chiral_smul H _))
    (chiral_smul (chiral_radius (chiral_deriv h i)) _)) _
theorem lift_chiral {A:Ops V} {g:Grading A} {b:Bool} {f:V} (h:chiral g b f) (d:ℂ) (i:Axis):
    chiral g b (lift A d f i):=by
  have H:=preB_chiral (B_chiral h d) d i
  rw [Bool.not_not] at H
  exact chiral_add (chiral_add (preA_chiral (A_chiral h d) d i) H) (preC_chiral (C_chiral h d) d i)
theorem tangent_chiral {A:Ops V} {g:Grading A} {b:Bool} {w:Axis→V}
    (h:∀i,chiral g b (w i)):chiral g b (tangency A w):=
  chiral_sum _ fun i=>chiral_X (h i) i
end AdS4CFT3.D4FluxRaritaPolynomialChirality
#print axioms AdS4CFT3.D4FluxRaritaPolynomialChirality.lift_chiral
