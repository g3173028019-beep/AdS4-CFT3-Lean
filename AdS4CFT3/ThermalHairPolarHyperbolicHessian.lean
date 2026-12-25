import AdS4CFT3.ThermalHairShearRotatedGradient

/-!
# Scalar-derived trace-free harmonics on the compact hyperbolic horizon

Unlike the odd Hodge one-form, the longitudinal perturbation couples to
Y, D_iY and Z_ij=D_iD_jY+(λ/2)γ_ijY. The original quotient has K=−1.
In this module the divergence of Z is derived from actual horizontal
differentiation: D^j Z_ij=−(1+λ/2)D_iY. Hence for every nonconstant
admissible scalar harmonic this tensor is not the exceptional zero
tensor. This is the input for extracting the angular Einstein constraint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open HorizonVector

def exactForm (P : ScalarPotential) : Form := ⟨P.dy,P.dx⟩

theorem exact_form_div {lam : ℝ} {P : ScalarPotential} (e : P.eigen lam) (y x : ℝ) :
    (exactForm P).div y x= -lam*P.val y x := by
  have h:=e y x
  change -(P.dy.y y x+P.dy.val y x+P.dx.x y x/(Real.exp y)^2)=_ at h
  unfold Form.div exactForm; dsimp; linarith

theorem exact_form_div_grad {lam : ℝ} {P : ScalarPotential} (e : P.eigen lam) (y x : ℝ) :
    gradDiv (Real.exp y) ((exactForm P).jet y x)=mulPair (-lam) (P.grad y x) := by
  let f:=exactForm P
  have Y:HasDerivAt (fun t=>f.div t x) (-lam*P.dy.val y x) y:=by
    rw [show (fun t=>f.div t x)=(fun t=>-lam*P.val t x) from funext (fun t=>exact_form_div e t x)]
    exact (P.valY y x).const_mul _
  have X:HasDerivAt (f.div y) (-lam*P.dx.val y x) x:=by
    rw [show f.div y=(fun t=>-lam*P.val y t) from funext (exact_form_div e y)]
    exact (P.valX y x).const_mul _
  exact Prod.ext ((f.div_y y x).unique Y) ((f.div_x y x).unique X)

theorem exact_curl_zero (P : ScalarPotential) (y x : ℝ) : (exactForm P).curl y x=0 := by
  simp [Form.curl,exterior,exactForm,Form.jet,P.exactJet]

theorem exact_curl_grad_zero (P : ScalarPotential) (y x : ℝ) :
    gradExterior ((exactForm P).jet y x)=(0,0) := by
  let f:=exactForm P
  have X:HasDerivAt (f.curl y) 0 x:=by rw [show f.curl y=(fun _=>0) from funext (exact_curl_zero P y)]; exact hasDerivAt_const _ _
  have Y:HasDerivAt (fun t=>f.curl t x) 0 y:=by
    rw [show (fun t=>f.curl t x)=(fun _=>0) from funext (fun t=>exact_curl_zero P t x)]
    exact hasDerivAt_const _ _
  exact Prod.ext ((f.curl_y y x).unique Y) ((f.curl_x y x).unique X)

theorem exact_hodge_eigen {lam : ℝ} {P : ScalarPotential} (e : P.eigen lam) (y x : ℝ) :
    hodgeLaplace (Real.exp y) ((exactForm P).jet y x)=mulPair lam (P.grad y x) := by
  unfold hodgeLaplace
  rw [exact_form_div_grad e,exact_curl_grad_zero,
    show exterior ((exactForm P).jet y x)=0 from exact_curl_zero P y x]
  apply Prod.ext <;> simp [deltaTwo,mulPair]

/-- Symmetric Hessian with its trace removed, in actual chart slots. -/
def hessianTF (f : ScalarPotential) (lam y x : ℝ) : Sym2 :=
  let v:=strain (Real.exp y) ((exactForm f).jet y x)
  ⟨v.yy/2+lam*f.val y x/2,v.yx/2,v.xx/2+lam*f.val y x*(Real.exp y)^2/2⟩

def hessianTFy (f : ScalarPotential) (lam y x : ℝ) : Sym2 :=
  let v:=strainY (Real.exp y) ((exactForm f).jet y x)
  ⟨v.yy/2+lam*f.dy.val y x/2,v.yx/2,v.xx/2+lam*(f.dy.val y x+2*f.val y x)*(Real.exp y)^2/2⟩

def hessianTFx (f : ScalarPotential) (lam y x : ℝ) : Sym2 :=
  let v:=strainX (Real.exp y) ((exactForm f).jet y x)
  ⟨v.yy/2+lam*f.dx.val y x/2,v.yx/2,v.xx/2+lam*f.dx.val y x*(Real.exp y)^2/2⟩

theorem hessian_trace_free {lam : ℝ} {P : ScalarPotential} (e : P.eigen lam) (y x : ℝ) :
    (hessianTF P lam y x).yy+(hessianTF P lam y x).xx/(Real.exp y)^2=0 := by
  have E:=e y x
  simp [hessianTF,strain,covY,covX,exactForm,Form.jet]
  field_simp [Real.exp_ne_zero] at E ⊢
  nlinarith [E]

theorem hessian_tf_divergence {lam : ℝ} {P : ScalarPotential} (E : P.eigen lam) (y x : ℝ) :
    divSym (Real.exp y) (hessianTF P lam y x) (hessianTFy P lam y x) (hessianTFx P lam y x)=
      mulPair (-(1+lam/2)) (P.grad y x) := by
  let L:=Real.exp y; let u:=(exactForm P).jet y x
  have h:L≠0:=Real.exp_ne_zero _
  have eig:connectionLaplace L u=mulPair (-(lam+1)) u.v:=rough_eigenvalue h u (exact_hodge_eigen E y x)
  have j:=strain_commutator h u
  rw [eig,show gradDiv L u=mulPair (-lam) u.v from exact_form_div_grad E y x] at j
  calc
    _ = ((divStrain L u).1/2+lam*P.dy.val y x/2,
      (divStrain L u).2/2+lam*P.dx.val y x/2) := by
      apply Prod.ext <;> simp only [hessianTF,hessianTFy,hessianTFx,divSym,divStrain,u,L] <;>
        field_simp [Real.exp_ne_zero] <;> ring
    _ = _ := by
      rw [j]
      apply Prod.ext <;> simp [mulPair,u,exactForm,Form.jet,ScalarPotential.grad] <;> ring

#print axioms hessian_tf_divergence
end AdS4CFT3.Scalar.Thermal.Polar
