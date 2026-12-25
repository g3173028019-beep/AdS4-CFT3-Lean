import AdS4CFT3.ThermalHairShearSurfaceOrientation

/-!
# Coexact vector harmonics from scalar eigenfunctions of the compact surface

For a smooth scalar potential with nonzero descended differential,
−Δφ=λφ gives d(⋆dφ)=−eʸ λφ dy∧dx. Differentiating that actual scalar
identity, rather than assuming a third-derivative commutator, establishes
Δ_H(⋆dφ)=λ⋆dφ. Oriented isometries preserve ⋆, so these are genuine
descended vector eigenforms. The harmonic cohomological sector is
separate and is already covered by Admissible at λ=0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.HorizonVector

def expFactor (a k y : ℝ) := a*Real.exp (k*y)
lemma expFactor_jet (a k y : ℝ) : HasDerivAt (expFactor a k) (k*expFactor a k y) y := by
  apply ((((hasDerivAt_id' y).const_mul k).exp).const_mul a).congr_deriv
  simp [expFactor]; ring

/-- Exact derivative jets after multiplication by a e^{ky}, including
the mixed coordinate derivative in both orders. -/
def ComponentC2.weight (f : ComponentC2) (a k : ℝ) : ComponentC2 where
  val y x:=expFactor a k y*f.val y x
  y y x:=expFactor a k y*(k*f.val y x+f.y y x)
  x y x:=expFactor a k y*f.x y x
  yy y x:=expFactor a k y*(k^2*f.val y x+2*k*f.y y x+f.yy y x)
  yx y x:=expFactor a k y*(k*f.x y x+f.yx y x)
  xx y x:=expFactor a k y*f.xx y x
  valY y x:=by apply ((expFactor_jet a k y).fun_mul (f.valY y x)).congr_deriv; ring
  valX y x:=by exact (f.valX y x).const_mul _
  yY y x:=by
    apply ((expFactor_jet a k y).fun_mul (((f.valY y x).const_mul k).fun_add (f.yY y x))).congr_deriv
    ring
  xY y x:=by apply ((expFactor_jet a k y).fun_mul (f.xY y x)).congr_deriv; ring
  yX y x:=by exact (((f.valX y x).const_mul k).fun_add (f.yX y x)).const_mul _
  xX y x:=by exact (f.xX y x).const_mul _

structure ScalarPotential where
  val : Component
  dy : ComponentC2
  dx : ComponentC2
  valY : ∀ y x,HasDerivAt (fun t=>val t x) (dy.val y x) y
  valX : ∀ y x,HasDerivAt (val y) (dx.val y x) x
  exactJet : ∀ y x,dy.x y x=dx.y y x

def ScalarPotential.grad (P : ScalarPotential) (y x : ℝ) : Pair := (P.dy.val y x,P.dx.val y x)
def ScalarPotential.rotated (P : ScalarPotential) : Form :=
  ⟨P.dx.weight (-1) (-1),P.dy.weight 1 1⟩
def ScalarPotential.eigen (P : ScalarPotential) (lam : ℝ) :=
  ∀ y x,-(P.dy.y y x+P.dy.val y x+P.dx.x y x/(Real.exp y)^2)=lam*P.val y x

lemma ScalarPotential.point_star (P : ScalarPotential) (y x : ℝ) :
    (P.rotated.jet y x).v=hodgeStar (Real.exp y) (P.grad y x) := by
  apply Prod.ext <;> simp [rotated,Form.jet,ComponentC2.weight,expFactor,hodgeStar,grad,Real.exp_neg] <;> ring

theorem ScalarPotential.rotated_coclosed (P : ScalarPotential) (y x : ℝ) : P.rotated.div y x=0 := by
  simp [rotated,Form.div,ComponentC2.weight,expFactor,Real.exp_neg,P.exactJet]
  field_simp; ring

def Form.curl (f : Form) (y x : ℝ) := exterior (f.jet y x)

lemma Form.curl_y (f : Form) (y x : ℝ) : HasDerivAt (fun t=>f.curl t x)
    (gradExterior (f.jet y x)).1 y := (f.xi.yY y x).fun_sub (f.eta.xY y x)

lemma Form.curl_x (f : Form) (y x : ℝ) : HasDerivAt (f.curl y)
    (gradExterior (f.jet y x)).2 x := (f.xi.yX y x).fun_sub (f.eta.xX y x)

theorem ScalarPotential.rotated_curl {P : ScalarPotential} {lam : ℝ} (E : P.eigen lam) (y x : ℝ) :
    P.rotated.curl y x= -Real.exp y*lam*P.val y x := by
  have v:=E y x
  simp [Form.curl,exterior,rotated,Form.jet,ComponentC2.weight,expFactor,Real.exp_neg]
  field_simp [Real.exp_ne_zero] at v ⊢
  linear_combination -v

theorem ScalarPotential.rotated_hodge {P : ScalarPotential} {lam : ℝ} (E : P.eigen lam) (y x : ℝ) :
    hodgeLaplace (Real.exp y) (P.rotated.jet y x)=mulPair lam (P.rotated.jet y x).v := by
  let f:=P.rotated
  have cy: (gradExterior (f.jet y x)).1= -Real.exp y*lam*(P.val y x+P.dy.val y x):=by
    have e:(fun t=>f.curl t x)=fun t=>(-Real.exp t*lam)*P.val t x:=
      funext (fun t=>P.rotated_curl E t x)
    have A:=(f.curl_y y x).deriv
    have hv:HasDerivAt (fun t=>-Real.exp t*lam*P.val t x)
        ((-Real.exp y*lam)*P.val y x+(-Real.exp y*lam)*P.dy.val y x) y:=
      ((Real.hasDerivAt_exp y).neg.mul_const lam).fun_mul (P.valY y x)
    rw [e,hv.deriv] at A
    rw [← A]; ring
  have cx:(gradExterior (f.jet y x)).2= -Real.exp y*lam*P.dx.val y x:=by
    have e:f.curl y=fun t=>(-Real.exp y*lam)*P.val y t:=funext (P.rotated_curl E y)
    have A:=(f.curl_x y x).deriv
    rw [e,((P.valX y x).const_mul (-Real.exp y*lam)).deriv] at A
    exact A.symm
  have cv:exterior (f.jet y x)= -Real.exp y*lam*P.val y x:=P.rotated_curl E y x
  unfold hodgeLaplace; change _ = mulPair lam (f.jet y x).v
  rw [f.coclosed_gradient P.rotated_coclosed,show (f.jet y x).v = _ from P.point_star y x]
  apply Prod.ext <;> simp only [deltaTwo,Prod.fst,Prod.snd,sub_zero] <;>
    rw [show P.rotated=f from rfl] <;> first | rw [cx] | rw [cv,cy]
  all_goals simp [hodgeStar,grad,mulPair]; field_simp [Real.exp_ne_zero] <;> ring

/-- From a global scalar eigenfunction with nonconstant differential to
the precise compact angular class accepted by the original branch orbit. -/
theorem from_scalar_eigenfunction {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential} {lam : ℝ}
    (N : 0≤lam) (D : CovectorDescent T P.grad) (E : P.eigen lam)
    (nz : ∃ y x,P.grad y x≠(0,0)) : Admissible T lam P.rotated := by
  refine ⟨?_,?_,P.rotated_coclosed,P.rotated_hodge E,N⟩
  · intro γ y x; rw [P.point_star,P.point_star]
    exact descend_star D γ y x
  · obtain ⟨y,x,h⟩:=nz
    exact ⟨y,x,by rw [P.point_star]; exact fun e=>h ((star_nondegenerate (Real.exp_ne_zero _) _).mp e)⟩

#print axioms from_scalar_eigenfunction
end AdS4CFT3.Scalar.Thermal.HorizonVector
