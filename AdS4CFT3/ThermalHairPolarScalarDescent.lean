import AdS4CFT3.ThermalHairShearRotatedGradient

/-!
# Differentiating scalar descent, rather than postulating gradient descent

For a true scalar function on a chosen compact quotient its lift obeys
Y∘g=Y. With its ordinary joint Fréchet derivative, differentiating this
identity in the chart y and x directions yields exactly the covector
pullback law. Thus the rotated-gradient axial construction and the polar
harmonic can both start from the same supplied global scalar eigenfunction.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open HorizonVector

def chartGradient (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma chartGradient_apply (a b y x : ℝ) : chartGradient a b (y,x)=a*y+b*x := by
  simp [chartGradient,smul_eq_mul]

def jointGradient (P : ScalarPotential) := ∀ y x,
  HasFDerivAt (fun t : ℝ × ℝ=>P.val t.1 t.2) (chartGradient (P.dy.val y x) (P.dx.val y x)) (y,x)

def descendsScalar {Γ : Type*} (T : Γ→DeckMap) (P : ScalarPotential) :=
  ∀ γ y x,P.val ((T γ).Y y x) ((T γ).X y x)=P.val y x

theorem differential_descends {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential}
    (J : jointGradient P) (D : descendsScalar T P) : CovectorDescent T P.grad := by
  intro γ y x
  let g:=T γ
  have dy:HasDerivAt (fun u=>(g.Y u x,g.X u x)) (g.yy y x,g.xy y x) y:=(g.Yy y x).prodMk (g.Xy y x)
  have dx:HasDerivAt (fun u=>(g.Y y u,g.X y u)) (g.yx y x,g.xx y x) x:=(g.Yx y x).prodMk (g.Xx y x)
  have jac : HasFDerivAt (fun t : ℝ × ℝ=>P.val t.1 t.2)
      (chartGradient (P.dy.val (g.Y y x) (g.X y x)) (P.dx.val (g.Y y x) (g.X y x)))
      (g.Y y x,g.X y x):=J _ _
  have yc:HasDerivAt (fun u=>P.val (g.Y u x) (g.X u x))
      (chartGradient (P.dy.val (g.Y y x) (g.X y x)) (P.dx.val (g.Y y x) (g.X y x)) (g.yy y x,g.xy y x)) y:=
    by simpa only [Function.comp_def] using jac.comp_hasDerivAt y dy
  have xc:HasDerivAt (fun u=>P.val (g.Y y u) (g.X y u))
      (chartGradient (P.dy.val (g.Y y x) (g.X y x)) (P.dx.val (g.Y y x) (g.X y x)) (g.yx y x,g.xx y x)) x:=
    by simpa only [Function.comp_def] using jac.comp_hasDerivAt x dx
  rw [show (fun u=>P.val (g.Y u x) (g.X u x))=(fun u=>P.val u x) from funext (fun u=>D γ u x)] at yc
  rw [show (fun u=>P.val (g.Y y u) (g.X y u))=P.val y from funext (D γ y)] at xc
  have Y:=(P.valY y x).unique yc
  have X:=(P.valX y x).unique xc
  rw [chartGradient_apply] at Y X
  apply Prod.ext
  · change P.dy.val y x=_
    rw [Y]; simp [DeckMap.pull,ScalarPotential.grad,g]; ring
  · change P.dx.val y x=_
    rw [X]; simp [DeckMap.pull,ScalarPotential.grad,g]; ring

structure ScalarHarmonic {Γ : Type*} (T : Γ→DeckMap) (P : ScalarPotential) (lam : ℝ) : Prop where
  descended : descendsScalar T P
  smooth : jointGradient P
  eigen : P.eigen lam
  nonnegative : 0≤lam
  nonconstant : ∃ y x,P.grad y x≠(0,0)

theorem ScalarHarmonic.coexact {Γ : Type*} {T : Γ→DeckMap} {P : ScalarPotential} {lam : ℝ}
    (H : ScalarHarmonic T P lam) : Admissible T lam P.rotated :=
  from_scalar_eigenfunction H.nonnegative (differential_descends H.smooth H.descended) H.eigen H.nonconstant

#print axioms ScalarHarmonic.coexact
end AdS4CFT3.Scalar.Thermal.Polar
