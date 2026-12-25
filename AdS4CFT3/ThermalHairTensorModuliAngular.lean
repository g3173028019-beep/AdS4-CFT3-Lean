import AdS4CFT3.ThermalHairShearHyperbolicChart

/-!
# The missing compact hyperbolic tensor (moduli) channel

For the actual surface metric dy²+L²dx² a symmetric trace-free tensor
has covariant components (A,B,−L²A). Its divergence equations are the
two Codazzi equations. Their derivatives force ∇²T=−2T, and contraction
of the two-dimensional Riemann tensor gives Δ_L T=−2T. Therefore the
*gravitational* tensor potential λ_L−2K vanishes. This agrees with
Ishibashi–Kodama (arXiv:1103.6148, Thm 3.3, eqs 3.33, 4.2); the chart
identities here are derived, not imported as a spectral assumption.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open HorizonVector

/-- Two coefficients represent the full covariant trace-free tensor. -/
def tensor (L : ℝ) (v : Pair) : Sym2 := ⟨v.1,v.2,-L^2*v.1⟩

def covY (v d : Pair) : Pair := (d.1,d.2-v.2)
def covX (L : ℝ) (v d : Pair) : Pair := (d.1-2*v.2,d.2+2*L^2*v.1)

def divergence (L : ℝ) (u : Jet) : Pair :=
  (u.y.1+2*u.v.1+u.x.2/L^2,u.y.2+u.v.2-u.x.1)

def ty (L : ℝ) (u : Jet) : Sym2 := ⟨u.y.1,u.y.2,-L^2*(2*u.v.1+u.y.1)⟩
def tx (L : ℝ) (u : Jet) : Sym2 := ⟨u.x.1,u.x.2,-L^2*u.x.1⟩

theorem true_divergence {L : ℝ} (l : L≠0) (u : Jet) :
    divSym L (tensor L u.v) (ty L u) (tx L u)=divergence L u := by
  apply Prod.ext <;> simp [divSym,tensor,ty,tx,divergence] <;> field_simp <;> ring

/-- The two independent Codazzi defects ∇_y T_xj−∇_x T_yj. -/
def codazzi (L : ℝ) (u : Jet) : Pair :=
  let Y:=covY u.v u.y
  let X:=covX L u.v u.x
  (Y.2-X.1, -L^2*Y.1-X.2)

theorem transverse_codazzi {L : ℝ} (l : L≠0) (u : Jet) :
    codazzi L u=((divergence L u).2,-L^2*(divergence L u).1) := by
  apply Prod.ext <;> simp [codazzi,divergence,covY,covX] <;> field_simp <;> ring

/-- Rough tensor Laplacian, including the connection on the derivative
index. ∇ preserves the trace-free two-component representation. -/
def rough (L : ℝ) (u : Jet) : Pair :=
  let vy:=covY u.v u.y
  let vx:=covX L u.v u.x
  let yy:=covY vy (u.yy.1,u.yy.2-u.y.2)
  let xx:=covX L vx (u.xx.1-2*u.x.2,u.xx.2+2*L^2*u.x.1)
  (yy.1+xx.1/L^2+vy.1,yy.2+xx.2/L^2+vy.2)

def divY (L : ℝ) (u : Jet) : Pair :=
  (u.yy.1+2*u.y.1+(u.yx.2-2*u.x.2)/L^2,u.yy.2+u.y.2-u.yx.1)
def divX (L : ℝ) (u : Jet) : Pair :=
  (u.yx.1+2*u.x.1+u.xx.2/L^2,u.yx.2+u.x.2-u.xx.1)

/-- The component data are actual C² functions in the archived
horocyclic coordinates, not unconstrained independent jets. -/
def chartDiv (F : Form) (y x : ℝ) := divergence (Real.exp y) (F.jet y x)

lemma div_y_eta (F : Form) (y x : ℝ) :
    HasDerivAt (fun t=>(chartDiv F t x).1) (divY (Real.exp y) (F.jet y x)).1 y := by
  apply (((F.eta.yY y x).fun_add ((F.eta.valY y x).const_mul 2)).fun_add
    ((F.xi.xY y x).fun_div ((Real.hasDerivAt_exp y).fun_pow 2) (pow_ne_zero _ (Real.exp_ne_zero _)))).congr_deriv
  simp [divY,Form.jet] <;> field_simp <;> ring

lemma div_y_xi (F : Form) (y x : ℝ) :
    HasDerivAt (fun t=>(chartDiv F t x).2) (divY (Real.exp y) (F.jet y x)).2 y :=
  ((F.xi.yY y x).fun_add (F.xi.valY y x)).fun_sub (F.eta.xY y x)

lemma div_x_eta (F : Form) (y x : ℝ) :
    HasDerivAt (fun t=>(chartDiv F y t).1) (divX (Real.exp y) (F.jet y x)).1 x :=
  ((F.eta.yX y x).fun_add ((F.eta.valX y x).const_mul 2)).fun_add ((F.xi.xX y x).div_const _)

lemma div_x_xi (F : Form) (y x : ℝ) :
    HasDerivAt (fun t=>(chartDiv F y t).2) (divX (Real.exp y) (F.jet y x)).2 x :=
  ((F.xi.yX y x).fun_add (F.xi.valX y x)).fun_sub (F.eta.xX y x)

lemma zero_slope {f : ℝ→ℝ} {x d : ℝ} (h : HasDerivAt f d x) (z : ∀ t,f t=0) : d=0 := by
  rw [show f=(fun _=>0) from funext z] at h
  exact h.unique (hasDerivAt_const _ _)

theorem hyperbolic_rough (F : Form) (T : ∀ y x,chartDiv F y x=(0,0)) (y x : ℝ) :
    rough (Real.exp y) (F.jet y x)=mulPair (-2) (F.jet y x).v := by
  let L:=Real.exp y;let u:=F.jet y x
  have n:L≠0:=Real.exp_ne_zero _
  have ay:=zero_slope (div_y_eta F y x) (fun t=>congrArg Prod.fst (T t x))
  have by':=zero_slope (div_y_xi F y x) (fun t=>congrArg Prod.snd (T t x))
  have ax:=zero_slope (div_x_eta F y x) (fun t=>congrArg Prod.fst (T y t))
  have bx:=zero_slope (div_x_xi F y x) (fun t=>congrArg Prod.snd (T y t))
  have a:=congrArg Prod.fst (T y x)
  have b:=congrArg Prod.snd (T y x)
  change (divY L u).1=0 at ay;change (divX L u).1=0 at ax
  change (divY L u).2=0 at by';change (divX L u).2=0 at bx
  change (divergence L u).1=0 at a;change (divergence L u).2=0 at b
  change rough L u=mulPair (-2) u.v
  apply Prod.ext <;> simp only [rough,covY,covX,mulPair]
  · simp only [divY,divX,divergence] at ay bx a
    linear_combination (norm:=field_simp [n] <;> ring) ay-bx/L^2-a
  · simp only [divY,divX,divergence] at by' ax b
    linear_combination (norm:=field_simp [n] <;> ring) by'+ax-2*b

/-- The two Ricci terms contribute 2K T. On a trace-free tensor
the R_ikjl contraction is −K T, hence another 2K T in Δ_L. -/
def lichnerowicz (L : ℝ) (u : Jet) : Pair :=
  (-(rough L u).1-4*u.v.1,-(rough L u).2-4*u.v.2)

theorem tensor_eigenvalue (F : Form) (T : ∀ y x,chartDiv F y x=(0,0)) (y x : ℝ) :
    lichnerowicz (Real.exp y) (F.jet y x)=mulPair (-2) (F.jet y x).v := by
  rw [lichnerowicz,hyperbolic_rough F T]
  apply Prod.ext <;> simp [mulPair] <;> ring

theorem effective_mass_zero (F : Form) (T : ∀ y x,chartDiv F y x=(0,0)) (y x : ℝ) :
    let u:=F.jet y x;let v:=lichnerowicz (Real.exp y) u
    (v.1+2*u.v.1,v.2+2*u.v.2)=(0,0) := by
  dsimp only;rw [tensor_eigenvalue F T]
  simp [mulPair] <;> ring

#print axioms tensor_eigenvalue
end AdS4CFT3.Scalar.Thermal.TensorModuli
