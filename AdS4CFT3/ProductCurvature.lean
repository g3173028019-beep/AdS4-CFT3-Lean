import AdS4CFT3.FluxForms

/-! # Lorentzian × Riemannian products: genuine vanishing of mixed curvature
The Christoffels start from the coordinate Levi–Civita formula and actual
real directional derivatives of metric entries. Splitting of curvature is
then proved, including the complete mixed block, not inserted as a field
equation assumption. The split identities work for arbitrary factor metrics.
-/
noncomputable section
namespace AdS4CFT3.ProductCurvature
open FluxForms

abbrev MField (n : ℕ) := Coord n → Fin n → Fin n → ℝ
abbrev GField (n : ℕ) := Coord n → Fin n → Fin n → Fin n → ℝ
abbrev D (m n : ℕ) := Coord m × Coord n
abbrev I (m n : ℕ) := Fin m ⊕ Fin n

def shift {n} (x : Coord n) (i : Fin n) (t : ℝ) : Coord n :=
  fun j => x j + if i=j then t else 0

def directional {n} (f : Coord n → ℝ) (x : Coord n) (i : Fin n) : ℝ :=
  deriv (fun t => f (shift x i t)) 0

def shiftP {m n} (x : D m n) : I m n → ℝ → D m n
  | .inl i,t => (shift x.1 i t,x.2)
  | .inr i,t => (x.1,shift x.2 i t)

def partialP {m n} (f : D m n → ℝ) (x : D m n) (i : I m n) : ℝ :=
  deriv (fun t => f (shiftP x i t)) 0

def b2 {m n} (a : MField m) (b : MField n) (x : D m n) : I m n → I m n → ℝ
  | .inl i,.inl j => a x.1 i j
  | .inr i,.inr j => b x.2 i j
  | _,_ => 0

def b3 {m n} (a : GField m) (b : GField n) (x : D m n) : I m n → I m n → I m n → ℝ
  | .inl i,.inl j,.inl k => a x.1 i j k
  | .inr i,.inr j,.inr k => b x.2 i j k
  | _,_,_ => 0

def LC {ι : Type*} [Fintype ι] (gi : ι → ι → ℝ) (d : ι → ι → ι → ℝ) (i j k : ι) : ℝ :=
  (∑ s, gi i s*(d j s k + d k j s - d s j k))/2

def gamma {n} (g gi : MField n) : GField n := fun x =>
  LC (gi x) (fun j s k => directional (fun y => g y s k) x j)

def gammaP {m n} (a ai : MField m) (b bi : MField n) (x : D m n) :
    I m n → I m n → I m n → ℝ :=
  LC (b2 ai bi x) (fun j s k => partialP (fun y => b2 a b y s k) x j)

theorem levi_civita_split {m n} (a ai : MField m) (b bi : MField n) (x : D m n) (i j k : I m n) :
    gammaP a ai b bi x i j k = b3 (gamma a ai) (gamma b bi) x i j k := by
  cases i <;> cases j <;> cases k <;>
    simp [gammaP,gamma,LC,b2,b3,partialP,directional,shiftP,Fintype.sum_sum_type]

def curv {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℝ) (dc : ι → ι → ι → ι → ℝ)
    (i j k l : ι) : ℝ :=
  dc k i l j - dc l i k j + ∑ s, (c i k s*c s l j - c i l s*c s k j)

def riem {n} (a ai : MField n) (x : Coord n) : Fin n → Fin n → Fin n → Fin n → ℝ :=
  curv (gamma a ai x) (fun k i l j => directional (fun y => gamma a ai y i l j) x k)

def riemP {m n} (a ai : MField m) (b bi : MField n) (x : D m n) :
    I m n → I m n → I m n → I m n → ℝ :=
  curv (gammaP a ai b bi x) (fun k i l j => partialP (fun y => gammaP a ai b bi y i l j) x k)

def b4 {m n} (a : Fin m → Fin m → Fin m → Fin m → ℝ) (b : Fin n → Fin n → Fin n → Fin n → ℝ) :
    I m n → I m n → I m n → I m n → ℝ
  | .inl i,.inl j,.inl k,.inl l => a i j k l
  | .inr i,.inr j,.inr k,.inr l => b i j k l
  | _,_,_,_ => 0

theorem riemann_split {m n} (a ai : MField m) (b bi : MField n) (x : D m n) (i j k l : I m n) :
    riemP a ai b bi x i j k l = b4 (riem a ai x.1) (riem b bi x.2) i j k l := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [riemP,riem,curv,levi_civita_split,b3,b4,partialP,directional,shiftP,Fintype.sum_sum_type]

def ricci {n} (a ai : MField n) : MField n := fun x i j => ∑ k, riem a ai x k i k j

def ricciP {m n} (a ai : MField m) (b bi : MField n) (x : D m n) (i j : I m n) : ℝ :=
  ∑ k, riemP a ai b bi x k i k j

theorem ricci_split {m n} (a ai : MField m) (b bi : MField n) (x : D m n) (i j : I m n) :
    ricciP a ai b bi x i j = b2 (ricci a ai) (ricci b bi) x i j := by
  cases i <;> cases j <;> simp [ricciP,ricci,riemann_split,b2,b4,Fintype.sum_sum_type]

end AdS4CFT3.ProductCurvature
