import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Trace-free intrinsic stress of a scalar harmonic on a 2+1 cutoff slice

Use an intrinsic spatial normal frame at a fixed cutoff. The spatial
two-metric is not flat and is not assumed unperturbed: in two dimensions
the mixed Ricci tensor is exactly pure trace, also after varying the
spatial metric. The only trace-free part of the three-dimensional
Ricci variation comes from differentiating the time connection. The
separated time dependence is exp(z t), and Z is the trace-free Hessian
of the compact scalar harmonic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV.Section
abbrev I := Fin 2
abbrev S := Option I
abbrev Tensor := I→I→ℂ

def δ (i j : I) : ℂ := if i=j then 1 else 0
def eps : Tensor := fun i j=>if i=0 ∧ j=1 then 1 else if i=1 ∧ j=0 then -1 else 0
def shape (lam Y : ℂ) (H : Tensor) (i j : I) := H i j+lam*Y*δ i j/2
def traceFree (V : Tensor) (i j : I) := V i j-(V 0 0+V 1 1)*δ i j/2

/-- Any covariant Riemann tensor in two dimensions is determined by
R₀₁₀₁; even pair-exchange and the Bianchi identity are not required. -/
theorem curvature_area (R : I→I→I→I→ℂ)
    (F : ∀ a b c d,R a b c d= -R b a c d) (L : ∀ a b c d,R a b c d= -R a b d c) :
    ∀ a b c d,R a b c d=R 0 1 0 1*eps a b*eps c d := by
  have Z (a c d : I) : R a a c d=0:=by have q:=F a a c d;linear_combination q/2
  have W (a b c : I) : R a b c c=0:=by have q:=L a b c c;linear_combination q/2
  have f:=F 1 0 0 1;have l:=L 0 1 1 0;have k:=F 1 0 1 0
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [eps,Z,W,f,l,k]

def intrinsicRicci (gInv : Tensor) (R : I→I→I→I→ℂ) (i j : I) :=
  ∑ a:I,∑ b:I,∑ c:I,gInv i a*gInv b c*R b a c j

theorem two_dimensional_ricci (gInv : Tensor) (sym : ∀a b,gInv a b=gInv b a)
    (R : I→I→I→I→ℂ) (F : ∀ a b c d,R a b c d= -R b a c d) (L : ∀ a b c d,R a b c d= -R a b d c)
    (i j : I) : intrinsicRicci gInv R i j=(gInv 0 0*gInv 1 1-gInv 0 1^2)*R 0 1 0 1*δ i j := by
  have E:=curvature_area R F L
  fin_cases i <;> fin_cases j <;>
    simp only [intrinsicRicci,Fin.sum_univ_two] <;>
    conv_lhs => rw [show R=fun a b c d=>R 0 1 0 1*eps a b*eps c d by funext a b c d;exact E a b c d]
  all_goals simp [eps,δ,sym 1 0] <;> ring

/-- Covariant first jet of separated induced metric at a spatial normal
frame: background (-N²,r²γ), h_tt=N²pY, h_ti=r²k Y_i,
h_ij=2r²(cγY+eZ). No spatial derivatives of H are used in the time rows. -/
def derivative (n r z p k c e lam Y : ℂ) (dY : I→ℂ) (H : Tensor) : S→S→S→ℂ
  | none,none,none => z*n*p*Y
  | none,none,some i | none,some i,none => z*r^2*k*dY i
  | some i,none,none => n*p*dY i
  | none,some i,some j => 2*z*r^2*(c*Y*δ i j+e*shape lam Y H i j)
  | some i,none,some j | some i,some j,none => r^2*k*H i j
  | some _,some _,some _ => 0

def timeConnection (n : ℂ) (d : S→S→S→ℂ) (i j : S) :=
  -(d i j none+d j i none-d none i j)/(2*n)

theorem time_connection_slots {n : ℂ} (nn : n≠0) (r z p k c e lam Y : ℂ) (dY : I→ℂ) (H : Tensor)
    (sym : ∀i j,H i j=H j i) :
    (∀i j,timeConnection n (derivative n r z p k c e lam Y dY H) (some i) (some j)=
       r^2/n*(z*(c*Y*δ i j+e*shape lam Y H i j)-k*H i j)) ∧
    (∀i,timeConnection n (derivative n r z p k c e lam Y dY H) (some i) none= -p*dY i/2) := by
  constructor
  · intro i j;simp only [timeConnection,derivative,sym j i];field_simp [nn] <;> ring
  · intro i;simp only [timeConnection,derivative];field_simp [nn] <;> ring

/-- The first term is δΓᵗᵢⱼ with a time derivative; the second subtracts
the spatial derivative of δΓᵗᵢₜ above. Spatial and time index raising are
kept distinct; n denotes the positive squared lapse, not the lapse. -/
def timeRicci (n r z p k c e lam Y : ℂ) (dY : I→ℂ) (H : Tensor) (i j : I) :=
  (z*timeConnection n (derivative n r z p k c e lam Y dY H) (some i) (some j)+p*H i j/2)/r^2

def intrinsicShear (n r z p k e : ℂ) := z^2*e/n-z*k/n+p/(2*r^2)

theorem tracefree_boundary_curvature {n r : ℂ} (nn : n≠0) (rn : r≠0) (z p k c e lam Y δK : ℂ)
    (dY : I→ℂ) (H : Tensor) (sym : ∀i j,H i j=H j i) (harmonic : H 0 0+H 1 1= -lam*Y) (i j : I) :
    traceFree (fun a b=>δK*δ a b+timeRicci n r z p k c e lam Y dY H a b) i j=
      intrinsicShear n r z p k e*shape lam Y H i j := by
  have T:=(time_connection_slots nn r z p k c e lam Y dY H sym).1
  have diag:H 1 1= -lam*Y-H 0 0:=by linear_combination harmonic
  fin_cases i <;> fin_cases j <;> simp [traceFree,timeRicci,T,shape,δ,intrinsicShear,diag] <;>
    field_simp [nn,rn] <;> ring

#print axioms two_dimensional_ricci
#print axioms tracefree_boundary_curvature
end AdS4CFT3.Scalar.Thermal.Polar.UV.Section
