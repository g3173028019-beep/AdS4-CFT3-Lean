import AdS4CFT3.FreeStress
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Dirac Wick loop and the independent free multiplet check

Take the two-component Euclidean Dirac kernel −γ·∂G with G=(4πr)⁻¹.
The sign of the closed fermion loop and both directions of the derivatives
in the symmetric stress bilinear are kept explicitly. We calculate the
T₁₂ channel at unit axial separation, fixing the free position coefficient. -/
noncomputable section
namespace AdS4CFT3.FreeStress
open Real AdS4CFT3.CFT.Spin

def W (p : ℝ) (x : X) := (sqr x)^p
lemma W_has {x : X} (hx : x≠0) (p : ℝ) (m : Fin 3) : PartialAt m (W p) x (2*p*x m*W (p-1) x) := by
  apply ((sqr_has x m).rpow_const (p:=p) (Or.inl (show sqr (shift x m 0) ≠ 0 by simpa using (sqr_pos hx).ne'))).congr_deriv
  simp only [shift_zero,W]; ring

def S0 (u : Fin 3) (x : X) := x u*W (-3/2) x
def S1 (m u : Fin 3) (x : X) := δ m u*W (-3/2) x-3*x u*x m*W (-5/2) x
def S2 (n m u : Fin 3) (x : X) :=
  -3*(δ m u*x n+δ n u*x m+δ n m*x u)*W (-5/2) x+15*x u*x m*x n*W (-7/2) x

/-- Component relation S=-γ·∂G for the same canonical Green normalization. -/
lemma dirac_from_scalar {x : X} (hx : x≠0) (u : Fin 3) :
    PartialAt u (fun y => amp*W (-1/2) y) x (-(amp*S0 u x)) := by
  apply ((W_has hx (-1/2) u).const_mul amp).congr_deriv
  rw [show (-1/2:ℝ)-1= -3/2 by norm_num]; unfold S0; ring

lemma S0_has {x : X} (hx : x≠0) (m u : Fin 3) :
    PartialAt m (S0 u) x (S1 m u x) := by
  apply ((coord_has x m u).fun_mul (W_has hx (-3/2) m)).congr_deriv
  simp only [shift_zero,S1,show (-3/2:ℝ)-1= -5/2 by norm_num]; ring

lemma S1_has {x : X} (hx : x≠0) (n m u : Fin 3) :
    PartialAt n (S1 m u) x (S2 n m u x) := by
  apply (((W_has hx (-3/2) n).const_mul (δ m u)).fun_sub
    ((((coord_has x n u).const_mul 3).fun_mul (coord_has x n m)).fun_mul (W_has hx (-5/2) n))).congr_deriv
  simp only [shift_zero,S2,show (-3/2:ℝ)-1= -5/2 by norm_num,show (-5/2:ℝ)-1= -7/2 by norm_num]; ring

abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ
def gamma : Fin 3 → M2 := ![!![0,1;1,0],!![0,-Complex.I;Complex.I,0],!![1,0;0,-1]]
def tr4 (a u c v : Fin 3) : ℝ := (gamma a*gamma u*gamma c*gamma v).trace.re

set_option maxHeartbeats 850000 in
lemma gamma_clifford (a b : Fin 3) : gamma a*gamma b+gamma b*gamma a=(2*(δ a b:ℂ)) • (1:M2) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [gamma,δ,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]

set_option maxHeartbeats 1600000 in
lemma gamma_trace (a u c v : Fin 3) :
    tr4 a u c v = 2*(δ a u*δ c v-δ a c*δ u v+δ a v*δ u c) := by
  fin_cases a <;> fin_cases u <;> fin_cases c <;> fin_cases v <;>
    norm_num [tr4,Matrix.trace,Matrix.diag,gamma,δ,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I]

def opposite : X := ![0,0,-1]

/-- Connected loop of Bₐᵦ=ψ̄γₐ↔∂ᵦψ and B𝒸𝒹, after factoring out (4π)⁻².
On S(A) S(B), A=xψ−yψ̄, B=yψ−xψ̄, either ↔∂ acts as ∂A+∂B,
which gives the four terms below. -/
def loop (a b c d : Fin 3) : ℝ := -(∑ u : Fin 3, ∑ v : Fin 3, tr4 a u c v*(
   S2 d b u point*S0 v opposite + S1 b u point*S1 d v opposite +
   S1 d u point*S1 b v opposite + S0 u point*S2 d b v opposite))

def diracShear : ℝ := amp^2/16*(loop 0 1 0 1 + loop 0 1 1 0 + loop 1 0 0 1 + loop 1 0 1 0)

set_option maxHeartbeats 1200000 in
theorem dirac_shear : diracShear=3/2*amp^2 := by
  have hp : sqr point=1 := by norm_num [sqr,dot,point,Fin.sum_univ_three]
  have hm : sqr opposite=1 := by norm_num [sqr,dot,opposite,Fin.sum_univ_three]
  unfold diracShear loop
  simp only [Fin.sum_univ_three,gamma_trace,S0,S1,S2,W,hp,hm,one_rpow]
  norm_num [point,opposite,δ]
  ring

theorem dirac_position : diracShear=(3/(16*π^2))*tensorTwo 3 point 0 1 0 1 := by
  rw [dirac_shear,unit_shear,amp]; ring

/-- Eight free real scalars and four two-component complex Dirac fermions.
No individual field charge is inserted as an input. The fermion contains two Majoranas. -/
theorem free_multiplet_shear :
    8*scalarShear+4*diracShear = (3/(2*π^2))*tensorTwo 3 point 0 1 0 1 := by
  rw [scalar_position,dirac_position]; ring

theorem finite_rank_one_free_match {k : ℕ} (hk : 0<k) {c : ℝ} (hward : RankOneMass.MassWard k c) :
    c=16 ∧ (3*c/(32*π^2))*tensorTwo 3 point 0 1 0 1 = 8*scalarShear+4*diracShear := by
  have h:=RankOneMass.bootstrap_charge hk hward
  refine ⟨h,?_⟩
  rw [h,free_multiplet_shear]; ring

end AdS4CFT3.FreeStress
