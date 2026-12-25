import AdS4CFT3.DistantDiskFLMScalarHypergeometricConvergence
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Gauss coefficients tend to the exact positive short-distance amplitude

The AdS₄ relation a+b-c=1 makes the Gauss coefficients approach
a finite constant Γ(c)/(Γ(a)Γ(b)). This is derived from Euler's
limit formula rather than assumed as a connection formula.
-/
noncomputable section
open Real Filter
open scoped Topology BigOperators Nat
namespace AdS4CFT3.DistantDiskFLM.ScalarGreen

def risingProduct (a : ℝ) (n : ℕ) := ∏ i ∈ Finset.range n,(a+(i:ℝ))

theorem rising_product_pos {a : ℝ} (A : 0<a) (n : ℕ) : 0<risingProduct a n := by
  unfold risingProduct
  exact Finset.prod_pos (fun i _=>by positivity)

theorem rising_product_succ (a : ℝ) (n : ℕ) :
    risingProduct a (n+1)=risingProduct a n*(a+n) := by
  unfold risingProduct; rw [Finset.prod_range_succ]

theorem coefficient_product {d : ℝ} (D : 1/2<d) (n : ℕ) :
    coefficient d n=risingProduct (hyperA d) n*risingProduct (hyperB d) n/
      (risingProduct (hyperC d) n*(n.factorial:ℝ)) := by
  obtain ⟨A,B,C⟩:=hyper_params_pos D
  induction n with
  | zero=>simp [coefficient,risingProduct]
  | succ n H=>
    rw [coefficient,H,Nat.factorial_succ]
    simp only [rising_product_succ,Nat.cast_mul,Nat.cast_succ]
    unfold step
    simp only [Nat.cast_zero,add_zero]
    have R:=rising_product_pos C n
    have T:(0:ℝ)<hyperC d+n:=by positivity
    have N:(0:ℝ)<(n:ℝ)+1:=by positivity
    have F:(0:ℝ)<(n.factorial:ℝ):=by positivity
    field_simp [T.ne',R.ne',N.ne',F.ne'] <;>ring

theorem coefficients_dimension_identity (d : ℝ) : hyperA d+hyperB d-hyperC d=1 := by
  unfold hyperA hyperB hyperC; ring

theorem gamma_seq_encoded (a : ℝ) (n : ℕ) :
    GammaSeq a n=(n:ℝ)^a*(n.factorial:ℝ)/risingProduct a (n+1) := rfl

theorem gamma_seq_ratio_algebra {x u v f p q r : ℝ}
    (X : x≠0) (U : u≠0) (V : v≠0) (F : f≠0) (P : p≠0)
    (Q : q≠0) (R : r≠0) (W : x+1≠0) :
    p*q/(r*((x+1)*f))=x/(x+1)*(u*f/r/(v*f/p*((x*u/v)*f/q))) := by
  field_simp [X,U,V,F,P,Q,R,W] <;>ring

theorem coefficient_gamma_seq {d : ℝ} (D : 1/2<d) {n : ℕ} (N : n≠0) :
    coefficient d (n+1)=(n:ℝ)/((n:ℝ)+1)*
      (GammaSeq (hyperC d) n/(GammaSeq (hyperA d) n*GammaSeq (hyperB d) n)) := by
  obtain ⟨A,B,C⟩:=hyper_params_pos D
  rw [coefficient_product D]
  simp only [gamma_seq_encoded,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have T:(0:ℝ)<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero N)
  have V:(0:ℝ)<(n:ℝ)+1:=by positivity
  have F:(0:ℝ)<(n.factorial:ℝ):=by positivity
  have P:=rising_product_pos A (n+1)
  have Q:=rising_product_pos B (n+1)
  have R:=rising_product_pos C (n+1)
  have X:=Real.rpow_pos_of_pos T (hyperA d)
  have Y:=Real.rpow_pos_of_pos T (hyperC d)
  have E:(n:ℝ)^(hyperB d)=(n:ℝ)*(n:ℝ)^(hyperC d)/(n:ℝ)^(hyperA d):=by
    rw [eq_div_iff X.ne',←Real.rpow_add T,show hyperB d+hyperA d=hyperC d+1 by
      have H:=coefficients_dimension_identity d;linarith,Real.rpow_add_one T.ne']
    ring
  rw [E]
  exact gamma_seq_ratio_algebra T.ne' Y.ne' X.ne' F.ne' P.ne' Q.ne' R.ne' V.ne'

def poleAmplitude (d : ℝ) := Gamma (hyperC d)/(Gamma (hyperA d)*Gamma (hyperB d))

theorem pole_amplitude_pos {d : ℝ} (D : 1/2<d) : 0<poleAmplitude d := by
  obtain ⟨A,B,C⟩:=hyper_params_pos D
  unfold poleAmplitude; exact div_pos (Gamma_pos_of_pos C) (mul_pos (Gamma_pos_of_pos A) (Gamma_pos_of_pos B))

theorem coefficient_limit {d : ℝ} (D : 1/2<d) :
    Tendsto (coefficient d) atTop (𝓝 (poleAmplitude d)) := by
  obtain ⟨A,B,C⟩:=hyper_params_pos D
  have G:Gamma (hyperA d)*Gamma (hyperB d)≠0:=
    mul_ne_zero (Gamma_pos_of_pos A).ne' (Gamma_pos_of_pos B).ne'
  have L:=(GammaSeq_tendsto_Gamma (hyperC d)).div
    ((GammaSeq_tendsto_Gamma (hyperA d)).mul (GammaSeq_tendsto_Gamma (hyperB d))) G
  have E:=(real_affine_ratio 0 1).mul L
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [one_mul] at E
  apply E.congr'
  filter_upwards [eventually_ne_atTop 0] with n N
  rw [coefficient_gamma_seq D N,add_zero]; rfl

#print axioms coefficient_limit
end AdS4CFT3.DistantDiskFLM.ScalarGreen
