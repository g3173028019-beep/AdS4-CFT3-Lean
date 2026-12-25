import AdS4CFT3.DistantDiskFLMDiracClifford
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Actual AdS₄ conformal spin connection for massless fermions

In the Euclidean Poincaré tetrad e_a^μ=(z/L)δ_a^μ, the ordinary
torsion-free spin connection is
ω_{μab}=−(δ_{μa}δ_{b0}−δ_{μb}δ_{a0})/z.
Contract its full Clifford contribution in the curved Dirac
operator. The coefficient is −3/(2L)Γ_z, so the actual normalizable
Weyl weight z^(3/2) cancels it. This uses the standard tetrad spin
connection formula and derives the physical coefficient explicitly.
-/
noncomputable section
open Real Complex Matrix
open scoped BigOperators
namespace AdS4CFT3.DistantDiskFLM.DiracImage

def omega (z : ℝ) (μ a b : Fin 4) := -(δ μ a*δ b 0-δ μ b*δ a 0)/z
def spinConnection (z : ℝ) := ∑μ:Fin 4,∑a:Fin 4,∑b:Fin 4,
  (omega z μ a b:ℂ) • (gamma μ*gamma a*gamma b)

theorem radial_sandwich {i : Fin 4} (N : i≠0) : gamma i*gamma 0*gamma i= -gamma 0 := by
  have H:=clifford i 0
  simp [δ,N] at H
  have E : gamma i*gamma 0= -(gamma 0*gamma i) := by exact eq_neg_of_add_eq_zero_left H
  rw [E,neg_mul,mul_assoc,gamma_square,Matrix.mul_one]

theorem diagonal_sandwich : gamma 0*gamma 0*gamma 0=gamma 0 := by rw [gamma_square,Matrix.one_mul]

theorem connection_mu (z : ℝ) (μ : Fin 4) :
    (∑a:Fin 4,∑b:Fin 4,(omega z μ a b:ℂ) • (gamma μ*gamma a*gamma b))=
      (((-1/z:ℝ):ℂ) • (gamma μ*gamma μ*gamma 0))+(((1/z:ℝ):ℂ) • (gamma μ*gamma 0*gamma μ)) := by
  have O (a b : Fin 4) : (omega z μ a b:ℂ)=(-1/(z:ℂ))*(δ μ a:ℂ)*(δ b 0:ℂ)+
      (1/(z:ℂ))*(δ μ b:ℂ)*(δ a 0:ℂ) := by unfold omega; push_cast; ring
  simp_rw [O,add_smul,Finset.sum_add_distrib]
  have C1 : (∑a:Fin 4,∑b:Fin 4,((-1/(z:ℂ))*(δ μ a:ℂ)*(δ b 0:ℂ)) • (gamma μ*gamma a*gamma b))=
      ((-1/z:ℝ):ℂ) • (gamma μ*gamma μ*gamma 0) := by
    fin_cases μ <;> simp [Fin.sum_univ_four,δ]
  have C2 : (∑a:Fin 4,∑b:Fin 4,((1/(z:ℂ))*(δ μ b:ℂ)*(δ a 0:ℂ)) • (gamma μ*gamma a*gamma b))=
      ((1/z:ℝ):ℂ) • (gamma μ*gamma 0*gamma μ) := by
    fin_cases μ <;> simp [Fin.sum_univ_four,δ]
  rw [C1,C2]

theorem radial_connection {z : ℝ} (Z : 0<z) : spinConnection z=((-6/z:ℝ):ℂ) • gamma 0 := by
  unfold spinConnection; simp_rw [connection_mu,gamma_square,Matrix.one_mul]
  simp only [Fin.sum_univ_four,diagonal_sandwich,radial_sandwich (by decide : (1:Fin 4)≠0),
    radial_sandwich (by decide : (2:Fin 4)≠0),radial_sandwich (by decide : (3:Fin 4)≠0),smul_neg]
  ext i j; simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  push_cast; ring

theorem physical_connection {L z : ℝ} (LP : 0<L) (Z : 0<z) :
    ((z/(4*L):ℝ):ℂ) • spinConnection z=((-(3/(2*L)):ℝ):ℂ) • gamma 0 := by
  rw [radial_connection Z,smul_smul]; congr 1
  push_cast; have H : (z:ℂ)≠0:=by exact_mod_cast Z.ne'
  have G : (L:ℂ)≠0:=by exact_mod_cast LP.ne'
  field_simp [H,G] <;> ring

def flatOperator (J : Fin 4→M) : M := ∑μ:Fin 4,gamma μ*J μ
def weightedJet (z : ℝ) (F : M) (J : Fin 4→M) (μ : Fin 4) :=
  ((z^(3/2:ℝ):ℝ):ℂ) • J μ+(((3/2:ℝ)*z^(1/2:ℝ)*δ μ 0:ℝ):ℂ) • F

theorem conformal_weight_derivative {z : ℝ} (Z : 0<z) :
    HasDerivAt (fun z:ℝ=>z^(3/2:ℝ)) (3/2*z^(1/2:ℝ)) z := by
  have D:=Real.hasDerivAt_rpow_const (p:=(3/2:ℝ)) (x:=z) (Or.inl Z.ne')
  apply D.congr_deriv; norm_num

theorem massless_covariance {L z : ℝ} (LP : 0<L) (Z : 0<z) (F : M) (J : Fin 4→M) :
    ((z/L:ℝ):ℂ) • flatOperator (weightedJet z F J)+
      (((-(3/(2*L)):ℝ):ℂ) • gamma 0)*(((z^(3/2:ℝ):ℝ):ℂ) • F)=
      (((z/L)*z^(3/2:ℝ):ℝ):ℂ) • flatOperator J := by
  have E : (z^(1/2:ℝ))*z=z^(3/2:ℝ) := by
    calc _=z^(1/2:ℝ)*z^(1:ℝ) := by rw [rpow_one]
         _=_ := by rw [←rpow_add Z]; norm_num
  have A : flatOperator (weightedJet z F J)=((z^(3/2:ℝ):ℝ):ℂ) • flatOperator J+
      (((3/2:ℝ)*z^(1/2:ℝ):ℝ):ℂ) • (gamma 0*F) := by
    unfold flatOperator weightedJet; simp [mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,
      Fin.sum_univ_four,δ,Matrix.add_apply]
    ext i j; simp [Matrix.smul_apply,Complex.real_smul]
  simp only [A,smul_add,smul_smul,mul_smul_comm,smul_mul_assoc]
  push_cast
  have E1 : z*z^(1/2:ℝ)=z^(3/2:ℝ) := by simpa [mul_comm] using E
  have B : (z:ℂ)*((z^(1/2:ℝ):ℝ):ℂ)=((z^(3/2:ℝ):ℝ):ℂ) := by exact_mod_cast E1
  ext i j; simp [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  have Q : (L:ℂ)≠0:=by exact_mod_cast LP.ne'
  field_simp [Q] <;> ring_nf <;> rw [show (z:ℂ)*((z^(1/2:ℝ):ℝ):ℂ)=((z^(3/2:ℝ):ℝ):ℂ) from B] <;> ring

#print axioms radial_connection
#print axioms physical_connection
#print axioms massless_covariance
end AdS4CFT3.DistantDiskFLM.DiracImage
