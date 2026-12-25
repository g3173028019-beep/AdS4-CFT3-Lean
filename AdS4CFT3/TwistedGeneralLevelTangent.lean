import AdS4CFT3.TwistedGeneralLevelScale
import AdS4CFT3.TwistedVacuumUpper
/-! General-level sharp comparison with the optimal rescaled lattice.
All microscopic kernels are unchanged; the angular slope and centered
lattice spacing carry the explicit k-dependent Chern-Simons coefficient. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real

theorem level_tangent {N:ℕ}(k:ℕ)(r a b:Fin N→ℝ)(ha:allowed a)(hb:allowed b):
    levelYang k r b≤levelYang k r a+
      ∑i,((k:ℝ)*r i-(∑j,A (orderedGap r i j) (a i+a j)))*(b i-a i):=by
  have e:=yangYang_tangent r a b ha hb
  unfold yangYang at e
  unfold levelYang
  simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum] at e ⊢
  simp only [mul_sub,sum_sub_distrib,←mul_sum] at e ⊢
  nlinarith

def levelRefA {N:ℕ}(k:ℕ)(h η:ℝ)(i:Fin N):ℝ:=(k:ℝ)*refA h η i

theorem level_ref_rescale {N k:ℕ}{h η:ℝ}(hk:0<k)(i:Fin N):
    levelRefA k h η i=refA (h*sqrt (k:ℝ)) η i:=by
  unfold levelRefA refA refR
  have q:(sqrt (k:ℝ))^2=(k:ℝ):=Real.sq_sqrt (Nat.cast_nonneg _)
  conv_lhs=>rw [←q]
  ring

theorem level_angular_ref {N k:ℕ}{h η:ℝ}(hk:0<k)(hp:0<h)(he:0<η)(he1:η≤1)(norm:(k:ℝ)*N*h^2=2*Real.pi^2):
    (∀i:Fin N,|levelRefA k h η i|≤((1-η)*(Real.pi/2))/2) ∧
    (∀i j:Fin N,|levelRefA k h η j-levelRefA k h η i|≤((k:ℝ)/(4*Real.pi))*h*gridGap h i j) ∧
    allowed (levelRefA (N:=N) k h η):=by
  have p:0<sqrt (k:ℝ):=sqrt_pos.mpr (by exact_mod_cast hk)
  have q:(N:ℝ)*(h*sqrt (k:ℝ))^2=2*Real.pi^2:=by rw [mul_pow,Real.sq_sqrt (by positivity)];linear_combination norm
  obtain ⟨a,b,c⟩:=angular_ref (N:=N) (mul_pos hp p) he he1 q
  refine ⟨fun i=>by rw [level_ref_rescale hk];exact a i,?_,fun i=>by rw [level_ref_rescale hk];exact c i⟩
  intro i j;rw [level_ref_rescale hk,level_ref_rescale hk]
  apply (b i j).trans_eq
  unfold gridGap
  have sc:(sqrt (k:ℝ))^2=(k:ℝ):=Real.sq_sqrt (by positivity)
  conv_rhs=>rw [←sc]
  ring

theorem level_quadratic_comparison {N k:ℕ}{h:ℝ}(hk:0<k)(hp:0<h)
    (norm:(k:ℝ)*N*h^2=2*Real.pi^2)(a:Fin N→ℝ)(ha:allowed a):
    (∑i:Fin N,((k:ℝ)*h*refR h i*a i+pairMass (2*a i)))≤(Real.pi^3/6)*N:=by
  have p:0<sqrt (k:ℝ):=sqrt_pos.mpr (by exact_mod_cast hk)
  have q:(N:ℝ)*(h*sqrt (k:ℝ))^2=2*Real.pi^2:=by rw [mul_pow,Real.sq_sqrt (by positivity)];linear_combination norm
  have t:=quadratic_comparison (mul_pos hp p) q a ha
  convert t using 1
  apply sum_congr rfl;intro i _;unfold refR
  conv_lhs=>rw [←Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]
  ring

#print axioms level_tangent
#print axioms level_angular_ref
#print axioms level_quadratic_comparison
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
