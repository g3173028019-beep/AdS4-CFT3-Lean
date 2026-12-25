import AdS4CFT3.TwistedABJMActualOrientedTorusLift
import AdS4CFT3.TwistedABJMActualFlavorHalfTurnReflection

/-! # True reverse coherent orientation on the physical flavor torus

The complementary coherent phase sector has both lower
letter imaginary parts positive and both upper negative.
Conjugate every holonomy and multiply the upper holonomies
by -1. At the transformed balanced flavor point
Y'_a=-conj Y_a and τ'=(-1)^k conj τ, every true normalized
letter is the complex conjugate of its original counterpart.
The exact rational Bethe equations and regularity transform,
with no root or sign approximation. Thus the reverse
orientation is mapped involutively to the ordinary
orientation at physical angles Δ'_a=π−Δ_a.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def reverseCoherentFlavor(Y:Flavors):Flavors:=fun a=> -conj (Y a)
def reverseCoherentTau(k:ℕ)(τ:ℂ):ℂ:=(-1:ℂ)^k*conj τ
def reverseCoherentPoint(z:CoeffPoint N):CoeffPoint N:=
  Sum.elim (fun i=>conj (lowerTuple z i)) (fun j=> -conj (upperTuple z j))
def reverseCoherentAngles(θ:Fin 4→ℝ):Fin 4→ℝ:=fun a=>Real.pi-θ a

def actualReverseLetterOrientation(Y:Flavors)(r:ℂ):Prop:=
  0<(normalizedLetter Y r 0).im∧0<(normalizedLetter Y r 1).im∧
  (normalizedLetter Y r 2).im<0∧(normalizedLetter Y r 3).im<0

def actualReverseTorusOrientation(Y:Flavors)(z:CoeffPoint N):Prop:=
  ∀i j,actualReverseLetterOrientation Y (upperTuple z j/lowerTuple z i)

theorem reverse_coherent_flavor_nonzero(ny:∀a,Y a≠0):∀a,reverseCoherentFlavor Y a≠0:=by
  intro a
  exact neg_ne_zero.mpr ((map_ne_zero _).mpr (ny a))

theorem reverse_coherent_flavor_involutive:Function.Involutive reverseCoherentFlavor:=by
  intro Y;funext a;simp [reverseCoherentFlavor]

theorem reverse_coherent_point_involutive:Function.Involutive (reverseCoherentPoint (N:=N)):=by
  intro z;funext u;cases u <;>simp [reverseCoherentPoint,lowerTuple,upperTuple]

theorem reverse_coherent_tau_involutive(k:ℕ):Function.Involutive (reverseCoherentTau k):=by
  intro τ
  unfold reverseCoherentTau
  simp only [map_mul,map_pow,map_neg,map_one,Complex.conj_conj]
  rw [←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem reverse_coherent_flavor_balanced(B:balanced Y):balanced (reverseCoherentFlavor Y):=by
  unfold balanced at B ⊢
  rw [Fin.prod_univ_four] at B ⊢
  simp only [reverseCoherentFlavor]
  calc
    _=conj (Y 0*Y 1*Y 2*Y 3):=by simp only [map_mul];ring
    _=1:=by rw [B,map_one]

theorem reverse_coherent_flavor_angles(θ:Fin 4→ℝ):
    reverseCoherentFlavor (actualPhysicalAngleFugacity θ)=actualPhysicalAngleFugacity (reverseCoherentAngles θ):=by
  funext a
  unfold reverseCoherentFlavor actualPhysicalAngleFugacity reverseCoherentAngles
  push_cast
  rw [mul_sub,Complex.exp_sub,mul_comm I (Real.pi:ℂ),Complex.exp_pi_mul_I,←Complex.exp_conj]
  simp only [map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul,Complex.exp_neg,div_eq_mul_inv,one_mul]

theorem reverse_coherent_angles_physical (θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (B:∑a:Fin 4,θ a=2*Real.pi):
    (∀a,0<reverseCoherentAngles θ a∧reverseCoherentAngles θ a<Real.pi)∧
      ∑a:Fin 4,reverseCoherentAngles θ a=2*Real.pi:=by
  refine ⟨fun a=>⟨by unfold reverseCoherentAngles;linarith [(P a).2],
    by unfold reverseCoherentAngles;linarith [(P a).1]⟩,?_⟩
  simp only [reverseCoherentAngles,Fin.sum_univ_four] at B ⊢
  linarith

theorem reverse_coherent_letter (Y:Flavors)(r:ℂ)(a:Fin 4):
    normalizedLetter (reverseCoherentFlavor Y) (-conj r) a=conj (normalizedLetter Y r a):=by
  fin_cases a <;>simp [normalizedLetter,reverseCoherentFlavor,map_div₀,map_mul]

theorem reverse_coherent_matter_factor (Y:Flavors)(r:ℂ)(a:Fin 4):
    normalizedMatterFactor (reverseCoherentFlavor Y) (-conj r) a=conj (normalizedMatterFactor Y r a):=by
  simp only [normalizedMatterFactor,reverse_coherent_letter,map_sub,map_one]

theorem reverse_coherent_regular (ny:∀a,Y a≠0){r:ℂ}(R:regular Y r):
    regular (reverseCoherentFlavor Y) (-conj r):=by
  apply (actual_normalized_factor_regular_iff _ _ (reverse_coherent_flavor_nonzero ny)).mpr
  intro a
  rw [reverse_coherent_matter_factor]
  exact (map_ne_zero _).mpr (actual_normalized_matter_factor_nonzero Y r ny R a)

theorem reverse_coherent_matter(ny:∀a,Y a≠0)(r:ℂ):
    matter (reverseCoherentFlavor Y) (-conj r)=conj (matter Y r):=by
  rw [actual_normalized_matter_factorization _ _ (reverse_coherent_flavor_nonzero ny),
    actual_normalized_matter_factorization _ _ ny]
  simp only [reverse_coherent_matter_factor,map_div₀,map_mul]

theorem reverse_coherent_pair_ratio(z:CoeffPoint N)(i j:Fin N):
    upperTuple (reverseCoherentPoint z) j/lowerTuple (reverseCoherentPoint z) i=
      -conj (upperTuple z j/lowerTuple z i):=by
  change -conj (upperTuple z j)/conj (lowerTuple z i)=_
  rw [map_div₀,neg_div]

theorem reverse_coherent_orientation(z:CoeffPoint N)(O:actualReverseTorusOrientation Y z):
    actualCoherentTorusOrientation (reverseCoherentFlavor Y) (reverseCoherentPoint z):=by
  intro i j
  unfold actualCoherentLetterOrientation
  rw [reverse_coherent_pair_ratio]
  simp only [reverse_coherent_letter,Complex.conj_im]
  exact ⟨neg_neg_of_pos (O i j).1,neg_neg_of_pos (O i j).2.1,
    neg_pos.mpr (O i j).2.2.1,neg_pos.mpr (O i j).2.2.2⟩

theorem reverse_coherent_regular_vacuum(ny:∀a,Y a≠0){z:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z):
    OriginalRegularVacuum k (reverseCoherentTau k τ) (reverseCoherentFlavor Y) (reverseCoherentPoint z):=by
  obtain ⟨X,Z,R,S⟩:=V
  have A:Function.Injective (lowerTuple (reverseCoherentPoint z)):=by
    intro i j E;apply X
    have H:=congrArg conj E
    exact (by simpa [reverseCoherentPoint,lowerTuple] using H)
  have D:Function.Injective (upperTuple (reverseCoherentPoint z)):=by
    intro i j E;apply Z
    have H:=congrArg conj E
    simpa [reverseCoherentPoint,upperTuple] using H
  have R':configurationRegular (reverseCoherentFlavor Y) (lowerTuple (reverseCoherentPoint z)) (upperTuple (reverseCoherentPoint z)):=by
    refine ⟨fun i=>(map_ne_zero _).mpr (R.1 i),fun j=>neg_ne_zero.mpr ((map_ne_zero _).mpr (R.2.1 j)),?_⟩
    intro i j
    rw [reverse_coherent_pair_ratio]
    exact reverse_coherent_regular ny (R.2.2 i j)
  have M(i j:Fin N):matter (reverseCoherentFlavor Y)
      (upperTuple (reverseCoherentPoint z) j/lowerTuple (reverseCoherentPoint z) i)=
      conj (matter Y (upperTuple z j/lowerTuple z i)):=by
    rw [reverse_coherent_pair_ratio,reverse_coherent_matter ny]
  refine ⟨A,D,R',?_,?_⟩
  · intro i
    unfold lowRow
    simp only [M]
    change conj (lowerTuple z i)^k*(∏j:Fin N,conj (matter Y (upperTuple z j/lowerTuple z i)))=1
    simpa only [lowRow,map_mul,map_pow,map_prod,map_one] using congrArg conj (S.1 i)
  · intro j
    unfold highRow reverseCoherentTau
    simp only [M]
    change (-1:ℂ)^k*conj τ*((-conj (upperTuple z j))^k*
      ∏i:Fin N,conj (matter Y (upperTuple z j/lowerTuple z i)))=1
    have E:(-1:ℂ)^k*(-1:ℂ)^k=1:=by rw [←mul_pow,neg_mul_neg,one_mul,one_pow]
    rw [show -conj (upperTuple z j)=(-1:ℂ)*conj (upperTuple z j) by ring,mul_pow]
    calc
      _=((-1:ℂ)^k*(-1:ℂ)^k)*(conj τ*(conj (upperTuple z j)^k*
        ∏i:Fin N,conj (matter Y (upperTuple z j/lowerTuple z i)))):=by ring
      _=1:=by rw [E,one_mul];simpa only [highRow,map_mul,map_pow,map_prod,map_one] using congrArg conj (S.2 j)

#print axioms reverse_coherent_regular_vacuum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
