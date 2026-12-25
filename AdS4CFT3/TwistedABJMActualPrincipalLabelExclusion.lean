import AdS4CFT3.TwistedABJMActualPrincipalLabelCenterWeyl
import AdS4CFT3.TwistedABJMActualPrincipalVacuumActivity
/-! # Pauli-type exclusion for actual principal Bethe integer labels

No two lower (respectively upper) integers can coincide in any
strict principal solution with actual Weyl-distinct roots. Swapping
such two indices would preserve the complete true integer vector
while preserving the strict strip; global injectivity of the actual
logarithmic equations would force the two logarithms themselves to
coincide. This is a physical consequence of the original Weyl
regularity, not a free-particle state-counting postulate.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
variable {N k:ℕ}

theorem actual_swap_equal_labels {A:Type*}(f:Fin N→A)(i j:Fin N)(h:f i=f j):
    ∀u,f (Equiv.swap i j u)=f u:=by
  intro u
  by_cases I:u=i
  · subst u;rw [Equiv.swap_apply_left,h]
  by_cases J:u=j
  · subst u;rw [Equiv.swap_apply_right,h]
  rw [Equiv.swap_apply_of_ne_of_ne I J]

theorem actual_principal_lower_label_injective(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(S:actualPrincipalCartanStrip θ w)(L:actualPrincipalIntegerLabel k η θ w n)
    (W:actualLogChartDistinct w):
    Function.Injective (fun i:Fin N=>n (.inl i)):=by
  intro i j H
  let σ:=Equiv.swap i j
  let π:Equiv.Perm (Fin N):=Equiv.refl _
  let v:=actualPrincipalWeylRelabel σ π w
  have A:actualPrincipalCartanStrip θ v:=actual_principal_weyl_preserves_strip θ σ π w S
  have E:actualPrincipalWeylLabel σ π n=n:=by
    funext u
    cases u with
    | inl u=>exact actual_swap_equal_labels (fun i:Fin N=>n (.inl i)) i j H u
    | inr u=>rfl
  have V:actualPrincipalIntegerLabel k η θ v n:=by
    rw [←E]
    exact actual_principal_weyl_label_transport k η θ σ π w n L
  have F:v=w:=actual_principal_fixed_integer_unique hk η θ A S V L
  have P:=congrFun F (Sum.inl i)
  change w (.inl (σ i))=w (.inl i) at P
  rw [show σ i=j from Equiv.swap_apply_left i j] at P
  apply W.1
  change Complex.exp (w (.inl i))=Complex.exp (w (.inl j))
  rw [P]

theorem actual_principal_upper_label_injective(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(S:actualPrincipalCartanStrip θ w)(L:actualPrincipalIntegerLabel k η θ w n)
    (W:actualLogChartDistinct w):
    Function.Injective (fun j:Fin N=>n (.inr j)):=by
  intro i j H
  let σ:Equiv.Perm (Fin N):=Equiv.refl _
  let π:=Equiv.swap i j
  let v:=actualPrincipalWeylRelabel σ π w
  have A:actualPrincipalCartanStrip θ v:=actual_principal_weyl_preserves_strip θ σ π w S
  have E:actualPrincipalWeylLabel σ π n=n:=by
    funext u
    cases u with
    | inl u=>rfl
    | inr u=>exact actual_swap_equal_labels (fun j:Fin N=>n (.inr j)) i j H u
  have V:actualPrincipalIntegerLabel k η θ v n:=by
    rw [←E]
    exact actual_principal_weyl_label_transport k η θ σ π w n L
  have F:v=w:=actual_principal_fixed_integer_unique hk η θ A S V L
  have P:=congrFun F (Sum.inr i)
  change w (.inr (π i))=w (.inr i) at P
  rw [show π i=j from Equiv.swap_apply_left i j] at P
  apply W.2
  change Complex.exp (w (.inr i))=Complex.exp (w (.inr j))
  rw [P]

#print axioms actual_principal_lower_label_injective
#print axioms actual_principal_upper_label_injective
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
