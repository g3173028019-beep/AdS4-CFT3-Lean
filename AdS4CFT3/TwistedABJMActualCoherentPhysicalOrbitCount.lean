import AdS4CFT3.TwistedABJMActualReverseOrientationCovariance
import AdS4CFT3.TwistedABJMActualPrincipalOrbitSubsetCount

/-! # True physical coherent-orientation sector orbit bounds

The existing strict-strip integer-subset theorem now
applies to every coherently oriented *physical torus*
vacuum, without an unwrapped-log premise. The
complementary orientation maps through the exact
reverse coherent reflection into the same principal
count at the complementary balanced chemical angles.
Both physical Weyl+center populations satisfy the
polynomial bound (N+1)^(4k+4). This does not bound
noncoherent mixed/wall sector weights or imply full
signed-index domination.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}

theorem actual_coherent_physical_orbit_family_count {I:Type*}[Fintype I]
    (hk:0<k)(nt:τ≠0)(θ:Fin 4→ℝ)(i0:Fin N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (z:I→CoeffPoint N)
    (V:∀a,OriginalRegularVacuum k τ (actualPhysicalAngleFugacity θ) (z a))
    (O:∀a,actualCoherentTorusOrientation (actualPhysicalAngleFugacity θ) (z a))
    (D:∀a b,actualPrincipalActiveWeylCenterRelated k (z a) (z b)→a=b):
    Fintype.card I≤(Nat.choose (N+2*k+2) N)^2∧Fintype.card I≤(N+1)^(4*k+4):=by
  let η:=Complex.log τ
  have ηe:Complex.exp η=τ:=Complex.exp_log nt
  have lift(a:I):∃w:CoeffPoint N,actualExpCartanLogPoint w=z a∧actualPrincipalCartanStrip θ w:=
    actual_coherent_torus_has_principal_lift θ P i0 (z a) (V a).2.2.1.1 (V a).2.2.1.2.1 (O a)
  choose w W S using lift
  have sol(a:I):solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
    (lowerTuple (actualExpCartanLogPoint (w a))) (upperTuple (actualExpCartanLogPoint (w a))):=by
      rw [ηe,W a]
      exact (V a).2.2.2
  have canon(a:I):∃v∈actualPrincipalCanonicalVacua k η θ i0,∃e:ℂ,e^k=1∧
      ∀u,actualExpCartanLogPoint v u=e*z a u:=by
    obtain ⟨v,A,e,E,F⟩:=actual_principal_canonical_center_rep hk η θ i0 (w a) (S a) (sol a)
    rw [W a] at F
    exact ⟨v,A,e,E,F⟩
  choose v C e E F using canon
  have en(a:I):e a≠0:=by
    intro H
    have V:=E a
    rw [H,zero_pow hk.ne'] at V
    exact zero_ne_one V
  have dis(a:I):actualLogChartDistinct (v a):=by
    constructor
    · intro i j H
      apply (V a).1
      change actualExpCartanLogPoint (v a) (.inl i)=actualExpCartanLogPoint (v a) (.inl j) at H
      rw [F,F] at H
      exact mul_left_cancel₀ (en a) H
    · intro i j H
      apply (V a).2.1
      change actualExpCartanLogPoint (v a) (.inr i)=actualExpCartanLogPoint (v a) (.inr j) at H
      rw [F,F] at H
      exact mul_left_cancel₀ (en a) H
  have sep(a b:I):actualPrincipalActiveWeylCenterRelated k
      (actualExpCartanLogPoint (v a)) (actualExpCartanLogPoint (v b))→a=b:=by
    rintro ⟨σ,π,c,hc,L,U⟩
    apply D a b
    refine ⟨σ,π,c*e b/e a,?_,?_,?_⟩
    · rw [div_pow,mul_pow,hc,E,E,one_mul,div_one]
    · intro i
      have H:=L i
      rw [F,F] at H
      have H':e a*z a (.inl i)=e a*(c*e b/e a*z b (.inl (σ i))):=by
        rw [H];field_simp [en a]
      exact mul_left_cancel₀ (en a) H'
    · intro j
      have H:=U j
      rw [F,F] at H
      have H':e a*z a (.inr j)=e a*(c*e b/e a*z b (.inr (π j))):=by
        rw [H];field_simp [en a]
      exact mul_left_cancel₀ (en a) H'
  exact actual_principal_canonical_active_subset_count hk η θ i0 v P Bal
    ⟨(Complex.neg_pi_lt_log_im τ).le,Complex.log_im_le_pi τ⟩ C dis sep

theorem reverse_coherent_center_related_reflect {z w:CoeffPoint N}
    (R:actualPrincipalActiveWeylCenterRelated k (reverseCoherentPoint z) (reverseCoherentPoint w)):
    actualPrincipalActiveWeylCenterRelated k z w:=by
  obtain ⟨σ,π,c,C,L,U⟩:=R
  refine ⟨σ,π,conj c,by rw [←map_pow,C,map_one],?_,?_⟩
  · intro i
    have E:=congrArg conj (L i)
    simpa [reverseCoherentPoint,lowerTuple,map_mul] using E
  · intro j
    have E:=congrArg conj (U j)
    simp only [map_mul,reverseCoherentPoint,lowerTuple,upperTuple,Sum.elim_inr,map_neg,Complex.conj_conj] at E
    linear_combination -E

theorem actual_reverse_physical_orbit_family_count {I:Type*}[Fintype I]
    (hk:0<k)(nt:τ≠0)(θ:Fin 4→ℝ)(i0:Fin N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (z:I→CoeffPoint N)
    (V:∀a,OriginalRegularVacuum k τ (actualPhysicalAngleFugacity θ) (z a))
    (O:∀a,actualReverseTorusOrientation (actualPhysicalAngleFugacity θ) (z a))
    (D:∀a b,actualPrincipalActiveWeylCenterRelated k (z a) (z b)→a=b):
    Fintype.card I≤(Nat.choose (N+2*k+2) N)^2∧Fintype.card I≤(N+1)^(4*k+4):=by
  let θ':=reverseCoherentAngles θ
  let z':I→CoeffPoint N:=fun a=>reverseCoherentPoint (z a)
  have T:reverseCoherentTau k τ≠0:=mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ((map_ne_zero _).mpr nt)
  obtain ⟨P',B'⟩:=reverse_coherent_angles_physical θ P Bal
  have A(a:I):OriginalRegularVacuum k (reverseCoherentTau k τ) (actualPhysicalAngleFugacity θ') (z' a):=by
    rw [←reverse_coherent_flavor_angles]
    exact reverse_coherent_regular_vacuum (fun _=>Complex.exp_ne_zero _) (V a)
  have X(a:I):actualCoherentTorusOrientation (actualPhysicalAngleFugacity θ') (z' a):=by
    rw [←reverse_coherent_flavor_angles]
    exact reverse_coherent_orientation (z a) (O a)
  exact actual_coherent_physical_orbit_family_count hk T θ' i0 P' B' z' A X
    (fun a b E=>D a b (reverse_coherent_center_related_reflect E))

#print axioms actual_coherent_physical_orbit_family_count
#print axioms actual_reverse_physical_orbit_family_count
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
