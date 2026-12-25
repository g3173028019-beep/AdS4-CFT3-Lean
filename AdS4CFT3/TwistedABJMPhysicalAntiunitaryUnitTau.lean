import AdS4CFT3.TwistedABJMPhysicalMatterRadialReflection
import AdS4CFT3.TwistedABJMActiveQuotientOrbits
/-! # Genuine antiunitary involution for unit topological fugacity

Conjugation plus exchange of the two gauge nodes is
compensated by a common complex amplitude ell satisfying
ell^k=conj τ. For |τ|=1 this amplitude has unit modulus,
so the compensated antiunitary exchange squares to the
identity exactly, not merely projectively. It preserves
the original equations, matter regularity and Weyl
distinctness for any rank at balanced unit chemical
fugacities. The corresponding matter and tangent
reflection laws are the genuine actual all-pair laws,
not limited to roots of equal modulus. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def compensatedAntiPoint(ell:ℂ)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples (fun i=>ell*conj (upperTuple z i)) (fun j=>ell*conj (lowerTuple z j))

theorem compensated_anti_lower(ell:ℂ)(z:CoeffPoint N)(i:Fin N):
    lowerTuple (compensatedAntiPoint ell z) i=ell*conj (upperTuple z i):=rfl
theorem compensated_anti_upper(ell:ℂ)(z:CoeffPoint N)(j:Fin N):
    upperTuple (compensatedAntiPoint ell z) j=ell*conj (lowerTuple z j):=rfl

theorem compensated_anti_ratio {ell:ℂ}(nell:ell≠0)(z:CoeffPoint N)(i j:Fin N)
    (nx:lowerTuple z j≠0)(ny:upperTuple z i≠0):
    upperTuple (compensatedAntiPoint ell z) j/lowerTuple (compensatedAntiPoint ell z) i=
      radialReflect (upperTuple z i/lowerTuple z j):=by
  rw [compensated_anti_lower,compensated_anti_upper,mul_div_mul_left _ _ nell,radialReflect,map_div₀,inv_div]

theorem compensated_anti_involutive {ell:ℂ}(U:‖ell‖=1):
    Function.Involutive (compensatedAntiPoint (N:=N) ell):=by
  have E:ell*conj ell=1:=by
    have nell:ell≠0:=by intro H;rw [H,norm_zero] at U;exact zero_ne_one U
    rw [←Complex.inv_eq_conj U,mul_inv_cancel₀ nell]
  intro z
  funext u
  cases u with
  | inl i =>
    change ell*conj (ell*conj (lowerTuple z i))=lowerTuple z i
    rw [map_mul,Complex.conj_conj,←mul_assoc,E,one_mul]
  | inr j =>
    change ell*conj (ell*conj (upperTuple z j))=upperTuple z j
    rw [map_mul,Complex.conj_conj,←mul_assoc,E,one_mul]

theorem compensated_anti_regular {ell:ℂ}(nell:ell≠0){Y:Flavors}(u:∀a,‖Y a‖=1)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    configurationRegular Y (lowerTuple (compensatedAntiPoint ell z)) (upperTuple (compensatedAntiPoint ell z)):=by
  refine ⟨fun i=>mul_ne_zero nell ((map_ne_zero _).mpr (R.2.1 i)),
    fun j=>mul_ne_zero nell ((map_ne_zero _).mpr (R.1 j)),?_⟩
  intro i j
  rw [compensated_anti_ratio nell z i j (R.1 j) (R.2.1 i)]
  exact radial_reflection_regular Y u (div_ne_zero (R.2.1 i) (R.1 j)) (R.2.2 j i)

theorem compensated_anti_distinct {ell:ℂ}(nell:ell≠0)(z:CoeffPoint N)
    (X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z)):
    Function.Injective (lowerTuple (compensatedAntiPoint ell z))∧
      Function.Injective (upperTuple (compensatedAntiPoint ell z)):=by
  constructor
  · intro i j E
    apply Z
    change ell*conj (upperTuple z i)=ell*conj (upperTuple z j) at E
    have h:=congrArg conj (mul_left_cancel₀ nell E)
    simpa only [Complex.conj_conj] using h
  · intro i j E
    apply X
    change ell*conj (lowerTuple z i)=ell*conj (lowerTuple z j) at E
    have h:=congrArg conj (mul_left_cancel₀ nell E)
    simpa only [Complex.conj_conj] using h

theorem compensated_anti_solutions {k:ℕ}{τ ell:ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    {Y:Flavors}(u:∀a,‖Y a‖=1)(B:balanced Y)(z:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    solutions k τ Y (lowerTuple (compensatedAntiPoint ell z)) (upperTuple (compensatedAntiPoint ell z)):=by
  have nt:τ≠0:=by intro E;rw [E,norm_zero] at T;exact zero_ne_one T
  have E(i j:Fin N):
      matter Y (upperTuple (compensatedAntiPoint ell z) j/lowerTuple (compensatedAntiPoint ell z) i)=
      conj (matter Y (upperTuple z i/lowerTuple z j)):=by
    rw [compensated_anti_ratio nell z i j (R.1 j) (R.2.1 i)]
    exact actual_matter_radial_reflection Y u B (div_ne_zero (R.2.1 i) (R.1 j)) (R.2.2 j i)
  have phase:τ*conj τ=1:=by rw [←Complex.inv_eq_conj T,mul_inv_cancel₀ nt]
  constructor
  · intro i
    unfold lowRow
    simp only [E]
    rw [compensated_anti_lower,mul_pow,L]
    have D:=congrArg conj (S.2 i)
    simp only [highRow,map_mul,map_pow,map_prod,map_one] at D
    rw [mul_assoc]
    exact D
  · intro j
    unfold highRow
    simp only [E]
    rw [compensated_anti_upper,mul_pow,L]
    have D:=congrArg conj (S.1 j)
    simp only [lowRow,map_mul,map_pow,map_prod,map_one] at D
    calc
      _=(τ*conj τ)*(conj (lowerTuple z j)^k*(∏i:Fin N,conj (matter Y (upperTuple z i/lowerTuple z j)))):=by ring
      _=1:=by rw [phase,one_mul];exact D

theorem compensated_anti_regular_vacuum {k:ℕ}{τ ell:ℂ}(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    {Y:Flavors}(u:∀a,‖Y a‖=1)(B:balanced Y){z:CoeffPoint N}
    (V:OriginalRegularVacuum k τ Y z):OriginalRegularVacuum k τ Y (compensatedAntiPoint ell z):=by
  obtain ⟨X,Z,R,S⟩:=V
  obtain ⟨A,D⟩:=compensated_anti_distinct nell z X Z
  exact ⟨A,D,compensated_anti_regular nell u z R,compensated_anti_solutions T nell L u B z R S⟩

theorem unit_tau_compensation_exists {k:ℕ}(hk:0<k){τ:ℂ}(T:‖τ‖=1):
    ∃ell:ℂ,ell^k=conj τ∧‖ell‖=1:=by
  obtain ⟨ell,L⟩:=IsAlgClosed.exists_pow_nat_eq (conj τ) hk
  refine ⟨ell,L,(pow_eq_one_iff_of_nonneg (norm_nonneg ell) hk.ne').mp ?_⟩
  have E:=congrArg norm L
  simpa [norm_pow,Complex.norm_conj,T] using E

#print axioms compensated_anti_regular_vacuum
#print axioms unit_tau_compensation_exists
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
