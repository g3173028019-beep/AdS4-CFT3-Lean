import AdS4CFT3.D4FluxActualHarmonicSpinorFiniteSpace
import AdS4CFT3.D4FluxActualFermionLevelArithmetic

/-! # Actual ordinary monogenic multiplicities from genuine scalar harmonic ranks

Use the actual finite fixed-Weyl scalar harmonic spinor
space and the genuine two-term homogeneous Clifford
Fischer split. Each chiral harmonic spinor of degree
n+1 is exactly a product of a same-chirality monogenic
degree n+1 factor and a normal-slash of opposite-
chirality degree n factor.

This proves the actual finite rank recursion
  M_(n+1)^b + M_n^(!b) = 8 h_(n+1).
At zero degree the genuine scalar harmonics are constant,
so the actual Dirac vanishes and the monogenic rank
equals the eight-dimensional Fock fiber. Solving the
recursion with the independent real scalar harmonic
rank yields 8 binomial(n+6,6), equivalently the exact
ordinary rank polynomial. No earlier spinor-shell rank
or finite Dirac primitive is assumed in this proof.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer
open D4FluxActualHarmonicSpinorFiniteSpace (HS HS_mem actual_harmonic_rank_rat scalar_component harmonic_finite)
open D4FluxActualScalarSpinHarmonicCoupling (supported lower_chiral upper_chiral slash_chiral)
open D4FluxActualDiracLaplacianFischer (harmonic lap dirac_square lower upper lower_mono upper_mono reconstructed split_unique harmonic_from_pair)
open D4FluxRaritaActualPolynomialOps (F actual dp dp_apply)
open MvPolynomial
open D4FluxRaritaWeylCliffordAlgebra (Axis D slash D_apply)
open D4FluxRaritaPolynomialGrades (mono)
open D4FluxActualTensorVectorHarmonic (H_mem)
open D4FluxActualTensorPolynomialTT (degree_zero_derivative)
open D4FluxActualClosedFormAllGradeDimension (harmonicPoly)
open D4FluxActualFermionLevelArithmetic (ordinaryPolynomial)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

def MS (b:Bool) (n:ℕ):Submodule ℂ F:=HS b n⊓LinearMap.ker (D actual)
instance mono_finite (b:Bool) (n:ℕ):FiniteDimensional ℂ (MS b n):=
  Submodule.finiteDimensional_of_le (show MS b n≤HS b n from inf_le_left)

theorem MS_mem (b:Bool) (n:ℕ) (f:F):f∈MS b n↔mono actual (n:ℂ) f∧supported b f:=by
  change f∈HS b n∧D actual f=0↔_
  rw [HS_mem]
  constructor
  · rintro ⟨⟨h,s⟩,d⟩
    exact ⟨⟨h.1,d⟩,s⟩
  · rintro ⟨h,s⟩
    exact ⟨⟨⟨h.1,by rw [←dirac_square,h.2,map_zero]⟩,s⟩,h.2⟩

def lowerMap (n:ℕ):F→ₗ[ℂ]F:=(8+2*(n:ℂ))⁻¹ • D actual
def upperMap (n:ℕ):F→ₗ[ℂ]F:=LinearMap.id-(slash actual).comp (lowerMap n)

theorem lower_in_MS (b:Bool) (n:ℕ) (f:HS b (n+1)):lowerMap n f.1∈MS (!b) n:=by
  have H:=(HS_mem b _ _).mp f.2
  rw [Nat.cast_succ] at H
  exact (MS_mem (!b) n _).mpr ⟨lower_mono H.1,lower_chiral n H.2⟩
theorem upper_in_MS (b:Bool) (n:ℕ) (f:HS b (n+1)):upperMap n f.1∈MS b (n+1):=by
  have H:=(HS_mem b _ _).mp f.2
  rw [Nat.cast_succ] at H
  have NZ:8+2*(n:ℂ)≠0:=by exact_mod_cast (by omega:8+2*n≠0)
  apply (MS_mem b (n+1) _).mpr
  exact ⟨by rw [Nat.cast_succ];exact upper_mono H.1 NZ,upper_chiral n H.2⟩

theorem pair_in_HS (b:Bool) (n:ℕ) (u:MS b (n+1)) (v:MS (!b) n):
    u.1+slash actual v.1∈HS b (n+1):=by
  have U:=(MS_mem b _ _).mp u.2
  have V:=(MS_mem (!b) n _).mp v.2
  apply (HS_mem b _ _).mpr
  refine ⟨?_,?_⟩
  · rw [Nat.cast_succ] at U ⊢
    exact harmonic_from_pair U.1 V.1
  · have W:=slash_chiral V.2
    rw [Bool.not_not] at W
    intro c hc s
    change u.1 c s+slash actual v.1 c s=0
    rw [U.2 c hc s,W c hc s,zero_add]

def fischerEquiv (b:Bool) (n:ℕ):HS b (n+1)≃ₗ[ℂ](MS b (n+1)×MS (!b) n) where
  toFun f:=⟨⟨upperMap n f.1,upper_in_MS b n f⟩,⟨lowerMap n f.1,lower_in_MS b n f⟩⟩
  invFun uv:=⟨uv.1.1+slash actual uv.2.1,pair_in_HS b n uv.1 uv.2⟩
  left_inv f:=Subtype.ext (reconstructed actual (n:ℂ) f.1)
  right_inv uv:=by
    have U:=(MS_mem b _ _).mp uv.1.2
    have V:=(MS_mem (!b) n _).mp uv.2.2
    rw [Nat.cast_succ] at U
    have NZ:8+2*(n:ℂ)≠0:=by exact_mod_cast (by omega:8+2*n≠0)
    obtain ⟨A,B⟩:=split_unique U.1 V.1 rfl NZ
    exact Prod.ext (Subtype.ext A) (Subtype.ext B)
  map_add' f g:=Prod.ext (Subtype.ext (map_add (upperMap n) f.1 g.1)) (Subtype.ext (map_add (lowerMap n) f.1 g.1))
  map_smul' a f:=Prod.ext (Subtype.ext (map_smul (upperMap n) a f.1)) (Subtype.ext (map_smul (lowerMap n) a f.1))

theorem rank_recursion (b:Bool) (n:ℕ):
    Module.finrank ℂ (MS b (n+1))+Module.finrank ℂ (MS (!b) n)=Module.finrank ℂ (HS b (n+1)):=by
  have E:=(fischerEquiv b n).finrank_eq
  rw [Module.finrank_prod] at E
  exact E.symm

theorem degree_zero_D (b:Bool) {f:F} (hf:f∈HS b 0):D actual f=0:=by
  have H:=(HS_mem b 0 f).mp hf
  have E (i:Axis):actual.deriv i f=0:=by
    rw [show actual.deriv i=dp i by rfl]
    funext c s
    have Q:=(H_mem 0 _).mp (scalar_component 0 f H.1 c s)
    have C:=Q.1
    simp only [Nat.cast_zero,zero_smul] at C
    rw [dp_apply,degree_zero_derivative C i]
    rfl
  simp [D_apply,E]

theorem ground_equal (b:Bool):MS b 0=HS b 0:=by
  apply le_antisymm inf_le_left
  intro f hf
  exact ⟨hf,degree_zero_D b hf⟩

theorem recurrence_polynomial (n:ℕ):
    ordinaryPolynomial (n+1)+ordinaryPolynomial n=8*harmonicPoly (n+1):=by
  unfold ordinaryPolynomial harmonicPoly
  ring

theorem actual_monogenic_rank (n:ℕ) (b:Bool):
    (Module.finrank ℂ (MS b n):ℚ)=ordinaryPolynomial n:=by
  induction n generalizing b with
  | zero=>
    rw [ground_equal,actual_harmonic_rank_rat]
    norm_num [ordinaryPolynomial,harmonicPoly]
  | succ n IH=>
    have E:=congrArg (fun m:ℕ=>(m:ℚ)) (rank_recursion b n)
    push_cast at E
    rw [IH (!b),actual_harmonic_rank_rat] at E
    rw [Nat.cast_succ] at E ⊢
    have H:=recurrence_polynomial n
    linarith

end D4FluxActualOrdinaryRankFromScalarFischer
#print axioms AdS4CFT3.D4FluxActualOrdinaryRankFromScalarFischer.actual_monogenic_rank
