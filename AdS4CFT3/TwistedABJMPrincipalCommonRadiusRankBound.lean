import AdS4CFT3.TwistedABJMQuantitativeWeylCollision
import AdS4CFT3.TwistedABJMUnitSquareReality
/-! # Principal common-radius sector: no Weyl coincidence, at most 2k labels

For a matter-regular quotient solution whose two spectra
share a common nonzero radius, every physical cross ratio is
unit modulus. The exact real radial part of each actual
microscopic slope vanishes. The repeated-root logarithmic
conditions then cannot equal the positive CS level, so both
spectra are injective. In an actual regular common-radius
Bethe vacuum each lower CS power must also be real because
all its true matter links are real. Its phase therefore
belongs to the 2k possible roots of one constant. In
particular such vacua cannot extend to N>2k at fixed level.
This excludes only the common-radius compact sector, not
the general radially spread large-N Bethe vacua. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Polynomial
variable {J:Type*}[Fintype J][DecidableEq J]

theorem common_radius_lower_CS_power_real
    {Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}{τ:ℂ}(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    {i:J}(ρ:∀j,‖y j‖=‖x i‖):
    conj (x i^k)=x i^k:=by
  have M:∀j:J,conj (matter Y (y j/x i))=matter Y (y j/x i):=by
    intro j
    apply actual_unit_matter_conj U B _ (R.2.2 i j)
    rw [norm_div,ρ j,div_self (norm_ne_zero_iff.mpr (R.1 i))]
  have Q:conj (∏j:J,matter Y (y j/x i))=∏j:J,matter Y (y j/x i):=by
    rw [map_prod];exact prod_congr rfl (fun j _=>M j)
  have N:(∏j:J,matter Y (y j/x i))≠0:=prod_ne_zero_iff.mpr
    (fun j _=>torus_matter_nz _ _ (R.2.2 i j) (unit_chemical_ne_zero U))
  have E:=S.1 i
  unfold lowRow at E
  have C:=congrArg conj E
  rw [map_mul,Q,map_one] at C
  exact mul_right_cancel₀ N (C.trans E.symm)

theorem common_radius_lower_row_CS_even_power
    {Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}{τ:ℂ}(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    {ρ:ℝ}{i:J}(X:‖x i‖=ρ)(Z:∀j,‖y j‖=ρ):
    x i^(2*k)=(ρ:ℂ)^(2*k):=by
  have C:=common_radius_lower_CS_power_real U B R S (fun j=>(Z j).trans X.symm)
  have E:=Complex.mul_conj' (x i^k)
  rw [C,norm_pow,X] at E
  rw [Nat.mul_comm 2 k,pow_mul,pow_mul,pow_two]
  rw [E]
  push_cast <;>rfl

theorem injective_common_even_power_card_bound {x:J→ℂ}(I:Function.Injective x)
    {k:ℕ}(hk:0<k){a:ℂ}(H:∀i,x i^(2*k)=a):Fintype.card J≤2*k:=by
  let p:ℂ[X]:=Polynomial.X^(2*k)-Polynomial.C a
  have D:p.natDegree=2*k:=natDegree_X_pow_sub_C a
  have np:p≠0:=by intro E;rw [E,natDegree_zero] at D;omega
  let Z:Finset ℂ:=univ.image x
  have C:Z.card=Fintype.card J:=by simp [Z,card_image_of_injective _ I]
  have R:Z.val⊆p.roots:=by
    intro b hb
    have hb':b∈Z:=hb
    obtain ⟨i,_,rfl⟩:=mem_image.mp hb'
    apply (mem_roots np).mpr
    simp [p,IsRoot,H i]
  have L:=card_le_degree_of_subset_roots R
  rwa [C,D] at L

theorem common_radius_regular_Bethe_rank_bound
    {Y:Flavors}(U:∀a,‖Y a‖=1)(B:balanced Y)
    {x y:J→ℂ}{k:ℕ}(hk:0<k){τ:ℂ}(R:configurationRegular Y x y)(S:solutions k τ Y x y)
    (I:Function.Injective x){ρ:ℝ}(X:∀i,‖x i‖=ρ)(Z:∀j,‖y j‖=ρ):
    Fintype.card J≤2*k:=
  injective_common_even_power_card_bound I hk (fun i=>common_radius_lower_row_CS_even_power U B R S (X i) Z)

theorem unit_ratio_tangentEdge_real_zero {Y:Flavors}(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    {r:ℂ}(R:regular Y r)(T:‖r‖=1):(tangentEdge Y r).re=0:=by
  rw [actual_edge_real_radial_formula Y r U ny R,T]
  simp

theorem common_radius_quotient_Weyl_distinct {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(B:balanced Y)(hk:0<k)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    (T:∀i j,‖upperTuple z j/lowerTuple z i‖=1):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  have ny:=unit_chemical_ne_zero U
  have Z:∀i j,(tangentEdge Y (upperTuple z j/lowerTuple z i)).re=0:=fun i j=>
    unit_ratio_tangentEdge_real_zero U ny (R.2.2 i j) (T i j)
  constructor
  · intro i j E
    by_contra ne
    have K:=congrArg Complex.re (lower_repeated_root_true_log_condition ny B z R Q ne E)
    simp [Complex.re_sum,Z] at K <;>omega
  · intro i j E
    by_contra ne
    have K:=congrArg Complex.re (upper_repeated_root_true_log_condition ny B z R Q ne E)
    simp [Complex.re_sum,Z] at K <;>omega

theorem common_radius_regular_quotient_rank_bound {N k:ℕ}{τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(B:balanced Y)(hk:0<k)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {ρ:ℝ}(X:∀i,‖lowerTuple z i‖=ρ)(Z:∀j,‖upperTuple z j‖=ρ):N≤2*k:=by
  have ny:=unit_chemical_ne_zero U
  have I:=common_radius_quotient_Weyl_distinct U B hk z R Q (fun i j=>by
    rw [norm_div,Z j,←X i]
    exact div_self (norm_ne_zero_iff.mpr (R.1 i)))
  have S:=zero_quotient_recovers_original ny B z R Q
  simpa using common_radius_regular_Bethe_rank_bound U B hk R S I.1 X Z

#print axioms common_radius_regular_quotient_rank_bound
#print axioms common_radius_regular_Bethe_rank_bound
#print axioms common_radius_quotient_Weyl_distinct
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
