import AdS4CFT3.D4CollectiveCurvatureSpace

/-! # The second-occupation spin singlet: exact global multiplicity

The polynomial curvature representative of a symmetric pair of dual
Goldstino bivectors at line degree N has a symmetric two-index
potential of degree N−2. At N≥3 its whole ambiguity is a vector of
degree N−3, not a pointwise arbitrary hyperplane vector. This produces
a short exact sequence with free homogeneous terms. Degrees 0 and 1
have no solutions; degree 2 has ten and no gauge ambiguity. -/

noncomputable section
namespace AdS4CFT3.D4CollectiveCurvatureMultiplicity
open MvPolynomial
open D4CollectiveSymmetricCore (F P H pack unpack)
open D4CollectiveDoubleKoszul (x doubleWedge)
open D4CollectivePotentialGauge (shift primitive factor)
open D4CollectiveCurvatureSpace (space curvature phi phi_sym phi_hom)

theorem phi_injective {d : ℕ} : Function.Injective (@phi d) := by
  intro a b h
  have eq : unpack a = unpack b := by
    funext i j; exact Subtype.ext (congrFun (congrFun h i) j)
  simpa only [D4CollectiveSymmetricCore.independent] using congrArg pack eq

theorem phi_smul {d : ℕ} (c : ℂ) (a : Fin 10 → H d) (i j : F) :
    phi (c • a) i j = c • phi a i j :=
  congrArg Subtype.val (D4CollectiveSymmetricCore.map_unpack (c • ·) a i j).symm

theorem phi_add {d : ℕ} (a b : Fin 10 → H d) (i j : F) :
    phi (a+b) i j = phi a i j + phi b i j :=
  congrArg Subtype.val (D4CollectiveSymmetricCore.map₂_unpack (·+·) a b i j).symm

def lifted (d : ℕ) (v : F → H d) (i j : F) : H (d+1) :=
  ⟨shift (fun k=>(v k).1) i j, (homogeneousSubmodule F ℂ (d+1)).add_mem
    (D4CollectiveCurvatureSpace.x_hom (v j).2 i)
    (D4CollectiveCurvatureSpace.x_hom (v i).2 j)⟩

theorem lifted_symmetric (d : ℕ) (v : F → H d) (i j : F) :
    lifted d v i j = lifted d v j i := Subtype.ext (add_comm _ _)

def potentialShift (d : ℕ) (v : F → H d) : Fin 10 → H (d+1) :=
  pack (lifted d v)

theorem shift_value (d : ℕ) (v : F → H d) (i j : F) :
    phi (potentialShift d v) i j = shift (fun k=>(v k).1) i j :=
  congrArg Subtype.val (congrFun (congrFun
    (D4CollectiveSymmetricCore.reconstruct _ (lifted_symmetric d v)) i) j)

def gauge (d : ℕ) : (F → H d) →ₗ[ℂ] (Fin 10 → H (d+1)) where
  toFun := potentialShift d
  map_add' a b := by
    apply phi_injective; funext i j
    simp only [phi_add,shift_value,shift,Pi.add_apply,Submodule.coe_add]
    ring
  map_smul' c a := by
    apply phi_injective; funext i j
    simp only [phi_smul,shift_value,shift,Pi.smul_apply,Submodule.coe_smul_of_tower,
      mul_smul_comm,smul_add]
    rfl

theorem gauge_injective (d : ℕ) : Function.Injective (gauge d) := by
  intro a b h
  have H' : shift (fun k=>(a k).1) = shift (fun k=>(b k).1) := by
    funext i j
    simpa only [gauge,LinearMap.coe_mk,AddHom.coe_mk,shift_value] using
      congrArg (fun u => phi u i j) h
  have h' := D4CollectivePotentialGauge.shift_injective H'
  exact funext fun i=> Subtype.ext (congrFun h' i)

theorem exact (d : ℕ) : LinearMap.range (gauge d) = LinearMap.ker (curvature (d+1)) := by
  ext s
  constructor
  · rintro ⟨v,rfl⟩
    apply Subtype.ext; funext i j k l
    change doubleWedge (phi (potentialShift d v)) i j k l = 0
    have p : phi (potentialShift d v) = shift (fun k=>(v k).1) :=
      funext fun u => funext (shift_value d v u)
    rw [p,D4CollectivePotentialGauge.null_shift]
  · intro h
    have z (i j k l : F) : doubleWedge (phi s) i j k l = 0 := by
      exact congrArg (fun (t:space ((d+1)+2))=> t.1 i j k l) (LinearMap.mem_ker.mp h)
    let u : F → H d := fun k => ⟨primitive (d+1) (phi s) k,
      D4CollectivePotentialGauge.primitive_hom (phi_hom s) k⟩
    have recover : gauge d u = factor (d+1) • s := by
      apply phi_injective; funext i j
      change phi (potentialShift d u) i j = phi (factor (d+1) • s) i j
      rw [shift_value,phi_smul,MvPolynomial.smul_eq_C_mul]
      exact (D4CollectivePotentialGauge.symmetric_kernel (phi_hom s) (phi_sym s) z i j).symm
    refine ⟨(factor (d+1))⁻¹ • u,?_⟩
    rw [map_smul,recover,inv_smul_smul₀ (D4CollectivePotentialGauge.factor_ne (d+1))]

theorem curvature_zero_injective : Function.Injective (curvature 0) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro s h
  change s = 0
  apply phi_injective; funext i j
  have z (i j k l : F) : doubleWedge (phi s) i j k l = 0 :=
    congrArg (fun (t:space 2)=>t.1 i j k l) (LinearMap.mem_ker.mp h)
  have v := D4CollectivePotentialGauge.constants_kernel (phi_hom s) z i j
  have p : phi (0 : Fin 10 → H 0) i j = 0 := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [v,p]

local instance finite (d : ℕ) : Module.Finite ℂ (H d) :=
  Module.finite_of_finrank_pos (by
    rw [D4CollectiveSymmetricMultiplicity.polynomial_rank 3 d]
    exact Nat.choose_pos (by omega))

def mult (N : ℕ) := Module.finrank ℂ (space N)

theorem degree_two : mult 2 = 10 := by
  have e := (LinearEquiv.ofBijective (curvature 0)
    ⟨curvature_zero_injective,D4CollectiveCurvatureSpace.onto 0⟩).finrank_eq.symm
  change Module.finrank ℂ (space (0+2)) = 10
  rw [e]
  simp only [Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,H,D4CollectiveSymmetricMultiplicity.polynomial_rank 3]
  decide

theorem euler_character (d : ℕ) :
    mult (d+3) + 4*(d+3).choose 3 = 10*(d+4).choose 3 := by
  have r := (curvature (d+1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D4CollectiveCurvatureSpace.onto _),finrank_top,
    ← exact d,LinearMap.finrank_range_of_inj (gauge_injective _)] at r
  simpa [mult,Nat.add_assoc,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,H,D4CollectiveSymmetricMultiplicity.polynomial_rank 3] using r

private theorem cubic (k : ℕ) : 6*(k+3).choose 3 = (k+1)*(k+2)*(k+3) := by
  have e := Nat.ascFactorial_eq_factorial_mul_choose k 3
  simpa [Nat.ascFactorial,Nat.factorial,mul_assoc,mul_comm,mul_left_comm] using e.symm

theorem rank (N : ℕ) : mult N = N*(N-1)*(N+3) := by
  rcases N with _|n
  · rw [mult,D4CollectiveCurvatureSpace.small_degrees (n:=0) (by omega),finrank_bot]
  rcases n with _|n
  · rw [mult,D4CollectiveCurvatureSpace.small_degrees (n:=1) (by omega),finrank_bot]
  rcases n with _|d
  · exact degree_two
  · have a := cubic d
    have b := cubic (d+1)
    have c := euler_character d
    change mult (d+3) = (d+3)*(d+2)*(d+6)
    ring_nf at a b c ⊢
    omega

theorem onset (N : ℕ) : 0 < mult N ↔ 2 ≤ N := by
  rw [rank]
  constructor
  · intro h; by_contra! q
    have : N-1=0 := by omega
    simp [this] at h
  · intro h; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)

theorem lowest_multiplets :
    mult 0 = 0 ∧ mult 1 = 0 ∧ mult 2 = 10 ∧ mult 3 = 36 ∧ mult 4 = 84 := by
  simp [rank]

end AdS4CFT3.D4CollectiveCurvatureMultiplicity
#print axioms AdS4CFT3.D4CollectiveCurvatureMultiplicity.exact
#print axioms AdS4CFT3.D4CollectiveCurvatureMultiplicity.rank
