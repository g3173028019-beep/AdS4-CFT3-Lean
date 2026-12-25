import AdS4CFT3.D4CollectiveMixedTensorCore

/-! # Global gauge kernel and Hilbert polynomial of the middle column

Two preserving matrices induce the same endomorphism of the moving
hyperplane iff their difference is a vector times its normal. In
homogeneous degree d that vector has degree d−1, and the associated
normal eigenvalue shifts by contraction with that same vector. We
prove exactness and rank-nullity, rather than subtract the number of
equations before establishing that they are independent. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveMixedTensorMultiplicity
open MvPolynomial
open D4CollectiveSymmetricCore (F P H dotX)
open D4CollectiveDoubleKoszul (x divergence)
open D4CollectiveMixedTensorCore (Admissible Source value condition space represent rowWedge)

theorem ext_matrix {d : ℕ} {a b : Admissible d} (h : value a=value b) : a=b := by
  apply Subtype.ext
  apply Prod.ext
  · funext i j; exact Subtype.ext (congrFun (congrFun h i) j)
  · apply Subtype.ext
    have K := congrArg (fun (m : F→F→P)=>dotX (fun i=>m i 0)) h
    change dotX (fun i=>(a.1.1 i 0).1)=dotX (fun i=>(b.1.1 i 0).1) at K
    rw [condition,condition] at K
    exact mul_left_cancel₀ (D4CollectivePotentialGauge.coordinate_nonzero 0) K

def nullPair (d : ℕ) (v : F → H d) : Source (d+1) :=
  (fun i j=>D4CollectiveMixedTensorCore.multiply j (v i),
   ⟨dotX (fun i=>(v i).1),D4CollectiveSymmetricCore.dot_hom (fun i=>(v i).2)⟩)

theorem compatible_null (d : ℕ) (v : F → H d) : nullPair d v ∈ Admissible (d+1) := by
  apply LinearMap.mem_ker.mpr; funext j; apply Subtype.ext
  change dotX (fun i=>x j*(v i).1)-x j*dotX (fun i=>(v i).1)=0
  rw [D4CollectiveMixedTensorCore.dot_coeff,sub_self]

def gauge (d : ℕ) : (F → H d) →ₗ[ℂ] Admissible (d+1) where
  toFun v := ⟨nullPair d v,compatible_null d v⟩
  map_add' a b := by
    apply ext_matrix; funext i j
    change x j*((a i).1+(b i).1)=x j*(a i).1+x j*(b i).1
    ring
  map_smul' c a := by
    apply ext_matrix; funext i j
    change x j*(c • (a i).1)=c • (x j*(a i).1)
    rw [mul_smul_comm]

theorem gauge_injective (d : ℕ) : Function.Injective (gauge d) := by
  intro a b h; funext i; apply Subtype.ext
  have eq := congrArg (fun p=>value p i 0) h
  change x 0*(a i).1=x 0*(b i).1 at eq
  exact mul_left_cancel₀ (D4CollectivePotentialGauge.coordinate_nonzero 0) eq

def primitive (d : ℕ) (a : Admissible (d+1)) (i : F) : H d :=
  ⟨divergence (value a i),by
    change (divergence (fun j=>(a.1.1 i j).1)).IsHomogeneous d
    simpa using D4CollectiveDoubleKoszul.div_hom (fun j=>(a.1.1 i j).2)⟩

theorem closed_row {d : ℕ} (a : Admissible d) (h : a ∈ LinearMap.ker (represent d))
    (i : F) : D4CollectiveDoubleKoszul.closed1 (value a i) := by
  intro j k
  exact congrArg (fun (t:space (d+1))=>t.1 i j k) (LinearMap.mem_ker.mp h)

theorem gauge_image (d : ℕ) : LinearMap.range (gauge d)=LinearMap.ker (represent (d+1)) := by
  ext a
  constructor
  · rintro ⟨v,rfl⟩
    apply Subtype.ext; funext i j k
    change x j*(x k*(v i).1)-x k*(x j*(v i).1)=0
    ring
  · intro h
    let c : ℂ := (d:ℂ)+4
    have recover : gauge d (primitive d a) = c • a := by
      apply ext_matrix; funext i j
      have e := D4CollectiveDoubleKoszul.one_exact (fun j=>(a.1.1 i j).2) (closed_row a h i) j
      change x j*divergence (value a i)=c • value a i j
      rw [MvPolynomial.smul_eq_C_mul]
      simp only [c,map_add,map_natCast,map_ofNat]
      push_cast at e
      change ((d:P)+1+3) * value a i j = x j*divergence (value a i) at e
      linear_combination -e
    have hc : c ≠ 0 := by dsimp only [c]; exact_mod_cast (by omega : d+4≠0)
    refine ⟨c⁻¹ • primitive d a,?_⟩
    rw [map_smul,recover,inv_smul_smul₀ hc]

theorem zero_injective : Function.Injective (represent 0) := by
  letI : AddCommGroup (Admissible 0) := Module.addCommMonoidToAddCommGroup ℂ
  apply (LinearMap.ker_eq_bot (f:=represent 0)).mp
  apply eq_bot_iff.mpr; intro a h
  change a=0; apply ext_matrix; funext i j
  have e := D4CollectiveDoubleKoszul.one_exact (fun j=>(a.1.1 i j).2) (closed_row a h i) j
  have z : divergence (value a i)=0 := by
    unfold divergence; apply Finset.sum_eq_zero; intro k _
    exact D4CollectiveSymmetricCore.zero_deriv (a.1.1 i k) k
  change (((0:ℕ):P)+3)*value a i j = x j*divergence (value a i) at e
  rw [z,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

local instance hfinite (d : ℕ) : Module.Finite ℂ (H d) := Module.finite_of_finrank_pos (by
  rw [D4CollectiveSymmetricMultiplicity.polynomial_rank 3]; exact Nat.choose_pos (by omega))

def h (d : ℕ) := (d+3).choose 3
def mult (n : ℕ) := Module.finrank ℂ (space n)

theorem admissible_rank (d : ℕ) :
    4*h (d+1)+Module.finrank ℂ (Admissible d)=17*h d := by
  have e := (D4CollectiveMixedTensorCore.compatibility d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D4CollectiveMixedTensorCore.compatibility_onto d),finrank_top] at e
  change _ + Module.finrank ℂ (Admissible d)=Module.finrank ℂ ((F→F→H d)×H d) at e
  rw [Module.finrank_prod] at e
  simp [Module.finrank_pi_fintype,F,H,D4CollectiveSymmetricMultiplicity.polynomial_rank 3] at e
  unfold h
  omega

theorem initial : mult 0=0 ∧ mult 1=1 := by
  constructor
  · rw [mult,D4CollectiveMixedTensorCore.degree_zero,finrank_bot]
  · have e := (LinearEquiv.ofBijective (represent 0)
      ⟨zero_injective,D4CollectiveMixedTensorCore.onto 0⟩).finrank_eq
    have a := admissible_rank 0
    have h0 : h 0=1 := by decide
    have h1 : h 1=4 := by decide
    rw [h0,h1] at a
    change Module.finrank ℂ (Admissible 0) = mult 1 at e
    omega

theorem euler_character (d : ℕ) :
    mult (d+2)+4*h d+4*h (d+2)=17*h (d+1) := by
  letI : AddCommGroup (Admissible (d+1)) := Module.addCommMonoidToAddCommGroup ℂ
  have e := (represent (d+1)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (D4CollectiveMixedTensorCore.onto _),finrank_top,
    ← gauge_image d,LinearMap.finrank_range_of_inj (gauge_injective _)] at e
  simp [Module.finrank_pi_fintype,H,F,D4CollectiveSymmetricMultiplicity.polynomial_rank 3] at e
  have a := admissible_rank (d+1)
  rw [show d+1+1=d+2 by omega] at a
  change mult (d+2)+4*h d=Module.finrank ℂ (Admissible (d+1)) at e
  omega

private theorem cubic (k : ℕ) : 6*h k=(k+1)*(k+2)*(k+3) := by
  have e := Nat.ascFactorial_eq_factorial_mul_choose k 3
  simpa [h,Nat.ascFactorial,Nat.factorial,mul_assoc,mul_comm,mul_left_comm] using e.symm

theorem rank (n : ℕ) : 2*mult n=(n+1)*(3*n^2+6*n-8) := by
  rcases n with _|n
  · rw [initial.1]; decide
  rcases n with _|d
  · rw [initial.2]; decide
  · have a := cubic d
    have b := cubic (d+1)
    have c := cubic (d+2)
    have eq := euler_character d
    change 2*mult (d+2)=(d+3)*(3*(d+2)^2+6*(d+2)-8)
    have form : 3*(d+2)^2+6*(d+2)-8=3*d^2+18*d+16 := by
      rw [Nat.sub_eq_iff_eq_add (by nlinarith : 8≤3*(d+2)^2+6*(d+2))]
      ring
    rw [form]
    ring_nf at a b c eq ⊢
    omega

theorem low_degrees :
    mult 1=1 ∧ mult 2=24 ∧ mult 3=74 ∧ mult 4=160 := by
  have a := rank 2
  have b := rank 3
  have c := rank 4
  norm_num at a b c
  exact ⟨initial.2,by omega,by omega,by omega⟩

end AdS4CFT3.D4CollectiveMixedTensorMultiplicity
#print axioms AdS4CFT3.D4CollectiveMixedTensorMultiplicity.gauge_image
#print axioms AdS4CFT3.D4CollectiveMixedTensorMultiplicity.rank
