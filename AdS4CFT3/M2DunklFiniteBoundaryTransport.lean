import AdS4CFT3.M2DunklFiniteWeylTraceMoments
import AdS4CFT3.M2DunklFiniteWardLowDegrees
/-! # Absence of nonlinear M2 contact below three position insertions
The nonlinear pure-position Ward starts at degree three. Formal
transport of the two endpoint source laws and polynomial degree
support of every product show that no contact survives for mixed
currents with fewer than three positions, however many momenta occur. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}

theorem short_endpoint (c:ℂ)(m:ℕ)(small:m≤1)(P:Wave N)(sym:P.IsSymmetric):
    bracket (traceMomentum N c 3) (tracePosition N (m+1)) P=
      (3*((m:ℂ)+1)) • trueTwoMomentum c m P:=by
  have h:=endpoint_cubic_wards c P sym
  interval_cases m
  · simpa using h.1
  · norm_num;convert h.2 using 1 <;> norm_num

def boundaryFamily (N:ℕ)(c:ℂ)(m:ℕ):Polynomial (Endo N):=
  bracket (Polynomial.C (traceMomentum N c 3)) (formalMeasuredMoment N c (m+1))-
    (3*((m:ℂ)+1)) • doubleShear N c m

theorem short_source_coeff (c:ℂ)(m j:ℕ)(small:m≤1)(P:Wave N)(sym:P.IsSymmetric):
    bracket (traceMomentum N c 3) (rawMixed N c (m+1) j) P=
      (3*((m:ℂ)+1)*((Fintype.card (Places m):ℂ)⁻¹/2*((j:ℂ)+1)*(j+2))) •
        rawMixed N c (m+2) (j+2) P:=by
  have X:=cubic_momentum_transport (N:=N) c
  have Y:=true_pencil_transport (N:=N) c (m+1)
  have law:transported (shearGenerator N c) (boundaryFamily N c m):=
    transport_sub (transport_sub (transport_mul X Y) (transport_mul Y X)) (transport_smul _ (double_shear_law c m))
  have coeff(k:ℕ):(bracket (Polynomial.C (traceMomentum N c 3)) (formalMeasuredMoment N c (m+1))).coeff k=
      bracket (traceMomentum N c 3) (rawMixed N c (m+1) k):=by
    simp only [bracket,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_mul_C,rawMixed]
  have base(Q:Wave N)(h:Q.IsSymmetric):(boundaryFamily N c m).coeff 0 Q=0:=by
    rw [boundaryFamily,Polynomial.coeff_sub,coeff,Polynomial.coeff_smul,LinearMap.sub_apply,
      LinearMap.smul_apply,true_sheared_two,rawMixed,unshifted_pencil,short_endpoint c m small Q h,sub_self]
  have h:=all_spherical_coefficients law (generator_preserves_sphere c) base j P sym
  rw [boundaryFamily,Polynomial.coeff_sub,coeff,Polynomial.coeff_smul,LinearMap.sub_apply,
    LinearMap.smul_apply,two_derivatives_read,LinearMap.smul_apply,smul_smul] at h
  exact sub_eq_zero.mp h

theorem pair_above_total_degree (c:ℂ)(m j:ℕ)(large:m<j):pairCoefficient N c m j=0:=by
  apply Finset.sum_eq_zero;intro s hs
  have b:s≤m:=by have h:=mem_range.mp hs;omega
  rw [Finset.sum_eq_zero,smul_zero]
  intro z hz
  have z' := Finset.mem_antidiagonal.mp hz
  by_cases h:s<z.1
  · rw [raw_outside_triangle c s z.1 h,zero_mul]
  · rw [raw_outside_triangle c (m-s) z.2 (by omega),mul_zero]

/-- d=m+1; the row is valid whenever d−j≤2. No bound on total
degree or rank, and no illegal t_{a,-1} convention. -/
theorem boundary_raw_ward (c:ℂ)(m j:ℕ)(near:m+1≤j+2)(P:Wave N)(sym:P.IsSymmetric):
    bracket (traceMomentum N c 3) (rawMixed N c (m+1) j) P=
      (3*((m:ℂ)+1)*((Fintype.card (Places m):ℂ)⁻¹/2*((j:ℂ)+1)*(j+2))) •
        rawMixed N c (m+2) (j+2) P:=by
  by_cases small:m≤1
  · exact short_source_coeff c m j small P sym
  · obtain ⟨v,rfl⟩:∃v:ℕ,m=v+2:=⟨m-2,by omega⟩
    have past:v<j:=by omega
    have h:=actual_mixed_current_contacts c v j P sym
    rw [raw_outside_triangle c v j past,pair_above_total_degree c v j past] at h
    simpa only [Nat.cast_add,Nat.cast_ofNat,show (2:ℂ)+1=3 by norm_num,
      LinearMap.zero_apply,smul_zero,add_zero,add_assoc] using h

theorem momentum_trace_commutes (c:ℂ)(a b:ℕ):
    bracket (mixedTrace N c a 0) (mixedTrace N c b 0)=0:=by
  rw [normalized_momentum,normalized_momentum,bracket,sub_eq_zero]
  apply Commute.sum_left;intro i _
  apply Commute.sum_right;intro j _
  have e:Commute (D c i) (D c j):=sub_eq_zero.mp (all_dunkl_commute c i j)
  exact (e.pow_left a).pow_right b

#print axioms boundary_raw_ward
#print axioms momentum_trace_commutes
end AdS4CFT3.M2DunklFinite
