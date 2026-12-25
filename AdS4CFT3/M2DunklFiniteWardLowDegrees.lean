import AdS4CFT3.M2DunklFinitePhysicalCubicHierarchy
/-! # Endpoint degrees d=0,1,2 of the cubic Ward hierarchy
At these low degrees there is no negative power-trace index: the
entire nonlinear contact vanishes. The coefficients 3d and the
Weyl order are retained without inserting fake negative-degree modes. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}

theorem too_short_cut (c:ℂ)(a b k:ℕ)(h:a+b+k≤1):scalarPlacement N c a b k=0:=by
  cases k with
  | zero=>rfl
  | succ k=>
    have hk:k=0:=by omega
    have ha:a=0:=by omega
    have hb:b=0:=by omega
    subst a;subst b;subst k;simp [scalarPlacement,driftTrace]

theorem no_negative_degree_contact (c:ℂ)(n:ℕ)(h:n≤1)(P:Wave N)(inv:P.IsSymmetric):
    hierarchyResidual c n P=0:=by
  have all(p:Places n):scalarPlacement N c (front p) (middle p) (back p)=0:=
    too_short_cut c _ _ _ (by rw [fills_all_gaps];exact h)
  rw [exact_nonlinear_multiplier c n P inv,too_short_cut c 0 0 n (by omega)]
  simp only [normalizedPlacementScalar,all,Finset.sum_const_zero,mul_zero,sub_zero,zero_mul]

theorem endpoint_cubic_wards (c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    bracket (traceMomentum N c 3) (tracePosition N 1) P=(3:ℂ) • trueTwoMomentum c 0 P ∧
    bracket (traceMomentum N c 3) (tracePosition N 2) P=(6:ℂ) • trueTwoMomentum c 1 P:=by
  have one:=sub_eq_zero.mp (no_negative_degree_contact c 0 (by decide) P inv)
  have two:=sub_eq_zero.mp (no_negative_degree_contact c 1 (by decide) P inv)
  constructor
  · simpa [scalar_as_constant,map_ofNat] using one
  · rw [scalar_as_constant]
    change bracket (traceMomentum N c 3) (tracePosition N 2) P=_ at two
    rw [two];congr 1
    norm_num [MvPolynomial.C_eq_natCast,map_ofNat]

theorem scalar_source_central (c:ℂ):bracket (traceMomentum N c 3) (tracePosition N 0)=0:=by
  rw [position_trace_is_operator_sum]
  simp only [pow_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    bracket]
  rw [Nat.cast_comm N (traceMomentum N c 3),sub_self]

#print axioms endpoint_cubic_wards
#print axioms scalar_source_central
end AdS4CFT3.M2DunklFinite
