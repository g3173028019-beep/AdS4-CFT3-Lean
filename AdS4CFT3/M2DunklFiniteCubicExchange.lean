import AdS4CFT3.M2DunklFiniteCubicCommutator
/-! # Exact exchange reduction of the cubic anomaly on spherical states
A diagonal color contact has a scalar value on symmetric states, but
its commutator with x_i must be retained. Here the exchange derivative
is a true polynomial first-order term. Its two gradients cancel only
after summing over both orientations of an ordered pair. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem contact_wave (c:ℂ)(i:Fin N)(P:Wave N):
    colorContact c i P=P-C c*∑j∈univ.erase i,exchange i j P:=by
  change D c i (X i*P)-X i*D c i P=_
  rw [actual_coordinate_contact,if_pos rfl]

theorem contact_spherical (c:ℂ)(i:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    colorContact c i P=C (linearSlope N c)*P:=by
  rw [contact_wave,Finset.sum_erase_eq_sub (mem_univ i)]
  simp only [show ∀j:Fin N,exchange i j P=P from (fun j=>inv (Equiv.swap i j)),
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,linearSlope,
    map_sub,map_one,map_mul,C_eq_natCast];ring

theorem squared_spherical_contact (c:ℂ)(i:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    ((colorContact c i)^2) P=C (linearSlope N c)^2*P:=by
  rw [pow_two,Module.End.mul_apply,contact_spherical _ _ _ inv,←scalar_as_constant,map_smul,
    scalar_as_constant,contact_spherical _ _ _ inv];ring

theorem reflected_x (i j:Fin N):exchange i j (X i)=X j:=by simp [exchange]

theorem exchanged_contact_derivative (c:ℂ)(i:Fin N)(P:Wave N):
    bracket (colorContact c i) (coordinate i) P=C c*∑j:Fin N,separation i j*exchange i j P:=by
  change colorContact c i (X i*P)-X i*colorContact c i P=_
  rw [contact_wave,contact_wave]
  calc
    _=C c*∑j∈univ.erase i,separation i j*exchange i j P:=by
      simp only [map_mul,reflected_x,separation,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum]
      ring
    _=_:=by rw [Finset.sum_erase_eq_sub (mem_univ i)];simp [separation]

theorem exchange_on_gradient (c:ℂ)(i j:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    exchange i j (D c i P)=D c j P:=by
  rw [swap_D,Equiv.swap_apply_left,show exchange i j P=P from inv (Equiv.swap i j)]

theorem antisymmetrized_gradient (c:ℂ)(i:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    anti (D c i) (bracket (colorContact c i) (coordinate i)) P=
      C c*(∑j:Fin N,(D c i (separation i j*P)+separation i j*(D c j P))):=by
  change D c i (bracket (colorContact c i) (coordinate i) P)+
    bracket (colorContact c i) (coordinate i) (D c i P)=_
  simp only [exchanged_contact_derivative,show ∀j:Fin N,exchange i j P=P
    from fun j=>inv (Equiv.swap i j),exchange_on_gradient c _ _ P inv,polynomial_scalar_moves,
    map_sum,Finset.sum_add_distrib,mul_add]

theorem gap_contact {i j:Fin N}(ne:i≠j)(c:ℂ)(P:Wave N)(inv:P.IsSymmetric):
    D c i (separation i j*P)-separation i j*D c i P=C (1-c*(N:ℂ))*P:=by
  have diag:=contact_spherical c i P inv
  change D c i (X i*P)-X i*D c i P=C (linearSlope N c)*P at diag
  have cross:=actual_coordinate_contact c i j P
  rw [if_neg ne,show exchange i j P=P from inv (Equiv.swap i j)] at cross
  simp only [separation,sub_mul,linearSlope,map_sub,map_one,map_mul,C_eq_natCast] at *
  linear_combination diag-cross

theorem single_pair_accounting (c:ℂ)(i j:Fin N)(P:Wave N)(inv:P.IsSymmetric):
    D c i (separation i j*P)+separation i j*(D c j P)=
      (if i=j then 0 else C (1-c*(N:ℂ))*P)+separation i j*(D c i P+D c j P):=by
  by_cases e:i=j
  · subst j;simp [separation]
  · rw [if_neg e];linear_combination gap_contact e c P inv

/-- A symmetric pair of gradients multiplied by its oriented separation
has zero all-color sum, including the coincident index. -/
theorem no_oriented_gradient (f:Fin N→Wave N):
    (∑i:Fin N,∑j:Fin N,separation i j*(f i+f j))=0:=by
  let T:=∑i:Fin N,∑j:Fin N,separation i j*(f i+f j)
  have rev:T= -T:=by
    calc
      T=∑j:Fin N,∑i:Fin N,separation i j*(f i+f j):=Finset.sum_comm
      _= -T:=by
        unfold T;rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl;intro j _;rw [←Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl;intro i _;unfold separation;ring
  have zero:(2:Wave N)*T=0:=by linear_combination rev
  exact (mul_eq_zero.mp zero).resolve_left (by norm_num)

#print axioms gap_contact
#print axioms no_oriented_gradient
end AdS4CFT3.M2DunklFinite
