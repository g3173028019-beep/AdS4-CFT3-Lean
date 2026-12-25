import AdS4CFT3.TwistedABJMPhysicalEdgeReflection
import AdS4CFT3.TwistedABJMPureWeylCollisionExclusion
/-! # Pure angular and radially reflection-closed Weyl collisions are forbidden
At positive integer Chern-Simons level a repeated lower eigenvalue
would require the sum of actual opposite-node tangent edges to
equal +k; a repeated upper eigenvalue requires −k. If the
opposite-node ratios are closed under conjugate reciprocal
reflection, the complete sum is purely imaginary. Thus each
individual repeated eigenvalue at a matter-regular quotient zero
must have an asymmetric radial/phase ratio spectrum. This covers
all compact angular ratio spectra as a strict special case. -/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def RatioReflectionClosed(r:Fin N→ℂ):Prop:=
  ∃e:Equiv.Perm (Fin N),∀j,r (e j)=radialReflect (r j)

theorem reflection_closed_edge_sum_imaginary (Y:Flavors)(r:Fin N→ℂ)
    (U:∀a,‖Y a‖=1)(nr:∀j,r j≠0)(R:∀j,regular Y (r j))
    (C:RatioReflectionClosed r):
    (∑j:Fin N,tangentEdge Y (r j))= -conj (∑j:Fin N,tangentEdge Y (r j)):=by
  obtain ⟨e,E⟩:=C
  calc
    _=∑j:Fin N,tangentEdge Y (r (e j)):=(Equiv.sum_comp e (fun j=>tangentEdge Y (r j))).symm
    _=∑j:Fin N,-conj (tangentEdge Y (r j)):=by
      apply sum_congr rfl
      intro j _
      rw [E j]
      exact actual_edge_radial_reflection Y _ U (nr j) (R j) (E j ▸ R (e j))
    _=_:=by simp [map_sum,sum_neg_distrib]

theorem compact_ratio_spectrum_reflection_closed (r:Fin N→ℂ)
    (U:∀j,‖r j‖=1):RatioReflectionClosed r:=by
  refine ⟨Equiv.refl _,?_⟩
  intro j
  simp [radialReflect,←Complex.inv_eq_conj (U j)]

theorem lower_collision_ratio_reflection_forbidden
    {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j:Fin N}(ne:i≠j)(eq:lowerTuple z i=lowerTuple z j):
    ¬RatioReflectionClosed (fun m=>upperTuple z m/lowerTuple z i):=by
  intro C
  have S:=lower_repeated_root_true_log_condition ny B z R Q ne eq
  have E:=reflection_closed_edge_sum_imaginary Y (fun m=>upperTuple z m/lowerTuple z i) U
    (fun m=>div_ne_zero (R.2.1 m) (R.1 i)) (R.2.2 i) C
  rw [←S,map_natCast] at E
  have Z:(k:ℂ)=0:=by linear_combination E/2
  exact (by exact_mod_cast hk.ne':(k:ℂ)≠0) Z

theorem upper_collision_ratio_reflection_forbidden
    {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j:Fin N}(ne:i≠j)(eq:upperTuple z i=upperTuple z j):
    ¬RatioReflectionClosed (fun m=>upperTuple z i/lowerTuple z m):=by
  intro C
  have S:=upper_repeated_root_true_log_condition ny B z R Q ne eq
  have E:=reflection_closed_edge_sum_imaginary Y (fun m=>upperTuple z i/lowerTuple z m) U
    (fun m=>div_ne_zero (R.2.1 i) (R.1 m)) (fun m=>R.2.2 m i) C
  have V:∑m:Fin N,tangentEdge Y (upperTuple z i/lowerTuple z m)=-(k:ℂ):=by
    linear_combination S
  rw [V,map_neg,map_natCast,neg_neg] at E
  have Z:(k:ℂ)=0:=by linear_combination -E/2
  exact (by exact_mod_cast hk.ne':(k:ℂ)≠0) Z

theorem compact_angular_original_quotient_roots_distinct
    {k:ℕ}(hk:0<k){τ:ℂ}{Y:Flavors}(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    (A:∀i j,‖upperTuple z j/lowerTuple z i‖=1):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  constructor
  · intro i j eq
    by_contra ne
    exact lower_collision_ratio_reflection_forbidden hk U ny B z R Q ne eq
      (compact_ratio_spectrum_reflection_closed _ (A i))
  · intro i j eq
    by_contra ne
    exact upper_collision_ratio_reflection_forbidden hk U ny B z R Q ne eq
      (compact_ratio_spectrum_reflection_closed _ (fun m=>A m i))

#print axioms compact_angular_original_quotient_roots_distinct
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
