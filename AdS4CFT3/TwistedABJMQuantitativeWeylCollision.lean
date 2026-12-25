import AdS4CFT3.TwistedABJMQuantitativeRadialEdge
import AdS4CFT3.TwistedABJMRepeatedRootLogConditions
/-! # Quantitative radial burden of actual repeated roots
On a unit-modulus chemical slice with a uniform four-letter
pole gap δ>0, each repeated physical lower or upper root
requires a total radial imbalance at least kδ²/2, measured by
Σ_j |1−|r_j|²| across the opposite node. Consequently a uniform
radial collar of width less than kδ²/(2N) in squared moduli
precludes all same-node repeated roots. This is an exact
finite-rank implication of the genuine logarithmic derivative
and is not a replacement for short-distance matter-tail bounds. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

theorem radial_burden_of_real_sum(Y:Flavors)(r:Fin N→ℂ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(R:∀j,regular Y (r j))
    {δ:ℝ}(dp:0<δ)(gap:∀j a,δ≤‖1-normalizedLetter Y (r j) a‖)
    (k:ℕ)(K:|(∑j:Fin N,tangentEdge Y (r j)).re|=(k:ℝ)):
    (k:ℝ)*δ^2/2≤∑j:Fin N,|1-‖r j‖^2|:=by
  have H:(k:ℝ)≤(2/δ^2)*(∑j:Fin N,|1-‖r j‖^2|):=calc
    _=|(∑j:Fin N,tangentEdge Y (r j)).re|:=K.symm
    _=|∑j:Fin N,(tangentEdge Y (r j)).re|:=by rw [Complex.re_sum]
    _≤∑j:Fin N,|(tangentEdge Y (r j)).re|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin N,2*|1-‖r j‖^2|/δ^2:=
      sum_le_sum (fun j _=>actual_edge_real_radial_bound Y _ U ny (R j) dp (gap j))
    _=_:=by rw [Finset.mul_sum];apply sum_congr rfl;intro j _;ring
  have E:=mul_le_mul_of_nonneg_right H (show 0≤δ^2/2 by positivity)
  convert E using 1 <;> field_simp [ne_of_gt dp] <;> ring

theorem lower_collision_radial_burden {k:ℕ}{τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j:Fin N}(ne:i≠j)(eq:lowerTuple z i=lowerTuple z j)
    {δ:ℝ}(dp:0<δ)(G:∀m a,δ≤‖1-normalizedLetter Y (upperTuple z m/lowerTuple z i) a‖):
    (k:ℝ)*δ^2/2≤∑m:Fin N,|1-‖upperTuple z m/lowerTuple z i‖^2|:=by
  have T:=lower_repeated_root_true_log_condition ny B z R Q ne eq
  apply radial_burden_of_real_sum Y _ U ny (R.2.2 i) dp G k
  rw [←T]
  simp

theorem upper_collision_radial_burden {k:ℕ}{τ:ℂ}{Y:Flavors}
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {i j:Fin N}(ne:i≠j)(eq:upperTuple z i=upperTuple z j)
    {δ:ℝ}(dp:0<δ)(G:∀m a,δ≤‖1-normalizedLetter Y (upperTuple z i/lowerTuple z m) a‖):
    (k:ℝ)*δ^2/2≤∑m:Fin N,|1-‖upperTuple z i/lowerTuple z m‖^2|:=by
  have T:=upper_repeated_root_true_log_condition ny B z R Q ne eq
  have E:∑m:Fin N,tangentEdge Y (upperTuple z i/lowerTuple z m)=-(k:ℂ):=by linear_combination T
  apply radial_burden_of_real_sum Y _ U ny (fun m=>R.2.2 m i) dp G k
  rw [E]
  simp

theorem narrow_radial_collar_quotient_distinct
    {k:ℕ}{τ:ℂ}{Y:Flavors}(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {δ ε:ℝ}(dp:0<δ)(size:(N:ℝ)*ε<(k:ℝ)*δ^2/2)
    (G:∀i j a,δ≤‖1-normalizedLetter Y (upperTuple z j/lowerTuple z i) a‖)
    (A:∀i j,|1-‖upperTuple z j/lowerTuple z i‖^2|≤ε):
    Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z):=by
  constructor
  · intro i j eq
    by_contra ne
    have H:=lower_collision_radial_burden U ny B z R Q ne eq dp (G i)
    have M:∑m:Fin N,|1-‖upperTuple z m/lowerTuple z i‖^2|≤(N:ℝ)*ε:=by
      calc
        _≤∑_m:Fin N,ε:=sum_le_sum (fun m _=>A i m)
        _=_:=by simp
    exact (not_le_of_gt size) (H.trans M)
  · intro i j eq
    by_contra ne
    have H:=upper_collision_radial_burden U ny B z R Q ne eq dp (fun m a=>G m i a)
    have M:∑m:Fin N,|1-‖upperTuple z i/lowerTuple z m‖^2|≤(N:ℝ)*ε:=by
      calc
        _≤∑_m:Fin N,ε:=sum_le_sum (fun m _=>A m i)
        _=_:=by simp
    exact (not_le_of_gt size) (H.trans M)

#print axioms narrow_radial_collar_quotient_distinct
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
