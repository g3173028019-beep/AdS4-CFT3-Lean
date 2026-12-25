import AdS4CFT3.TwistedABJMQuantitativeWeylCollision
/-! # Pure-Weyl repeated-label cut: exact CS pressure identity

In a matter-regular quotient zero, the true repeated lower
rows have logarithmic matter sum +k, while repeated upper
rows have sum −k. Summing only those rows cancels every edge
whose two endpoints are repeated. The resulting total
positive Chern-Simons pressure k times the number of repeated
labels must be carried entirely by cut edges to singleton
(non-repeated) labels at the other node. The exact physical
radial real-part estimate bounds this required pressure.
This gives a stronger necessary constraint than the
complete-two-node-repeat impossibility, and particularly
controls extensive repetition with few singleton labels. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def repeatedLabels (x:Fin N→ℂ):Finset (Fin N):=
  univ.filter (fun i=>∃j:Fin N,i≠j∧x i=x j)

theorem mem_repeatedLabels {x:Fin N→ℂ}{i:Fin N}:
    i∈repeatedLabels x↔∃j:Fin N,i≠j∧x i=x j:=by simp [repeatedLabels]

theorem repeated_cut_algebra (f:Fin N→Fin N→ℂ)(L U:Finset (Fin N))(k:ℂ)
    (X:∀i∈L,∑j:Fin N,f i j=k)
    (Y:∀j∈U,∑i:Fin N,f i j=-k):
    (L.card+U.card:ℕ)*k=
      (∑i∈L,∑j∈univ\U,f i j)-(∑j∈U,∑i∈univ\L,f i j):=by
  have SX:(∑i∈L,∑j:Fin N,f i j)=(L.card:ℂ)*k:=by
    rw [show (∑i∈L,∑j:Fin N,f i j)=∑i∈L,k from sum_congr rfl X]
    simp
  have SY:(∑j∈U,∑i:Fin N,f i j)=-(U.card:ℂ)*k:=by
    rw [show (∑j∈U,∑i:Fin N,f i j)=∑j∈U,-k from sum_congr rfl Y]
    simp
  have PX:(∑i∈L,∑j:Fin N,f i j)=
      (∑i∈L,∑j∈U,f i j)+(∑i∈L,∑j∈univ\U,f i j):=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [add_comm,sum_sdiff (subset_univ U)]
  have PY:(∑j∈U,∑i:Fin N,f i j)=
      (∑j∈U,∑i∈L,f i j)+(∑j∈U,∑i∈univ\L,f i j):=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [add_comm,sum_sdiff (subset_univ L)]
  have C:(∑i∈L,∑j∈U,f i j)=(∑j∈U,∑i∈L,f i j):=sum_comm
  rw [PX,C] at SX
  rw [PY] at SY
  push_cast
  linear_combination SY-SX

theorem actual_repeated_labels_cut_identity
    {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    let L:=repeatedLabels (lowerTuple z)
    let U:=repeatedLabels (upperTuple z)
    let f:=fun i j=>tangentEdge Y (upperTuple z j/lowerTuple z i)
    (L.card+U.card:ℕ)*(k:ℂ)=
      (∑i∈L,∑j∈univ\U,f i j)-(∑j∈U,∑i∈univ\L,f i j):=by
  dsimp only
  apply repeated_cut_algebra
  · intro i hi
    obtain ⟨j,ne,E⟩:=mem_repeatedLabels.mp hi
    exact (lower_repeated_root_true_log_condition ny B z R Q ne E).symm
  · intro j hj
    obtain ⟨i,ne,E⟩:=mem_repeatedLabels.mp hj
    have T:=upper_repeated_root_true_log_condition ny B z R Q ne E
    linear_combination T

theorem actual_repeated_cut_radial_pressure
    {k:ℕ}{τ:ℂ}{Y:Flavors}(UY:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {δ:ℝ}(dp:0<δ)
    (G:∀i j a,δ≤‖1-normalizedLetter Y (upperTuple z j/lowerTuple z i) a‖):
    let L:=repeatedLabels (lowerTuple z)
    let U:=repeatedLabels (upperTuple z)
    let d:=fun i j=>|1-‖upperTuple z j/lowerTuple z i‖^2|
    ((L.card+U.card:ℕ):ℝ)*(k:ℝ)*δ^2/2≤
      (∑i∈L,∑j∈univ\U,d i j)+(∑j∈U,∑i∈univ\L,d i j):=by
  dsimp only
  let L:=repeatedLabels (lowerTuple z)
  let U:=repeatedLabels (upperTuple z)
  let f:=fun i j=>tangentEdge Y (upperTuple z j/lowerTuple z i)
  let d:=fun i j=>|1-‖upperTuple z j/lowerTuple z i‖^2|
  let A:=∑i∈L,∑j∈univ\U,d i j
  let C:=∑j∈U,∑i∈univ\L,d i j
  have E:=congrArg Complex.re (actual_repeated_labels_cut_identity ny B z R Q)
  change ((↑(L.card+U.card:ℕ):ℂ)*(k:ℂ)).re=
    ((∑i∈L,∑j∈univ\U,f i j)-(∑j∈U,∑i∈univ\L,f i j)).re at E
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,
    Complex.sub_re,Complex.re_sum] at E
  have A0:0≤A:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>abs_nonneg _))
  have C0:0≤C:=sum_nonneg (fun j _=>sum_nonneg (fun i _=>abs_nonneg _))
  have U0:∀i j,|(f i j).re|≤(2/δ^2)*d i j:=by
    intro i j
    rw [div_mul_eq_mul_div]
    exact actual_edge_real_radial_bound Y _ UY ny (R.2.2 i j) dp (G i j)
  have Lb:(∑i∈L,∑j∈univ\U,(f i j).re)≤(2/δ^2)*A:=by
    unfold A
    simp_rw [mul_sum]
    exact sum_le_sum (fun i _=>sum_le_sum (fun j _=>(le_abs_self _).trans (U0 i j)))
  have Ub:-(∑j∈U,∑i∈univ\L,(f i j).re)≤(2/δ^2)*C:=by
    rw [←sum_neg_distrib]
    simp_rw [←sum_neg_distrib]
    unfold C
    simp_rw [mul_sum]
    exact sum_le_sum (fun j _=>sum_le_sum (fun i _=>(neg_le_abs _).trans (U0 i j)))
  have H:((L.card+U.card:ℕ):ℝ)*(k:ℝ)≤(2/δ^2)*(A+C):=by
    rw [E,mul_add]
    linarith [Lb,Ub]
  have V:=mul_le_mul_of_nonneg_right H (show 0≤δ^2/2 by positivity)
  change ((L.card+U.card:ℕ):ℝ)*(k:ℝ)*δ^2/2≤A+C
  convert V using 1 <;>field_simp [ne_of_gt dp] <;>ring

theorem repeated_cut_uniform_radial_collar_bound
    {k:ℕ}{τ:ℂ}{Y:Flavors}(UY:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0)
    {δ ε:ℝ}(dp:0<δ)
    (G:∀i j a,δ≤‖1-normalizedLetter Y (upperTuple z j/lowerTuple z i) a‖)
    (A:∀i j,|1-‖upperTuple z j/lowerTuple z i‖^2|≤ε):
    let L:=repeatedLabels (lowerTuple z)
    let U:=repeatedLabels (upperTuple z)
    ((L.card+U.card:ℕ):ℝ)*(k:ℝ)*δ^2/2≤
      ((L.card:ℝ)*((N-U.card:ℕ):ℝ)+(U.card:ℝ)*((N-L.card:ℕ):ℝ))*ε:=by
  dsimp only
  let L:=repeatedLabels (lowerTuple z)
  let U:=repeatedLabels (upperTuple z)
  have H:=actual_repeated_cut_radial_pressure UY ny B z R Q dp G
  have LC:(univ\L:Finset (Fin N)).card=N-L.card:=by
    rw [card_sdiff_of_subset (subset_univ L),card_univ,Fintype.card_fin]
  have UC:(univ\U:Finset (Fin N)).card=N-U.card:=by
    rw [card_sdiff_of_subset (subset_univ U),card_univ,Fintype.card_fin]
  have P:(∑i∈L,∑j∈univ\U,|1-‖upperTuple z j/lowerTuple z i‖^2|)≤
      (L.card:ℝ)*((N-U.card:ℕ):ℝ)*ε:=by
    calc
      _≤∑i∈L,∑j∈univ\U,ε:=sum_le_sum (fun i _=>sum_le_sum (fun j _=>A i j))
      _=_:=by simp [UC,mul_assoc]
  have T:(∑j∈U,∑i∈univ\L,|1-‖upperTuple z j/lowerTuple z i‖^2|)≤
      (U.card:ℝ)*((N-L.card:ℕ):ℝ)*ε:=by
    calc
      _≤∑j∈U,∑i∈univ\L,ε:=sum_le_sum (fun j _=>sum_le_sum (fun i _=>A i j))
      _=_:=by simp [LC,mul_assoc]
  exact H.trans (by rw [add_mul];exact add_le_add P T)

#print axioms repeated_cut_uniform_radial_collar_bound
#print axioms actual_repeated_labels_cut_identity
#print axioms actual_repeated_cut_radial_pressure
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
