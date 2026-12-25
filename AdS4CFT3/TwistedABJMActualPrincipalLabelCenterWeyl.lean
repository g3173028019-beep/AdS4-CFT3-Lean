import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity
/-! # Exact Weyl and center classes of the strict actual Bethe labels

The true principal log map transforms equivariantly under independent
lower/upper Weyl permutations. A common logarithmic shift adds k times
the shift to every original row, leaving all pair letters unchanged.
Consequently two strict-strip physical configurations whose full
integer labels differ by independent node permutations and a common
integer shift are related by physical Weyl relabelling and a common
k-th-root rotation. This is an orbit-uniqueness mechanism within
the strict principal strip; other strips and the existence of labels
are not classified by it.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

def actualPrincipalWeylRelabel(σ π:Equiv.Perm (Fin N))(w:CoeffPoint N):CoeffPoint N:=
  Sum.elim (fun i=>w (.inl (σ i))) (fun j=>w (.inr (π j)))

def actualPrincipalCommonShift(w:CoeffPoint N)(d:ℂ):CoeffPoint N:=fun u=>w u+d

def actualPrincipalWeylLabel(σ π:Equiv.Perm (Fin N))(n:CoeffIndex N→ℤ):CoeffIndex N→ℤ:=
  Sum.elim (fun i=>n (.inl (σ i))) (fun j=>n (.inr (π j)))

theorem actual_principal_weyl_pair(σ π:Equiv.Perm (Fin N))(w:CoeffPoint N)(i j:Fin N):
    actualPrincipalPairDifference (actualPrincipalWeylRelabel σ π w) i j=
      actualPrincipalPairDifference w (σ i) (π j):=rfl

theorem actual_principal_common_shift_pair(w:CoeffPoint N)(d:ℂ)(i j:Fin N):
    actualPrincipalPairDifference (actualPrincipalCommonShift w d) i j=actualPrincipalPairDifference w i j:=by
  unfold actualPrincipalPairDifference actualPrincipalCommonShift
  ring

theorem actual_principal_weyl_preserves_strip(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))(w:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ w):
    actualPrincipalCartanStrip θ (actualPrincipalWeylRelabel σ π w):=by
  intro i j
  rw [actual_principal_weyl_pair]
  exact H _ _

theorem actual_principal_shift_preserves_strip(θ:Fin 4→ℝ)(w:CoeffPoint N)(d:ℂ)
    (H:actualPrincipalCartanStrip θ w):
    actualPrincipalCartanStrip θ (actualPrincipalCommonShift w d):=by
  intro i j
  rw [actual_principal_common_shift_pair]
  exact H _ _

theorem actual_principal_weyl_log_lower(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))
    (w:CoeffPoint N)(i:Fin N):
    actualPrincipalCartanLogRows k η θ (actualPrincipalWeylRelabel σ π w) (.inl i)=
      actualPrincipalCartanLogRows k η θ w (.inl (σ i)):=by
  change (k:ℂ)*w (.inl (σ i))+
    (∑j:Fin N,actualPrincipalLogEdge θ (actualPrincipalPairDifference w (σ i) (π j)))=
    (k:ℂ)*w (.inl (σ i))+(∑j:Fin N,actualPrincipalLogEdge θ (actualPrincipalPairDifference w (σ i) j))
  rw [Equiv.sum_comp π (fun j=>actualPrincipalLogEdge θ (actualPrincipalPairDifference w (σ i) j))]

theorem actual_principal_weyl_log_upper(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))
    (w:CoeffPoint N)(j:Fin N):
    actualPrincipalCartanLogRows k η θ (actualPrincipalWeylRelabel σ π w) (.inr j)=
      actualPrincipalCartanLogRows k η θ w (.inr (π j)):=by
  change η+((k:ℂ)*w (.inr (π j))+
    (∑i:Fin N,actualPrincipalLogEdge θ (actualPrincipalPairDifference w (σ i) (π j))))=
    η+((k:ℂ)*w (.inr (π j))+(∑i:Fin N,actualPrincipalLogEdge θ (actualPrincipalPairDifference w i (π j))))
  rw [Equiv.sum_comp σ (fun i=>actualPrincipalLogEdge θ (actualPrincipalPairDifference w i (π j)))]

theorem actual_principal_shift_log_rows(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)(d:ℂ)(u:CoeffIndex N):
    actualPrincipalCartanLogRows k η θ (actualPrincipalCommonShift w d) u=
      actualPrincipalCartanLogRows k η θ w u+(k:ℂ)*d:=by
  cases u <;>
    simp only [actualPrincipalCartanLogRows,Sum.elim_inl,Sum.elim_inr,actualLowerUnwrappedBetheRow,
      actualUpperUnwrappedBetheRow,lowerTuple,upperTuple,actualPrincipalCommonShift,actualPrincipalCartanLogEdges]
  all_goals simp_rw [actual_principal_common_shift_pair]
  all_goals ring

theorem actual_principal_weyl_label_transport(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))
    (w:CoeffPoint N)(n:CoeffIndex N→ℤ)(H:actualPrincipalIntegerLabel k η θ w n):
    actualPrincipalIntegerLabel k η θ (actualPrincipalWeylRelabel σ π w) (actualPrincipalWeylLabel σ π n):=by
  intro u
  cases u with
  | inl i=>rw [actual_principal_weyl_log_lower];exact H _
  | inr j=>rw [actual_principal_weyl_log_upper];exact H _

def actualPrincipalLabelShift(k:ℕ)(r:ℤ):ℂ:=(r:ℂ)*(2*(Real.pi:ℂ)*I)/k

theorem actual_principal_label_shift_level(hk:0<k)(r:ℤ):
    (k:ℂ)*actualPrincipalLabelShift k r=(r:ℂ)*(2*(Real.pi:ℂ)*I):=by
  unfold actualPrincipalLabelShift
  have K:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  field_simp [K] <;>ring

theorem actual_principal_label_shift_center(hk:0<k)(r:ℤ):
    (Complex.exp (actualPrincipalLabelShift k r))^k=1:=by
  rw [←Complex.exp_natCast_mul,actual_principal_label_shift_level hk r]
  exact Complex.exp_eq_one_iff.mpr ⟨r,rfl⟩

theorem actual_principal_integer_shift_transport(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (w:CoeffPoint N)(n:CoeffIndex N→ℤ)(r:ℤ)(H:actualPrincipalIntegerLabel k η θ w n):
    actualPrincipalIntegerLabel k η θ (actualPrincipalCommonShift w (actualPrincipalLabelShift k r))
      (fun u=>n u+r):=by
  intro u
  rw [actual_principal_shift_log_rows,actual_principal_label_shift_level hk r,H u]
  push_cast
  ring

theorem actual_principal_label_orbit_injective(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    {a b:CoeffPoint N}{na nb:CoeffIndex N→ℤ}
    (A:actualPrincipalCartanStrip θ a)(B:actualPrincipalCartanStrip θ b)
    (LA:actualPrincipalIntegerLabel k η θ a na)(LB:actualPrincipalIntegerLabel k η θ b nb)
    (σ π:Equiv.Perm (Fin N))(r:ℤ)
    (L:∀u,nb u=actualPrincipalWeylLabel σ π na u+r):
    b=actualPrincipalCommonShift (actualPrincipalWeylRelabel σ π a) (actualPrincipalLabelShift k r):=by
  let v:=actualPrincipalCommonShift (actualPrincipalWeylRelabel σ π a) (actualPrincipalLabelShift k r)
  have V:actualPrincipalCartanStrip θ v:=
    actual_principal_shift_preserves_strip θ _ _ (actual_principal_weyl_preserves_strip θ σ π a A)
  have LV:actualPrincipalIntegerLabel k η θ v nb:=by
    have H:=actual_principal_integer_shift_transport hk η θ (actualPrincipalWeylRelabel σ π a)
      (actualPrincipalWeylLabel σ π na) r (actual_principal_weyl_label_transport k η θ σ π a na LA)
    rw [show nb=(fun u=>actualPrincipalWeylLabel σ π na u+r) from funext L]
    exact H
  exact actual_principal_fixed_integer_unique hk η θ B V LB LV

theorem actual_principal_label_orbit_physical_center(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    {a b:CoeffPoint N}{na nb:CoeffIndex N→ℤ}
    (A:actualPrincipalCartanStrip θ a)(B:actualPrincipalCartanStrip θ b)
    (LA:actualPrincipalIntegerLabel k η θ a na)(LB:actualPrincipalIntegerLabel k η θ b nb)
    (σ π:Equiv.Perm (Fin N))(r:ℤ)
    (L:∀u,nb u=actualPrincipalWeylLabel σ π na u+r):
    ∃e:ℂ,e^k=1∧
      (∀i,actualExpCartanLogPoint b (.inl i)=e*actualExpCartanLogPoint a (.inl (σ i)))∧
      (∀j,actualExpCartanLogPoint b (.inr j)=e*actualExpCartanLogPoint a (.inr (π j))):=by
  have E:=actual_principal_label_orbit_injective hk η θ A B LA LB σ π r L
  refine ⟨Complex.exp (actualPrincipalLabelShift k r),actual_principal_label_shift_center hk r,?_,?_⟩
  · intro i
    rw [E]
    change Complex.exp (a (.inl (σ i))+actualPrincipalLabelShift k r)=
      Complex.exp (actualPrincipalLabelShift k r)*Complex.exp (a (.inl (σ i)))
    rw [Complex.exp_add,mul_comm]
  · intro j
    rw [E]
    change Complex.exp (a (.inr (π j))+actualPrincipalLabelShift k r)=
      Complex.exp (actualPrincipalLabelShift k r)*Complex.exp (a (.inr (π j)))
    rw [Complex.exp_add,mul_comm]

#print axioms actual_principal_label_orbit_physical_center
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
