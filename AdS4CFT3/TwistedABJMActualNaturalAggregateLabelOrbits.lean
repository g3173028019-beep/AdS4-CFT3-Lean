import AdS4CFT3.TwistedABJMActualNaturalAggregateInjectivity
import AdS4CFT3.TwistedABJMActualPrincipalOrbitSubsetCount

/-! # Exact physical label orbit classification on the enlarged split strip

Independent node permutations and common logarithmic shifts
transport the actual aggregate Bethe rows with their true
CS shift. Conversely a physical Weyl+center equivalence of
two actual natural-strip lifts forces equality of every
shifted relative log: its phase interval is shorter than
2π. The two lifts consequently differ by one common shift
after permutations, not independent hidden windings. Thus
the unordered two integer label multisets, modulo one common
integer translation, exactly classify genuine physical
Weyl/center orbits within this enlarged strip.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_split_weyl_pair(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))(w:CoeffPoint N)(i j:Fin N):
    actualSplitShiftedPair θ (actualPrincipalWeylRelabel σ π w) i j=
      actualSplitShiftedPair θ w (σ i) (π j):=rfl

theorem actual_split_shift_pair(θ:Fin 4→ℝ)(w:CoeffPoint N)(d:ℂ)(i j:Fin N):
    actualSplitShiftedPair θ (actualPrincipalCommonShift w d) i j=actualSplitShiftedPair θ w i j:=by
  unfold actualSplitShiftedPair actualPrincipalCommonShift
  ring

theorem actual_split_shift_strip(θ:Fin 4→ℝ)(w:CoeffPoint N)(d:ℂ)(S:actualSplitCartanStrip θ w):
    actualSplitCartanStrip θ (actualPrincipalCommonShift w d):=by
  intro i j;rw [actual_split_shift_pair];exact S i j

theorem actual_split_weyl_strip(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))(w:CoeffPoint N)
    (S:actualSplitCartanStrip θ w):actualSplitCartanStrip θ (actualPrincipalWeylRelabel σ π w):=by
  intro i j;rw [actual_split_weyl_pair];exact S _ _

theorem actual_split_weyl_rows(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))(w:CoeffPoint N)
    (u:CoeffIndex N):
    actualSplitCartanRows k η θ (actualPrincipalWeylRelabel σ π w) u=
      (match u with
      | .inl i=>actualSplitCartanRows k η θ w (.inl (σ i))
      | .inr j=>actualSplitCartanRows k η θ w (.inr (π j))) :=by
  cases u with
  | inl i=>
    change (k:ℂ)*w (.inl (σ i))+(∑j:Fin N,actualSplitCartanEdges θ w (σ i) (π j))=
      (k:ℂ)*w (.inl (σ i))+(∑j:Fin N,actualSplitCartanEdges θ w (σ i) j)
    rw [Equiv.sum_comp π]
  | inr j=>
    change η+((k:ℂ)*w (.inr (π j))+(∑i:Fin N,actualSplitCartanEdges θ w (σ i) (π j)))=
      η+((k:ℂ)*w (.inr (π j))+(∑i:Fin N,actualSplitCartanEdges θ w i (π j)))
    rw [Equiv.sum_comp σ (fun i => actualSplitCartanEdges θ w i (π j))]

theorem actual_split_shift_rows(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)(d:ℂ)(u:CoeffIndex N):
    actualSplitCartanRows k η θ (actualPrincipalCommonShift w d) u=actualSplitCartanRows k η θ w u+(k:ℂ)*d:=by
  cases u <;>
    simp only [actualSplitCartanRows,Sum.elim_inl,Sum.elim_inr,actualLowerUnwrappedBetheRow,
      actualUpperUnwrappedBetheRow,lowerTuple,upperTuple,actualPrincipalCommonShift,actualSplitCartanEdges]
  all_goals simp_rw [actual_split_shift_pair]
  all_goals ring

theorem actual_split_weyl_label(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(σ π:Equiv.Perm (Fin N))(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(L:actualSplitIntegerLabel k η θ w n):
    actualSplitIntegerLabel k η θ (actualPrincipalWeylRelabel σ π w) (actualPrincipalWeylLabel σ π n):=by
  intro u
  cases u with
  | inl i=>rw [actual_split_weyl_rows];exact L _
  | inr j=>rw [actual_split_weyl_rows];exact L _

theorem actual_split_center_label(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (n:CoeffIndex N→ℤ)(r:ℤ)(L:actualSplitIntegerLabel k η θ w n):
    actualSplitIntegerLabel k η θ (actualPrincipalCommonShift w (actualPrincipalLabelShift k r))
      (fun u=>n u+r):=by
  intro u
  rw [actual_split_shift_rows,actual_principal_label_shift_level hk r,L u]
  push_cast
  ring

theorem actual_split_labels_imply_physical_center(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)(η:ℂ)
    {u v:CoeffPoint N}{nu nv:CoeffIndex N→ℤ}(U:actualSplitCartanStrip θ u)(V:actualSplitCartanStrip θ v)
    (LU:actualSplitIntegerLabel k η θ u nu)(LV:actualSplitIntegerLabel k η θ v nv)
    (σ π:Equiv.Perm (Fin N))(r:ℤ)(L:∀x,nv x=actualPrincipalWeylLabel σ π nu x+r):
    actualPrincipalActiveWeylCenterRelated k (actualExpCartanLogPoint v) (actualExpCartanLogPoint u):=by
  let w:=actualPrincipalCommonShift (actualPrincipalWeylRelabel σ π u) (actualPrincipalLabelShift k r)
  have W:actualSplitCartanStrip θ w:=actual_split_shift_strip θ _ _ (actual_split_weyl_strip θ σ π u U)
  have K:actualSplitIntegerLabel k η θ w nv:=by
    have A:=actual_split_center_label hk η θ (actualPrincipalWeylRelabel σ π u)
      (actualPrincipalWeylLabel σ π nu) r (actual_split_weyl_label k η θ σ π u nu LU)
    rw [show nv=(fun x=>actualPrincipalWeylLabel σ π nu x+r) from funext L]
    exact A
  have E:v=w:=actual_split_cartan_rows_injective θ P Bal hk η V W
    (funext fun x=>(LV x).trans (K x).symm)
  refine ⟨σ,π,Complex.exp (actualPrincipalLabelShift k r),actual_principal_label_shift_center hk r,?_,?_⟩
  · intro i;rw [E]
    change Complex.exp (u (.inl (σ i))+actualPrincipalLabelShift k r)=
      Complex.exp (actualPrincipalLabelShift k r)*Complex.exp (u (.inl (σ i)))
    rw [Complex.exp_add,mul_comm]
  · intro j;rw [E]
    change Complex.exp (u (.inr (π j))+actualPrincipalLabelShift k r)=
      Complex.exp (actualPrincipalLabelShift k r)*Complex.exp (u (.inr (π j)))
    rw [Complex.exp_add,mul_comm]

theorem actual_split_physical_center_has_common_shift(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)(i0:Fin N){u v:CoeffPoint N}
    (U:actualSplitCartanStrip θ u)(V:actualSplitCartanStrip θ v)
    (C:actualPrincipalActiveWeylCenterRelated k (actualExpCartanLogPoint v) (actualExpCartanLogPoint u)):
    ∃σ π:Equiv.Perm (Fin N),∃d:ℂ,∃r:ℤ,(k:ℂ)*d=(r:ℂ)*(2*(Real.pi:ℂ)*I)∧
      v=actualPrincipalCommonShift (actualPrincipalWeylRelabel σ π u) d:=by
  obtain ⟨σ,π,e,E,L,Q⟩:=C
  have ne:e≠0:=fun H=>by rw [H,zero_pow hk.ne'] at E;exact zero_ne_one E
  have W(i j:Fin N):actualSplitShiftedPair θ v i j=actualSplitShiftedPair θ u (σ i) (π j):=by
    have P':=(actual_split_centered_parameters θ P Bal).1
    have S:=V i j
    have T:=U (σ i) (π j)
    apply Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (by linarith [S.1,P'.2.2.2,Real.pi_pos]) (by linarith [S.2,P'.2.1,Real.pi_pos])
      (by linarith [T.1,P'.2.2.2,Real.pi_pos]) (by linarith [T.2,P'.2.1,Real.pi_pos])
    have A:Complex.exp (v (.inl i))=e*Complex.exp (u (.inl (σ i))) :=L i
    have B:Complex.exp (v (.inr j))=e*Complex.exp (u (.inr (π j))) :=Q j
    unfold actualSplitShiftedPair
    rw [Complex.exp_sub,Complex.exp_sub,Complex.exp_sub,Complex.exp_sub,A,B,mul_div_mul_left _ _ ne]
  let d:=v (.inl i0)-u (.inl (σ i0))
  have J(j:Fin N):v (.inr j)-u (.inr (π j))=d:=by
    have A:=W i0 j
    unfold actualSplitShiftedPair at A
    unfold d
    linear_combination A
  have I(i:Fin N):v (.inl i)-u (.inl (σ i))=d:=by
    have A:=W i i0
    unfold actualSplitShiftedPair at A
    linear_combination (J i0)-A
  have de:Complex.exp d=e:=by
    unfold d
    have A:Complex.exp (v (.inl i0))=e*Complex.exp (u (.inl (σ i0))):=L i0
    rw [Complex.exp_sub,A,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]
  have H:Complex.exp ((k:ℂ)*d)=1:=by rw [Complex.exp_natCast_mul,de,E]
  obtain ⟨r,R⟩:=Complex.exp_eq_one_iff.mp H
  refine ⟨σ,π,d,r,R,?_⟩
  funext x
  cases x with
  | inl i=>change v (.inl i)=u (.inl (σ i))+d;linear_combination I i
  | inr j=>change v (.inr j)=u (.inr (π j))+d;linear_combination J j

theorem actual_split_label_orbit_iff(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(hk:0<k)(η:ℂ)(i0:Fin N)
    {u v:CoeffPoint N}{nu nv:CoeffIndex N→ℤ}(U:actualSplitCartanStrip θ u)(V:actualSplitCartanStrip θ v)
    (LU:actualSplitIntegerLabel k η θ u nu)(LV:actualSplitIntegerLabel k η θ v nv):
    actualPrincipalActiveWeylCenterRelated k (actualExpCartanLogPoint v) (actualExpCartanLogPoint u)↔
      ∃σ π:Equiv.Perm (Fin N),∃r:ℤ,∀x,nv x=actualPrincipalWeylLabel σ π nu x+r:=by
  constructor
  · intro H
    obtain ⟨σ,π,d,r,R,E⟩:=actual_split_physical_center_has_common_shift θ P Bal hk i0 U V H
    refine ⟨σ,π,r,?_⟩
    intro x
    have Q:=LV x
    rw [E,actual_split_shift_rows,R] at Q
    have L:=actual_split_weyl_label k η θ σ π u nu LU x
    rw [L,←add_mul] at Q
    have A:((nv x:ℤ):ℂ)=((actualPrincipalWeylLabel σ π nu x:ℤ):ℂ)+(r:ℂ):=
      mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) Q.symm
    exact_mod_cast A
  · rintro ⟨σ,π,r,L⟩
    exact actual_split_labels_imply_physical_center θ P Bal hk η U V LU LV σ π r L

#print axioms actual_split_label_orbit_iff
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
