import AdS4CFT3.TwistedABJMActualSplitSelectedAnalyticPath

/-! # Canonical triangular labels force literal paired original logs

At τ=1 their anti-label vector equals the original vector
plus the single integer 1 with no Weyl permutation. True
global fixed-label injection thus fixes the exact compensated
anti-exchange of the canonical selected root in log
coordinates: w_U=conj w_L−2πi/k. This follows from the
actual labels, and is independent of the particular
variational construction of the selected root.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex
variable {N k:ℕ}

theorem actual_split_selected_triangular_literal_pair(hk:0<k)(hN:0<N)(θ:Fin 4→ℝ)
    (P:actualSplitPhysicalAngles θ):
    let w:=actualSplitSelectedLog hk hN θ
    let d:=conj (actualPrincipalLabelShift k 1)
    d.re=0∧(Complex.exp d)^k=1∧∀i,w (.inr i)=conj (w (.inl i))+d:=by
  dsimp only
  let w:=actualSplitSelectedLog hk hN θ
  let e:=actualPrincipalLabelShift k 1
  let n:=actualTriangularPhaseLabels N
  obtain ⟨S,L,V⟩:=actual_split_selected_log_spec hk hN θ P
  have E:actualSplitAntiLabel n=(fun u=>n u+1):=by
    funext u
    cases u with
    | inl i=>change -(N:ℤ)-(-(i.val:ℤ)-1)=(i.val:ℤ)-(N:ℤ)+1;ring
    | inr j=>change -(N:ℤ)-((j.val:ℤ)-(N:ℤ))=-(j.val:ℤ)-1+1;ring
  have C:actualSplitIntegerLabel k 0 θ (actualSplitAntiLog w) (fun u=>n u+1):=by
    rw [←E]
    exact actual_split_anti_label_transport θ P.1 P.2 w S n L
  have D:actualSplitIntegerLabel k 0 θ (actualPrincipalCommonShift w e) (fun u=>n u+1):=
    actual_split_center_label hk 0 θ w n 1 L
  have U:actualSplitAntiLog w=actualPrincipalCommonShift w e:=
    actual_split_cartan_rows_injective θ P.1 P.2 hk 0 (actual_split_anti_strip θ w S)
      (actual_split_shift_strip θ w e S) (funext fun u=>(C u).trans (D u).symm)
  have R:e.re=0:=by
    have H:=actual_principal_label_shift_level hk 1
    change (k:ℂ)*e=(1:ℂ)*(2*(Real.pi:ℂ)*I) at H
    have J:=congrArg Complex.re H
    simp only [Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_add,sub_zero] at J
    norm_num at J
    exact J.resolve_left hk.ne'
  refine ⟨by simpa only [Complex.conj_re] using R,?_,?_⟩
  · have J:(Complex.exp e)^k=1:=actual_principal_label_shift_center hk 1
    rw [Complex.exp_conj,←map_pow,J,map_one]
  · intro i
    have J:=congrFun U (.inl i)
    change conj (w (.inr i))=w (.inl i)+e at J
    have K:=congrArg conj J
    simpa only [Complex.conj_conj,map_add] using K

#print axioms actual_split_selected_triangular_literal_pair
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
