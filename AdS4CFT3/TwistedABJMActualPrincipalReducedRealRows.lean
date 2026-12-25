import AdS4CFT3.TwistedABJMActualPrincipalAdditiveCLM
import AdS4CFT3.TwistedABJMActualPrincipalLabelCenterWeyl
import AdS4CFT3.TwistedABJMActualPrincipalVacuumActivity
/-! # Remaining physical angular stationarity after exact phase balance

For two strict-principal configurations satisfying all imaginary
rows at the same true integer labels, the difference of the
remaining real row vectors paired against the angular difference
has exactly the negative actual secant dissipative energy. With
a common real radial gauge the inequality is strict off equality.

The angular feasibility hyperplane has tangent
sum lower h = sum upper h. If the actual signed real residual
annihilates every such tangent, all real residual rows have the
same scalar value. A common real radial translation cancels it
at positive physical level k and preserves every phase equation
and original regular divisor. Thus the genuinely remaining
finite-dimensional angular stationarity, after solving phase
capacities, is precisely sufficient for a full physical Bethe root.
No unproved existence of this angular stationary point is assumed.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Matrix
variable {N k:ℕ}

def actualPrincipalAngularTangent(h:CoeffIndex N→ℝ):Prop:=
  (∑i:Fin N,h (.inl i))=(∑j:Fin N,h (.inr j))

def actualPrincipalSignedRealAnglePairing(r h:CoeffIndex N→ℝ):ℝ:=
  (∑i:Fin N,h (.inl i)*r (.inl i))-(∑j:Fin N,h (.inr j)*r (.inr j))

theorem actual_phase_balanced_additive_difference_secant(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (a b:CoeffPoint N)(A:actualPrincipalCartanStrip θ a)(B:actualPrincipalCartanStrip θ b):
    actualPrincipalAdditiveResidual k η θ n b-actualPrincipalAdditiveResidual k η θ n a=
      (edgeJacobian (k:ℂ) (actualPrincipalCartanSecant θ a b)).mulVec (b-a):=by
  unfold actualPrincipalAdditiveResidual
  rw [show actualPrincipalCartanLogRows k η θ b-(fun u=>(n u:ℂ)*(2*(Real.pi:ℂ)*I))-
      (actualPrincipalCartanLogRows k η θ a-fun u=>(n u:ℂ)*(2*(Real.pi:ℂ)*I))=
      actualPrincipalCartanLogRows k η θ b-actualPrincipalCartanLogRows k η θ a by abel]
  exact actual_principal_cartan_finite_secant k η θ a b A B

theorem actual_principal_reduced_real_angle_work(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (a b:CoeffPoint N)(A:actualPrincipalCartanStrip θ a)(B:actualPrincipalCartanStrip θ b)
    (LA:∀u,(actualPrincipalAdditiveResidual k η θ n a u).im=0)
    (LB:∀u,(actualPrincipalAdditiveResidual k η θ n b u).im=0):
    actualPrincipalSignedRealAnglePairing
      (fun u=>(actualPrincipalAdditiveResidual k η θ n b u).re-(actualPrincipalAdditiveResidual k η θ n a u).re)
      (fun u=>(b u).im-(a u).im)=
      -actualAbstractEdgeEnergy (actualPrincipalCartanSecant θ a b) (b-a):=by
  let d:=b-a
  let g:=actualPrincipalCartanSecant θ a b
  let r:=actualPrincipalAdditiveResidual k η θ n b-actualPrincipalAdditiveResidual k η θ n a
  have E:r=(edgeJacobian (k:ℂ) g).mulVec d:=actual_phase_balanced_additive_difference_secant k η θ n a b A B
  have J(u:CoeffIndex N):(r u).im=0:=by
    change (actualPrincipalAdditiveResidual k η θ n b u-actualPrincipalAdditiveResidual k η θ n a u).im=0
    rw [Complex.sub_im,LA u,LB u,sub_self]
  have C (u:CoeffIndex N):(conj (d u)*(r u)).im= -(d u).im*(r u).re:=by
    rw [Complex.mul_im,conj_re,conj_im,J,mul_zero,zero_add]
  have H:=actual_generic_signed_edge_energy k g d
  rw [←E] at H
  simp_rw [C,neg_mul,Finset.sum_neg_distrib] at H
  have V:(∑i:Fin N,(d (.inl i)).im*(r (.inl i)).re)-
    (∑j:Fin N,(d (.inr j)).im*(r (.inr j)).re)= -actualAbstractEdgeEnergy g d:=by linarith
  simpa only [actualPrincipalSignedRealAnglePairing,d,r,Pi.sub_apply,Complex.sub_im,Complex.sub_re] using V

theorem actual_principal_reduced_real_angle_strict(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (a b:CoeffPoint N)(i0:Fin N)(A:actualPrincipalCartanStrip θ a)(B:actualPrincipalCartanStrip θ b)
    (LA:∀u,(actualPrincipalAdditiveResidual k η θ n a u).im=0)
    (LB:∀u,(actualPrincipalAdditiveResidual k η θ n b u).im=0)
    (G:(a (.inl i0)).re=(b (.inl i0)).re)(ne:a≠b):
    actualPrincipalSignedRealAnglePairing
      (fun u=>(actualPrincipalAdditiveResidual k η θ n b u).re-(actualPrincipalAdditiveResidual k η θ n a u).re)
      (fun u=>(b u).im-(a u).im)<0:=by
  let d:=b-a
  let g:=actualPrincipalCartanSecant θ a b
  let e(i j:Fin N):ℝ:= -(g i j).im*‖d (.inr j)-d (.inl i)‖^2
  have P(i j:Fin N):0< -(g i j).im:=(actual_principal_log_secant_dissipative θ (A i j) (B i j)).2
  have EN(i j:Fin N):0≤e i j:=mul_nonneg (P i j).le (sq_nonneg _)
  have E0:0≤actualAbstractEdgeEnergy g d:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>EN i j))
  rw [actual_principal_reduced_real_angle_work k η θ n a b A B LA LB]
  change -actualAbstractEdgeEnergy g d<0
  apply neg_neg_of_pos
  by_contra! Q
  have EZ:actualAbstractEdgeEnergy g d=0:=le_antisymm Q E0
  have H(i j:Fin N):d (.inr j)=d (.inl i):=by
    have E:e i j≤0:=by
      calc
        _≤∑v:Fin N,e i v:=single_le_sum (fun v _=>EN i v) (mem_univ j)
        _≤actualAbstractEdgeEnergy g d:=single_le_sum (fun u _=>sum_nonneg fun v _=>EN u v) (mem_univ i)
        _=0:=EZ
    have Z:‖d (.inr j)-d (.inl i)‖^2≤0:=nonpos_of_mul_nonpos_right E (P i j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (d (.inr j)-d (.inl i))]))
  have K(u:CoeffIndex N):d u=d (.inl i0):=by
    cases u with
    | inl i=>exact (H i i0).symm.trans (H i0 i0)
    | inr j=>exact H i0 j
  have J:=congrFun (actual_phase_balanced_additive_difference_secant k η θ n a b A B) (.inl i0)
  rw [actual_generic_edge_lower_action] at J
  change actualPrincipalAdditiveResidual k η θ n b (.inl i0)-
      actualPrincipalAdditiveResidual k η θ n a (.inl i0)=(k:ℂ)*d (.inl i0)+
        ∑j:Fin N,g i0 j*(d (.inr j)-d (.inl i0)) at J
  have H0(j:Fin N):d (.inr j)-d (.inl i0)=0:=sub_eq_zero.mpr (H i0 j)
  rw [show (∑j:Fin N,g i0 j*(d (.inr j)-d (.inl i0)))=0 by simp_rw [H0,mul_zero,sum_const_zero],add_zero] at J
  have I:=congrArg Complex.im J
  simp only [Complex.sub_im,LA,LB,sub_self,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,mul_zero,zero_mul,add_zero] at I
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  have I0:(d (.inl i0)).im=0:=by rcases mul_eq_zero.mp I.symm with Z|Z;exact (k0.ne' Z).elim;exact Z
  have R0:(d (.inl i0)).re=0:=by change (b (.inl i0)-a (.inl i0)).re=0;rw [Complex.sub_re,←G,sub_self]
  have Z:d (.inl i0)=0:=Complex.ext (by simpa using R0) (by simpa using I0)
  apply ne
  funext u
  have D: b u-a u=0:=(K u).trans Z
  exact (sub_eq_zero.mp D).symm

def actualPrincipalCrossAngleTangent(i j:Fin N):CoeffIndex N→ℝ:=
  Sum.elim (fun a=>if a=i then 1 else 0) (fun b=>if b=j then 1 else 0)

theorem actual_principal_cross_angle_tangent(i j:Fin N):
    actualPrincipalAngularTangent (actualPrincipalCrossAngleTangent i j):=by
  unfold actualPrincipalAngularTangent actualPrincipalCrossAngleTangent
  simp

theorem actual_signed_real_angle_stationarity_common(i0:Fin N)(r:CoeffIndex N→ℝ)
    (H:∀h:CoeffIndex N→ℝ,actualPrincipalAngularTangent h→actualPrincipalSignedRealAnglePairing r h=0):
    ∀u,r u=r (.inl i0):=by
  have E(i j:Fin N):r (.inl i)=r (.inr j):=by
    have K:=H (actualPrincipalCrossAngleTangent i j) (actual_principal_cross_angle_tangent i j)
    unfold actualPrincipalSignedRealAnglePairing actualPrincipalCrossAngleTangent at K
    simp only [Sum.elim_inl,Sum.elim_inr,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at K
    exact sub_eq_zero.mp K
  intro u
  cases u with
  | inl i=>exact (E i i0).trans (E i0 i0).symm
  | inr j=>exact (E i0 j).symm

theorem actual_principal_phase_balanced_common_real_shift_root(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(w:CoeffPoint N)(i0:Fin N)(S:actualPrincipalCartanStrip θ w)
    (P:∀u,(actualPrincipalAdditiveResidual k η θ n w u).im=0)
    (H:∀h:CoeffIndex N→ℝ,actualPrincipalAngularTangent h→actualPrincipalSignedRealAnglePairing
      (fun u=>(actualPrincipalAdditiveResidual k η θ n w u).re) h=0):
    ∃v:CoeffPoint N,
      (∀u,(v u).im=(w u).im)∧actualPrincipalCartanStrip θ v∧
      actualPrincipalIntegerLabel k η θ v n∧
      solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
        (lowerTuple (actualExpCartanLogPoint v)) (upperTuple (actualExpCartanLogPoint v)):=by
  let r:ℝ:=(actualPrincipalAdditiveResidual k η θ n w (.inl i0)).re
  let d:ℂ:=(-r/(k:ℝ):ℝ)
  let v:=actualPrincipalCommonShift w d
  have D:(k:ℂ)*d= -(r:ℂ):=by
    have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
    have E:(k:ℝ)*(-r/(k:ℝ))= -r:=by field_simp [K] <;>ring
    unfold d
    exact_mod_cast E
  have S':actualPrincipalCartanStrip θ v:=actual_principal_shift_preserves_strip θ w d S
  have E(u:CoeffIndex N):actualPrincipalAdditiveResidual k η θ n w u=(r:ℂ):=
    Complex.ext (actual_signed_real_angle_stationarity_common i0 _ H u) (by simpa using P u)
  have L:actualPrincipalIntegerLabel k η θ v n:=by
    apply (actual_principal_additive_residual_zero_iff k η θ n v).mp
    funext u
    unfold actualPrincipalAdditiveResidual
    change actualPrincipalCartanLogRows k η θ v u-(n u:ℂ)*(2*(Real.pi:ℂ)*I)=0
    have K:=E u
    change actualPrincipalCartanLogRows k η θ w u-(n u:ℂ)*(2*(Real.pi:ℂ)*I)=(r:ℂ) at K
    rw [actual_principal_shift_log_rows k η θ w d u,D]
    linear_combination K
  exact ⟨v,fun u=>by simp [v,actualPrincipalCommonShift,d,Complex.add_im],S',L,
    (actual_principal_vacuum_iff_labels k η θ v S').mpr ⟨n,L⟩⟩

#print axioms actual_principal_reduced_real_angle_strict
#print axioms actual_principal_phase_balanced_common_real_shift_root
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
