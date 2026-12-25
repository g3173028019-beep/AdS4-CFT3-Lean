import AdS4CFT3.TwistedABJMActualSplitAllRankPositiveOrbit

/-! # Actual split physical source dependent log chart is continuous

The enlarged aggregate strip has moving endpoints depending
on the actual flavor angles, through continuous minima.
Its exact normalized logarithm has nonzero slit-plane
numerator and denominator in the natural strip. This gives
open persistence of the strict physical log chart and
continuity of all true integer-labelled original Bethe rows
under actual joint changes in flavor angles and Cartan logs.
It supplies the precise local label-preservation bridge for
complex source continuation, not an assumed regular branch.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}

@[fun_prop] theorem actual_split_angle_center_continuous:Continuous actualSplitAngleCenter:=by
  unfold actualSplitAngleCenter
  fun_prop

theorem actual_split_lower_angle_continuous:Continuous actualSplitLowerAngle:=by
  unfold actualSplitLowerAngle
  fun_prop

theorem actual_split_upper_angle_continuous:Continuous actualSplitUpperAngle:=by
  unfold actualSplitUpperAngle
  fun_prop

theorem actual_split_pair_dependent_continuousAt {θ:ℝ→Fin 4→ℝ}{w:ℝ→CoeffPoint N}{t:ℝ}
    (C:ContinuousAt θ t)(D:ContinuousAt w t)(i j:Fin N):
    ContinuousAt (fun r=>actualSplitShiftedPair (θ r) (w r) i j) t:=by
  unfold actualSplitShiftedPair
  have H:ContinuousAt (fun r=>actualSplitAngleCenter (θ r)) t:=actual_split_angle_center_continuous.continuousAt.comp C
  have W(u:CoeffIndex N):ContinuousAt (fun r=>w r u) t:=(continuous_apply u).continuousAt.comp D
  have U:ContinuousAt (fun r=>(actualSplitAngleCenter (θ r):ℂ)) t:=Complex.continuous_ofReal.continuousAt.comp H
  exact ((W (.inr j)).sub (W (.inl i))).sub (continuousAt_const.mul U)

theorem actual_split_strip_persists {θ:ℝ→Fin 4→ℝ}{w:ℝ→CoeffPoint N}{t:ℝ}
    (C:ContinuousAt θ t)(D:ContinuousAt w t)(S:actualSplitCartanStrip (θ t) (w t)):
    ∀ᶠr in 𝓝 t,actualSplitCartanStrip (θ r) (w r):=by
  unfold actualSplitCartanStrip
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have A:=actual_split_lower_angle_continuous.continuousAt.comp C
  have B:=actual_split_upper_angle_continuous.continuousAt.comp C
  have Q:=Complex.continuous_im.continuousAt.comp (actual_split_pair_dependent_continuousAt C D i j)
  exact ((B.neg.eventually_lt Q (S i j).1).and (Q.eventually_lt A (S i j).2))

theorem actual_split_natural_edge_dependent_continuousAt {a b:ℝ→ℝ}{s:ℝ→ℂ}{t:ℝ}
    (A:ContinuousAt a t)(B:ContinuousAt b t)(C:ContinuousAt s t)
    (P:actualSplitNaturalParameters (a t) (b t))(S:actualSplitNaturalStrip (a t) (b t) (s t)):
    ContinuousAt (fun r=>actualSplitNaturalLogEdge (a r) (b r) (s r)) t:=by
  have U:ContinuousAt (fun r=>actualSplitNaturalNumerator (b r) (s r)) t:=by
    unfold actualSplitNaturalNumerator
    fun_prop
  have V:ContinuousAt (fun r=>actualSplitNaturalDenominator (a r) (s r)) t:=by
    unfold actualSplitNaturalDenominator
    fun_prop
  have H:=continuousAt_clog (actual_split_natural_numerator_slit _ _ P _ S)
  have K:=continuousAt_clog (actual_split_natural_denominator_slit _ _ P _ S)
  unfold actualSplitNaturalLogEdge
  have H':ContinuousAt (fun r=>Complex.log (actualSplitNaturalNumerator (b r) (s r))) t:=ContinuousAt.comp' (f:=fun r:ℝ=>actualSplitNaturalNumerator (b r) (s r)) H U
  have K':ContinuousAt (fun r=>Complex.log (actualSplitNaturalDenominator (a r) (s r))) t:=ContinuousAt.comp' (f:=fun r:ℝ=>actualSplitNaturalDenominator (a r) (s r)) K V
  exact (H'.sub K').sub_const _

theorem actual_split_physical_rows_continuousAt {θ:ℝ→Fin 4→ℝ}{w:ℝ→CoeffPoint N}{t:ℝ}
    (C:ContinuousAt θ t)(D:ContinuousAt w t)
    (P:∀a,0<θ t a∧θ t a<Real.pi)(Bal:∑a:Fin 4,θ t a=2*Real.pi)
    (S:actualSplitCartanStrip (θ t) (w t))(η:ℂ)(u:CoeffIndex N):
    ContinuousAt (fun r=>actualSplitCartanRows k η (θ r) (w r) u) t:=by
  have A:=actual_split_lower_angle_continuous.continuousAt.comp C
  have B:=actual_split_upper_angle_continuous.continuousAt.comp C
  have Q(i j:Fin N):ContinuousAt (fun r=>actualSplitCartanEdges (θ r) (w r) i j) t:=
    actual_split_natural_edge_dependent_continuousAt A B (actual_split_pair_dependent_continuousAt C D i j)
      (actual_split_centered_parameters (θ t) P Bal).1 (S i j)
  have W(u:CoeffIndex N):ContinuousAt (fun r=>w r u) t:=(continuous_apply u).continuousAt.comp D
  cases u with
  | inl i=>
    change ContinuousAt (fun r=>(k:ℂ)*w r (.inl i)+∑j:Fin N,actualSplitCartanEdges (θ r) (w r) i j) t
    have F:ContinuousAt (fun r=>∑j:Fin N,actualSplitCartanEdges (θ r) (w r) i j) t:=by fun_prop
    exact (continuousAt_const.mul (W (.inl i))).add F
  | inr j=>
    change ContinuousAt (fun r=>η+((k:ℂ)*w r (.inr j)+∑i:Fin N,actualSplitCartanEdges (θ r) (w r) i j)) t
    have F:ContinuousAt (fun r=>∑i:Fin N,actualSplitCartanEdges (θ r) (w r) i j) t:=by fun_prop
    exact continuousAt_const.add ((continuousAt_const.mul (W (.inr j))).add F)

theorem actual_split_source_labels_persist {θ:ℝ→Fin 4→ℝ}{w:ℝ→CoeffPoint N}{t:ℝ}
    (C:ContinuousAt θ t)(D:ContinuousAt w t)(η:ℂ)
    (P:∀a,0<θ t a∧θ t a<Real.pi)(Bal:∑a:Fin 4,θ t a=2*Real.pi)
    (S:actualSplitCartanStrip (θ t) (w t))(n:CoeffIndex N→ℤ)
    (L:actualSplitIntegerLabel k η (θ t) (w t) n)
    (V:∀ᶠr in 𝓝 t,(∀a,0<θ r a∧θ r a<Real.pi)∧(∑a:Fin 4,θ r a)=2*Real.pi∧
      solutions k (Complex.exp η) (actualPhysicalAngleFugacity (θ r))
        (lowerTuple (actualExpCartanLogPoint (w r))) (upperTuple (actualExpCartanLogPoint (w r)))):
    ∀ᶠr in 𝓝 t,actualSplitCartanStrip (θ r) (w r)∧actualSplitIntegerLabel k η (θ r) (w r) n:=by
  have G:=actual_split_strip_persists C D S
  have H(u:CoeffIndex N):∀ᶠr in 𝓝 t,
      |(actualSplitCartanRows k η (θ r) (w r) u).im-(actualSplitCartanRows k η (θ t) (w t) u).im|<2*Real.pi:=by
    have Q:=Complex.continuous_im.continuousAt.comp (actual_split_physical_rows_continuousAt (k:=k) C D P Bal S η u)
    have E:ContinuousAt (fun r=> |(actualSplitCartanRows k η (θ r) (w r) u).im-
        (actualSplitCartanRows k η (θ t) (w t) u).im|) t:=(Q.sub_const _).abs
    apply E.eventually_lt continuousAt_const
    simp [Real.pi_pos]
  have H':∀ᶠr in 𝓝 t,∀u,|(actualSplitCartanRows k η (θ r) (w r) u).im-
      (actualSplitCartanRows k η (θ t) (w t) u).im|<2*Real.pi:=eventually_all.mpr H
  filter_upwards [G,V,H'] with r T R J
  refine ⟨T,?_⟩
  obtain ⟨m,M⟩:=(actual_split_cartan_vacuum_iff_labels (θ r) R.1 R.2.1 k η (w r) T).mp R.2.2
  intro u
  have A:=J u
  rw [M u,L u] at A
  simp only [Complex.mul_im,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_add,add_zero,mul_one] at A
  norm_num at A
  have E: |((m u-n u:ℤ):ℝ)|<1:=by
    have Q: |(m u:ℝ)*(2*Real.pi)-(n u:ℝ)*(2*Real.pi)|=
        |((m u-n u:ℤ):ℝ)| *(2*Real.pi):=by
      rw [←sub_mul,abs_mul,abs_of_pos (by positivity:0<2*Real.pi),Int.cast_sub]
    rw [Q] at A
    exact lt_of_mul_lt_mul_right (A.trans_eq (by ring)) (by positivity)
  have E':m u=n u:=by
    have K: |(m u-n u:ℤ)|<1:=by exact_mod_cast E
    obtain ⟨A,B⟩:=abs_lt.mp K
    omega
  rw [←E']
  exact M u

#print axioms actual_split_source_labels_persist
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
