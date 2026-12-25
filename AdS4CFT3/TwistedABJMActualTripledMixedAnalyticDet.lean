import AdS4CFT3.TwistedABJMActualSplitSelectedAnalyticPath
import AdS4CFT3.TwistedABJMActualTripledMixedHandleRatio
import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Analytic original lifted active determinant along physical split paths

The true unique all-rank selected log root is real analytic
along balanced physical affine chemical paths. Its cube-root
sections are actual exponentials of one-third logs, so no
arbitrary discontinuous root selector enters. The actual
three-sheet microscopic logarithmic Jacobian is rational in
these physical holonomies and true chemical sources. The
exact four-chiral tangent-edge formula realizes it as an
analytic determinant where the actual base root is regular,
which is every interior positive balanced angle on the path.
This determinant is not assumed nonzero: its zeros are
precisely the questioned physical transverse activation set.
-/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Set
variable {m κ:ℕ}

theorem actual_split_selected_affine_analytic_at(hκ:0<κ)(hm:0<m)(θ h:Fin 4→ℝ)
    (B:∑a:Fin 4,h a=0)(t:ℝ)(P:actualSplitPhysicalAngles (actualSplitAffineAngles θ h t)):
    AnalyticAt ℝ (fun r:ℝ=>actualSplitSelectedLog hκ hm (actualSplitAffineAngles θ h r)) t:=by
  have L:=actual_split_selected_affine_analytic_at_zero hκ hm (actualSplitAffineAngles θ h t) h P B
  have C:AnalyticAt ℝ (fun r:ℝ=>r-t) t:=analyticAt_id.sub analyticAt_const
  have Q:AnalyticAt ℝ (fun r:ℝ=>actualSplitSelectedLog hκ hm
      (actualSplitAffineAngles (actualSplitAffineAngles θ h t) h (r-t))) t:=
    L.comp_of_eq C (sub_self t)
  apply Q.congr
  apply Filter.Eventually.of_forall
  intro r
  apply congrArg (actualSplitSelectedLog hκ hm)
  funext i
  unfold actualSplitAffineAngles
  ring

theorem actual_real_analytic_cexp {f:ℝ→ℂ}{t:ℝ}(F:AnalyticAt ℝ f t):
    AnalyticAt ℝ (fun r=>Complex.exp (f r)) t:=by
  have A:AnalyticAt ℝ Complex.exp (f t):=(analyticAt_cexp (z:=f t)).restrictScalars
  exact A.comp F

def actualTripledLogLower(w:CoeffPoint m):Fin m→ℂ:=fun i=>Complex.exp (w (.inl i)/3)
def actualTripledLogUpper(w:CoeffPoint m):Fin m→ℂ:=fun j=>Complex.exp (w (.inr j)/3)

theorem actual_tripled_log_lower_power(w:CoeffPoint m):
    quotientPoint 3 (actualTripledLogLower w)=lowerTuple (actualExpCartanLogPoint w):=by
  funext i
  change (Complex.exp (w (.inl i)/3))^3=Complex.exp (w (.inl i))
  rw [←Complex.exp_natCast_mul]
  congr 1
  push_cast;ring

theorem actual_tripled_log_upper_power(w:CoeffPoint m):
    quotientPoint 3 (actualTripledLogUpper w)=upperTuple (actualExpCartanLogPoint w):=by
  funext j
  change (Complex.exp (w (.inr j)/3))^3=Complex.exp (w (.inr j))
  rw [←Complex.exp_natCast_mul]
  congr 1
  push_cast;ring

theorem actual_tripled_log_lift_regular(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(φ:Fin 4→ℝ)(w:CoeffPoint m)
    (V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) (actualExpCartanLogPoint w)):
    configurationRegular (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
      (spread (d:=3) ω (actualTripledLogLower w)) (spread (d:=3) ω (actualTripledLogUpper w)):=by
  rw [all_regularity_iff hω (by decide),actual_tripled_log_lower_power,actual_tripled_log_upper_power,
    actual_tripled_mixed_powered_fugacities]
  exact V.1.2.2.1

def actualTripledLiftedRationalJacobian(ω:ℂ)(κ:ℕ)(φ:Fin 4→ℝ)(w:CoeffPoint m):
    Matrix ((Fin m×Fin 3)⊕(Fin m×Fin 3)) ((Fin m×Fin 3)⊕(Fin m×Fin 3)) ℂ:=
  edgeJacobian ((3*κ:ℕ):ℂ) (fun i j=>fourSlope (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
    (spread (d:=3) ω (actualTripledLogUpper w) j/spread (d:=3) ω (actualTripledLogLower w) i))

def actualTripledSelectedPathDet(hκ:0<κ)(hm:0<m)(ω:ℂ)(θ h:Fin 4→ℝ)(t:ℝ):ℂ:=
  (actualTripledLiftedRationalJacobian ω κ (actualSplitAffineAngles θ h t)
    (actualSplitSelectedLog hκ hm (actualSplitAffineAngles θ h t))).det

attribute [local irreducible] edgeJacobian fourSlope tangentEdge in
theorem actual_tripled_lifted_rational_jacobian_eq(ω:ℂ)(hω:IsPrimitiveRoot ω 3)(φ:Fin 4→ℝ)(w:CoeffPoint m)
    (V:ActiveOriginalVacuum κ 1 (actualPhysicalAngleFugacity φ) (actualExpCartanLogPoint w)):
    actualTripledLiftedRationalJacobian ω κ φ w=
      originalLogJacobian (3*κ:ℕ) (actualPhysicalAngleFugacity (actualTripledMixedAngles φ))
        (spread (d:=3) ω (actualTripledLogLower w)) (spread (d:=3) ω (actualTripledLogUpper w)):=by
  let Y:=actualPhysicalAngleFugacity (actualTripledMixedAngles φ)
  let x:=spread (d:=3) ω (actualTripledLogLower w)
  let y:=spread (d:=3) ω (actualTripledLogUpper w)
  have R:=actual_tripled_log_lift_regular ω hω φ w V
  have E:(fun i j=>fourSlope Y (y j/x i))=(fun i j=>tangentEdge Y (y j/x i)):=by
    funext i j
    exact (actual_slope_orientations Y (y j/x i) (R.2.2 i j) (fun _=>Complex.exp_ne_zero _)).symm
  unfold actualTripledLiftedRationalJacobian originalLogJacobian
  change edgeJacobian ((3*κ:ℕ):ℂ) (fun i j=>fourSlope Y (y j/x i))=
    edgeJacobian ((3*κ:ℕ):ℂ) (fun i j=>tangentEdge Y (y j/x i))
  rw [E]

theorem actual_tripled_selected_path_det_analytic_at (hκ:0<κ)(hm:0<m)(ω:ℂ)(hω:IsPrimitiveRoot ω 3)
    (θ h:Fin 4→ℝ)(B:∑a:Fin 4,h a=0)(t:ℝ)(P:actualSplitPhysicalAngles (actualSplitAffineAngles θ h t)):
    AnalyticAt ℝ (actualTripledSelectedPathDet hκ hm ω θ h) t:=by
  let φ:=actualSplitAffineAngles θ h
  let w(r:ℝ):CoeffPoint m:=actualSplitSelectedLog hκ hm (φ r)
  let Y(r:ℝ):Flavors:=actualPhysicalAngleFugacity (actualTripledMixedAngles (φ r))
  let x(r:ℝ):Fin m×Fin 3→ℂ:=spread (d:=3) ω (actualTripledLogLower (w r))
  let y(r:ℝ):Fin m×Fin 3→ℂ:=spread (d:=3) ω (actualTripledLogUpper (w r))
  have W:AnalyticAt ℝ w t:=actual_split_selected_affine_analytic_at hκ hm θ h B t P
  obtain ⟨S,L,V⟩:=actual_split_selected_log_spec hκ hm (φ t) P
  have Reg:configurationRegular (Y t) (x t) (y t):=actual_tripled_log_lift_regular ω hω (φ t) (w t) V
  have YA(i:Fin 4):AnalyticAt ℝ (fun r=>Y r i) t:=by
    apply actual_real_analytic_cexp
    unfold actualTripledMixedAngles φ actualSplitAffineAngles
    push_cast
    have A:AnalyticAt ℝ (fun r:ℝ=>(r:ℂ)) t:=Complex.ofRealCLM.analyticAt t
    have B:AnalyticAt ℝ (fun r:ℝ=>(θ i:ℂ)+(r:ℂ)*(h i:ℂ)) t:=analyticAt_const.add (A.mul analyticAt_const)
    have C:AnalyticAt ℝ (fun r:ℝ=>(θ i:ℂ)+(r:ℂ)*(h i:ℂ)+
        (if i.val<2 then 2*Real.pi else 0:ℝ)) t:=B.add analyticAt_const
    exact analyticAt_const.mul C.div_const
  have XA(i:Fin m×Fin 3):AnalyticAt ℝ (fun r=>x r i) t:=by
    change AnalyticAt ℝ (fun r=>ω^i.2.val*Complex.exp (w r (.inl i.1)/3)) t
    exact analyticAt_const.mul (actual_real_analytic_cexp (((analyticAt_pi_iff.mp W) (.inl i.1)).div_const))
  have UA(j:Fin m×Fin 3):AnalyticAt ℝ (fun r=>y r j) t:=by
    change AnalyticAt ℝ (fun r=>ω^j.2.val*Complex.exp (w r (.inr j.1)/3)) t
    exact analyticAt_const.mul (actual_real_analytic_cexp (((analyticAt_pi_iff.mp W) (.inr j.1)).div_const))
  have L(i j:Fin m×Fin 3)(a:Fin 4):AnalyticAt ℝ (fun r=>normalizedLetter (Y r) (y r j/x r i) a) t:=by
    have A:AnalyticAt ℝ (fun r=>y r j/x r i) t:=(UA j).div (XA i) (Reg.1 i)
    fin_cases a
    · exact A.div (YA 0) (Complex.exp_ne_zero _)
    · exact A.div (YA 1) (Complex.exp_ne_zero _)
    · exact (YA 2).mul A
    · exact (YA 3).mul A
  have Q(i j:Fin m×Fin 3)(a:Fin 4):AnalyticAt ℝ (fun r=>chiralSlope (normalizedLetter (Y r) (y r j/x r i) a)) t:=by
    have E:regular (powered 1 (Y t)) ((y t j/x t i)^1):=by simpa only [show powered 1 (Y t)=Y t from funext fun a=>pow_one _,
      pow_one] using (Reg.2.2 i j)
    have nz : ∀i,Y t i≠0:=fun _=>Complex.exp_ne_zero _
    have U:=protected_letters_safe (d:=1) (Y t) (y t j/x t i) E nz a
    rw [pow_one] at U
    unfold chiralSlope
    exact (L i j a).div (analyticAt_const.sub (L i j a)) (sub_ne_zero.mpr U.symm)
  have G (i j:Fin m×Fin 3):AnalyticAt ℝ (fun r=>fourSlope (Y r) (y r j/x r i)) t:=by
    unfold fourSlope orientationDifference
    exact (((Q i j 0).add (Q i j 1)).sub (Q i j 2)).sub (Q i j 3)
  let ge (r:ℝ)(i j:Fin m×Fin 3):ℂ:=fourSlope (Y r) (y r j/x r i)
  have M (i j:(Fin m×Fin 3)⊕(Fin m×Fin 3)):
      AnalyticAt ℝ (fun r=>edgeJacobian ((3*κ:ℕ):ℂ) (ge r) i j) t:=by
    cases i with
    | inl i=>
      cases j with
      | inl j=>
        by_cases E:i=j
        · simpa only [edgeJacobian,Matrix.of_apply,E,if_true] using
            (show AnalyticAt ℝ (fun r=>((3*κ:ℕ):ℂ)-∑v:Fin m×Fin 3,ge r j v) t from
              analyticAt_const.sub ((Finset.univ).analyticAt_fun_sum fun v _=>G j v))
        · simp only [edgeJacobian,Matrix.of_apply,E,if_false];exact analyticAt_const
      | inr j=>exact G i j
    | inr i=>
      cases j with
      | inl j=>exact (G j i).neg
      | inr j=>
        by_cases E:i=j
        · simpa only [edgeJacobian,Matrix.of_apply,E,if_true] using
            (show AnalyticAt ℝ (fun r=>((3*κ:ℕ):ℂ)+∑u:Fin m×Fin 3,ge r u j) t from
              analyticAt_const.add ((Finset.univ).analyticAt_fun_sum fun u _=>G u j))
        · simp only [edgeJacobian,Matrix.of_apply,E,if_false];exact analyticAt_const
  change AnalyticAt ℝ (fun r=>(edgeJacobian ((3*κ:ℕ):ℂ) (ge r)).det) t
  simp_rw [Matrix.det_apply']
  fun_prop

#print axioms actual_tripled_selected_path_det_analytic_at
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
