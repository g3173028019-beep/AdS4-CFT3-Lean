import AdS4CFT3.TwistedABJMActualPrincipalBranchInjectivity
import AdS4CFT3.TwistedABJMActualAdmittanceCandidateCertificate
/-! # Direct continuous-linear derivative of the true additive rows

Each edge is the actual principal complex log matter composed with
the continuous-linear difference of the two original Cartan
coordinate projections. Differentiate directly in the full log
space, assemble the rows by finite sums and then subtract the
fixed Bethe integer RHS. This avoids an expensive globally
unfolded directional-derivative uniqueness proof. The resulting
continuous-linear derivative acts exactly by the original
microscopic log Jacobian at every strict-strip configuration.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def actualPrincipalAdditiveResidual(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N):CoeffPoint N:=
  actualPrincipalCartanLogRows k η θ l-fun u=>(n u:ℂ)*(2*(Real.pi:ℂ)*I)

theorem actual_principal_additive_residual_zero_iff(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (n:CoeffIndex N→ℤ)(l:CoeffPoint N):
    actualPrincipalAdditiveResidual k η θ n l=0↔actualPrincipalIntegerLabel k η θ l n:=by
  unfold actualPrincipalAdditiveResidual actualPrincipalIntegerLabel
  rw [sub_eq_zero]
  exact ⟨fun e u=>congrFun e u,fun e=>funext e⟩

def actualPrincipalPairCLM(i j:Fin N):CoeffPoint N→L[ℂ]ℂ:=
  ContinuousLinearMap.proj (.inr j)-ContinuousLinearMap.proj (.inl i)

def actualPrincipalEdgeCLM(θ:Fin 4→ℝ)(l:CoeffPoint N)(i j:Fin N):CoeffPoint N→L[ℂ]ℂ:=
  tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp (actualPrincipalPairDifference l i j)) •
    actualPrincipalPairCLM i j

theorem actual_principal_edge_hasFDerivAt(θ:Fin 4→ℝ)(l:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ l)(i j:Fin N):
    HasFDerivAt (fun w=>actualPrincipalCartanLogEdges θ w i j) (actualPrincipalEdgeCLM θ l i j) l:=by
  let P:=actualPrincipalPairCLM i j
  let G:=tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp (actualPrincipalPairDifference l i j))
  have D:HasDerivAt (actualPrincipalLogEdge θ) G (P l):=actual_principal_log_edge_deriv θ _ (H i j)
  have E:G•P=(ContinuousLinearMap.toSpanSingleton ℂ G).comp P:=by
    ext w
    change G*P w=P w*G
    ring
  change HasFDerivAt (fun w=>actualPrincipalLogEdge θ (P w)) (G•P) l
  rw [E]
  exact D.hasFDerivAt.comp l P.hasFDerivAt

def actualPrincipalLogJacobianCLM(k:ℕ)(θ:Fin 4→ℝ)(l:CoeffPoint N):CoeffPoint N→L[ℂ]CoeffPoint N:=
  ContinuousLinearMap.pi (fun u=>match u with
    | .inl i=>(k:ℂ)•(ContinuousLinearMap.proj (.inl i):CoeffPoint N→L[ℂ]ℂ)+
      ∑j:Fin N,actualPrincipalEdgeCLM θ l i j
    | .inr j=>(k:ℂ)•(ContinuousLinearMap.proj (.inr j):CoeffPoint N→L[ℂ]ℂ)+
      ∑i:Fin N,actualPrincipalEdgeCLM θ l i j)

theorem actual_principal_log_rows_hasFDerivAt(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(l:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ l):
    HasFDerivAt (actualPrincipalCartanLogRows k η θ) (actualPrincipalLogJacobianCLM k θ l) l:=by
  apply hasFDerivAt_pi.mpr
  rintro (i|j)
  · change HasFDerivAt (fun w:CoeffPoint N=>(k:ℂ)*w (.inl i)+∑j:Fin N,actualPrincipalCartanLogEdges θ w i j)
      ((k:ℂ)•ContinuousLinearMap.proj (.inl i)+∑j:Fin N,actualPrincipalEdgeCLM θ l i j) l
    let p:CoeffPoint N→L[ℂ]ℂ:=ContinuousLinearMap.proj (Sum.inl i:CoeffIndex N)
    have pD:HasFDerivAt p p l:=ContinuousLinearMap.hasFDerivAt p
    have B:HasFDerivAt (fun w:CoeffPoint N=>(k:ℂ)*w (.inl i)) ((k:ℂ)•p) l:=by
      change HasFDerivAt (fun w:CoeffPoint N=>(k:ℂ)*p w) ((k:ℂ)•p) l
      simpa only [Pi.smul_def,smul_eq_mul] using pD.const_smul (k:ℂ)
    exact B.add (HasFDerivAt.fun_sum (fun j _=>actual_principal_edge_hasFDerivAt θ l H i j))
  · change HasFDerivAt (fun w:CoeffPoint N=>η+((k:ℂ)*w (.inr j)+∑i:Fin N,actualPrincipalCartanLogEdges θ w i j))
      ((k:ℂ)•ContinuousLinearMap.proj (.inr j)+∑i:Fin N,actualPrincipalEdgeCLM θ l i j) l
    let p:CoeffPoint N→L[ℂ]ℂ:=ContinuousLinearMap.proj (Sum.inr j:CoeffIndex N)
    have pD:HasFDerivAt p p l:=ContinuousLinearMap.hasFDerivAt p
    have B:HasFDerivAt (fun w:CoeffPoint N=>(k:ℂ)*w (.inr j)) ((k:ℂ)•p) l:=by
      change HasFDerivAt (fun w:CoeffPoint N=>(k:ℂ)*p w) ((k:ℂ)•p) l
      simpa only [Pi.smul_def,smul_eq_mul] using pD.const_smul (k:ℂ)
    exact (B.add (HasFDerivAt.fun_sum (fun i _=>actual_principal_edge_hasFDerivAt θ l H i j))).const_add η

theorem actual_principal_edge_clm_action(θ:Fin 4→ℝ)(l w:CoeffPoint N)(i j:Fin N):
    actualPrincipalEdgeCLM θ l i j w=
      tangentEdge (actualPhysicalAngleFugacity θ)
        (actualExpCartanLogPoint l (.inr j)/actualExpCartanLogPoint l (.inl i))*(w (.inr j)-w (.inl i)):=by
  change tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp (actualPrincipalPairDifference l i j))*
      (w (.inr j)-w (.inl i))=_
  unfold actualPrincipalPairDifference actualExpCartanLogPoint
  rw [Complex.exp_sub]

theorem actual_principal_log_jacobian_clm_action(k:ℕ)(θ:Fin 4→ℝ)(l w:CoeffPoint N):
    actualPrincipalLogJacobianCLM k θ l w=
      actualLogJacobianAction k (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l) w:=by
  funext u
  cases u with
  | inl i=>
    rw [actualLogJacobianAction,original_lower_log_action]
    simp [actualPrincipalLogJacobianCLM,actual_principal_edge_clm_action]
  | inr j=>
    rw [actualLogJacobianAction,original_upper_log_action]
    simp [actualPrincipalLogJacobianCLM,actual_principal_edge_clm_action]

theorem actual_principal_additive_hasFDerivAt(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (l:CoeffPoint N)(H:actualPrincipalCartanStrip θ l):
    HasFDerivAt (actualPrincipalAdditiveResidual k η θ n) (actualPrincipalLogJacobianCLM k θ l) l:=
  (actual_principal_log_rows_hasFDerivAt k η θ l H).sub_const _

theorem actual_principal_additive_differentiable(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (l:CoeffPoint N)(H:actualPrincipalCartanStrip θ l):
    DifferentiableAt ℂ (actualPrincipalAdditiveResidual k η θ n) l:=
  (actual_principal_additive_hasFDerivAt k η θ n l H).differentiableAt

theorem actual_principal_additive_fderiv_action(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (l w:CoeffPoint N)(H:actualPrincipalCartanStrip θ l):
    fderiv ℂ (actualPrincipalAdditiveResidual k η θ n) l w=
      actualLogJacobianAction k (actualPhysicalAngleFugacity θ) (actualExpCartanLogPoint l) w:=by
  rw [(actual_principal_additive_hasFDerivAt k η θ n l H).fderiv,actual_principal_log_jacobian_clm_action]

#print axioms actual_principal_additive_fderiv_action
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
