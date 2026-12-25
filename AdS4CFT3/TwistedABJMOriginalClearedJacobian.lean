import AdS4CFT3.TwistedABJMOriginalRowLogDerivative
import AdS4CFT3.TwistedABJMQuotientEvaluatedJacobian
/-! # The original Bethe Jacobian is the true quotient-coordinate Jacobian
A cleared row equals (original row−1) times its actual product
of matter denominators in a pole-free neighborhood. At a genuine
vacuum the original row−1 is zero, so differentiation retains
only the denominator factor multiplying the original microscopic
logarithmic Jacobian. Comparing this with the differentiated
symmetric remainder chart gives an exact full finite matrix
identity including the genuine logarithmic coordinate velocities,
upper flavor normalization, and both complete Weyl sectors. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

def clearedDenominatorRows(Y:Flavors)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples
    (fun i=>∏j:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))
    (fun j=>∏i:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))

theorem cleared_eq_original_minus_one {k:ℕ}{τ:ℂ}{Y:Flavors}(z:CoeffPoint N)
    (nx:∀i:Fin N,z (.inl i)≠0)
    (D:∀i j:Fin N,edgeDen Y (z (.inl i)) (z (.inr j))≠0)(u:CoeffIndex N):
    clearedRows k τ Y z u=(trueRows k τ Y z u-1)*clearedDenominatorRows Y z u:=by
  rcases u with i|j
  · change (lowerRowPolynomial k Y (upperTuple z)).eval (lowerTuple z i)=
      (lowRow k Y (lowerTuple z) (upperTuple z) i-1)*
        (∏j:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))
    rw [actual_lower_polynomial_eval]
    unfold lowRow lowerTuple upperTuple
    simp_rw [←homogeneousLink_is_actual _ (nx i),homogeneousLink]
    rw [prod_mul_distrib,prod_const,card_univ,prod_div_distrib,←mul_div_assoc,←mul_div_assoc]
    have E:(∏j:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))≠0:=prod_ne_zero_iff.mpr (fun j _=>D i j)
    field_simp [E]
  · change (upperRowPolynomial k τ Y (lowerTuple z)).eval (upperTuple z j)=
      (highRow k τ Y (lowerTuple z) (upperTuple z) j-1)*
        (∏i:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))
    rw [actual_upper_polynomial_eval]
    unfold highRow lowerTuple upperTuple
    have E(i:Fin N):matter Y (z (.inr j)/z (.inl i))=homogeneousLink Y (z (.inl i)) (z (.inr j)):=
      (homogeneousLink_is_actual _ (nx i)).symm
    simp_rw [E,homogeneousLink]
    rw [prod_mul_distrib,prod_const,card_univ,prod_div_distrib,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc]
    have P:(∏i:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))≠0:=prod_ne_zero_iff.mpr (fun i _=>D i j)
    field_simp [P] <;>ring

theorem genuine_denominator_rows_nonzero {Y:Flavors}{z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z)):
    ∀u,clearedDenominatorRows Y z u≠0:=by
  rintro (i|j)
  · change (∏j:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))≠0
    exact prod_ne_zero_iff.mpr (fun j _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2)
  · change (∏i:Fin N,edgeDen Y (z (.inl i)) (z (.inr j)))≠0
    exact prod_ne_zero_iff.mpr (fun i _=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2)

theorem cleared_denominator_path_differentiable (Y:Flavors)(z w:CoeffPoint N)(u:CoeffIndex N):
    DifferentiableAt ℂ (fun t=>clearedDenominatorRows Y (rootPath z (logVelocity z w) t) u) 0:=by
  have A(i j:Fin N):DifferentiableAt ℂ
      (fun t:ℂ=>edgeDen Y (rootPath z (logVelocity z w) t (.inl i)) (rootPath z (logVelocity z w) t (.inr j))) 0:=by
    unfold edgeDen logVelocity rootPath
    fun_prop
  rcases u with i|j
  · exact DifferentiableAt.fun_finsetProd (u:=univ) (fun j _=>A i j)
  · exact DifferentiableAt.fun_finsetProd (u:=univ) (fun i _=>A i j)

theorem cleared_original_local_product {k:ℕ}{τ:ℂ}{Y:Flavors}(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(u:CoeffIndex N):
    (fun t=>clearedRows k τ Y (rootPath z (logVelocity z w) t) u)=ᶠ[𝓝 0]
      (fun t=>(trueRows k τ Y (rootPath z (logVelocity z w) t) u-1)*
        clearedDenominatorRows Y (rootPath z (logVelocity z w) t) u):=by
  have NX:∀ᶠt:ℂ in 𝓝 0,∀i:Fin N,rootPath z (logVelocity z w) t (.inl i)≠0:=by
    apply eventually_all.mpr
    intro i
    exact (path_coordinate_deriv z (logVelocity z w) (.inl i)).continuousAt.eventually_ne
      (by rw [rootPath_at_zero];exact R.1 i)
  have ED:∀ᶠt:ℂ in 𝓝 0,∀i j:Fin N,
      edgeDen Y (rootPath z (logVelocity z w) t (.inl i)) (rootPath z (logVelocity z w) t (.inr j))≠0:=by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have C:ContinuousAt (fun t:ℂ=>edgeDen Y
      (rootPath z (logVelocity z w) t (.inl i)) (rootPath z (logVelocity z w) t (.inr j))) 0:=by
      unfold edgeDen rootPath logVelocity;fun_prop
    exact C.eventually_ne (by rw [rootPath_at_zero];exact (regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2)
  filter_upwards [NX,ED] with t nz den
  exact cleared_eq_original_minus_one _ nz den u

theorem actual_cleared_row_log_derivative {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))(u:CoeffIndex N):
    HasDerivAt (fun t=>clearedRows k τ Y (rootPath z (logVelocity z w) t) u)
      (clearedDenominatorRows Y z u*((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u)) 0:=by
  have D:=(hasDerivAt_pi.mp (true_full_row_log_derivative ny z w R S)) u
  have E:=((D.sub_const 1).mul (cleared_denominator_path_differentiable Y z w u).hasDerivAt)
  rw [rootPath_at_zero,trueRows_at_vacuum S,Pi.one_apply,sub_self,zero_mul,add_zero] at E
  have F:=E.congr_deriv (show _=clearedDenominatorRows Y z u*((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w u) by ring)
  exact F.congr_of_eventuallyEq (cleared_original_local_product z w R u)

theorem original_logJacobian_equals_quotient {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(X:Function.Injective (lowerTuple z))(Z:Function.Injective (upperTuple z))
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    quotientClearedJacobian k τ Y z*Matrix.diagonal z=
      Matrix.diagonal (clearedDenominatorRows Y z)*originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z):=by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [←mulVec_mulVec,←mulVec_mulVec]
  have velocity:Matrix.diagonal z *ᵥ w=logVelocity z w:=by
    funext u;rw [Matrix.mulVec_diagonal];rfl
  rw [velocity]
  funext u
  rw [Matrix.mulVec_diagonal]
  have D:=(hasDerivAt_pi.mp (evaluated_quotient_derivative ny B z (logVelocity z w) X Z R S)) u
  have E:=actual_cleared_row_log_derivative ny z w R S u
  exact D.unique E

#print axioms original_logJacobian_equals_quotient
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
