import AdS4CFT3.TwistedABJMActualLogJacobianMeanModes
/-! # Exact equivalence of full original and projected transverse Jacobian kernels

For positive rank and level, project out both original node means.
The full original logarithmic Jacobian is nonsingular if and only if
its projected action has no kernel on vectors of zero lower/upper
mean. Indeed the original relative mean equation eliminates relative
mean for any full kernel vector; the common right eigenvector fixes
the remaining common component. Conversely a projected transverse
kernel produces a full kernel by subtracting its common image
divided by k. Thus the two global microscopic mean modes need not
be included as unexplained transverse inverse hypotheses.
This is exact algebra for the original physical log Jacobian,
not proof that the remaining transverse operator is nonsingular.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}

def actualZeroNodeMeans(w:CoeffPoint N):Prop:=
  actualLowerLogMean w=0∧actualUpperLogMean w=0

def actualTransverseLogKernelTrivial(k:ℕ)(Y:Flavors)(z:CoeffPoint N):Prop:=
  ∀w:CoeffPoint N,actualZeroNodeMeans w→
    actualCenteredLogVector (actualLogJacobianAction k Y z w)=0→w=0

theorem actual_common_lower_mean(hN:0<N)(c:ℂ):
    actualLowerLogMean (actualCommonLogVector (N:=N) c)=c:=by
  have Nn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  simp [actualLowerLogMean,actualCommonLogVector,Finset.sum_const,nsmul_eq_mul,Nn]

theorem actual_centered_vector_zero_means(hN:0<N)(w:CoeffPoint N):
    actualZeroNodeMeans (actualCenteredLogVector w):=
  ⟨actual_centered_log_vector_lower_mean hN w,actual_centered_log_vector_upper_mean hN w⟩

theorem actual_log_jacobian_action_sub(k:ℂ)(Y:Flavors)(z w v:CoeffPoint N):
    actualLogJacobianAction k Y z (w-v)=actualLogJacobianAction k Y z w-actualLogJacobianAction k Y z v:=
  Matrix.mulVec_sub _ _ _

theorem actual_relative_log_vector_zero:
    actualRelativeLogVector (N:=N) 0=0:=by funext u;cases u <;> rfl

theorem actual_centered_log_vector_zero:
    actualCenteredLogVector (0:CoeffPoint N)=0:=by
  funext u
  cases u <;> simp [actualCenteredLogVector,actualLowerLogMean,actualUpperLogMean]

theorem actual_centered_relative_zero_implies_common(w:CoeffPoint N)
    (H:actualRelativeLogMean w=0)(T:actualCenteredLogVector w=0):
    w=actualCommonLogVector (actualLowerLogMean w):=by
  nth_rw 1 [actual_log_vector_mean_decomposition w]
  rw [H,T,actual_relative_log_vector_zero,add_zero,add_zero]

theorem actual_log_jacobian_transverse_injective_equivalence(hN:0<N)(hk:0<k)
    (Y:Flavors)(z:CoeffPoint N):
    Function.Injective (actualLogJacobianAction k Y z)↔actualTransverseLogKernelTrivial k Y z:=by
  have kn:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  constructor
  · intro Inj w M K
    have Z:actualRelativeLogMean w=0:=by unfold actualRelativeLogMean;rw [M.1,M.2,sub_self]
    have G:actualRelativeLogMean (actualLogJacobianAction k Y z w)=0:=by
      rw [actual_log_jacobian_relative_mean,Z,mul_zero]
    have D:=actual_centered_relative_zero_implies_common _ G K
    let c:ℂ:=actualLowerLogMean (actualLogJacobianAction k Y z w)
    have E:actualLogJacobianAction k Y z w=actualLogJacobianAction k Y z (actualCommonLogVector (c/k)):=by
      change _= _
      rw [actual_log_jacobian_common_mode]
      change actualLogJacobianAction k Y z w=actualCommonLogVector ((k:ℂ)*(c/k))
      rw [mul_div_cancel₀ c kn]
      exact D
    have T:=Inj E
    have L:=congrArg actualLowerLogMean T
    rw [M.1,actual_common_lower_mean hN] at L
    rw [T,←L]
    rfl
  · intro T x y E
    let w:=x-y
    have Jw:actualLogJacobianAction k Y z w=0:=by
      calc
        _=actualLogJacobianAction k Y z x-actualLogJacobianAction k Y z y:=
          actual_log_jacobian_action_sub k Y z x y
        _=0:=by rw [E,sub_self]
    have D:=actual_log_jacobian_differential_mean_elimination hN hk Y z w 0 Jw
    have R:actualRelativeLogMean w=0:=by
      simpa [actualRelativeLogMean,actualLowerLogMean,actualUpperLogMean] using D.1
    have Q:actualCenteredLogVector (actualLogJacobianAction k Y z (actualCenteredLogVector w))=0:=by
      have E0:actualRelativeLogMean (0:CoeffPoint N)/k=0:=by
        simp [actualRelativeLogMean,actualUpperLogMean,actualLowerLogMean]
      have Z0:actualLogJacobianAction k Y z (0:CoeffPoint N)=0:=Matrix.mulVec_zero _
      simpa only [E0,actual_relative_log_vector_zero,Z0,actual_centered_log_vector_zero,sub_self] using D.2
    have C:=T (actualCenteredLogVector w) (actual_centered_vector_zero_means hN w) Q
    have H:=actual_centered_relative_zero_implies_common w R C
    have G:=Jw
    rw [H,actual_log_jacobian_common_mode] at G
    let i:Fin N:=⟨0,hN⟩
    have F:(k:ℂ)*actualLowerLogMean w=0:=congrFun G (.inl i)
    have M:actualLowerLogMean w=0:=(mul_eq_zero.mp F).resolve_left kn
    have W:w=0:=by rw [H,M];rfl
    exact sub_eq_zero.mp W

theorem actual_log_jacobian_transverse_det_criterion(hN:0<N)(hk:0<k)
    (Y:Flavors)(z:CoeffPoint N):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).det≠0↔
      actualTransverseLogKernelTrivial k Y z:=by
  rw [←isUnit_iff_ne_zero,←Matrix.isUnit_iff_isUnit_det,←Matrix.mulVec_injective_iff_isUnit]
  exact actual_log_jacobian_transverse_injective_equivalence hN hk Y z

#print axioms actual_log_jacobian_transverse_det_criterion
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
