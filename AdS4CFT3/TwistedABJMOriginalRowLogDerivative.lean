import AdS4CFT3.TwistedABJMCharacteristicJacobian
import AdS4CFT3.TwistedABJMCyclicPhysicalJacobian
/-! # Original microscopic Bethe derivative on the root-log tangent
Use an affine path with velocity z_u w_u: at its origin this is
exactly the logarithmic holonomy tangent. Differentiate the actual
regular rational matter factors, full finite products, and the
Chern-Simons powers. At a true vacuum the ordinary row multipliers
equal one, leaving precisely the repository's original four-flavor
logarithmic Jacobian. No determinant convention or approximation
is introduced by the symmetric quotient chart. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix
variable {N:ℕ}

def logVelocity(z w:CoeffPoint N):CoeffPoint N:=fun u=>z u*w u

theorem original_lower_log_action(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(i:Fin N):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inl i)=
    (k:ℂ)*w (.inl i)+∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)):=by
  simp [originalLogJacobian,edgeJacobian,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,lowerTuple,upperTuple,
    mul_sub,sub_mul,Finset.sum_sub_distrib,←Finset.sum_mul]
  ring

theorem original_upper_log_action(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(j:Fin N):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inr j)=
    (k:ℂ)*w (.inr j)+∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)):=by
  simp [originalLogJacobian,edgeJacobian,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,lowerTuple,upperTuple,
    mul_sub,add_mul,Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_neg_distrib]
  ring

theorem finite_product_log_derivative {I:Type*}[Fintype I](f:I→ℂ→ℂ)(g:I→ℂ)
    (H:∀i,HasDerivAt (f i) (f i 0*g i) 0):
    HasDerivAt (fun t=>∏i:I,f i t) ((∏i:I,f i 0)*(∑i:I,g i)) 0:=by
  have D:=HasDerivAt.fun_finsetProd (u:=(univ:Finset I)) (fun i _=>H i)
  apply D.congr_deriv
  simp only [smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [←mul_assoc,mul_comm (∏j∈univ.erase i,f j 0) (f i 0),mul_prod_erase univ (fun j=>f j 0) hi]

theorem cs_power_log_derivative {k:ℕ}(z w:CoeffPoint N)(u:CoeffIndex N):
    HasDerivAt (fun t=>(rootPath z (logVelocity z w) t u)^k) (z u^k*((k:ℂ)*w u)) 0:=by
  have D:HasDerivAt (fun t=>rootPath z (logVelocity z w) t u) (z u*w u) 0:=
    (hasDerivAt_pi.mp (rootPath_deriv z (logVelocity z w))) u
  have E:=D.pow k
  rw [rootPath_at_zero] at E
  apply E.congr_deriv
  cases k with
  | zero=>simp
  | succ k=>simp only [Nat.add_one_sub_one,pow_succ];ring

theorem pair_ratio_log_derivative(z w:CoeffPoint N)(i j:Fin N)(nx:z (.inl i)≠0):
    HasDerivAt (fun t=>rootPath z (logVelocity z w) t (.inr j)/
        rootPath z (logVelocity z w) t (.inl i))
      ((z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))) 0:=by
  have D(u:CoeffIndex N):HasDerivAt (fun t=>rootPath z (logVelocity z w) t u) (z u*w u) 0:=
    (hasDerivAt_pi.mp (rootPath_deriv z (logVelocity z w))) u
  have A:rootPath z (logVelocity z w) 0 (.inl i)≠0:=by simpa only [rootPath_at_zero] using nx
  have E:=(D (.inr j)).div (D (.inl i)) A
  rw [rootPath_at_zero] at E
  apply E.congr_deriv
  field_simp [nx] <;> ring

theorem pair_matter_log_derivative {Y:Flavors}(ny:∀a,Y a≠0)(z w:CoeffPoint N)(i j:Fin N)
    (nx:z (.inl i)≠0)(R:regular Y (z (.inr j)/z (.inl i))):
    HasDerivAt (fun t=>matter Y (rootPath z (logVelocity z w) t (.inr j)/
      rootPath z (logVelocity z w) t (.inl i)))
      (matter Y (z (.inr j)/z (.inl i))*
        (tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))) 0:=by
  let r:=z (.inr j)/z (.inl i)
  have rD:=pair_ratio_log_derivative z w i j nx
  have md:HasDerivAt (matter Y) (deriv (matter Y) r) r:=(matter_analytic Y r R).hasDerivAt
  have E:=md.comp_of_eq (0:ℂ) rD (by rw [rootPath_at_zero])
  apply E.congr_deriv
  unfold tangentEdge logDeriv
  have nm:=torus_matter_nz Y r R ny
  change deriv (matter Y) r*(r*(w (.inr j)-w (.inl i)))=
    matter Y r*(r*(deriv (matter Y) r/matter Y r)*(w (.inr j)-w (.inl i)))
  field_simp [nm]

def trueRows(k:ℕ)(τ:ℂ)(Y:Flavors)(z:CoeffPoint N):CoeffPoint N:=
  joinTuples (lowRow k Y (lowerTuple z) (upperTuple z)) (highRow k τ Y (lowerTuple z) (upperTuple z))

theorem trueRows_at_vacuum {k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    trueRows k τ Y z=1:=by
  funext u;cases u with
  | inl i=>exact S.1 i
  | inr j=>exact S.2 j

theorem true_lower_row_log_derivative {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))(i:Fin N):
    HasDerivAt (fun t=>trueRows k τ Y (rootPath z (logVelocity z w) t) (.inl i))
      ((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inl i)) 0:=by
  let f(j:Fin N)(t:ℂ):ℂ:=matter Y (rootPath z (logVelocity z w) t (.inr j)/rootPath z (logVelocity z w) t (.inl i))
  let g(j:Fin N):ℂ:=tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))
  have fD(j:Fin N):HasDerivAt (f j) (f j 0*g j) 0:=by
    simpa only [f,g,rootPath_at_zero] using pair_matter_log_derivative ny z w i j (R.1 i) (R.2.2 i j)
  have D:=(cs_power_log_derivative (k:=k) z w (.inl i)).mul (finite_product_log_derivative f g fD)
  have row:z (.inl i)^k*(∏j:Fin N,f j 0)=1:=by simpa only [f,rootPath_at_zero,lowRow,lowerTuple,upperTuple] using S.1 i
  rw [rootPath_at_zero] at D
  apply D.congr_deriv
  rw [original_lower_log_action]
  change _=(k:ℂ)*w (.inl i)+∑j:Fin N,g j
  calc _=(z (.inl i)^k*(∏j:Fin N,f j 0))*((k:ℂ)*w (.inl i)+∑j:Fin N,g j):=by ring
       _=_:=by rw [row,one_mul]

theorem true_upper_row_log_derivative {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))(j:Fin N):
    HasDerivAt (fun t=>trueRows k τ Y (rootPath z (logVelocity z w) t) (.inr j))
      ((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inr j)) 0:=by
  let f(i:Fin N)(t:ℂ):ℂ:=matter Y (rootPath z (logVelocity z w) t (.inr j)/rootPath z (logVelocity z w) t (.inl i))
  let g(i:Fin N):ℂ:=tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))
  have fD(i:Fin N):HasDerivAt (f i) (f i 0*g i) 0:=by
    simpa only [f,g,rootPath_at_zero] using pair_matter_log_derivative ny z w i j (R.1 i) (R.2.2 i j)
  have D:=((cs_power_log_derivative (k:=k) z w (.inr j)).mul (finite_product_log_derivative f g fD)).const_mul τ
  have row:τ*(z (.inr j)^k*(∏i:Fin N,f i 0))=1:=by simpa only [f,rootPath_at_zero,highRow,lowerTuple,upperTuple] using S.2 j
  rw [rootPath_at_zero] at D
  apply D.congr_deriv
  rw [original_upper_log_action]
  change _=(k:ℂ)*w (.inr j)+∑i:Fin N,g i
  calc _=(τ*(z (.inr j)^k*(∏i:Fin N,f i 0)))*((k:ℂ)*w (.inr j)+∑i:Fin N,g i):=by ring
       _=_:=by rw [row,one_mul]

theorem true_full_row_log_derivative {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(z w:CoeffPoint N)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z)):
    HasDerivAt (fun t=>trueRows k τ Y (rootPath z (logVelocity z w) t))
      ((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w) 0:=by
  apply hasDerivAt_pi.mpr
  rintro (i|j)
  · exact true_lower_row_log_derivative ny z w R S i
  · exact true_upper_row_log_derivative ny z w R S j

#print axioms true_full_row_log_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
