import AdS4CFT3.TwistedABJMActualBalancedChemicalEdgeResponse
import AdS4CFT3.TwistedABJMActiveQuotientOrbits
/-! # Full physical Bethe linear response to chemical and topological sources

Every genuine differentiable local branch of the original
regular Bethe equations obeys the finite microscopic linear
system J w = b. The actual Jacobian J is the unsquared log
Jacobian of the original rows; the source b has one true
four-flavor Cauchy score on each of the N² edges and subtracts
the topological log holonomy variation only from upper rows.
The formula does not assume reciprocal fugacity, a selected
large-rank saddle, or simultaneous shift of all holonomies.

The balance identity on the chemical source is independent
of the derivative identity. On an active root, J is invertible,
so this determines the unique physical branch log drift. The
relative barycentric drift follows from the two sums of
the genuine rows: k(Σ w_upper−Σ w_lower)=−N u. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Matrix Filter
variable {N k:ℕ}{Y:Flavors}{τ:ℂ}{z w:CoeffPoint N}

def microscopicChemicalHolonomySource(Y:Flavors)(z:CoeffPoint N)(h:Flavors)(u:ℂ):CoeffPoint N:=
  joinTuples (fun i=>∑j:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h)
    (fun j=>(∑i:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h)-u)

theorem actual_cs_path_log_derivative {zt:ℂ→CoeffPoint N}
    (z0:zt 0=z)(V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)(a:CoeffIndex N):
    HasDerivAt (fun t=>(zt t a)^k) (z a^k*((k:ℂ)*w a)) 0:=by
  have E:=(V a).pow k
  rw [z0] at E
  apply E.congr_deriv
  cases k with
  | zero=>simp
  | succ k=>simp only [Nat.add_one_sub_one,pow_succ];ring

theorem actual_pair_ratio_path_log_derivative {zt:ℂ→CoeffPoint N}
    (z0:zt 0=z)(V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)(i j:Fin N)
    (nx:z (.inl i)≠0):
    HasDerivAt (fun t=>zt t (.inr j)/zt t (.inl i))
      ((z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))) 0:=by
  have A:zt 0 (.inl i)≠0:=by rw [z0];exact nx
  have E:=(V (.inr j)).div (V (.inl i)) A
  rw [z0] at E
  apply E.congr_deriv
  field_simp [nx] <;>ring

theorem actual_pair_matter_source_derivative {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(i j:Fin N):
    HasDerivAt (fun t=>matter (Yt t) (zt t (.inr j)/zt t (.inl i)))
      (matter Y (z (.inr j)/z (.inl i))*
       (tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))-
        microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h)) 0:=
  actual_matter_path_log_derivative Y0 (by rw [z0]) ny (R.2.2 i j) D
    (actual_pair_ratio_path_log_derivative z0 V i j (R.1 i))

theorem true_lower_row_source_log_derivative {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))(i:Fin N):
    HasDerivAt (fun t=>trueRows k (τt t) (Yt t) (zt t) (.inl i))
      ((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inl i)-
        microscopicChemicalHolonomySource Y z h u (.inl i)) 0:=by
  let f(j:Fin N)(t:ℂ):ℂ:=matter (Yt t) (zt t (.inr j)/zt t (.inl i))
  let g(j:Fin N):ℂ:=tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))-
      microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h
  have fD(j:Fin N):HasDerivAt (f j) (f j 0*g j) 0:=by
    simpa only [f,g,Y0,z0] using actual_pair_matter_source_derivative Y0 z0 ny D V R i j
  have HD:=(actual_cs_path_log_derivative (k:=k) z0 V (.inl i)).mul (finite_product_log_derivative f g fD)
  have row:z (.inl i)^k*(∏j:Fin N,f j 0)=1:=by
    simpa only [f,Y0,z0,lowRow,lowerTuple,upperTuple] using S.1 i
  rw [z0] at HD
  apply HD.congr_deriv
  rw [original_lower_log_action]
  calc
    _=(z (.inl i)^k*(∏j:Fin N,f j 0))*((k:ℂ)*w (.inl i)+∑j:Fin N,g j):=by ring
    _=(k:ℂ)*w (.inl i)+∑j:Fin N,g j:=by rw [row,one_mul]
    _=_:=by
      change _=(k:ℂ)*w (.inl i)+(∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))-
        ∑j:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h
      simp only [g,Finset.sum_sub_distrib]
      ring

theorem true_upper_row_source_log_derivative {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))(j:Fin N):
    HasDerivAt (fun t=>trueRows k (τt t) (Yt t) (zt t) (.inr j))
      ((originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w (.inr j)-
        microscopicChemicalHolonomySource Y z h u (.inr j)) 0:=by
  let f(i:Fin N)(t:ℂ):ℂ:=matter (Yt t) (zt t (.inr j)/zt t (.inl i))
  let g(i:Fin N):ℂ:=tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))-
      microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h
  have fD(i:Fin N):HasDerivAt (f i) (f i 0*g i) 0:=by
    simpa only [f,g,Y0,z0] using actual_pair_matter_source_derivative Y0 z0 ny D V R i j
  have HD:=U.mul ((actual_cs_path_log_derivative (k:=k) z0 V (.inr j)).mul (finite_product_log_derivative f g fD))
  have row:τ*(z (.inr j)^k*(∏i:Fin N,f i 0))=1:=by
    simpa only [f,Y0,z0,highRow,lowerTuple,upperTuple] using S.2 j
  rw [z0,τ0] at HD
  apply HD.congr_deriv
  rw [original_upper_log_action]
  calc
    _=(τ*(z (.inr j)^k*(∏i:Fin N,f i 0)))*(u+(k:ℂ)*w (.inr j)+∑i:Fin N,g i):=by simp only [Pi.mul_apply,z0];ring
    _=u+(k:ℂ)*w (.inr j)+∑i:Fin N,g i:=by rw [row,one_mul]
    _=_:=by
      change _=(k:ℂ)*w (.inr j)+(∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))-
        ((∑i:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h)-u)
      simp only [g,Finset.sum_sub_distrib]
      ring

theorem actual_branch_chemical_holonomy_linear_system
    {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}{τt:ℂ→ℂ}{u:ℂ}
    (Y0:Yt 0=Y)(z0:zt 0=z)(τ0:τt 0=τ)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (U:HasDerivAt τt (τ*u) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (S:solutions k τ Y (lowerTuple z) (upperTuple z))
    (B:∀ᶠt:ℂ in 𝓝 0,solutions k (τt t) (Yt t) (lowerTuple (zt t)) (upperTuple (zt t))):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w=
      microscopicChemicalHolonomySource Y z h u:=by
  have E(a:CoeffIndex N):HasDerivAt (fun t=>trueRows k (τt t) (Yt t) (zt t) a) 0 0:=by
    apply (hasDerivAt_const (0:ℂ) (1:ℂ)).congr_of_eventuallyEq
    filter_upwards [B] with t T
    exact congrFun (trueRows_at_vacuum T) a
  funext a
  cases a with
  | inl i =>
    have H:=true_lower_row_source_log_derivative (u:=u) (τt:=τt) Y0 z0 ny D V R S i
    exact sub_eq_zero.mp (H.unique (E (.inl i)))
  | inr j =>
    have H:=true_upper_row_source_log_derivative Y0 z0 τ0 ny D V U R S j
    exact sub_eq_zero.mp (H.unique (E (.inr j)))

theorem actual_log_drift_barycenters (h:Flavors)(u:ℂ)
    (E:(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w=
      microscopicChemicalHolonomySource Y z h u):
    (k:ℂ)*((∑j:Fin N,w (.inr j))-(∑i:Fin N,w (.inl i)))= -(N:ℂ)*u:=by
  have L(i:Fin N): (k:ℂ)*w (.inl i)+
    (∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))=
      ∑j:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h:=by
    have A:=congrFun E (.inl i)
    rw [original_lower_log_action] at A
    exact A
  have H(j:Fin N): (k:ℂ)*w (.inr j)+
    (∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))=
      (∑i:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h)-u:=by
    have A:=congrFun E (.inr j)
    rw [original_upper_log_action] at A
    exact A
  have L':=(sum_congr (rfl: (univ:Finset (Fin N))=univ) (fun i _=>L i))
  have H':=(sum_congr (rfl: (univ:Finset (Fin N))=univ) (fun j _=>H j))
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at L' H'
  rw [Finset.sum_comm (f:=fun j i=>tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i))),
    Finset.sum_comm (f:=fun j i=>microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h)] at H'
  linear_combination H'-L'

theorem active_actual_chemical_holonomy_drift_unique (V:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ):
    ∃!w:CoeffPoint N,(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w=
      microscopicChemicalHolonomySource Y z h u:=by
  let J:=originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)
  have H:(originalJacobian k τ Y (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E;apply V.2;simp [handleElement,E]
  rw [original_on_solutions V.1.2.2.2] at H
  have Inj:Function.Injective J.mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    (J.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr H))
  have Surj:Function.Surjective J.mulVec:=Matrix.mulVec_surjective_iff_isUnit.mpr
    (J.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr H))
  obtain ⟨w,E⟩:=Surj (microscopicChemicalHolonomySource Y z h u)
  exact ⟨w,E,fun v F=>Inj (F.trans E.symm)⟩

#print axioms actual_branch_chemical_holonomy_linear_system
#print axioms actual_log_drift_barycenters
#print axioms active_actual_chemical_holonomy_drift_unique
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
