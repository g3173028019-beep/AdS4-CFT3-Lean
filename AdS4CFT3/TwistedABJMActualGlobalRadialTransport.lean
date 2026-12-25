import AdS4CFT3.TwistedABJMActualGlobalRadialRows
/-! Exact physical radial-discrepancy work under arbitrary real test
functions, summing the true lower and upper rows with opposite signs.
For Lipschitz test functions the near-wall logarithmic divergence is
cancelled by the true radial gap. Holds for EVERY original regular
vacuum, not merely an assumed root family or coherent sector. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualGlobalRadialDiscrepancy(z:CoeffPoint N)(f:ℝ→ℝ):ℝ:=
    (∑i:Fin N,actualGlobalLowerLogRadius z i*f (actualGlobalLowerLogRadius z i))-
    (∑j:Fin N,actualGlobalUpperLogRadius z j*f (actualGlobalUpperLogRadius z j))

def actualGlobalRadialOverlap(z:CoeffPoint N):ℝ:=
  ∑i:Fin N,∑j:Fin N,actualGlobalRadialWorkKernel |actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|

theorem actual_global_radial_discrepancy_identity (T:‖τ‖=1)(U:∀a,‖Y a‖=1)
    (V:OriginalRegularVacuum k τ Y z)(f:ℝ→ℝ):
    (k:ℝ)*actualGlobalRadialDiscrepancy z f=
      ∑i:Fin N,∑j:Fin N,(f (actualGlobalUpperLogRadius z j)-f (actualGlobalLowerLogRadius z i))*actualGlobalMatterForce Y z i j:=by
  let a:=actualGlobalLowerLogRadius z
  let b:=actualGlobalUpperLogRadius z
  let F:=actualGlobalMatterForce Y z
  obtain ⟨L,H⟩:=actual_global_real_rows T U V
  have A(i:Fin N):(k:ℝ)*(a i*f (a i))=∑j:Fin N,-(f (a i)*F i j):=by
    rw [sum_neg_distrib,←mul_sum]
    have P:(k:ℝ)*a i+∑j:Fin N,F i j=0:=L i
    linear_combination f (a i)*P
  have B(j:Fin N):(k:ℝ)*(b j*f (b j))=∑i:Fin N,-(f (b j)*F i j):=by
    rw [sum_neg_distrib,←mul_sum]
    have P:(k:ℝ)*b j+∑i:Fin N,F i j=0:=H j
    linear_combination f (b j)*P
  have C:(∑j:Fin N,∑i:Fin N,-(f (b j)*F i j))=∑i:Fin N,∑j:Fin N,-(f (b j)*F i j):=sum_comm
  change (k:ℝ)*((∑i:Fin N,a i*f (a i))-(∑j:Fin N,b j*f (b j)))=_
  rw [mul_sub,mul_sum,mul_sum]
  simp_rw [A,B]
  rw [C,←sum_sub_distrib]
  apply sum_congr rfl;intro i _
  rw [←sum_sub_distrib]
  apply sum_congr rfl;intro j _
  change -(f (a i)*F i j)- -(f (b j)*F i j)=(f (b j)-f (a i))*F i j
  ring

theorem actual_global_radial_transport_pair (U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)
    (f:ℝ→ℝ){L:ℝ}(L0:0≤L)(H:∀a b:ℝ,|f b-f a|≤L*|b-a|)(i j:Fin N):
    |(f (actualGlobalUpperLogRadius z j)-f (actualGlobalLowerLogRadius z i))*actualGlobalMatterForce Y z i j|≤
      4*L*actualGlobalRadialWorkKernel |actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|:=by
  let a:=actualGlobalLowerLogRadius z i
  let b:=actualGlobalUpperLogRadius z j
  let F:=actualGlobalMatterForce Y z i j
  change |(f b-f a)*F|≤4*L*actualGlobalRadialWorkKernel |b-a|
  calc
    _=|f b-f a| * |F|:=abs_mul _ _
    _≤(L*|b-a|)*|F|:=mul_le_mul_of_nonneg_right (H a b) (abs_nonneg _)
    _=L * |(b-a)*F|:=by rw [abs_mul];ring
    _≤L*(4*actualGlobalRadialWorkKernel |b-a|):=mul_le_mul_of_nonneg_left (actual_global_radial_pair_work U V i j) L0
    _=_:=by ring

theorem actual_global_radial_transport_bound (T:‖τ‖=1)(U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)
    (f:ℝ→ℝ){L:ℝ}(L0:0≤L)(H:∀a b:ℝ,|f b-f a|≤L*|b-a|):
    (k:ℝ)*|actualGlobalRadialDiscrepancy z f|≤4*L*actualGlobalRadialOverlap z:=by
  let g(i j:Fin N):ℝ:=(f (actualGlobalUpperLogRadius z j)-f (actualGlobalLowerLogRadius z i))*actualGlobalMatterForce Y z i j
  have E:|(k:ℝ)*actualGlobalRadialDiscrepancy z f|=|∑i:Fin N,∑j:Fin N,g i j|:=
    congrArg abs (actual_global_radial_discrepancy_identity T U V f)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at E
  rw [E]
  calc
    _≤∑i:Fin N,|∑j:Fin N,g i j|:=abs_sum_le_sum_abs _ _
    _≤∑i:Fin N,∑j:Fin N,|g i j|:=sum_le_sum fun i _=>abs_sum_le_sum_abs _ _
    _≤∑i:Fin N,∑j:Fin N,4*L*actualGlobalRadialWorkKernel |actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i|:=
      sum_le_sum fun i _=>sum_le_sum fun j _=>actual_global_radial_transport_pair U V f L0 H i j
    _=_:=by unfold actualGlobalRadialOverlap;simp_rw [mul_sum]

theorem actual_global_radial_overlap_bound (z:CoeffPoint N):actualGlobalRadialOverlap z≤(N:ℝ)^2:=by
  unfold actualGlobalRadialOverlap
  calc
    _≤∑_i:Fin N,∑_j:Fin N,(1:ℝ):=sum_le_sum fun i _=>sum_le_sum fun j _=>
      (global_radial_work_kernel_bounds (abs_nonneg (actualGlobalUpperLogRadius z j-actualGlobalLowerLogRadius z i))).2
    _=_:=by simp;ring

theorem actual_global_radial_transport_uniform (T:‖τ‖=1)(U:∀a,‖Y a‖=1)(V:OriginalRegularVacuum k τ Y z)
    (f:ℝ→ℝ){L:ℝ}(L0:0≤L)(H:∀a b:ℝ,|f b-f a|≤L*|b-a|):
    (k:ℝ)*|actualGlobalRadialDiscrepancy z f|≤4*L*(N:ℝ)^2:=
  (actual_global_radial_transport_bound T U V f L0 H).trans
    (mul_le_mul_of_nonneg_left (actual_global_radial_overlap_bound z) (by positivity))

#print axioms actual_global_radial_discrepancy_identity
#print axioms actual_global_radial_transport_bound
#print axioms actual_global_radial_transport_uniform
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
