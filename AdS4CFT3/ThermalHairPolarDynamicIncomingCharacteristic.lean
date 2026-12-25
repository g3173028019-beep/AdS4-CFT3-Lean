import AdS4CFT3.ThermalHairPolarDynamicIncomingPackets

/-!
# Actual characteristic rows of the two-column incoming Lagrangian plane

The source map has metric and logarithmic scalar rows.
Its Dirichlet determinant and Robin determinant are
computed from the actual normalized incoming columns.
The proved physical spanning/IVP result supplies both
directions of the exact original mode criterion, even
for an arbitrary canonical-phase-decaying OnShell mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem two_source_kernel_iff {M N A B:ℂ}:
    M*B-N*A=0↔∃c v:ℂ,(c≠0∨v≠0)∧M*c+N*v=0∧A*c+B*v=0:=by
  constructor
  · intro D
    by_cases h:M≠0∨N≠0
    · refine ⟨N,-M,?_,by ring,?_⟩
      · rcases h with h|h
        · exact Or.inr (neg_ne_zero.mpr h)
        · exact Or.inl h
      · linear_combination -D
    · push_neg at h
      by_cases k:A≠0∨B≠0
      · refine ⟨B,-A,?_,by simp [h.1,h.2],by ring⟩
        rcases k with k|k
        · exact Or.inr (neg_ne_zero.mpr k)
        · exact Or.inl k
      · push_neg at k
        exact ⟨1,0,Or.inl one_ne_zero,by simp [h.1,h.2],by simp [k.1,k.2]⟩
  · rintro ⟨c,v,n,p,q⟩
    rcases n with h|h
    · have E:(M*B-N*A)*c=0:=by linear_combination B*p-N*q
      exact (mul_eq_zero.mp E).resolve_right h
    · have E:(M*B-N*A)*v=0:=by linear_combination M*q-A*p
      exact (mul_eq_zero.mp E).resolve_right h

namespace PhysicalIncomingBasis

variable {P:PhysicalWeylProblem} {z:ℂ}

def dirichletDet (C:PhysicalIncomingBasis P z):ℂ:=C.m 0*C.α 1-C.m 1*C.α 0
def scalarNumerator (C:PhysicalIncomingBasis P z):ℂ:=C.m 0*C.β 1-C.m 1*C.β 0
def robinDet (C:PhysicalIncomingBasis P z) (κ:ℝ):ℂ:=
  (κ:ℂ)*C.dirichletDet-C.scalarNumerator

theorem robin_det_rows (C:PhysicalIncomingBasis P z) (κ:ℝ):
    C.robinDet κ=C.m 0*((κ:ℂ)*C.α 1-C.β 1)-C.m 1*((κ:ℂ)*C.α 0-C.β 0):=by
  unfold robinDet dirichletDet scalarNumerator
  ring

theorem combine_nonzero_at_matching_point (C:PhysicalIncomingBasis P z) {a b:ℂ}
    (nonzero:a≠0∨b≠0):
    waveCombine a b (C.w 0) (C.w 1) C.r₀≠0:=by
  intro Z
  let u:=actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z
  let w:=waveCombine a b (C.w 0) (C.w 1)
  have Y:stateCell (u w C.r₀)=0:=by
    rw [actual_stateCell_is_reduced]
    unfold reducedCanonicalCurve reducedCurve
    change encode C.r₀ (P.d C.r₀) (P.s C.r₀) (P.Z C.r₀) (P.p C.r₀) (P.b C.r₀) P.g P.lam 0
      ((reducedCurve (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) P.lam z w C.r₀))=0
    dsimp [reducedCurve,read]
    change w C.r₀=0 at Z
    rw [Z]
    funext i;fin_cases i <;> simp [encode,phasePack,gravMomentum,scalarMomentum]
  have eq:(∑i:Fin 2,(![a,b]:Fin 2→ℂ) i•stateCell (u (C.w i) C.r₀))=0:=by
    rw [←Y,Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,actual_stateCell_is_reduced]
    funext i
    exact (reduced_canonical_linear _ _ _ _ _ _ _ _ _ _ _ _ _ i).symm
  have h:=Fintype.linearIndependent_iff.mp C.independent ![a,b] eq
  rcases nonzero with n|n
  · exact n (h 0)
  · exact n (h 1)

theorem dirichlet_free_of_det_ne (B:WeylBackground P) (zn:z≠0)
    (C:PhysicalIncomingBasis P z) (D:C.dirichletDet≠0):DirichletFree P z:=by
  intro β w W
  obtain ⟨a,b,E⟩:=C.spans_original B zn W.toIncoming
  have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
  obtain ⟨m,h,_⟩:=incoming_packets_same_trace B.mupos W.toIncoming Y E
  have M:C.m 0*a+C.m 1*b=0:=by simpa only [mul_comm] using m.symm
  have A:C.α 0*a+C.α 1*b=0:=by simpa only [mul_comm] using h.symm
  have e:C.dirichletDet*a=0:=by unfold dirichletDet;linear_combination C.α 1*M-C.m 1*A
  have f:C.dirichletDet*b=0:=by unfold dirichletDet;linear_combination C.m 0*A-C.α 0*M
  have z1: a=0:=(mul_eq_zero.mp e).resolve_left D
  have z2: b=0:=(mul_eq_zero.mp f).resolve_left D
  intro r hr
  rw [E r hr,z1,z2]
  funext i;simp [waveCombine,cellCombine]

theorem dirichlet_free_iff (B:WeylBackground P) (zn:z≠0) (C:PhysicalIncomingBasis P z):
    DirichletFree P z↔C.dirichletDet≠0:=by
  refine ⟨?_,dirichlet_free_of_det_ne B zn C⟩
  intro D h
  obtain ⟨a,b,n,M,A⟩:=two_source_kernel_iff.mp h
  let w:=waveCombine a b (C.w 0) (C.w 1)
  have Y:IncomingPacket P z 0 0 (a*C.β 0+b*C.β 1) w:=by
    have y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
    have m:a*C.m 0+b*C.m 1=0:=by simpa only [mul_comm] using M
    have α:a*C.α 0+b*C.α 1=0:=by simpa only [mul_comm] using A
    simpa only [m,α] using y
  exact C.combine_nonzero_at_matching_point n (D Y.toWeyl C.r₀ C.ordinary)

def unitScalarResponse (C:PhysicalIncomingBasis P z):ℂ:=C.scalarNumerator/C.dirichletDet

theorem unit_response_solved (C:PhysicalIncomingBasis P z) (D:C.dirichletDet≠0):
    UnitWeylSolved P z C.unitScalarResponse:=by
  let a:ℂ:= -C.m 1/C.dirichletDet
  let b:ℂ:= C.m 0/C.dirichletDet
  have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
  have M:a*C.m 0+b*C.m 1=0:=by dsimp [a,b];field_simp [D] <;> ring
  have A:a*C.α 0+b*C.α 1=1:=by
    dsimp [a,b]
    field_simp [D]
    unfold dirichletDet;ring
  have B':a*C.β 0+b*C.β 1=C.unitScalarResponse:=by
    dsimp [a,b,unitScalarResponse,scalarNumerator]
    field_simp [D] <;> ring
  rw [M,A,B'] at Y
  exact ⟨_,Y.toWeyl⟩

theorem robin_mode_iff_det_zero (B:WeylBackground P) (zn:z≠0)
    (C:PhysicalIncomingBasis P z) (κ:ℝ):
    RealRobinMode P κ z↔C.robinDet κ=0:=by
  rw [C.robin_det_rows]
  constructor
  · rintro ⟨α,w,W,N⟩
    obtain ⟨a,b,E⟩:=C.spans_original B zn W.toIncoming
    have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
    obtain ⟨m,s,t⟩:=incoming_packets_same_trace B.mupos W.toIncoming Y E
    have nonzero:a≠0∨b≠0:=by
      by_contra! h
      obtain ⟨r,hr,n⟩:=N
      apply n
      rw [E r hr,h.1,h.2]
      funext i;simp [waveCombine,cellCombine]
    apply two_source_kernel_iff.mpr
    refine ⟨a,b,nonzero,?_,?_⟩
    · simpa only [mul_comm] using m.symm
    · linear_combination t-(κ:ℂ)*s
  · intro D
    obtain ⟨a,b,n,M,S⟩:=two_source_kernel_iff.mp D
    let α:=a*C.α 0+b*C.α 1
    let w:=waveCombine a b (C.w 0) (C.w 1)
    have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
    have m:a*C.m 0+b*C.m 1=0:=by simpa only [mul_comm] using M
    have β:a*C.β 0+b*C.β 1=(κ:ℂ)*α:=by dsimp [α];linear_combination -S
    rw [m,β] at Y
    exact ⟨α,w,Y.toWeyl,⟨C.r₀,C.ordinary,C.combine_nonzero_at_matching_point n⟩⟩

theorem robin_at_dirichlet_root (B:WeylBackground P) (zn:z≠0) (C:PhysicalIncomingBasis P z)
    (D:C.dirichletDet=0) (κ:ℝ):
    RealRobinMode P κ z↔C.scalarNumerator=0:=by
  rw [C.robin_mode_iff_det_zero B zn κ]
  simp [robinDet,D]

#print axioms PhysicalIncomingBasis.dirichlet_free_iff
#print axioms PhysicalIncomingBasis.robin_mode_iff_det_zero
end PhysicalIncomingBasis
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
