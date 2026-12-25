import AdS4CFT3.TwistedABJMActualSplitPhysicalRecoveryError
/-! # Normalized genuine physical upper recovery by coarse continuum cells

For any ordered, guard-separated trial lattice cells with
their actual finite occupancies, the true original saddle
normalized Yang--Yang energy is bounded above by the explicit
coarse continuum expression evaluated at the actual cell mean
angles. The only errors are the uniform microscopic diagonal,
guard tail, and within-cell CS displacement terms quantified
below. In particular this is uniform over every microscopic
mark choice at the true physical saddle, not merely the
constant-angle lattice test.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set
open AdS4CFT3.Twisted
variable {N k:ℕ} {A B d:ℝ}

theorem actual_split_physical_coarse_recovery_upper{C:Type*}[Fintype C]
    (hN:0<N)(hk:0<k)(m:C→ℕ)(hm:∀c,0<m c)(e:(Σc:C,Fin (m c))≃Fin N)
    (P:actualSplitNaturalParameters A B)(D:-d∈actualSplitAllowedAngles A B)
    (S:ActualSplitControlledSaddle N k A B d)
    (x:ActualPairedRealPoint N)(Ord:Monotone x)(base len center:C→ℝ)(len0:∀c,0<len c)
    {G η:ℝ}(η0:0≤η)
    (Mesh:∀c i,x (e ⟨c,i⟩)=base c+(Real.sqrt (N:ℝ)*len c/(m c:ℝ))*(i.val:ℝ))
    (Sep:∀c q:C,c≠q→∀i j,G≤|x (e ⟨c,i⟩)-x (e ⟨q,j⟩)|)
    (Near:∀c i,|x (e ⟨c,i⟩)-Real.sqrt (N:ℝ)*center c|≤Real.sqrt (N:ℝ)*η):
    actualSplitPhysicalRenorm k A B d (actualSplitPhysicalRadialPoint hN S) S.δ/
      ((N:ℝ)*Real.sqrt (N:ℝ))≤
      (∑c:C,actualSplitPhysicalCoarseCellValue k A B d (len c) ((m c:ℝ)/(N:ℝ)) (center c)
        (actualSplitMarkedMean (fun i=>S.δ (e ⟨c,i⟩))))+
        8/Real.sqrt (N:ℝ)+8*Real.sqrt (N:ℝ)*Real.exp (-G)+(k:ℝ)*η/2:=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have s0:=Real.sqrt_pos.mpr n0
  have s2:=Real.sq_sqrt n0.le
  let R:ℝ:=(N:ℝ)*Real.sqrt (N:ℝ)
  have R0:0 < R :=by unfold R;positivity
  let s (c:C) :ℝ:=Real.sqrt (N:ℝ)*len c/(m c:ℝ)
  let v (c:C) :ℝ:=actualSplitMarkedMean (fun i=>S.δ (e ⟨c,i⟩))
  let p (c:C) :ℝ:=(m c:ℝ)/(N:ℝ)
  let mass (c:C) :ℝ:=bethePoly (actualSplitCenteredCharges A B) (v c)/(2*Real.pi)
  let q:ℝ:=(k:ℝ)/(2*Real.pi)
  let Self:=∑c:C,(m c:ℝ)*actualSplitPhysicalKernel A B (v c) 0
  let Bulk:=∑c:C,(m c:ℝ)*(mass c/s c)
  let Guard:=8*(N:ℝ)^2*Real.exp (-G)
  let CS:=∑i:Fin N,(d+S.δ i)*x i
  let CSapprox:=∑c:C,(m c:ℝ)*(d+v c)*(Real.sqrt (N:ℝ)*center c)
  have pos(c:C):0<s c:=by
    have a0:0<(m c:ℝ):=by exact_mod_cast hm c
    unfold s;positivity [len0 c]
  have E:=actual_split_physical_original_recovery_cells_upper hN hk m hm e P D S x Ord base s pos G Mesh Sep
  have F:(∑c:C,(m c:ℝ)*(actualSplitPhysicalKernel A B (v c) 0+
        bethePoly (actualSplitCenteredCharges A B) (v c)/(2*Real.pi*s c)))=Self+Bulk:=by
    unfold Self Bulk mass
    simp only [mul_add,Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    ring
  change _≤(∑c:C,(m c:ℝ)*(actualSplitPhysicalKernel A B (v c) 0+
      bethePoly (actualSplitCenteredCharges A B) (v c)/(2*Real.pi*s c)))+Guard-q*CS at E
  rw [F] at E
  have BulkEq:Bulk/R=∑c:C,p c^2/len c*mass c:=by
    unfold Bulk
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    have mc:(m c:ℝ)≠0:=by exact_mod_cast (hm c).ne'
    unfold s p R
    field_simp [n0.ne',s0.ne',mc,(len0 c).ne']
    ring_nf
    rw [s2]
    <;> ring
  have CSEq:CSapprox/R=∑c:C,center c*p c*(d+v c):=by
    unfold CSapprox
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c _
    unfold p R
    field_simp [n0.ne',s0.ne']
    <;>ring
  have J:|CS-CSapprox|≤Real.pi*R*η:=by
    have T:=actual_split_physical_cell_CS_error hN m hm e P D x S.δ (actual_split_saddle_allowed S) center η0 Near
    convert T using 1 <;> unfold R <;>ring
  have J2:CSapprox-CS≤Real.pi*R*η:=by linarith [(abs_le.mp J).1]
  have J3:-q*(CS/R)≤ -q*(CSapprox/R)+(k:ℝ)*η/2:=by
    have q0:0≤q:=by unfold q;positivity
    have T:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left J2 q0) R0.le
    have ID:q*(Real.pi*R*η)/R=(k:ℝ)*η/2:=by unfold q;field_simp [R0.ne',Real.pi_ne_zero] <;>ring
    rw [ID,show q*(CSapprox-CS)/R=q*(CSapprox/R)-q*(CS/R) by ring] at T
    linarith
  have G0:(Self+Guard)/R≤8/Real.sqrt (N:ℝ)+8*Real.sqrt (N:ℝ)*Real.exp (-G):=
    actual_split_physical_cell_self_guard_scaled hN m hm e P S.δ (actual_split_saddle_allowed S) G
  have Q:=div_le_div_of_nonneg_right E R0.le
  have U:actualSplitPhysicalRenorm k A B d (actualSplitPhysicalRadialPoint hN S) S.δ/R≤
      (Self+Guard)/R+Bulk/R-q*(CS/R):=by
    convert Q using 1 <;>ring
  have V:=add_le_add (add_le_add G0 (le_of_eq BulkEq)) J3
  rw [sub_eq_add_neg,←neg_mul] at U
  have W:=U.trans V
  rw [CSEq] at W
  change actualSplitPhysicalRenorm k A B d (actualSplitPhysicalRadialPoint hN S) S.δ/R≤_
  have Exact:(∑c:C,p c^2/len c*mass c)-q*(∑c:C,center c*p c*(d+v c))=
    ∑c:C,actualSplitPhysicalCoarseCellValue k A B d (len c) (p c) (center c) (v c):=by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _
    unfold actualSplitPhysicalCoarseCellValue mass q
    ring
  change _≤(∑c:C,actualSplitPhysicalCoarseCellValue k A B d (len c) (p c) (center c) (v c))+
    8/Real.sqrt (N:ℝ)+8*Real.sqrt (N:ℝ)*Real.exp (-G)+(k:ℝ)*η/2
  rw [←Exact]
  linarith

#print axioms actual_split_physical_coarse_recovery_upper
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
