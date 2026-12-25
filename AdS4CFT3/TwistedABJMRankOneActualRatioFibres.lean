import AdS4CFT3.TwistedABJMRankOneStrictBoundaryFixture
import Mathlib.RingTheory.RootsOfUnity.Complex
/-! # Genuine abelian Bethe spectrum at arbitrary nonzero topological fugacity

For rank one, r=y/x must obey τ r^k=1 and the actual
one-pair matter factor is nonzero precisely at regular
r. The lower Chern-Simons equation fixes x^k=M(r)⁻¹,
leaving exactly k center lifts for each regular ratio.
Every combination gives an active original root because
the actual two-color Jacobian is nonsingular for k>0.

This yields a canonical finite label set for the true
symmetric quotient spectrum without importing a
specialized τ=1/genus-three formula. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem rank_one_matter_nonzero {Y:Flavors}(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r):
    matter Y r≠0:=mul_ne_zero (mul_ne_zero (ny 0) (ny 1)) (div_ne_zero R.1 R.2)

theorem rank_one_rows_det_equations {k:ℕ}{τ:ℂ}{Y:Flavors}{x y:Fin 1→ℂ}
    (nx:x 0≠0)(R:regular Y (y 0/x 0))(ny:∀a,Y a≠0):
    solutions k τ Y x y↔
      (x 0)^k=(matter Y (y 0/x 0))⁻¹∧τ*(y 0/x 0)^k=1:=by
  have M:matter Y (y 0/x 0)≠0:=rank_one_matter_nonzero ny R
  constructor
  · intro S
    have L:=S.1 0
    have U:=S.2 0
    simp only [lowRow,highRow,Fin.prod_univ_one] at L U
    have A:(x 0)^k=(matter Y (y 0/x 0))⁻¹:=by
      calc
        _=(x 0)^k*matter Y (y 0/x 0)*(matter Y (y 0/x 0))⁻¹:=by rw [mul_assoc,mul_inv_cancel₀ M,mul_one]
        _=_:=by rw [L,one_mul]
    refine ⟨A,?_⟩
    rw [div_pow,←mul_div_assoc,A,div_inv_eq_mul]
    simpa only [mul_assoc] using U
  · rintro ⟨L,U⟩
    have A:(x 0)^k*matter Y (y 0/x 0)=1:=by rw [L,inv_mul_cancel₀ M]
    have D:τ*(y 0)^k=(x 0)^k:=by
      rw [div_pow,←mul_div_assoc] at U
      simpa only [one_mul] using (div_eq_iff (pow_ne_zero _ nx)).mp U
    have C:τ*((y 0)^k*matter Y (y 0/x 0))=1:=by rw [←mul_assoc,D,A]
    constructor
    · intro i
      have E:i=0:=Subsingleton.elim _ _
      rw [E]
      simpa only [lowRow,Fin.prod_univ_one] using A
    · intro j
      have E:j=0:=Subsingleton.elim _ _
      rw [E]
      simpa only [highRow,Fin.prod_univ_one] using C

def rankOneRegularRatioFinset(k:ℕ)(τ:ℂ)(Y:Flavors):Finset ℂ:=
  (nthRootsFinset k τ⁻¹).filter (regular Y)

def rankOneCenterLiftFinset(k:ℕ)(Y:Flavors)(r:ℂ):Finset ℂ:=
  nthRootsFinset k (matter Y r)⁻¹

abbrev RankOneActualLabel(k:ℕ)(τ:ℂ)(Y:Flavors):=
  Σ r:↥(rankOneRegularRatioFinset k τ Y),↥(rankOneCenterLiftFinset k Y r.val)

theorem rank_one_regular_ratio_mem_iff {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0)(Y:Flavors)(r:ℂ):
    r∈rankOneRegularRatioFinset k τ Y↔regular Y r∧τ*r^k=1:=by
  rw [rankOneRegularRatioFinset,mem_filter,mem_nthRootsFinset hk]
  constructor
  · rintro ⟨E,R⟩
    exact ⟨R,by rw [E,mul_inv_cancel₀ nt]⟩
  · rintro ⟨R,E⟩
    refine ⟨?_,R⟩
    calc
      r^k=τ⁻¹*(τ*r^k):=by rw [←mul_assoc,inv_mul_cancel₀ nt,one_mul]
      _=_:=by rw [E,mul_one]

theorem rank_one_label_nonzero {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0)
    (q:RankOneActualLabel k τ Y):
    q.1.val≠0∧q.2.val≠0∧regular Y q.1.val∧τ*q.1.val^k=1∧q.2.val^k=(matter Y q.1.val)⁻¹:=by
  obtain ⟨R,T⟩:=(rank_one_regular_ratio_mem_iff hk nt Y q.1.val).mp q.1.property
  have X:= (mem_nthRootsFinset hk (matter Y q.1.val)⁻¹).mp q.2.property
  refine ⟨?_,?_,R,T,X⟩
  · intro H;rw [H,zero_pow hk.ne',mul_zero] at T;exact zero_ne_one T
  · intro H;rw [H,zero_pow hk.ne'] at X;exact (inv_ne_zero (rank_one_matter_nonzero ny R)) X.symm

def rankOneRootOfLabel {k:ℕ}{τ:ℂ}{Y:Flavors}(q:RankOneActualLabel k τ Y):CoeffPoint 1:=
  joinTuples (fun _=>q.2.val) (fun _=>q.2.val*q.1.val)

theorem rank_one_root_of_label_active {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0)
    (q:RankOneActualLabel k τ Y):ActiveOriginalVacuum k τ Y (rankOneRootOfLabel q):=by
  obtain ⟨nr,nx,R,T,X⟩:=rank_one_label_nonzero hk nt ny q
  let z:=rankOneRootOfLabel q
  have E:∀i j,upperTuple z j/lowerTuple z i=q.1.val:=fun i j=>by
    change q.2.val*q.1.val/q.2.val=q.1.val
    field_simp [nx]
  have Reg:configurationRegular Y (lowerTuple z) (upperTuple z):=
    ⟨fun _=>nx,fun _=>mul_ne_zero nx nr,fun i j=>by rw [E i j];exact R⟩
  have S:solutions k τ Y (lowerTuple z) (upperTuple z):=by
    apply (rank_one_rows_det_equations nx (Reg.2.2 0 0) ny).mpr
    rw [E]
    exact ⟨X,T⟩
  exact ⟨⟨fun _ _ _=>Subsingleton.elim _ _,fun _ _ _=>Subsingleton.elim _ _,Reg,S⟩,
    rank_one_regular_original_handle_nonzero hk z Reg S⟩

def rankOneLabelOfActiveRoot {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0)
    (z:ActiveOriginalPoint 1 k τ Y):RankOneActualLabel k τ Y:=by
  let r:=upperTuple z.val 0/lowerTuple z.val 0
  let x:=lowerTuple z.val 0
  have R:=z.property.1.2.2.1
  obtain ⟨X,T⟩:=(rank_one_rows_det_equations (R.1 0) (R.2.2 0 0) ny).mp z.property.1.2.2.2
  let rr:↥(rankOneRegularRatioFinset k τ Y):=⟨r,(rank_one_regular_ratio_mem_iff hk nt Y r).mpr ⟨R.2.2 0 0,T⟩⟩
  let xx:↥(rankOneCenterLiftFinset k Y rr.val):=⟨x,(mem_nthRootsFinset hk (matter Y rr.val)⁻¹).mpr X⟩
  exact ⟨rr,xx⟩

def rankOneLabelToActiveRoot {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0)
    (q:RankOneActualLabel k τ Y):ActiveOriginalPoint 1 k τ Y:=
  ⟨rankOneRootOfLabel q,rank_one_root_of_label_active hk nt ny q⟩

theorem rankOneLabelToActiveRoot_bijective {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0):
    Function.Bijective (rankOneLabelToActiveRoot hk nt ny):=by
  constructor
  · rintro ⟨r,x⟩ ⟨s,y⟩ H
    have E:=congrArg Subtype.val H
    have X:x.val=y.val:=congrFun E (Sum.inl 0)
    have W:x.val*r.val=y.val*s.val:=congrFun E (Sum.inr 0)
    have nx:x.val≠0:=(rank_one_label_nonzero hk nt ny ⟨r,x⟩).2.1
    rw [←X] at W
    have R:r=s:=Subtype.ext (mul_left_cancel₀ nx W)
    subst s
    have X':x=y:=Subtype.ext X
    subst y
    rfl
  · intro z
    let q:=rankOneLabelOfActiveRoot hk nt ny z
    refine ⟨q,Subtype.ext ?_⟩
    funext u
    cases u with
    | inl i =>
      have E:i=0:=Subsingleton.elim _ _
      subst i
      rfl
    | inr j =>
      have E:j=0:=Subsingleton.elim _ _
      subst j
      change lowerTuple z.val 0*(upperTuple z.val 0/lowerTuple z.val 0)=upperTuple z.val 0
      field_simp [z.property.1.2.2.1.1 0]

def rankOneActualLabelsEquivActiveOriginal {k:ℕ}(hk:0<k){τ:ℂ}(nt:τ≠0){Y:Flavors}(ny:∀a,Y a≠0):
    RankOneActualLabel k τ Y≃ActiveOriginalPoint 1 k τ Y:=
  Equiv.ofBijective _ (rankOneLabelToActiveRoot_bijective hk nt ny)

theorem rank_one_center_fibre_cardinality {k:ℕ}(hk:0<k){Y:Flavors}(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r):
    (rankOneCenterLiftFinset k Y r).card=k:=by
  have w:=Complex.isPrimitiveRoot_exp k hk.ne'
  have n:(matter Y r)⁻¹≠0:=inv_ne_zero (rank_one_matter_nonzero ny R)
  rw [rankOneCenterLiftFinset,nthRootsFinset_def,Multiset.toFinset_card_of_nodup (w.nthRoots_nodup n),
    w.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ hk)]

#print axioms rankOneActualLabelsEquivActiveOriginal
#print axioms rank_one_center_fibre_cardinality
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
