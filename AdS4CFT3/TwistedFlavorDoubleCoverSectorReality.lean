import AdS4CFT3.TwistedFlavorDoubleCoverPositiveReal
import AdS4CFT3.TwistedFlavorDoubleCoverFullIndex
/-! # Conjugation preserves each term of the order-two sector decomposition
Reality of the total index alone does not imply that its fixed and free
contributions are separately real. On actual root spectra conjugation
commutes with squaring, and the antiunitary involution therefore
restricts to the fixed sector; its reduced partner is exactly the
conjugate reduced vacuum. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical

theorem anti_orbit_rep {n k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y){o:Orbit n k 1 Y}{z:Point n}
    (on:o.val=supportOrbit z):(antiOrbit hk h o).val=supportOrbit (anti z):=by
  have own:=support_self (rep o);rw [←(rep_spec o).2.2,on] at own;obtain ⟨g,e⟩:=own
  change supportOrbit (anti (rep o))=supportOrbit (anti z)
  rw [←e,anti_perm,support_act]

theorem physical_fixed_anti_closed {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y)(q:Fixed m k 1 Y):
    centerAt (minusCenter k) (antiOrbit (by omega:0<2*k) h q.val)=antiOrbit (by omega:0<2*k) h q.val:=by
  obtain ⟨z,_,_,_,_,_,on⟩:=(fixed_iff_original_cover hk (phase_nz h) q.val).mp q.property
  apply original_rep_is_lift_fixed (z:=anti z)
  rw [anti_orbit_rep _ h on,anti_lifts]

def fixedAnti {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y)(q:Fixed m k 1 Y):Fixed m k 1 Y:=
  ⟨antiOrbit (by omega) h q.val,physical_fixed_anti_closed hk h q⟩
theorem fixed_anti_involutive {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    Function.Involutive (fixedAnti (m:=m) hk h):=fun q=>Subtype.ext (anti_orbit_involutive (by omega) h q.val)
theorem descent_commutes_with_anti {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y)
    {q:Fixed m k 1 Y}{o:Orbit m k 1 (squareY Y)}(d:Descends q o):
    Descends (fixedAnti hk h q) (antiOrbit hk (square_physical_phase h) o):=by
  obtain ⟨z,big,small⟩:=d
  refine ⟨anti z,?_,?_⟩
  · change (antiOrbit (by omega) h q.val).val=_
    rw [anti_orbit_rep _ h big,anti_lifts]
  · rw [anti_orbit_rep hk (square_physical_phase h) small,anti_square]

theorem fixed_sector_real {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    starRingEnd ℂ (fixedSectorSum (m:=m) (τ:=1) hk (phase_nz h))=fixedSectorSum (m:=m) (τ:=1) hk (phase_nz h):=by
  letI:Fintype (Fixed m k 1 Y):=fixedFinite hk (phase_nz h)
  let σ:Equiv.Perm (Fixed m k 1 Y):=Function.Involutive.toPerm _ (fixed_anti_involutive hk h)
  have w(q:Fixed m k 1 Y):starRingEnd ℂ (weight q.val)=weight (σ q).val:=(anti_orbit_weight (by omega) h q.val).symm
  simp only [fixedSectorSum,map_sum,w];exact Equiv.sum_comp σ (fun q=>weight q.val)
theorem complement_half_real {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    starRingEnd ℂ (complementHalfSum (m:=m) (τ:=1) hk (phase_nz h))=complementHalfSum (m:=m) (τ:=1) hk (phase_nz h):=by
  have e:=uninserted_physical_reality (N:=m+m) (by omega:0<2*k) h
  rw [complete_index_decomposition hk (phase_nz h),←exact_fixed_sector_sum,map_add,map_mul,map_ofNat,fixed_sector_real hk h] at e
  exact mul_left_cancel₀ (by norm_num: (2:ℂ)≠0) (add_left_cancel e)

theorem projective_descends {m:ℕ}{z:Point m}(sep:separated (squarePoint z))(h:ProjectiveReal (liftPoint z)):
    ProjectiveReal (squarePoint z):=by
  obtain ⟨c,cn,on⟩:=h
  have se:separated (squarePoint (dilate c z)):=by rw [dilation_square];exact dilation_separated (pow_ne_zero _ cn) sep
  rw [anti_lifts,←dilation_lifts] at on
  have sq:=equivalent_cover_implies_equivalent_square se on
  rw [anti_square,dilation_square] at sq
  exact ⟨c^2,pow_ne_zero _ cn,sq⟩

theorem center_orbit_rep {n k:ℕ}{Y:Four}{τ:ℂ}(c:rootsOfUnity k ℂ){o:Orbit n k τ Y}{z:Point n}
    (on:o.val=supportOrbit z):(centerAt c o).val=supportOrbit (dilate (c.val:ℂ) z):=by
  have own:=support_self (rep o);rw [←(rep_spec o).2.2,on] at own;obtain ⟨g,e⟩:=own
  change supportOrbit (dilate (c.val:ℂ) (rep o))=_
  rw [←e,show dilate (c.val:ℂ) (act g z)=act g (dilate (c.val:ℂ) z) by rfl,support_act]

def RealUpToCenter {m k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y)(q:Fixed m k 1 Y):Prop:=
  ∃c:rootsOfUnity (2*k) ℂ,antiOrbit (by omega) h q.val=centerAt c q.val

/-- Holds at any reduced rank m>0. A negative real fixed-sector weight
cannot occur at a projectively self-conjugate vacuum. -/
theorem real_up_to_center_fixed_positive {m k:ℕ}{Y:Four}(hm:0<m)(hk:0<k)(h:PhysicalPhase Y)
    (q:Fixed m k 1 Y)(p:RealUpToCenter hk h q):∃a:ℝ,0<a ∧ weight q.val=(a:ℂ):=by
  obtain ⟨z,nz,R,sol,base,odd,on⟩:=(fixed_iff_original_cover hk (phase_nz h) q.val).mp q.property
  obtain ⟨c,e⟩:=p
  have red:=true_domain hk (fun i=>pow_ne_zero 2 (phase_nz h i)) sol base
  have up:ProjectiveReal (liftPoint z):=by
    refine ⟨(c.val:ℂ),c.val.ne_zero,?_⟩
    rw [←anti_orbit_rep (by omega:0<2*k) h on,←center_orbit_rep c on,e]
  obtain ⟨a,pos,w⟩:=projectively_real_cover_positive hm hk h nz R sol ((original_cover_active_iff nz R sol base).mpr odd)
    (projective_descends red.2.2.1 up)
  exact ⟨a,pos,(every_weighted_rep (by omega:0<2*k) (phase_nz h) on).2.1.symm.trans w⟩

#print axioms descent_commutes_with_anti
#print axioms complement_half_real
#print axioms real_up_to_center_fixed_positive
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
