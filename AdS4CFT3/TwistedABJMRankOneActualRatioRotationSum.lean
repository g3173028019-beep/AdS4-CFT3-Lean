import AdS4CFT3.TwistedABJMRankOneUniversalNeutralWilsonExterior
/-! # Actual fixed rotation coordinates for moving abelian ratio spectrum

For τ(r)=(r^k)^-1 and r≠0, every allowed relative root
is uniquely ωr with ω^k=1. The original active support
is the subset where the rotated ratio is physically
regular. This fixed finite rotation enumeration is exact
for arbitrary nonzero flavor fugacities and all integer
center-neutral winding, including exterior winding with
poles. It converts the moving genuine relative-root sum
to a fixed finite sum with regularity cutoff, useful to
isolate a single actual chiral pole in the full sum. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {k:ℕ}{Y H:Flavors}

def rankOneRatioTopologicalParam(k:ℕ)(r:ℂ):ℂ:=(r^k)⁻¹

theorem rank_one_ratio_topological_nonzero {r:ℂ}(nr:r≠0):
    rankOneRatioTopologicalParam k r≠0:=inv_ne_zero (pow_ne_zero _ nr)

def rankOneRotateAllRatios(hk:0<k){r:ℂ}(nr:r≠0):
    ↥(nthRootsFinset k (1:ℂ))≃↥(nthRootsFinset k (rankOneRatioTopologicalParam k r)⁻¹) where
  toFun w:=⟨w.val*r,by
    rw [mem_nthRootsFinset hk,mul_pow,(mem_nthRootsFinset hk _).mp w.property,one_mul]
    unfold rankOneRatioTopologicalParam
    rw [inv_inv]⟩
  invFun z:=⟨z.val/r,by
    rw [mem_nthRootsFinset hk,div_pow,(mem_nthRootsFinset hk _).mp z.property]
    unfold rankOneRatioTopologicalParam
    rw [inv_inv,div_self (pow_ne_zero _ nr)]⟩
  left_inv w:=Subtype.ext (by change w.val*r/r=w.val;field_simp [nr])
  right_inv z:=Subtype.ext (by change z.val/r*r=z.val;field_simp [nr])

theorem rank_one_rotated_regular_ratio_sum(hk:0<k){r:ℂ}(nr:r≠0)(Y:Flavors)(f:ℂ→ℂ):
    (∑z:↥(rankOneRegularRatioFinset k (rankOneRatioTopologicalParam k r) Y),f z.val)=
      ∑w:↥(nthRootsFinset k (1:ℂ)),if regular Y (w.val*r) then f (w.val*r) else 0:=by
  unfold rankOneRegularRatioFinset
  rw [Finset.sum_coe_sort,Finset.sum_filter,←Finset.sum_coe_sort]
  exact (Equiv.sum_comp (rankOneRotateAllRatios hk nr) (fun z=>if regular Y z.val then f z.val else 0)).symm

theorem rank_one_rotated_regular_ratio_sum_all_regular (hk:0<k){r:ℂ}(nr:r≠0)(Y:Flavors)
    (Reg:∀w:↥(nthRootsFinset k (1:ℂ)),regular Y (w.val*r))(f:ℂ→ℂ):
    (∑z:↥(rankOneRegularRatioFinset k (rankOneRatioTopologicalParam k r) Y),f z.val)=
      ∑w:↥(nthRootsFinset k (1:ℂ)),f (w.val*r):=by
  rw [rank_one_rotated_regular_ratio_sum hk nr]
  simp only [Reg,if_true]

theorem rank_one_universal_neutral_wilson_rotated_signed_sum {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k){r:ℂ}(nr:r≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (p:ℕ)(m:ℤ)(D:∑i:J,d i=(k:ℤ)*m):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=rankOneRatioTopologicalParam k r) upper d)=
      (k:ℂ)*∑w:↥(nthRootsFinset k (1:ℂ)),if regular Y (w.val*r) then
        rankOneUniversalNeutralWilsonSignedTerm k Y p m (rankOneMultitraceUpperWinding upper d) (w.val*r) else 0:=by
  rw [rank_one_universal_neutral_wilson_signed_regular_sum upper d hk (rank_one_ratio_topological_nonzero nr) ny B L p m D]
  rw [rank_one_rotated_regular_ratio_sum hk nr]

theorem rank_one_universal_neutral_wilson_rotated_all_regular_sum {J:Type*}[Fintype J](upper:J→Bool)(d:J→ℤ)
    (hk:0<k){r:ℂ}(nr:r≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (p:ℕ)(m:ℤ)(D:∑i:J,d i=(k:ℤ)*m)(Reg:∀w:↥(nthRootsFinset k (1:ℂ)),regular Y (w.val*r)):
    actualAllGenusInsertedIndex (N:=1) (2*p+1) (rankOneUniversalOddFlux p) (rank_one_universal_odd_flux_balanced p)
      ny B H (actualOrbitalMultiTrace (k:=k) (τ:=rankOneRatioTopologicalParam k r) upper d)=
      (k:ℂ)*∑w:↥(nthRootsFinset k (1:ℂ)),
        rankOneUniversalNeutralWilsonSignedTerm k Y p m (rankOneMultitraceUpperWinding upper d) (w.val*r):=by
  rw [rank_one_universal_neutral_wilson_rotated_signed_sum upper d hk nr ny B L p m D]
  simp only [Reg,if_true]

#print axioms rank_one_universal_neutral_wilson_rotated_signed_sum
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
