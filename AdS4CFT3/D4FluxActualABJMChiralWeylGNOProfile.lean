import AdS4CFT3.D4FluxActualABJMChiralSignedCoefficientBasis

/-! # Actual Weyl orbit of signed GNO profile on each chiral basis label

The actual signed residual chiral monomial has one unique
integer GNO flux per row. Its gauge-invariant magnetic
profile is the unordered multiset of those signed integers,
not merely their sum. The true row multiset label recovers
exactly this profile, with equal flux and empty rows kept.
This permits resolution of actual protected operator sectors
by the full matched-node GNO profile in addition to the
total topological charge. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualABJMChiralWeylGNOProfile
open D4FluxActualSingleFlavorDressingImage (ActualExponent)
open D4FluxActualMultiflavorResidualRing (row)
open D4FluxActualABJMChiralSignedRowSelection (signedWeight signedAllowed)
open D4FluxActualABJMChiralSignedGaussGrades (gauss topological signedTotal exact_gauss_profile exact_signed_charge)
open D4FluxActualResidualHomogeneousOrbitLabels (Assignment Label label actualExponent)
open D4FluxActualResidualHilbertSpace (representative representative_label)
open D4FluxActualABJMChiralSignedOrbitSector (SignedLabel labelAllowed label_allowed_assignment)
open D4FluxActualFiniteTupleWeylOrbits (bag)
variable {N D:ℕ}
def fluxOfRow (k:ℕ) (r:D4FluxActualMultiflavorResidualRing.Row):ℤ:=signedWeight r/(k:ℤ)
def fluxProfile (k:ℕ) (d:ActualExponent N):Multiset ℤ:=
  List.ofFn (fun i:Fin N=>fluxOfRow k (row d i))
def labelProfile (k:ℕ) (s:Label N 1 D):Multiset ℤ:=
  s.val.val.map (fun r=>fluxOfRow k r.val)
theorem profile_assignment (k:ℕ) (t:Assignment N 1 D):
    labelProfile k (label t)=fluxProfile k (actualExponent t):=by
  simp [labelProfile,label,bag,fluxProfile]
  rfl
theorem actual_flux_row {k:ℕ} (hk:0<k) {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m) (i:Fin N):
    fluxOfRow k (row d i)=m i:=by
  rw [fluxOfRow,h i,Int.mul_ediv_cancel_left _ (by exact_mod_cast hk.ne')]
theorem actual_flux_profile {k:ℕ} (hk:0<k) {d:ActualExponent N} {m:Fin N→ℤ} (h:gauss (k:=k) d m):
    fluxProfile k d=(List.ofFn m:Multiset ℤ):=by
  unfold fluxProfile
  simp_rw [actual_flux_row hk h]
theorem label_actual_profile {k:ℕ} (hk:0<k) {q:ℤ} {t:Assignment N 1 D}
    (ht:labelAllowed k q (label t)):
    ∃!m:Fin N→ℤ,gauss (k:=k) (actualExponent t) m∧labelProfile k (label t)=(List.ofFn m:Multiset ℤ):=by
  have ⟨m,H,uniq⟩:=(exact_gauss_profile hk (actualExponent t)).mp ((label_allowed_assignment t).mp ht).1
  refine ⟨m,⟨H,?_⟩,fun n hn=>uniq n hn.1⟩
  rw [profile_assignment,actual_flux_profile hk H]
theorem exact_label_topological_charge {k:ℕ} (hk:0<k) (q:ℤ) (s:SignedLabel N k D q):
    (k:ℤ)*(labelProfile k s.val).sum=q:=by
  let t:=representative s.val
  have L:label t=s.val:=representative_label _
  have S:labelAllowed k q (label t):=L.symm ▸ s.property
  obtain ⟨m,H,_⟩:=label_actual_profile hk S
  rw [←L,H.2]
  change (k:ℤ)*(List.ofFn m).sum=q
  rw [List.sum_ofFn]
  exact (exact_signed_charge H.1).symm.trans ((label_allowed_assignment t).mp S).2
end AdS4CFT3.D4FluxActualABJMChiralWeylGNOProfile
#print axioms AdS4CFT3.D4FluxActualABJMChiralWeylGNOProfile.label_actual_profile
#print axioms AdS4CFT3.D4FluxActualABJMChiralWeylGNOProfile.exact_label_topological_charge
