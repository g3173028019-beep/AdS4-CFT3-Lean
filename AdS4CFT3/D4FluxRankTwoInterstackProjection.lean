import AdS4CFT3.D4FluxRankTwoSignedCrossSum

/-! # Signed inter-stack coefficient of the localized ABJM index

All scalar occupation entries here carry the complete symmetric
power of the original flavor doublet. The four U(1) phases of the
two distinct colors are integrated against Haar probability. The
NineCrossFlows classification is both necessary and sufficient
at the first relative magnetic crossing x^(2h); formally negative
diagonal occupation has zero multiplicity. What survives is the
deviation from the product of two independent localized color
indices, not their full coefficient at this degree. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankTwoInterstackProjection
open MeasureTheory
open D4FluxRankTwoGroundTransport (RootTerms Matter balanced physical)
open D4FluxFullIndexGroundGap (total2 difference zero)
open D4FluxRankTwoFirstCrossPurity (roots crossings onset frequency)
open D4FluxRankTwoNineCrossFlows (Choice table localized solves from_onset recover leftShift rightShift)
open D4FluxRankTwoGroundCharacter (chi)
open D4FluxRankTwoSignedCrossSum (shifted correction endpoints kernel signed)
open D4FluxRankTwoHolonomyIntegrand (raw C integral)
open D4FluxIndexHaarProjection (probability)
theorem diff_zero (A:Matter):difference A zero=A:=by cases A;simp [difference,zero]
theorem completeness {k s h:ℤ} (H:0<h) {R:RootTerms} {A B:Matter}
    (P:physical A) (Q:physical B) (G:balanced k s 0 h R (difference A B)) (f d:ℕ)
    (E:total2 s 0 h R A B f d=k*(2*s+h)+4*h) (X:0<crossings R A B):
    B=zero ∧ f=0 ∧ d=0 ∧ ∃!z:Choice,z.val.1=R ∧ table (k*(s+h)) (k*s) z.val=A := by
  obtain ⟨two,rfl,rfl,rfl⟩:=onset H G Q f d E X
  rw [diff_zero] at G
  have c:roots R+A.b+A.c=2:=by simpa [crossings,zero] using two
  obtain ⟨z,a,b⟩:=from_onset P ((localized _ _ _ _ _).mp G) c
  exact ⟨rfl,rfl,rfl,z,⟨a,b⟩,fun w e=>recover w z (e.1.trans a.symm) (e.2.trans b.symm)⟩
theorem converse (k s h:ℤ) (H:0≤h) (z:Choice):
    let A:=table (k*(s+h)) (k*s) z.val
    crossings z.val.1 A zero=2 ∧ balanced k s 0 h z.val.1 A ∧
      total2 s 0 h z.val.1 A zero 0 0=k*(2*s+h)+4*h := by
  dsimp only
  obtain ⟨a,b⟩:=solves (k*(s+h)) (k*s) z
  have X:crossings z.val.1 (table (k*(s+h)) (k*s) z.val) zero=2:=by simpa [crossings,zero] using b
  have G:=(localized k s h _ _).mpr a
  refine ⟨X,G,?_⟩
  rw [frequency H (by simpa [diff_zero] using G),X];simp [D4FluxRankTwoFirstCrossPurity.count,zero];ring
def multiplicity (r:ℂ) (n:ℤ):ℂ:=if n<0 then 0 else chi n.toNat r
def matterFlavor (r:ℂ) (A:Matter):ℂ:=multiplicity r A.a*multiplicity r A.b*multiplicity r A.c*multiplicity r A.f
theorem physical_support (r:ℂ) {A:Matter} (h:¬physical A):matterFlavor r A=0 := by
  unfold physical at h
  by_cases a:A.a<0
  · simp [matterFlavor,multiplicity,a]
  by_cases b:A.b<0
  · simp [matterFlavor,multiplicity,b]
  by_cases c:A.c<0
  · simp [matterFlavor,multiplicity,c]
  have d:A.f<0:=by omega
  simp [matterFlavor,multiplicity,d]
theorem small_pair (z:Choice):z.val.2.1.val≤1 ∧ z.val.2.2.val≤1 := by
  obtain ⟨i,e⟩:=D4FluxRankTwoNineCrossFlows.listed _ z.property
  rw [←e];fin_cases i <;>decide
theorem flow_flavors (p q:ℕ) (r:ℂ) (z:Choice):
    matterFlavor r (table p q z.val)=shifted p r (leftShift z.val)*shifted q r (rightShift z.val)*
      (chi 1 r)^(z.val.2.1.val+z.val.2.2.val) := by
  obtain ⟨a,b⟩:=small_pair z
  have leaf (d:ℕ) (h:d≤1):multiplicity r (d:ℤ)=(chi 1 r)^d := by
    interval_cases d <;>simp [multiplicity,D4FluxRankTwoGroundCharacter.zero]
  simp only [matterFlavor,table,leaf _ a,leaf _ b,pow_add]
  change shifted p r _*_ * _*shifted q r _=_
  ring
def projection (k s h:ℕ) (r:ℂ):ℂ:=∑z:Choice,
  let A:=table (k*(s+h):ℕ) (k*s:ℕ) z.val
  (-1:ℂ)^(roots z.val.1).toNat*matterFlavor r A*
      ∫x,raw k s 0 h z.val.1 A x ∂probability C
theorem projected (k s h:ℕ) (r:ℂ):
    projection k s h r=correction (k*(s+h)) (k*s) r := by
  unfold projection correction signed
  apply Finset.sum_congr rfl;intro z _
  have G:balanced (k:ℤ) s 0 h z.val.1 (table (k*(s+h):ℕ) (k*s:ℕ) z.val):=by
    push_cast;exact (localized _ _ _ _ _).mpr (solves _ _ z).1
  simp only [integral,if_pos G,mul_one,flow_flavors,kernel];ring
theorem first_interstack (k s h:ℕ) {r:ℂ} (R:r≠0):
    projection k s h r=r^(k*(s+h)+k*s)+r⁻¹^(k*(s+h)+k*s) := by rw [projected,endpoints _ _ R]
theorem unrefined (k s h:ℕ):projection k s h 1=2:=by rw [first_interstack _ _ _ one_ne_zero];norm_num
end AdS4CFT3.D4FluxRankTwoInterstackProjection
#print axioms AdS4CFT3.D4FluxRankTwoInterstackProjection.completeness
#print axioms AdS4CFT3.D4FluxRankTwoInterstackProjection.first_interstack
