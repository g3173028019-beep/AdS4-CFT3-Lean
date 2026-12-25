import AdS4CFT3.D4FluxRankTwoInterstackProjection

/-! # Actual negative-momentum rank-two index chamber

Negating *both* node spectra reverses matter orientation and exchanges
the two root numerator directions at each U(2) node. This involution
preserves every absolute monopole-energy and all four compact Gauss
constraints. In particular the first nonfactorizing signed correction
in (−s−h,−s) has the opposite-flavor endpoints, not the same-flavor
character inserted by analytic continuation of a positive occupation.
The result integrates the original negative-charge holonomy monomials. -/
noncomputable section
namespace AdS4CFT3.D4FluxRankTwoConjugateHermitianIndex
open MeasureTheory
open D4FluxRankTwoGroundTransport
open D4FluxFullIndexGroundGap (total2 difference zero join)
open D4FluxRankTwoFirstCrossPurity (roots crossings)
open D4FluxRankTwoNineCrossFlows (Choice table)
open D4FluxRankTwoInterstackProjection (projection completeness matterFlavor first_interstack)
open D4FluxRankTwoHolonomyIntegrand (raw C integral)
open D4FluxIndexHaarProjection (probability)
def reverse (r:RootTerms):RootTerms:=⟨r.lm,r.lp,r.rm,r.rp⟩
theorem twice (r:RootTerms):reverse (reverse r)=r:=rfl
theorem left (s d h:ℤ) (i:Fin 2):lf (-s) (-d) (-h) i= -lf s d h i:=by fin_cases i <;>simp [lf] <;>ring
theorem right (s d h:ℤ) (i:Fin 2):rf (-s) (-d) (-h) i= -rf s d h i:=by fin_cases i <;>simp [rf] <;>ring
theorem node (k s d h:ℤ) (R:RootTerms) (A B:Matter):
    balanced k (-s) (-d) (-h) (reverse R) (difference B A) ↔ balanced k s d h R (difference A B) := by
  simp only [balanced,left,right,reverse,netL,netR,difference,mul_neg]
  constructor <;>rintro ⟨e,f,g,j⟩ <;>exact ⟨by omega,by omega,by omega,by omega⟩
theorem gap (a b:ℤ):abs (-a- -b)=abs (a-b):=by rw [neg_sub_neg,abs_sub_comm]
theorem bare_equal (s d h:ℤ):
    D4FluxBareCasimirCuts.epsilon (lf (-s) (-d) (-h)) (rf (-s) (-d) (-h))=
    D4FluxBareCasimirCuts.epsilon (lf s d h) (rf s d h) := by
  unfold D4FluxBareCasimirCuts.epsilon D4FluxBareCasimirCuts.pair D4FluxBareCasimirCuts.roots
  simp only [left,right,gap]
theorem energy (s d h:ℤ) (R:RootTerms) (A B:Matter) (f l:ℕ):
    total2 (-s) (-d) (-h) (reverse R) B A f l=total2 s d h R A B f l := by
  simp only [total2,bare_equal,matter2,roots2,left,right,gap,reverse,join];ring
theorem cross (R:RootTerms) (A B:Matter):crossings (reverse R) B A=crossings R A B := by unfold crossings roots reverse;ring
theorem num (R:RootTerms):roots (reverse R)=roots R:=by unfold roots reverse;ring
theorem hermitian (k s d h:ℤ) (R:RootTerms) (A B:Matter):
    (∫x,raw k (-s) (-d) (-h) (reverse R) (difference B A) x ∂probability C)=
    (∫x,raw k s d h R (difference A B) x ∂probability C) := by
  rw [integral,integral];simp [node]
theorem negative_onset {k s h:ℤ} (H:0<h) {R:RootTerms} {A B:Matter}
    (P:physical A) (Q:physical B) (G:balanced k (-s) 0 (-h) R (difference A B)) (f l:ℕ)
    (E:total2 (-s) 0 (-h) R A B f l=k*(2*s+h)+4*h) (X:0<crossings R A B):
    A=zero ∧ f=0 ∧ l=0 ∧ ∃!z:Choice,z.val.1=reverse R ∧ table (k*(s+h)) (k*s) z.val=B := by
  refine completeness H Q P ?_ f l ?_ ?_
  · apply (node k s 0 h (reverse R) B A).mp;simpa only [neg_zero,twice] using G
  · rw [←energy s 0 h (reverse R) B A f l];simpa only [neg_zero,twice] using E
  · rw [←cross (reverse R) B A];simpa only [twice] using X
def projected (k s h:ℕ) (t:ℂ):ℂ:=∑z:Choice,
  let B:=table (k*(s+h):ℕ) (k*s:ℕ) z.val
  (-1:ℂ)^(roots (reverse z.val.1)).toNat*matterFlavor t B*
    ∫x,raw k (-(s:ℤ)) 0 (-(h:ℤ)) (reverse z.val.1) (difference zero B) x ∂probability C
theorem signed (k s h:ℕ) {t:ℂ} (T:t≠0):
    projected k s h t=t^(k*(s+h)+k*s)+t⁻¹^(k*(s+h)+k*s) := by
  rw [←first_interstack k s h T];unfold projected projection
  apply Finset.sum_congr rfl;intro z _
  let B:=table (k*(s+h):ℕ) (k*s:ℕ) z.val
  have H:=hermitian k s 0 h z.val.1 B zero
  simp only [neg_zero,D4FluxRankTwoInterstackProjection.diff_zero] at H
  simp only [num];rw [H]
end AdS4CFT3.D4FluxRankTwoConjugateHermitianIndex
#print axioms AdS4CFT3.D4FluxRankTwoConjugateHermitianIndex.negative_onset
#print axioms AdS4CFT3.D4FluxRankTwoConjugateHermitianIndex.signed
