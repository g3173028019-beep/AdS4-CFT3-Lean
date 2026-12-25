import AdS4CFT3.MellinOddKKProjectedRadialRecursion
import AdS4CFT3.MellinOddKKFastWardFiniteBand
/-!
# Executable original source after the exact narrow radial projection

The projected recursion is now an actual rational evaluator using
the already verified finite marked angular formula for each contributing
ancestor. It requires no noncomputable polynomial evaluation or
recursive angular same-shell inversion. Only spins j=l+k,
0≤k≤q−i, are traversed. Therefore a new physical diagonal can
be certified along increasing radial order with its true old
lower diagonal supplied as explicit evidence.
-/
namespace AdS4CFT3.MellinOddKKExecutableProjectedRows
open Finset
open MellinOddKKChargeReadout (spectrum a₀ head₀ source₀ block₀)
open MellinOddKKClosedCollinearInverse (dual)
open MellinOddKKClosedCollinearProjection (project)
open MellinOddKKProjectedRadialRecursion (angular entry)
open MellinOddKKRationalPhysicalProjection (transfer actual)
open MellinOddKKRationalDescendantCollinearExpansion (base)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKRayTriangle (addTerms_range)
noncomputable section

def projected (A:ℚ) (f:ℕ→ℚ) (n:ℕ):ℚ:=addTerms (fun i=>dual A i n*f i) (n+1)

theorem projected_exact (A:ℚ) (f:ℕ→ℚ) (n:ℕ):projected A f n=project A f n:=by
  simp only [projected,project,addTerms_range]

def block (p i J d n:ℕ):ℚ:=
  projected (base (p:ℚ) i d) (MellinOddKKFastWardFiniteBand.block p i J d) n

theorem block_exact (p i J d n:ℕ) (hp:1<(p:ℚ)):
    block p i J d n=transfer p i J d n:=by
  unfold block
  have B:MellinOddKKFastWardFiniteBand.block p i J d=block₀ p i J d:=by
    funext m;rw [←MellinOddKKFastWardFiniteBand.exact_block,MellinOddKKIntegerReplay.block_exact]
  rw [B,projected_exact,actual hp]

def trial (g:ℕ→ℕ→ℚ) (p q l:ℕ):ℚ:=
  (projected (a₀ p+q) (source₀ p q) (2*l)-
    addTerms (fun i=>addTerms (fun k=>g i (l+k)*
      block p i (2*(l+k)) (q-i) (2*l)) (q-i+1)) q)/head₀ p q (2*l)

theorem original (p q l:ℕ) (hp:1<(p:ℚ)):
    spectrum p q l=trial (spectrum p) p q l:=by
  rw [MellinOddKKProjectedRadialRecursion.physical p q l hp]
  simp only [trial,projected_exact,angular,addTerms_range,entry,block_exact _ _ _ _ _ hp]

theorem locality (p q l:ℕ) (u v:ℕ→ℕ→ℚ)
    (H:∀i k,i<q→k≤q-i→u i (l+k)=v i (l+k)):
    trial u p q l=trial v p q l:=by
  unfold trial;congr 2
  apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro i hi;apply MellinOddKKHigherRowCertificate.addTerms_congr
  intro k hk;rw [H i k hi (by omega)]

/-- Only one new projected equation per physical radial level is
required. Every same-diagonal input has lower radial index i<q,
and every strictly earlier-diagonal input is already known. -/
theorem advance {p D:ℕ} {g:ℕ→ℕ→ℚ} (hp:1<(p:ℚ))
    (earlier:∀q l,q+l<D→spectrum p q l=g q l)
    (edge:∀q:Fin (D+1),trial g p q.val (D-q.val)=g q.val (D-q.val)):
    ∀q l,q+l≤D→spectrum p q l=g q l:=by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro l Q
    by_cases L:q+l<D
    · exact earlier q l L
    · have E:q+l=D:=by omega
      rw [original p q l hp]
      rw [locality p q l (spectrum p) g]
      · have H:=edge ⟨q,by omega⟩
        change trial g p q (D-q)=g q (D-q) at H
        rwa [show D-q=l by omega] at H
      · intro i k I K;exact ih i I (l+k) (by omega)

#print axioms original
#print axioms advance
end
end AdS4CFT3.MellinOddKKExecutableProjectedRows
