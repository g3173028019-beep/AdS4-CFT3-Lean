import AdS4CFT3.MellinOddKKClosedCollinearProjection
import AdS4CFT3.MellinOddKKCollinearDirectCrossing
import AdS4CFT3.MellinOddKKIntegratedMackParity
/-!
# Ward crossing is diagonal in the exact collinear inverse

The closed inverse, not a formal collinear ansatz, commutes with
the physical crossing involution up to (-1)^J at projected spin J.
Consequently the true full incoming/reflected source and every
physical even-spin radial descendant have zero odd-spin projections.
This statement is at every angular order and all regular rational
external charges; no finite sampled spin ray is involved.
-/
namespace AdS4CFT3.MellinOddKKCollinearProjectedParity
open MellinOddKKClosedCollinearProjection (project inverse linear)
open MellinOddKKCollinearSourceRecovery (expand recover)
open MellinOddKKCollinearDirectCrossing (reflected)
open MellinOddKKLeadingBarnesSource (reflect)
open MellinOddKKChargeReadout (a₀ source₀ block₀)
noncomputable section

theorem reconstruct {A:ℚ} (hA:1/2<A) (f:ℕ→ℚ):expand A (project A f)=f:=by
  apply recover A (project A) _ f
  intro g;funext n
  exact inverse hA g n

theorem eigen {A:ℚ} (hA:1/2<A) (f:ℕ→ℚ) (n:ℕ):
    project A (reflect A f) n=(-1:ℚ)^n*project A f n:=by
  let g:=project A f
  have E:expand A g=f:=reconstruct hA f
  calc
    _=project A (reflect A (expand A g)) n:=by rw [E]
    _=project A (expand A (fun j=>(-1:ℚ)^j*g j)) n:=by rw [reflected (by linarith:0<A)]
    _=_:=inverse hA _ n

theorem symmetric {A:ℚ} (hA:1/2<A) (f:ℕ→ℚ) (H:reflect A f=f) (j:ℕ):
    project A f (2*j+1)=0:=by
  have E:=eigen hA f (2*j+1)
  rw [H,pow_succ,pow_mul] at E
  norm_num at E
  linarith

theorem source {p:ℚ} (hp:1<p) (q j:ℕ):
    project (a₀ p+q) (source₀ p q) (2*j+1)=0:=by
  apply symmetric
  · unfold a₀;linarith [Nat.cast_nonneg (α:=ℚ) q]
  · funext n;exact MellinOddKKAllRadialWardParity.crossed p q n

theorem descendant {p:ℚ} (hp:1<p) (i J d L:ℕ):
    (-1:ℚ)^J*project (a₀ p+i+d) (block₀ p i J d) L=
    (-1:ℚ)^L*project (a₀ p+i+d) (block₀ p i J d) L:=by
  let A:=a₀ p+i+d
  have E:1/2<A:=by unfold A a₀;linarith [Nat.cast_nonneg (α:=ℚ) i,Nat.cast_nonneg (α:=ℚ) d]
  have C:reflect A (block₀ p i J d)=fun n=>(-1:ℚ)^J*block₀ p i J d n:=by
    funext n;exact MellinOddKKIntegratedMackParity.block_parity p i J d n (by linarith)
  have F:=eigen E (block₀ p i J d) L
  rw [C,linear] at F
  exact F

theorem even_descendant {p:ℚ} (hp:1<p) (i j d L:ℕ):
    project (a₀ p+i+d) (block₀ p i (2*j) d) (2*L+1)=0:=by
  have H:=descendant hp i (2*j) d (2*L+1)
  rw [pow_succ,pow_mul,pow_mul] at H
  norm_num at H;linarith

#print axioms eigen
#print axioms even_descendant
end
end AdS4CFT3.MellinOddKKCollinearProjectedParity
