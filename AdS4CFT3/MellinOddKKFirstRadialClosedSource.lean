import AdS4CFT3.MellinOddKKSpinFactoredSource
/-!
# Exact first inward projected Ward source at every angular spin

The first two Barnes residual coefficients are evaluated directly
from the original charge recurrence. The factored angular source
then needs two rational terms with no spin-length residual sum.
This will be used with the actual d=1 two-wave descendant
normalization rather than a fitted primary ratio.
-/
namespace AdS4CFT3.MellinOddKKFirstRadialClosedSource
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKChargeReadout (a₀ B₀ c₀ residue₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKSpinFactoredSource (ratio reduced physical)
noncomputable section

theorem constant_residue {p:ℚ} (hp:1<p):residue₀ p 1 0=1/16:=by
  unfold residue₀ c₀ B₀ a₀
  norm_num [poch,c₀]
  field_simp (disch:=positivity [sub_pos.mpr hp]) <;> ring

theorem next_residue {p:ℚ} (hp:1<p):residue₀ p 1 1=(B₀ p)^2/4:=by
  unfold residue₀ c₀ B₀ a₀
  norm_num [poch,c₀]
  field_simp (disch:=positivity [sub_pos.mpr hp]) <;> ring

theorem zero_ratio (x:ℚ) (n:ℕ):ratio x 0 n=1/x:=by
  simp [ratio,poch]

theorem inward_ratio (x:ℚ) (n:ℕ):ratio x 1 n=(x-1)*x/(x*(x+n-1)*(x+n+1)):=by
  norm_num [ratio,poch]

theorem first {p:ℚ} (hp:1<p) (l:ℕ):
    exactSource p 1 l=
      weight (a₀ p+1) (2*l)*
        (B₀ p/(16*(B₀ p+2*l)*(B₀ p+2*l+2))+
          (B₀ p)^2/(4*(B₀ p+1))):=by
  rw [physical hp];unfold reduced
  simp only [show 1+1=2 by decide,sum_range_succ,sum_range_zero,zero_add]
  rw [constant_residue hp,next_residue hp]
  simp only [Nat.sub_zero,Nat.sub_self]
  let B:=B₀ p
  have HB:0<B:=by unfold B B₀;linarith
  have H0:ratio (B+1) 1 (2*l)=B/((B+2*l)*(B+2*l+2)):=by
    rw [inward_ratio]
    push_cast
    rw [show B+1-1=B by ring,
      show B+1+2*(l:ℚ)-1=B+2*l by ring,
      show B+1+2*(l:ℚ)+1=B+2*l+2 by ring]
    have E:B+1≠0:=by positivity
    have F:B+2*(l:ℚ)≠0:=by positivity
    have G:B+2*(l:ℚ)+2≠0:=by positivity
    field_simp [E,F,G]
  change weight (a₀ p+1) (2*l)*(1/16*ratio (B+1) 1 (2*l)+
    B^2/4*ratio (B+1) 0 (2*l))=_
  rw [H0,zero_ratio]
  change weight (a₀ p+1) (2*l)*(1/16*(B/((B+2*l)*(B+2*l+2)))+
    B^2/4*(1/(B+1)))=weight (a₀ p+1) (2*l)*(B/(16*(B+2*l)*(B+2*l+2))+B^2/(4*(B+1)))
  congr 1
  have E:B+1≠0:=by positivity
  have F:B+2*(l:ℚ)≠0:=by positivity
  have G:B+2*(l:ℚ)+2≠0:=by positivity
  field_simp [E,F,G] <;> ring

#print axioms first
end
end AdS4CFT3.MellinOddKKFirstRadialClosedSource
