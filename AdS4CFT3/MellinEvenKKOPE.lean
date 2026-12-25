import AdS4CFT3.MellinEvenKKPolyBarnes
import AdS4CFT3.MellinEvenKKSL2Dual
/-! # Removing the lower-twist descendants in the mixed D⁶R⁴ contact

CLPY arXiv:1406.4814 Eq. (C.31) contains only Δ+2,+4,+6 and j−2,j,j+2
in the 35 channel. We build its fixed-energy Mack descendants with
their true twist offsets (CGP arXiv:1209.4355 (166),(176)). All nine
scalar weights may be arbitrary; their physical values cannot create the
high-spin signal. Only the unique leading conformal primary has a fixed
known nonzero weight. The standard perturbative projected superblock OPE
is an explicit hypothesis; no individual mixing eigenvalue is extracted. -/
namespace AdS4CFT3.MellinEvenKKOPE
open Finset Polynomial Real MellinD6MixedWard MellinEvenKKTomography MellinEvenKKAllShell
open MellinEvenKKAllBarnes MellinEvenKKSL2Dual MellinEvenKKMack MellinEvenKKPolyBarnes
noncomputable section
def spin (j:ℕ)(c:Fin 3):ℕ:=j+2*c.val-2
def gap (a c:Fin 3):ℕ:=a.val+2-c.val
def dim (b j:ℕ)(a:Fin 3):ℕ:=2*b+2+j+2*(a.val+1)
abbrev Weights:=ℕ→ℕ→ℕ→Fin 3→Fin 3→ℂ
def residue (w:Weights)(b m j:ℕ):ℂ[X]:=∑a:Fin 3,∑c:Fin 3,
    if 2≤j+2*c.val ∧ b+gap a c≤m then
      C (w b m j a c)*descendant (3/2) (dim b j a) (spin j c) (m-b-gap a c) else 0
theorem gap_correct (b j:ℕ)(a c:Fin 3)(nz:2≤j+2*c.val):
    dim b j a-spin j c=2*b+2+2*gap a c:=by
  unfold dim spin gap;have ca:=c.isLt;omega
theorem bound (w:Weights)(b m j:ℕ):(residue w b m j).natDegree≤j+2:=by
  unfold residue
  apply natDegree_sum_le_of_forall_le;intro a _
  apply natDegree_sum_le_of_forall_le;intro c _
  split_ifs
  · exact (descendant_degree ..).trans (by unfold spin;have h:=c.isLt;omega)
  · simp
/-- (C.31), first-shell g_{Δ+2,j+2} coefficient, with Δ=τ+j,
combined with the lightcone block coefficient and the exponent derivative 1/2. -/
def leadWeight (b j:ℕ):ℝ:=
  let x:ℝ:=j;let d:ℝ:=2*(b:ℝ)+2+x
  Gamma (x+5/2)/(4^(2*b+j+4)*sqrt π*(j+2).factorial)*
  (32*(x+1)*(x+2)*(d+x)*(d+x+2)/((2*x+1)*(2*x+3)*(d+x+1)*(d+x+3)))/2
theorem lead_pos (b j:ℕ):0<leadWeight b j:=by
  unfold leadWeight
  have g:=Gamma_pos_of_pos (by positivity:0<(j:ℝ)+5/2)
  have s:=sqrt_pos.mpr pi_pos
  positivity
def leading (a:ℕ→ℂ)(b i:ℕ):ℂ:=∑l∈range (i+1),(leadWeight b (2*l):ℂ)*a l*(dual b (2*i+2) (2*l+2):ℂ)
theorem diag (a:ℕ→ℂ)(b i:ℕ):leading a b i=(leadWeight b (2*i):ℂ)*a i:=by
  unfold leading
  rw [Finset.sum_eq_single i]
  · simp [diagonal]
  · intro l _ h;simp [diagonal,Ne.symm h]
  · intro h;exact (h (mem_range.mpr (by omega))).elim
/-- A is signed raw U^(b+n+1) log U data; a is explicitly the OPE-weighted
long-sector insertion, with spin=2l. The sum can include degeneracy via a.
Conformal kinematics fixes w in applications. Only its independence of
the angular variable is used; it is NOT any unknown high-spin selection. -/
structure Expansion (b:ℕ)(A:ℕ→ℕ→ℂ) where
  a : ℕ→ℕ→ℂ
  w : Weights
  conv : ∀n i t,t<n→Summable (fun l=>‖a t l*projection (b+n) (2*i+2) (residue w (b+t) (b+n) (2*l))‖)
  row : ∀n i,A n i=leading (a n) (b+n) i+
    ∑t∈range n,∑'l:ℕ,a t l*projection (b+n) (2*i+2) (residue w (b+t) (b+n) (2*l))
theorem subtraction {b:ℕ}{A:ℕ→ℕ→ℂ}(E:Expansion b A)(zero:∀t i,1 < i→A t i=0):
    ∀n i,1 < i→E.a n i=0:=by
  intro n;induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro i hi
    have q (t:ℕ)(ht:t<n):∑'l:ℕ,E.a t l*projection (b+n) (2*i+2) (residue E.w (b+t) (b+n) (2*l))=0:=by
      have f (l:ℕ):E.a t l*projection (b+n) (2*i+2) (residue E.w (b+t) (b+n) (2*l))=0:=by
        by_cases e:1 < l
        · rw [ih t ht l e,zero_mul]
        · rw [annihilate _ _ _ ((bound ..).trans_lt (by omega)),mul_zero]
      simp only [f,tsum_zero]
    have r:=E.row n i
    rw [zero n i hi,diag,sum_eq_zero (by intro t ht;exact q t (mem_range.mp ht)),add_zero] at r
    exact (mul_eq_zero.mp r.symm).resolve_left (by exact_mod_cast (lead_pos (b+n) (2*i)).ne')
def logAt (k:ℕ)(M:Amp)(n i:ℕ):ℂ:=
  -(MellinEvenKKPole.weight (k+1) (k+1+n))/4*measuredAt k (k+1+n) (2*i) M
theorem mixed_cutoff {k:ℕ}{M:Amp}(F:FlatLocal k M)(C:Contact k M)(E:Expansion (k+1) (logAt k M))
    (n i:ℕ)(hi:1 < i):E.a n i=0:=by
  apply subtraction E _ n i hi
  intro t j hj
  rw [logAt,cutoff F C _ _ (by omega),mul_zero]
#print axioms mixed_cutoff
end
end AdS4CFT3.MellinEvenKKOPE
