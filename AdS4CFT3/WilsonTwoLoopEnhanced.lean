import AdS4CFT3.WilsonTwoLoop
/-! # Enhanced levels and the three distinct massless triplet boundary conditions
At k=1,2 the p=1 triplet must be split; a common positive massless sign is
not the supersymmetric assignment of arXiv:2609.14497v3, App. J. The result
is the single-saddle perturbation with its stated preserved supercharge,
not a sum over the continuous families of degenerate saddles. -/
noncomputable section
namespace AdS4CFT3.Wilson.TwoLoop
open AdS4CFT3.Wilson.Spectral
def tripMode (U q a b c p:ℝ):ℝ:=boson U p-
  (2*(p+1)*fG U q p+2*p*(fG U a (p-1)+fG U b (p-1)+fG U c (p-1)))/(2*Real.pi)
theorem trip_generic (U q a b c p:ℝ)(hp:p≠1):tripMode U q a b c p=mode U q p:=by
  have h:p-1≠0:=sub_ne_zero.mpr hp
  unfold tripMode mode boson
  simp only [fG,if_neg h];ring
theorem half_pair (U q:ℝ):mode U q (1/2)+mode U q (-1/2)= -1/Real.pi:=by
  have ha:=psi_step (by norm_num:0<(1/2:ℝ));have hb:=psi_step (by norm_num:0<(3/2:ℝ))
  norm_num at ha hb
  norm_num [mode,bG,fG]
  field_simp [Real.pi_ne_zero] <;> linarith
theorem unit_pair (U q a b c:ℝ):
    tripMode U q a b c 1+tripMode U q a b c (-1)= -1/(2*Real.pi)-2*(a+b+c):=by
  have ha:=psi_step (u:=1) (by norm_num);have hb:=psi_step (u:=2) (by norm_num)
  norm_num at ha hb
  norm_num [tripMode,boson,bG,fG]
  field_simp [Real.pi_ne_zero] <;> linarith
theorem half_grid_pair (U q a b c:ℝ)(hbc:a+b+c=1/(4*Real.pi)){r:ℕ}(hr:0<r):
    tripMode U q a b c ((r:ℝ)/2)+tripMode U q a b c (-((r:ℝ)/2))= -1/Real.pi:=by
  rcases r with _|r
  · omega
  rcases r with _|r
  · norm_num only [Nat.cast_one]
    rw [trip_generic U q a b c _ (by norm_num),trip_generic U q a b c _ (by norm_num)]
    convert half_pair U q using 2 <;> ring_nf
  rcases r with _|s
  · norm_num only [Nat.cast_ofNat,Nat.cast_succ,Nat.cast_zero,zero_add,one_add_one_eq_two,div_self (by norm_num:(2:ℝ)≠0)]
    rw [unit_pair,hbc];field_simp [Real.pi_ne_zero] <;>ring
  · have hp:3/2≤((s+3:ℕ):ℝ)/2:=by
      have hs:0≤(s:ℝ):=Nat.cast_nonneg s
      push_cast;linarith
    change tripMode U q a b c (((s+3:ℕ):ℝ)/2)+tripMode U q a b c (-(((s+3:ℕ):ℝ)/2))=_
    rw [trip_generic U q a b c _ (by linarith),trip_generic U q a b c _ (by linarith)]
    exact paired_mode U q hp
def tripTrace (k M:ℕ)(U q a b c:ℝ):ℝ:=k/(4*Real.pi)*
  (tripMode U q a b c 0+ (∑ j ∈ Finset.range M,
    (tripMode U q a b c (pKK k j)+tripMode U q a b c (-(pKK k j))+1/Real.pi))-
    (riemannZeta 0).re/Real.pi)
/-- This is valid on *every* positive integer level for the stated
supercharge. At k=1,2 it uses a non-uniform quantization of the three
triplets; for k>2 the exceptional triplet values are never sampled. -/
theorem all_levels_two_loop {k:ℕ}(hk:0<k)(M:ℕ)(U:ℝ)
    (a b c:ℝ)(H:a+b+c=1/(4*Real.pi)):
    tripTrace k M U (1/(4*Real.pi)) a b c = 0 := by
  have h(j:ℕ):tripMode U (1/(4*Real.pi)) a b c (pKK k j)+
      tripMode U (1/(4*Real.pi)) a b c (-pKK k j)= -1/Real.pi:=by
    have h:=half_grid_pair U (1/(4*Real.pi)) a b c H (Nat.mul_pos hk (Nat.succ_pos j))
    simpa [pKK,Nat.cast_mul,Nat.cast_add,Nat.cast_one] using h
  unfold tripTrace;simp_rw [h]
  rw [trip_generic _ _ _ _ _ _ (by norm_num),zero_mode,riemannZeta_zero]
  simp [Complex.div_re,Complex.normSq_ofNat];field_simp [Real.pi_ne_zero] <;> first | right;ring | ring
theorem preserved_triplet (k M:ℕ)(hk:0<k)(U:ℝ):
    tripTrace k M U (1/(4*Real.pi)) (1/(4*Real.pi)) (1/(4*Real.pi)) (-1/(4*Real.pi))=0:=by
  apply all_levels_two_loop hk;ring
#print axioms unit_pair
#print axioms preserved_triplet
end AdS4CFT3.Wilson.TwoLoop
