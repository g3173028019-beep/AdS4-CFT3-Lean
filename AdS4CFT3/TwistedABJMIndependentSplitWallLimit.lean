import AdS4CFT3.TwistedABJMIndependentSplitDiagonalWall
/-! # Uniformly negligible diagonal split remainders at N^(3/2)
The two separated diagonal chiral-wall differences contribute
exactly the negative and positive parts of the genuine diagonal
force, modulo a fixed compact-window logarithmic bound per root.
Thus the error vanishes on the M-theory canonical scale with no
empirical gap, spacing, or tail-decay hypothesis. The lower and
upper split sources retain their different signed wall parts. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open Real Finset Filter
def canonicalScale (N:ℕ):ℝ:=(N:ℝ)*Real.sqrt N

theorem bounded_per_site_over_canonical_scale (f:∀N:ℕ,Fin N→ℝ){K:ℝ}(Kp:0≤K)
    (B:∀N i,|f N i|≤K):
    Tendsto (fun N=> (∑i:Fin N,f N i)/canonicalScale N) atTop (𝓝 0):=by
  have invRoot:Tendsto (fun n:ℕ=>(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have bound:∀ᶠn:ℕ in atTop,‖(∑i:Fin n,f n i)/canonicalScale n‖≤K/Real.sqrt n:=by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have np:0<(n:ℝ):=by exact_mod_cast hn
    have sp:=Real.sqrt_pos.mpr np
    have H:|∑i:Fin n,f n i|≤(n:ℝ)*K:=by
      calc
        _≤∑i:Fin n,|f n i|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑i:Fin n,K:=sum_le_sum (fun i _=>B n i)
        _=_:=by simp
    rw [Real.norm_eq_abs,abs_div]
    unfold canonicalScale
    rw [abs_of_nonneg (mul_nonneg np.le sp.le)]
    exact (div_le_div_of_nonneg_right H (mul_nonneg np.le sp.le)).trans_eq
      (by field_simp [np.ne',sp.ne'] <;>ring)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall (fun _=>norm_nonneg _)) bound
  have l:=invRoot.const_mul K
  simpa only [mul_zero,div_eq_mul_inv] using l

theorem two_true_diagonal_split_remainders_subleading {α β:ℝ}(αp:0<α)(βp:0<β)(sum:α+β<π)
    (q:∀N:ℕ,Fin N→ℝ)(hq:∀N i,q N i∈openChamber α β):
    Tendsto (fun N:ℕ=>((∑i:Fin N,diagonalFirstSplit α (q N i))-
      ∑i:Fin N,max (-(diagonalForce α β (q N i))) 0)/canonicalScale N) atTop (𝓝 0) ∧
    Tendsto (fun N:ℕ=>((∑i:Fin N,diagonalSecondSplit β (q N i))-
      ∑i:Fin N,max (diagonalForce α β (q N i)) 0)/canonicalScale N) atTop (𝓝 0):=by
  obtain ⟨K,Kp,H⟩:=uniformly_bounded_independent_diagonal_walls αp βp sum
  have L:=bounded_per_site_over_canonical_scale
    (fun N i=>diagonalFirstSplit α (q N i)-max (-(diagonalForce α β (q N i))) 0)
    Kp (fun N i=>(H _ (hq N i)).1)
  have U:=bounded_per_site_over_canonical_scale
    (fun N i=>diagonalSecondSplit β (q N i)-max (diagonalForce α β (q N i)) 0)
    Kp (fun N i=>(H _ (hq N i)).2)
  exact ⟨by simpa only [Finset.sum_sub_distrib] using L,by simpa only [Finset.sum_sub_distrib] using U⟩

#print axioms two_true_diagonal_split_remainders_subleading
end AdS4CFT3.Twisted.CyclicSector.SplitDiagonal

