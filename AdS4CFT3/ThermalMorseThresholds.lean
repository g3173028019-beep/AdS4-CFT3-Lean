import AdS4CFT3.ThermalMorseTrace

/-! A new momentum sheet opens with a universal 3/2 volume law whenever
the true Lorentzian pole crosses a Matsubara frequency. This computes its
coefficient at every threshold, not by assuming a quadratic dispersion. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

lemma matEdge_anti {s:ℝ}(S:0<s)(U:s<1):StrictAntiOn (matEdge s) (Ici (0:ℝ)):=mode_euclid_strict S U 0
lemma matEdge_gap {s:ℝ}(S:0<s)(U:s<1)(N:ℕ):0<matEdge s N-matEdge s (N+1):=by
  apply sub_pos.mpr;exact (matEdge_anti S U) (show (N:ℝ)∈Ici (0:ℝ) from Nat.cast_nonneg (α:=ℝ) N) (by show 0≤(N:ℝ)+1;positivity) (by linarith)
lemma sliceCut_limit {s g:ℝ}(S:0<s)(U:s<1)(G:0≤g):
    Tendsto (fun δ=>sliceCut s g (matEdge s g-δ)) (𝓝[>]0) (𝓝[>]0):=by
  have Z:∀δ:ℝ,0<δ→0<sliceCut s g (matEdge s g-δ):=fun δ D=>(sliceCut_spec S U G (by linarith:matEdge s g-δ<matEdge s g)).1
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · apply tendsto_order.mpr;constructor
    · intro m M;filter_upwards [self_mem_nhdsWithin] with δ D using M.trans (Z _ D)
    · intro m M;have L:euclidRobin s m g<matEdge s g:=(momentum_strict S U G) (show 0∈Ici (0:ℝ) from le_refl (0:ℝ)) M.le M
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr L)] with δ D;obtain ⟨Q,R⟩:=sliceCut_spec S U G (show matEdge s g-δ<matEdge s g by linarith [D.1])
      exact ((momentum_strict S U G).lt_iff_gt M.le Q.le).mp (by rw[R];linarith [D.2])
  · filter_upwards [self_mem_nhdsWithin] with δ D using Z _ D
lemma sliceCut_sqrt {s g:ℝ}(S:0<s)(U:s<1)(G:0≤g):
    Tendsto (fun δ:ℝ=>sliceCut s g (matEdge s g-δ)/Real.sqrt δ) (𝓝[>]0) (𝓝 ((Real.sqrt (-edgeBend s g))⁻¹)):=by
  have X:0<abscissa s g:=by unfold abscissa;linarith
  have T:=edge_parabola S X 0;simp only[zero_mul,add_zero] at T
  have V:=sliceCut_limit S U G
  have L:𝓝[>](0:ℝ)≤𝓝[≠](0:ℝ):=nhdsWithin_mono _ (fun z Z=>(show 0<z from Z).ne')
  have Q:Tendsto (fun δ:ℝ=>δ/(sliceCut s g (matEdge s g-δ))^2) (𝓝[>]0) (𝓝 (-edgeBend s g)):=by
    apply ((T.mono_left L).neg.comp V).congr';filter_upwards [self_mem_nhdsWithin] with δ D
    change -((euclidRobin s (sliceCut s g (matEdge s g-δ)) g-matEdge s g)/(sliceCut s g (matEdge s g-δ))^2)=_
    rw[(sliceCut_spec S U G (show matEdge s g-δ<matEdge s g by linarith [show 0<δ from D])).2];ring
  have J:=(Q.inv₀ (neg_ne_zero.mpr (edgeBend_neg S U X).ne)).sqrt
  rw[Real.sqrt_inv] at J;apply J.congr';filter_upwards [self_mem_nhdsWithin] with δ D
  change Real.sqrt ((δ/(sliceCut s g (matEdge s g-δ))^2)⁻¹)=_
  rw[inv_div,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (sliceCut_nonneg S U G _)]
theorem sheet_onset {s g:ℝ}(S:0<s)(U:s<1)(G:0≤g):
    0<sliceAmp s g ∧ Tendsto (fun δ:ℝ=>indexVol (sliceCut s g (matEdge s g-δ))/4/δ^(3/2:ℝ)) (𝓝[>]0) (𝓝 (sliceAmp s g)):=by
  have B:0< -edgeBend s g:=neg_pos.mpr (edgeBend_neg S U (by unfold abscissa;linarith))
  refine ⟨div_pos zero_lt_one (mul_pos (by norm_num) (Real.rpow_pos_of_pos B _)),?_⟩
  have Q:=((indexVol_cubic.comp (sliceCut_limit S U G)).mul ((sliceCut_sqrt S U G).pow 3)).div_const 4
  have I:(1/6:ℝ)*((Real.sqrt (-edgeBend s g))⁻¹)^3/4=sliceAmp s g:=by rw[inv_pow,sqrt_cube B.le,sliceAmp];ring
  rw[I] at Q;apply Q.congr';filter_upwards [self_mem_nhdsWithin] with δ D
  let p:=sliceCut s g (matEdge s g-δ);have DT:0<δ:=D
  have P:0<p:=(sliceCut_spec S U G (show matEdge s g-δ<matEdge s g by linarith)).1
  change indexVol p/p^3*(p/Real.sqrt δ)^3/4=indexVol p/4/δ^(3/2:ℝ)
  rw[←sqrt_cube DT.le];field_simp[P.ne',(Real.sqrt_pos.mpr DT).ne'] <;> ring

/-- The exact finite, already-open lower Matsubara sheets, not an arbitrary
polynomial fit subtracted from data. -/
def lowerSheets (s:ℝ)(N:ℕ)(κ:ℝ):ℝ:=(∑n∈Finset.Ioo (-(N:ℤ)) (N:ℤ),indexVol (sliceCut s |(n:ℝ)| κ))/4
lemma matCeil {s κ:ℝ}(S:0<s)(U:s<1)(N:ℕ)(L:matEdge s (N+1)≤κ)(H:κ<matEdge s N):
    ⌈bandRate s κ 0⌉=(N:ℤ)+1:=by
  have V:(N:ℝ)<bandRate s κ 0:=(rate_superlevel S U (le_refl (0:ℝ)) (Nat.cast_nonneg N)).mpr H
  have Y:bandRate s κ 0≤(N:ℝ)+1:=not_lt.mp (mt (rate_superlevel S U (le_refl (0:ℝ)) (show 0≤(N:ℝ)+1 by positivity)).mp L.not_gt)
  have A:(N:ℤ)<⌈bandRate s κ 0⌉:=Int.lt_ceil.mpr (by exact_mod_cast V)
  have B:⌈bandRate s κ 0⌉≤(N:ℤ)+1:=Int.ceil_le.mpr (by exact_mod_cast Y)
  omega
lemma matWindow {s κ:ℝ}(S:0<s)(U:s<1)(N:ℕ)(L:matEdge s (N+1)≤κ)(H:κ<matEdge s N):
    morseModes s κ 0=Finset.Icc (-(N:ℤ)) (N:ℤ):=by
  change Finset.Ioo (-⌈bandRate s κ 0⌉) ⌈bandRate s κ 0⌉=Finset.Icc (-(N:ℤ)) (N:ℤ);rw[matCeil S U N L H];ext n;simp only[Finset.mem_Ioo,Finset.mem_Icc];omega
lemma newPair {s κ ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref){N:ℕ}(N0:0<N)(L:matEdge s (N+1)≤κ)(H:κ<matEdge s N):
    phaseTrace s κ ref-lowerSheets s N κ=2*(indexVol (sliceCut s N κ)/4):=by
  have Np:0<(N:ℤ):=by exact_mod_cast N0
  let A:=Finset.Ioo (-(N:ℤ)) (N:ℤ)
  have F:Finset.Icc (-(N:ℤ)) (N:ℤ)=insert (-(N:ℤ)) (insert (N:ℤ) A):=by ext i;simp only[A,Finset.mem_Icc,Finset.mem_insert,Finset.mem_Ioo];omega
  have L0:-(N:ℤ)∉insert (N:ℤ) A:=by simp only[A,Finset.mem_insert,Finset.mem_Ioo];omega
  have R0:(N:ℤ)∉A:=by simp [A]
  rw[finite_phase S U R κ,matWindow S U N L H,F,Finset.sum_insert L0,Finset.sum_insert R0]
  simp only[Int.cast_neg,abs_neg,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)]
  unfold lowerSheets A;ring

/-- Beyond the primary threshold, each pair ±N adds precisely two copies
of the fractional cusp to the full determinant phase minus its actual
lower-frequency channels. -/
theorem secondary_threshold {s ref:ℝ}(S:0<s)(U:s<1)(R:criticalRobin s<ref){N:ℕ}(N0:0<N):
    0<sliceAmp s N ∧ Tendsto (fun δ:ℝ=>(phaseTrace s (matEdge s N-δ) ref-lowerSheets s N (matEdge s N-δ))/δ^(3/2:ℝ))
      (𝓝[>]0) (𝓝 (2*sliceAmp s N)):=by
  obtain ⟨C,Q⟩:=sheet_onset S U (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨C,?_⟩;apply (Q.const_mul 2).congr';filter_upwards [Ioo_mem_nhdsGT (matEdge_gap S U N)] with δ D
  rw[newPair S U R N0 (by linarith [D.2]) (by linarith [D.1])];ring
#print axioms secondary_threshold
end
end AdS4CFT3.Scalar.Thermal
