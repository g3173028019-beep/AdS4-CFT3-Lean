import AdS4CFT3.TwistedABJMActualSplitPairedOriginalRows
import AdS4CFT3.TwistedABJMActualSplitNaturalActivity
import AdS4CFT3.TwistedABJMActualNaturalAggregateAngleGauge
/-! # Actual all-rank regular active ABJM Bethe vacuum for every positive split

For every positive integer N,k and every four strictly positive chemical
angles below π with sum 2π, at unit topological fugacity, the exact original
microscopic ABJM Bethe equations have a Weyl-distinct active root.
Construct it by the actual paired Yang–Yang variational saddle, with
centered angular mean −d, strict natural-strip walls, and all original
integer-labelled rows. Strict physical aggregate dissipation proves the
original handle is nonzero. This closes finite-rank existence in the
general positive split chamber without presuming a continuum saddle.

It does not assert a uniform large-N density, the N^(3/2) coefficient,
all-sector dominance, or phase coherence of the full signed Bethe sum.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_split_distinct_labels_distinct_roots(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)
    (w:CoeffPoint N)(i0:Fin N)(P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (S:actualSplitCartanStrip θ w)(n:CoeffIndex N→ℤ)(L:actualSplitIntegerLabel k η θ w n)
    (A:Function.Injective (fun i:Fin N=>n (.inl i)))(B:Function.Injective (fun j:Fin N=>n (.inr j))):
    actualLogChartDistinct w:=by
  have E(a b:CoeffIndex N)(H:Complex.exp (w a)=Complex.exp (w b)):w a=w b:=by
    have D:|(w a).im-(w b).im|<2*Real.pi:=abs_lt.mpr ⟨
      by linarith [actual_split_angle_diameter θ P Bal w S i0 b a,Real.pi_pos],
      by linarith [actual_split_angle_diameter θ P Bal w S i0 a b,Real.pi_pos]⟩
    apply Complex.ext
    · have X:=congrArg norm H
      rw [Complex.norm_exp,Complex.norm_exp] at X
      exact Real.exp_injective X
    · exact actual_small_log_phase_exp_collision _ _ D H
  have J(a b:CoeffIndex N)(H:actualSplitCartanRows k η θ w a=actualSplitCartanRows k η θ w b):n a=n b:=by
    rw [L a,L b] at H
    have K:=congrArg Complex.im H
    simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at K
    norm_num at K
    exact K
  constructor
  · intro i j H
    change Complex.exp (w (.inl i))=Complex.exp (w (.inl j)) at H
    have X:=E (.inl i) (.inl j) H
    apply A
    apply J
    change (k:ℂ)*w (.inl i)+∑v:Fin N,actualSplitNaturalLogEdge (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (w (.inr v)-w (.inl i)-I*(actualSplitAngleCenter θ:ℂ))=
      (k:ℂ)*w (.inl j)+∑v:Fin N,actualSplitNaturalLogEdge (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (w (.inr v)-w (.inl j)-I*(actualSplitAngleCenter θ:ℂ))
    rw [X]
  · intro i j H
    change Complex.exp (w (.inr i))=Complex.exp (w (.inr j)) at H
    have X:=E (.inr i) (.inr j) H
    apply B
    apply J
    change η+((k:ℂ)*w (.inr i)+∑v:Fin N,actualSplitNaturalLogEdge (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (w (.inr i)-w (.inl v)-I*(actualSplitAngleCenter θ:ℂ)))=
      η+((k:ℂ)*w (.inr j)+∑v:Fin N,actualSplitNaturalLogEdge (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (w (.inr j)-w (.inl v)-I*(actualSplitAngleCenter θ:ℂ)))
    rw [X]

set_option maxHeartbeats 700000 in
theorem actual_split_all_rank_active_bethe(hk:0<k)(hN:0<N)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi):
    ∃x δ:ActualPairedRealPoint N,
      δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)∧
      (∑i:Fin N,δ i)= -(N:ℝ)*actualSplitAngleCenter θ∧
      actualSplitIntegerLabel k 0 θ (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ) (actualTriangularPhaseLabels N)∧
      ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
        (actualExpCartanLogPoint (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ)):=by
  let A:=actualSplitLowerAngle θ
  let B:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  have Par:=actual_split_centered_parameters θ P Bal
  have D:-d∈actualSplitAllowedAngles A B:=Par.2
  obtain ⟨x,δ,X,Mean,G,R⟩:=actual_split_paired_exact_rows_exists A B d Par.1 D hk hN
  let w:=actualSplitPairedCartan k d x δ
  let n:=actualTriangularPhaseLabels N
  have L:actualSplitIntegerLabel k 0 θ w n:=actual_split_paired_full_labels hk θ P Bal x δ X G R
  have S:actualSplitCartanStrip θ w:=actual_split_paired_cartan_in_strip k θ x δ X
  have Dist:actualLogChartDistinct w:=by
    apply actual_split_distinct_labels_distinct_roots k 0 θ w ⟨0,hN⟩ P Bal S n L
    · intro i j E
      change (i.val:ℤ)-(N:ℤ)=(j.val:ℤ)-(N:ℤ) at E
      exact Fin.ext (by omega)
    · intro i j E
      change -(i.val:ℤ)-1= -(j.val:ℤ)-1 at E
      exact Fin.ext (by omega)
  have Sol:solutions k (Complex.exp 0) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w)):=
    (actual_split_cartan_vacuum_iff_labels θ P Bal k 0 w S).mpr ⟨n,L⟩
  have H:=actual_split_strict_vacuum_active hk 0 θ P Bal w S Dist Sol
  exact ⟨x,δ,X,Mean,L,by simpa only [Complex.exp_zero] using H⟩

#print axioms actual_split_distinct_labels_distinct_roots
#print axioms actual_split_all_rank_active_bethe
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
