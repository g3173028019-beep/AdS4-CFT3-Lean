import AdS4CFT3.TwistedABJMGeneralPhysicalAnnulus
/-! # Compact extraction of every bounded nonzero physical spectrum
The uniform annulus gives a subsequence with finite nonzero limits
at both gauge nodes. No same-node rank separation or matter gap is
inferred: those are strictly separate boundary questions. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Star
variable {J:Type*}[Fintype J][Nonempty J]

theorem compact_annulus_subsequence (x y:ℕ→J→ℂ){M:ℝ}(mp:0<M)
    (H:∀n,(∀i,M⁻¹≤‖x n i‖∧‖x n i‖≤M)∧(∀j,M⁻¹≤‖y n j‖∧‖y n j‖≤M)):
    ∃(φ:ℕ→ℕ)(ξ η:J→ℂ),StrictMono φ∧
      (∀i,ξ i≠0)∧(∀j,η j≠0)∧
      (∀i,Tendsto (fun n=>x (φ n) i) atTop (𝓝 (ξ i)))∧
      (∀j,Tendsto (fun n=>y (φ n) j) atTop (𝓝 (η j)))∧
      Tendsto (fun n=>wholeSpectrum (x (φ n)) (y (φ n))) atTop (𝓝 (wholeSpectrum ξ η)):=by
  let W(n:ℕ):WholeTuple J:=wholeSpectrum (x n) (y n)
  have bounded(n:ℕ):W n∈Metric.closedBall 0 M:=by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg mp.le).mpr
    rintro (i|j)
    · exact ((H n).1 i).2
    · exact ((H n).2 j).2
  obtain ⟨w,hw,φ,mono,C⟩:=(isCompact_closedBall (0:WholeTuple J) M).tendsto_subseq bounded
  let ξ(i:J):ℂ:=w (.inl i)
  let η(j:J):ℂ:=w (.inr j)
  have NX(i:J):Tendsto (fun n=>x (φ n) i) atTop (𝓝 (ξ i)):=
    ((continuous_apply (Sum.inl i:J⊕J)).continuousAt (x:=w)).tendsto.comp C
  have NZ(j:J):Tendsto (fun n=>y (φ n) j) atTop (𝓝 (η j)):=
    ((continuous_apply (Sum.inr j:J⊕J)).continuousAt (x:=w)).tendsto.comp C
  have nX(i:J):ξ i≠0:=by
    have G:M⁻¹≤‖ξ i‖:=ge_of_tendsto' (NX i).norm (fun n=>((H (φ n)).1 i).1)
    exact norm_pos_iff.mp ((inv_pos.mpr mp).trans_le G)
  have nZ(j:J):η j≠0:=by
    have G:M⁻¹≤‖η j‖:=ge_of_tendsto' (NZ j).norm (fun n=>((H (φ n)).2 j).1)
    exact norm_pos_iff.mp ((inv_pos.mpr mp).trans_le G)
  have E:wholeSpectrum ξ η=w:=by funext v;cases v<;>rfl
  exact ⟨φ,ξ,η,mono,nX,nZ,NX,NZ,by rw [E];exact C⟩

#print axioms compact_annulus_subsequence
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
