import AdS4CFT3.TwistedABJMNoPureWeylLimit
import AdS4CFT3.TwistedABJMUniformPhysicalAnnulus
/-! # Actual finite alternatives for every nearby physical Bethe sequence
At fixed rank, nonresonance gives a common compact annulus for all
holonomies. Every sequence of regular Weyl-distinct solutions as
t→0 therefore has a subsequence converging to a *nonzero* tuple.
If there is no limiting chiral ratio a or b, continuity yields the
ordinary reciprocal roots, and scalar row uniqueness excludes a
same-node collision. Otherwise the sequence tends to an actual
finite chiral collision. Thus a pure Weyl collision or radial
escape cannot create an additional nearby vacuum in this regime.
This is a limit classification, not a count of all chiral seeds. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]
variable {ι:Type*}{F:Filter ι}[NeBot F]

theorem noncolliding_limit_becomes_paired_occupations (k:ℕ)(hk:0<k){a b τ:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)
    (t:ι→ℂ)(x y:ι→J→ℂ)(ξ η:J→ℂ)
    (ht:Tendsto t F (𝓝 0))(hx:Tendsto x F (𝓝 ξ))(hy:Tendsto y F (𝓝 η))
    (nx:∀i,ξ i≠0)(ny:∀j,η j≠0)
    (S:∀ᶠq in F,solutions k τ (pairedMass a b (t q)) (x q) (y q))
    (R:∀ᶠq in F,configurationRegular (pairedMass a b (t q)) (x q) (y q))
    (I:∀ᶠq in F,Function.Injective (x q)∧Function.Injective (y q))
    (NC:∀i j,η j≠a*ξ i ∧ η j≠b*ξ i):
    (∀i,(ξ i)^k=1) ∧ (∀j,τ*(η j)^k=1) ∧ Function.Injective ξ ∧ Function.Injective η:=by
  have X(i:J):Tendsto (fun q=>x q i) F (𝓝 (ξ i)):=
    (tendsto_pi_nhds.mp hx) i
  have Y(j:J):Tendsto (fun q=>y q j) F (𝓝 (η j)):=
    (tendsto_pi_nhds.mp hy) j
  have link(i j:J):Tendsto (fun q=>matter (pairedMass a b (t q)) (y q j/x q i)) F (𝓝 1):=
    finite_off_collision_link_limit na nb
      (fun e=>(NC i j).1 ((div_eq_iff (nx i)).mp e))
      (fun e=>(NC i j).2 ((div_eq_iff (nx i)).mp e)) ht ((Y j).div (X i) (nx i))
  have LP(i:J):Tendsto (fun q=>∏j:J,matter (pairedMass a b (t q)) (y q j/x q i)) F (𝓝 1):=by
    simpa only [prod_const_one] using (tendsto_finsetProd univ (fun j _=>link i j))
  have UP(j:J):Tendsto (fun q=>∏i:J,matter (pairedMass a b (t q)) (y q j/x q i)) F (𝓝 1):=by
    simpa only [prod_const_one] using (tendsto_finsetProd univ (fun i _=>link i j))
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have L:=((X i).pow k).mul (LP i)
    rw [mul_one] at L
    have eq:(fun q=>(x q i)^k*(∏j:J,matter (pairedMass a b (t q)) (y q j/x q i)))=ᶠ[F](fun _=>1):=
      S.mono (fun q h=>h.1 i)
    exact tendsto_nhds_unique L (tendsto_const_nhds.congr' eq.symm)
  · intro j
    have C:Tendsto (fun _ :ι=>τ) F (𝓝 τ):=tendsto_const_nhds
    have L:=C.mul (((Y j).pow k).mul (UP j))
    rw [mul_one] at L
    have eq:(fun q=>τ*((y q j)^k*(∏i:J,matter (pairedMass a b (t q)) (y q j/x q i))))=ᶠ[F](fun _=>1):=
      S.mono (fun q h=>h.2 j)
    exact tendsto_nhds_unique L (tendsto_const_nhds.congr' eq.symm)
  · intro i j eq
    by_contra ne
    have hyj:Tendsto (fun q=>x q j) F (𝓝 (ξ i)):=by rw [eq];exact X j
    obtain ⟨l,h⟩:=distinct_lower_limit_collision_requires_matter_pole k hk na nb t ht x y η hy (ξ i)
      (nx i) i j ne (X i) hyj S R (I.mono (fun _ h=>h.1))
    exact h.elim (NC i l).1 (NC i l).2
  · intro i j eq
    by_contra ne
    have hyj:Tendsto (fun q=>y q j) F (𝓝 (η i)):=by rw [eq];exact Y j
    obtain ⟨l,h⟩:=distinct_upper_limit_collision_requires_matter_pole k hk nt na nb t ht x y ξ hx (η i)
      (ny i) i j ne (Y i) hyj S R (I.mono (fun _ h=>h.2))
    exact h.elim (NC l i).1 (NC l i).2

theorem every_nearby_solution_sequence_has_finite_classified_limit (k:ℕ)(hk:0<k){a b τ:ℂ}
    (na:a≠0)(nb:b≠0)(nt:τ≠0)
    (NR:∀m:ℕ,0<m→m≤Fintype.card J→∀q:ℤ,τ^m*b^(k*m)*(a/b)^(q*(k:ℤ))≠1)
    (t:ℕ→ℂ)(x y:ℕ→J→ℂ)(ht:Tendsto t atTop (𝓝 0))
    (S:∀n,solutions k τ (pairedMass a b (t n)) (x n) (y n))
    (R:∀n,configurationRegular (pairedMass a b (t n)) (x n) (y n))
    (I:∀n,Function.Injective (x n)∧Function.Injective (y n)):
    ∃φ:ℕ→ℕ,∃ξ η:J→ℂ,StrictMono φ ∧
      Tendsto (x∘φ) atTop (𝓝 ξ) ∧ Tendsto (y∘φ) atTop (𝓝 η) ∧
      (∀i,ξ i≠0) ∧ (∀j,η j≠0) ∧
      ((∃i j,η j=a*ξ i ∨ η j=b*ξ i) ∨
       ((∀i,(ξ i)^k=1) ∧ (∀j,τ*(η j)^k=1) ∧ Function.Injective ξ ∧ Function.Injective η)):=by
  obtain ⟨ε,M,he,hm,H⟩:=actual_all_regular_vacua_in_one_annulus k hk na nb nt NR
  have near:∀ᶠn in atTop,‖t n‖<ε:=by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp ht ε he)
  have bound:∀ᶠn in atTop,(∀i,M⁻¹≤‖x n i‖ ∧ ‖x n i‖≤M)∧(∀j,M⁻¹≤‖y n j‖ ∧ ‖y n j‖≤M):=
    near.mono (fun n h=>H (t n) (x n) (y n) h (S n) (R n))
  let z(n:ℕ):WholeTuple J:=wholeSpectrum (x n) (y n)
  have cb:IsCompact (Metric.closedBall (0:WholeTuple J) M):=isCompact_closedBall _ _
  have mem:∀ᶠn in atTop,z n∈Metric.closedBall (0:WholeTuple J) M:=by
    filter_upwards [bound] with n bn
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hm.le]
    intro q;rcases q with i|j
    · exact (bn.1 i).2
    · exact (bn.2 j).2
  obtain ⟨w,wm,φ,mono,conv⟩:=cb.tendsto_subseq' mem.frequently
  let ξ(i:J):ℂ:=w (.inl i);let η(j:J):ℂ:=w (.inr j)
  have X(i:J):Tendsto (fun n=>x (φ n) i) atTop (𝓝 (ξ i)):=by
    have C:ContinuousAt (fun (v:WholeTuple J)=>v (.inl i)) w:=(continuous_apply (Sum.inl i:J⊕J)).continuousAt
    exact C.tendsto.comp conv
  have Y(j:J):Tendsto (fun n=>y (φ n) j) atTop (𝓝 (η j)):=by
    have C:ContinuousAt (fun (v:WholeTuple J)=>v (.inr j)) w:=(continuous_apply (Sum.inr j:J⊕J)).continuousAt
    exact C.tendsto.comp conv
  have W:∀ᶠn in atTop,(∀i,M⁻¹≤‖x (φ n) i‖ ∧ ‖x (φ n) i‖≤M)∧(∀j,M⁻¹≤‖y (φ n) j‖ ∧ ‖y (φ n) j‖≤M):=
    mono.tendsto_atTop.eventually bound
  have NX(i:J):ξ i≠0:=by
    have L:M⁻¹≤‖ξ i‖:=le_of_tendsto_of_tendsto tendsto_const_nhds (X i).norm (W.mono (fun n h=>(h.1 i).1))
    exact norm_pos_iff.mp ((inv_pos.mpr hm).trans_le L)
  have NY(j:J):η j≠0:=by
    have L:M⁻¹≤‖η j‖:=le_of_tendsto_of_tendsto tendsto_const_nhds (Y j).norm (W.mono (fun n h=>(h.2 j).1))
    exact norm_pos_iff.mp ((inv_pos.mpr hm).trans_le L)
  have hx:Tendsto (x∘φ) atTop (𝓝 ξ):=tendsto_pi_nhds.mpr X
  have hy:Tendsto (y∘φ) atTop (𝓝 η):=tendsto_pi_nhds.mpr Y
  refine ⟨φ,ξ,η,mono,hx,hy,NX,NY,?_⟩
  by_cases collision:∃i j,η j=a*ξ i ∨ η j=b*ξ i
  · exact Or.inl collision
  · push_neg at collision;apply Or.inr
    exact noncolliding_limit_becomes_paired_occupations k hk na nb nt (t∘φ) (x∘φ) (y∘φ) ξ η
      (ht.comp mono.tendsto_atTop) hx hy NX NY (.of_forall (fun n=>S (φ n))) (.of_forall (fun n=>R (φ n)))
      (.of_forall (fun n=>I (φ n))) collision

#print axioms every_nearby_solution_sequence_has_finite_classified_limit
end AdS4CFT3.Twisted.CyclicSector.Star

