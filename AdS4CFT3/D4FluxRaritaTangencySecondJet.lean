import AdS4CFT3.D4FluxRaritaHomogeneousSphereJets

/-! # The actual second-jet consequence of ambient monogenic tangency

A differentiable tangent monogenic vector-spinor need not be supplied
with an independent divergence-free hypothesis. Commuting derivatives
and the Clifford anticommutator give the flat harmonic equation for
each component. Differentiating tangency twice and summing the
diagonal then gives 2 div W=0. This establishes transverse
integrability of the general homogeneous sphere jet, and the two
unprojected intrinsic Dirac equations follow. -/

noncomputable section
namespace AdS4CFT3.D4FluxRaritaTangencySecondJet
open D4FluxAmbientSphereCliffordSplit D4FluxRaritaHomogeneousSphereJets
variable {S:Type*} [AddCommGroup S] [Module ℂ S]
structure Hessian {G:Gamma S} {n:X} {p:ℕ} (d:Data G n p) where
  K:Axis→Axis→Axis→S
  symmetric:∀i j a,K i j a=K j i a
  diff_monogenic:∀j a,(∑i,G i (K j i a))=0
  diff_tangent:∀i j,d.J i j+d.J j i+(∑a,n a • K i j a)=0
theorem flat_harmonic {G:Gamma S} {n:X} {p:ℕ} {d:Data G n p} (h:Hessian d)
    (H:full G) (a:Axis):(∑i,h.K i i a)=0:=by
  have A:(∑i:Axis,∑j:Axis,G i (G j (h.K i j a)))=0:=by
    simp only [←map_sum,h.diff_monogenic,map_zero,Finset.sum_const_zero]
  have B:(∑i:Axis,∑j:Axis,G j (G i (h.K i j a)))=0:=by
    rw [Finset.sum_comm]
    have E:(∑j:Axis,∑i:Axis,G j (G i (h.K i j a)))=
        ∑j:Axis,∑i:Axis,G j (G i (h.K j i a)):=by
      congr 1;funext j
      apply Finset.sum_congr rfl;intro i _
      rw [h.symmetric i j a]
    rw [E,A]
  have T:(∑i:Axis,∑j:Axis,(G i (G j (h.K i j a))+G j (G i (h.K i j a))))=0:=by
    simp only [Finset.sum_add_distrib,A,B,add_zero]
  have C:(∑i:Axis,∑j:Axis,(G i (G j (h.K i j a))+G j (G i (h.K i j a))))=
      (2:ℂ) • (∑i:Axis,h.K i i a):=by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [H i]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij;simp [Ne.symm hij]
    · simp
  rw [C] at T
  exact (smul_eq_zero.mp T).resolve_left (by norm_num)
theorem flat_divergence {G:Gamma S} {n:X} {p:ℕ} {d:Data G n p} (h:Hessian d)
    (H:full G):(∑i,d.J i i)=0:=by
  have E:(∑i,(d.J i i+d.J i i+∑a,n a • h.K i i a))=0:=by
    simp only [h.diff_tangent,Finset.sum_const_zero]
  have Z:(∑i:Axis,∑a:Axis,n a • h.K i i a)=0:=by
    rw [Finset.sum_comm]
    simp only [←Finset.smul_sum,flat_harmonic h H,smul_zero,Finset.sum_const_zero]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Z,add_zero,←two_smul ℂ] at E
  exact (smul_eq_zero.mp E).resolve_left (by norm_num)
theorem physical_negative {G:Gamma S} {n:X} {p:ℕ} {d:Data G n p} (h:Hessian d)
    (H:full G) (hn:unit n):
    (∑i,intrinsic G n i (d.w i))=0 ∧sphereDiv d=0 ∧
    ∀a,sphereD d a= -((p:ℂ)+7/2) • d.w a:=by
  exact ⟨intrinsic_trace d,(divergence d).trans (flat_divergence h H),dirac_eigen d H hn⟩
theorem physical_positive {G:Gamma S} {n:X} {p:ℕ} {d:Data G n p} (h:Hessian d)
    (H:full G) (hn:unit n):
    (∑i,intrinsic G n i (normal G n (d.w i)))=0 ∧
    (∑i,conjugateJet d i i)=0 ∧
    ∀a,(∑i,intrinsic G n i (conjugateJet d i a))=((p:ℂ)+7/2) • normal G n (d.w a):=by
  constructor
  · simp only [D4FluxRaritaNormalConjugateEigen.gamma_parallel_anticommute G H n hn,
      Finset.sum_neg_distrib,←map_sum,intrinsic_trace d,map_zero,neg_zero]
  · exact ⟨by rw [positive_divergence d H hn,flat_divergence h H,map_zero],
      positive_eigen d H hn⟩
end AdS4CFT3.D4FluxRaritaTangencySecondJet
#print axioms AdS4CFT3.D4FluxRaritaTangencySecondJet.physical_negative
#print axioms AdS4CFT3.D4FluxRaritaTangencySecondJet.physical_positive
