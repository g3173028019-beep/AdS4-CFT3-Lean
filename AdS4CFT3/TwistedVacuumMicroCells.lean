import AdS4CFT3.TwistedVacuumAngularGap
import AdS4CFT3.TwistedVacuumChart
import AdS4CFT3.TwistedVacuumNormalizedCells
/-! # Microscopic cell sampling without pointwise spacing hypotheses
A partition into O(√N) cells of physical width at most one controls
one-particle angular errors using pair defects. Arbitrarily underoccupied
cells are allowed and their *total* mass is estimated, not assumed small. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real Finset Set
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
theorem pair_square {ι:Type*}(J:Finset ι)(d:ι→ℝ):
    (∑i∈J,∑j∈J,(d i+d j)^2)=2*(J.card:ℝ)*(∑i∈J,d i^2)+2*(∑i∈J,d i)^2:=by
  have e(i j:ι):(d i+d j)^2=d i^2+2*d i*d j+d j^2:=by ring
  simp only [e,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,←sum_mul];ring
theorem occupancy_square {ι:Type*}(J:Finset ι)(d:ι→ℝ){K z:ℝ}(z0:0≤z)(kp:0≤K)(hb:∀i∈J,d i^2≤K):
    z*(∑i∈J,d i^2)≤z^2*K+(∑i∈J,∑j∈J,(d i+d j)^2)/2:=by
  by_cases h:J.Nonempty
  · obtain ⟨i,hi⟩:=h
    have sum0:0≤∑i∈J,d i^2:=sum_nonneg fun i _=>sq_nonneg _
    rw [pair_square];rcases le_total z (J.card:ℝ) with hn|hn
    · nlinarith [mul_le_mul_of_nonneg_right hn sum0,mul_nonneg (sq_nonneg z) kp,sq_nonneg (∑i∈J,d i)]
    · have qq:=sum_le_sum (s:=J) hb;simp only [sum_const,nsmul_eq_mul] at qq
      have A:=mul_le_mul_of_nonneg_left (qq.trans (mul_le_mul_of_nonneg_right hn kp)) z0
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) J.card) sum0,sq_nonneg (∑i∈J,d i)]
  · have hempty:=Finset.not_nonempty_iff_eq_empty.mp h;subst J;simp only [sum_empty,mul_zero,zero_div,add_zero];positivity
def microCount (N:ℕ):ℕ:=⌈2*Λ*Real.sqrt N⌉₊+1
theorem micro_pos (N:ℕ):0<microCount N:=Nat.succ_pos _
theorem micro_bounds (N:ℕ):2*Λ*Real.sqrt N≤(microCount N:ℝ) ∧ (microCount N:ℝ)≤2*Λ*Real.sqrt N+2:=by
  unfold microCount;push_cast;have lo:=Nat.le_ceil (2*Λ*Real.sqrt N)
  have hi:=Nat.ceil_lt_add_one (show 0≤2*Λ*Real.sqrt N by positivity [L_pos]);constructor <;>linarith
def microTag {N:ℕ}(R:ℝ)(w:Point N)(i:Fin N):Option (Fin (microCount N)):=
  if |radialX w i|≤R then chartBin (micro_pos N) (radialX w i) else none
theorem micro_all {N:ℕ}{w:Point N}{R:ℝ}(rr:R<Λ)(i:Fin N):
    (microTag R w i).isSome=true ↔ |radialX w i|≤R:=by
  unfold microTag;split_ifs with h
  · have ix:radialX w i∈Set.Ico (-Λ) Λ:=by have e:=abs_le.mp h;exact ⟨by linarith [e.1],by linarith [e.2]⟩
    simp [chartBin,ix,h]
  · simp [h]
theorem micro_cell {N:ℕ}{w:Point N}{R:ℝ}{k:Fin (microCount N)}{i:Fin N}(hi:i∈binFiber (microTag R w) (some k)):
    |radialX w i|≤R ∧ radialX w i∈Set.Icc (binBase k) (binBase k+binWidth (microCount N)):=by
  have h:microTag R w i=some k:=(mem_filter.mp hi).2
  unfold microTag at h;split_ifs at h with e
  · exact ⟨e,chart_inside (micro_pos N) h⟩
theorem micro_physical_dist {N:ℕ}{w:Point N}(hN:0<N){R:ℝ}{k:Fin (microCount N)}{i j:Fin N}
    (hi:i∈binFiber (microTag R w) (some k))(hj:j∈binFiber (microTag R w) (some k)):|rpart w i-rpart w j|≤1:=by
  have a:=(micro_cell hi).2;have b:=(micro_cell hj).2
  have p:0<Real.sqrt (N:ℝ):=by positivity
  have mp:0<(microCount N:ℝ):=by exact_mod_cast micro_pos N
  have q:|radialX w i-radialX w j|≤binWidth (microCount N):=by apply abs_le.mpr;constructor <;>linarith [a.1,a.2,b.1,b.2]
  unfold radialX at q;rw [←sub_div,abs_div,abs_of_pos p,div_le_iff₀ p] at q
  apply q.trans;unfold binWidth;rw [div_mul_eq_mul_div,div_le_iff₀ mp,one_mul];exact (micro_bounds N).1
theorem micro_sum {N:ℕ}{w:Point N}{R:ℝ}(rr:R<Λ)(f:Fin N→ℝ):
    (∑k:Fin (microCount N),∑i∈binFiber (microTag R w) (some k),f i)=∑i,if |radialX w i|≤R then f i else 0:=by
  let q:=microTag R w
  let g:=fun i=>if |radialX w i|≤R then f i else 0
  have E:=split_bins q g
  have zo(i:Fin N)(hi:i∈binFiber q none):g i=0:=by
    have h:q i=none:=(mem_filter.mp hi).2
    have n:¬ |radialX w i|≤R:=fun z=>by have I:=(micro_all rr i).mpr z;change (q i).isSome=true at I;simp [h] at I
    simp [g,n]
  have zi(k:Fin (microCount N))(i:Fin N)(hi:i∈binFiber q (some k)):g i=f i:=by simp [g,(micro_cell hi).1]
  have rep(k:Fin (microCount N)):(∑i∈binFiber q (some k),g i)=∑i∈binFiber q (some k),f i:=sum_congr rfl (fun i hi=>zi k i hi)
  rw [sum_eq_zero (fun i hi=>zo i hi),zero_add] at E;simp_rw [rep] at E;exact E
#print axioms micro_physical_dist
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

