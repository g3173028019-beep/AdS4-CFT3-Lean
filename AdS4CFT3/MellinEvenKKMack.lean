import AdS4CFT3.MellinEvenKKAllBarnes
/-! # Actual fixed-energy Mack residue polynomials for the mixed channel

Costa–Gonçalves–Penedones, arXiv:1209.4355, (166)–(169),(176), for
Δ₁₂=Δ₃₄=0 and centered angular Mellin variable v. The four cross ratios
δ₁₃,δ₁₄,δ₂₃,δ₂₄ become τ/4−v,τ/4+v,τ/4+v,τ/4−v.
The degree bound is deduced from the summation constraint, not a cutoff
assumed for any of the unknown OPE data. -/
namespace AdS4CFT3.MellinEvenKKMack
open Finset Polynomial MellinMackMoments
noncomputable section
def rising (P:ℂ[X]):ℕ→ℂ[X]
  | 0=>1
  | n+1=>rising P n*(P+C (n:ℂ))
theorem rising_eval (P:ℂ[X])(n:ℕ)(v:ℂ):(rising P n).eval v=rise (P.eval v) n:=by
  induction n with
  | zero=>simp [rising,rise]
  | succ n ih=>simp [rising,rise,ih,mul_comm]
theorem rising_bound (P:ℂ[X])(h:P.natDegree≤1)(n:ℕ):(rising P n).natDegree≤n:=by
  induction n with
  | zero=>simp [rising]
  | succ n ih=>
    change (rising P n*(P+C (n:ℂ))).natDegree≤n+1
    exact (natDegree_mul_le).trans (Nat.add_le_add ih (by simpa only [natDegree_add_C] using h))
abbrev Idx (J:ℕ):=Fin 4→Fin (J+1)
def size {J:ℕ}(K:Idx J):ℕ:=(K 0).val+(K 1).val+(K 2).val+(K 3).val
def indices (J r:ℕ):Finset (Idx J):=univ.filter (fun K=>size K=J-2*r)
def form {J:ℕ}(τ:ℂ)(K:Idx J):ℂ[X]:=rising (C (τ/4)-X) (K 0).val*rising (C (τ/4)+X) (K 1).val*
    rising (C (τ/4)+X) (K 2).val*rising (C (τ/4)-X) (K 3).val
def angular (h η:ℂ)(J r:ℕ)(K:Idx J):ℂ:=
  let u:=1-(h+η+J)/2
  let w:=1-(h-η+J)/2
  let a:=(K 0).val;let b:=(K 1).val;let c:=(K 2).val;let d:=(K 3).val
  (-1:ℂ)^(a+d)*rise u (J-r-a-b)*rise u (J-r-c-d)*rise w (J-r-a-c)*rise w (J-r-b-d)/
    ((a.factorial:ℂ)*b.factorial*c.factorial*d.factorial)
def wave (h:ℂ)(J r:ℕ):ℂ:=(-1:ℂ)^r*J.factorial/
    (rise (h+J-1-r) r*(2:ℂ)^(2*r)*r.factorial*(J-2*r).factorial)
def weight (h η τ:ℂ)(J r:ℕ):ℂ:=wave h J r*(2:ℂ)^(J+2*r)*rise ((h+η-J-τ)/2) r*
    rise ((h-η-J-τ)/2) r*(J-2*r).factorial/(rise (h+η-1) J*rise (h-η-1) J)
def mack (h η τ:ℂ)(J:ℕ):ℂ[X]:=∑r∈range (J/2+1),C (weight h η τ J r)*
    ∑K∈indices J r,C (angular h η J r K)*form τ K
theorem form_bound {J:ℕ}(τ:ℂ)(K:Idx J):(form τ K).natDegree≤size K:=by
  have a:(C (τ/4)-X).natDegree≤1:=by compute_degree
  have b:(C (τ/4)+X).natDegree≤1:=by compute_degree
  unfold form size
  exact (natDegree_mul_le).trans (Nat.add_le_add ((natDegree_mul_le).trans (Nat.add_le_add
    ((natDegree_mul_le).trans (Nat.add_le_add (rising_bound _ a _) (rising_bound _ b _))) (rising_bound _ b _))) (rising_bound _ a _))
theorem degree (h η τ:ℂ)(J:ℕ):(mack h η τ J).natDegree≤J:=by
  unfold mack;apply natDegree_sum_le_of_forall_le;intro r hr
  apply (natDegree_C_mul_le ..).trans
  apply natDegree_sum_le_of_forall_le;intro K hK
  apply (natDegree_C_mul_le ..).trans
  have b:=form_bound τ K;rw [(mem_filter.mp hK).2] at b;omega
/-- Physical s-channel conformal-block level m specializes t=Δ−J+2m and
iν=h−Δ. Any separate scalar residue normalization does not alter the bound. -/
def descendant (h Δ:ℂ)(J m:ℕ):ℂ[X]:=mack h (h-Δ) (Δ-J+2*m) J
theorem descendant_degree (h Δ c:ℂ)(J m:ℕ):(C c*descendant h Δ J m).natDegree≤J:=
  (natDegree_C_mul_le ..).trans (degree ..)
#print axioms descendant_degree
end
end AdS4CFT3.MellinEvenKKMack
