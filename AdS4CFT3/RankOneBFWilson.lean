import AdS4CFT3.RankOneBFProjection
/-! Polar or unrefined Wilson lines inserted in the abelian BF path-integrand.
In the Ω-refined case the line includes its flux character ζ^(±Qm);
omitting it would give the wrong shift of the relative holonomy.
No fusion/contact law for coincident defects is assumed. -/
noncomputable section
namespace AdS4CFT3.RankOneWilson
open MeasureTheory Complex Filter RankOneBF
open scoped BigOperators Topology
theorem ch_scale (n p:ℤ) (s:T):ch n (p • s)=ch (n*p) s:=by simp only [ch,AddCircle.fourier_apply,mul_smul]
/-- A is σQ and B is τQ̃ for the standard polar Wilson loops; keeping
A,B general also covers their ordinary unrefined holonomy insertions. -/
def src (Q Qt A B m mt:ℤ) (s t η:T):ℂ:=ch Q (s+t)*ch Qt s*ch (A*m+B*mt) η
def eff (u b:T) (A B:ℤ):T:=u-(A+B) • b
def decorate (Q:ℤ) (f:C(T,ℂ)):C(T,ℂ):=ch Q*f
theorem split_classical (k:ℕ) (Q Qt A B m d:ℤ) (s t η:T):
    cs k m (m-d) s t*src Q Qt A B m (m-d) s t η=
     ch (k*d+Q+Qt) s*(ch (k*m) t*ch Q t*ch (A*m+B*(m-d)) η):=by
  rw [cs_split,show m-(m-d)=d by abel,src,ch_add,AddCircle.fourier_add (m:=(k:ℤ)*d+Q) (n:=Qt) (x:=s),AddCircle.fourier_add (m:=(k:ℤ)*d) (n:=Q) (x:=s)];ring
theorem polar_phase (k:ℕ) (m d A B:ℤ) (b:T):
    ch (A*m+B*(m-d)) ((k:ℤ) • b)=
      ch (-(B*d)) ((k:ℤ) • b)*ch (k*m) ((A+B) • b):=by
  rw [show A*m+B*(m-d)= -(B*d)+(A+B)*m by ring,AddCircle.fourier_add,ch_scale,ch_scale,ch_scale]
  congr 2;ring
theorem cell (k:ℕ) (Q Qt A B m d:ℤ) (u b t:T) (f:ℂ):
  ch (-(k*m:ℤ)) u*(∫s:T,cs k m (m-d) s t*src Q Qt A B m (m-d) s t ((k:ℤ) • b)*f ∂μ)=
    if k*d+Q+Qt=0 then ch (-(B*d)) ((k:ℤ) • b)*ch (k*m) (t-eff u b A B)*(ch Q t*f) else 0:=by
  simp_rw [split_classical,mul_assoc];rw [integral_mul_const,ch_mean]
  split_ifs with h
  · rw [one_mul,polar_phase,ch_sub,eff,ch_sub,neg_neg];ring
  · simp
def raw (k M:ℕ) (Q Qt A B:ℤ) (u b:T) (D:Finset ℤ) (F:ℤ→C(T,ℂ)):ℂ:=
  ∫t:T,((M:ℂ)+1)⁻¹*∑a∈Finset.range (M+1),∑c∈Finset.range (M+1),∑d∈D,
    let m:ℤ:=a-c
    ch (-(k*m:ℤ)) u*(∫s:T,cs k m (m-d) s t*src Q Qt A B m (m-d) s t ((k:ℤ) • b)*F d t ∂μ) ∂μ
theorem raw_zero (k M:ℕ) (Q Qt A B:ℤ) (u b:T) (D:Finset ℤ) (F:ℤ→C(T,ℂ)) (forbid:¬(k:ℤ)∣Q+Qt):
    raw k M Q Qt A B u b D F=0:=by
  have all (d:ℤ): (k:ℤ)*d+Q+Qt≠0:=by intro h;apply forbid;exact ⟨-d,by linear_combination h⟩
  unfold raw;dsimp only;simp_rw [cell];simp [all]
theorem raw_selected (k M:ℕ) [NeZero k] (Q Qt A B d₀:ℤ) (u b:T) (D:Finset ℤ) (F:ℤ→C(T,ℂ))
    (hit:(k:ℤ)*d₀+Q+Qt=0) (included:d₀∈D):
    raw k M Q Qt A B u b D F=
      ch (-(B*d₀)) ((k:ℤ) • b)*project k M (eff u b A B) (decorate Q (F d₀)):=by
  have nz:(k:ℤ)≠0:=by exact_mod_cast NeZero.ne k
  have choose (d:ℤ): ((k:ℤ)*d+Q+Qt=0)↔d=d₀:=by
    constructor
    · intro h;have e:(k:ℤ)*(d-d₀)=0:=by linear_combination h-hit
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left nz)
    · rintro rfl;exact hit
  unfold raw project;rw [←integral_const_mul];apply integral_congr_ae;filter_upwards with t;dsimp only
  have cells (m:ℤ): (∑d∈D,ch (-(k*m:ℤ)) u*(∫s:T,cs k m (m-d) s t*src Q Qt A B m (m-d) s t ((k:ℤ) • b)*F d t ∂μ))=
      ch (-(B*d₀)) ((k:ℤ) • b)*ch (k*m) (t-eff u b A B)*(decorate Q (F d₀) t):=by
    simp_rw [cell,choose];rw [Finset.sum_ite_eq',if_pos included];rfl
  simp_rw [cells];rw [finite_flux_sum];simp only [Finset.mul_sum,Finset.sum_mul];congr 1
  funext i;apply Finset.sum_congr rfl;intro j _;ring
theorem selected (k:ℕ) [NeZero k] (Q Qt A B d₀:ℤ) (u b:T) (D:ℕ→Finset ℤ) (F:ℤ→C(T,ℂ))
    (hit:(k:ℤ)*d₀+Q+Qt=0) (included:∀ᶠ M in atTop,d₀∈D M):
    Tendsto (fun M=>raw k M Q Qt A B u b (D M) F) atTop
       (𝓝 (ch (-(B*d₀)) ((k:ℤ) • b)*rootMean k (eff u b A B) (decorate Q (F d₀)))):=by
  apply ((weak_limit k (eff u b A B) (decorate Q (F d₀))).const_mul _).congr'
  filter_upwards [included] with M hM;exact (raw_selected k M Q Qt A B d₀ u b _ _ hit hM).symm
end AdS4CFT3.RankOneWilson
#print axioms AdS4CFT3.RankOneWilson.raw_zero
#print axioms AdS4CFT3.RankOneWilson.selected
