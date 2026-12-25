import AdS4CFT3.TwistedVacuumAngleFit
/-! # From finite bulk angle tests to the continuum clipped line
All estimates refer to the actual solved positions; a chosen bin's
representative differs by at most the mesh, even for an uneven cloud. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Finset Real Set Filter
open scoped Topology
open AdS4CFT3.TwistedContinuumCertificate
local notation "Λ" => AdS4CFT3.TwistedContinuumCertificate.L
def lineSlope:ℝ:=1/(2*Real.sqrt 2)
def angleMeshError (N M:ℕ):ℝ:=(1-shrink N)*(Real.pi/4)+lineSlope*binWidth M
theorem lineSlope_pos:0<lineSlope:=by unfold lineSlope;positivity
theorem edge_angle:lineSlope*Λ=Real.pi/4:=by unfold lineSlope AdS4CFT3.TwistedContinuumCertificate.L;field_simp [show Real.sqrt 2≠0 by positivity];rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] <;>ring
theorem angleMeshError_lim (M:ℕ):Tendsto (fun N=>angleMeshError N M) atTop (𝓝 (lineSlope*binWidth M)):=by
  simpa [angleMeshError] using (((tendsto_const_nhds (x:=(1:ℝ))).sub shrink_tends_one).mul_const (Real.pi/4)).add_const (lineSlope*binWidth M)
theorem sampled_angle_est {N M:ℕ}(hM:0<M)(w:Point N){R:ℝ}(rr:R<Λ)(small:binWidth M≤(Λ-R)/2)(i:Fin N)(hi:|radialX w i|≤R):
    |sampledAngle hM w i|≤Real.pi/4-(lineSlope*(Λ-R))/2 ∧ |sampledAngle hM w i-b (radialX w i)|≤angleMeshError N M:=by
  let x:=radialX w i;let q:=sampleTag hM w;let δ:=binWidth M
  have xint:x∈Set.Icc (-Λ) Λ:=abs_le.mp (hi.trans rr.le)
  obtain ⟨j,hj⟩:∃j,q i=some j:=by
    cases e:q i with
    |none=>have h:=chart_outside hM e;rcases h with hl|hr
           · exfalso;linarith [(abs_le.mp hi).1]
           · exfalso;linarith [(abs_le.mp hi).2]
    |some j=>exact ⟨j,rfl⟩
  let c:=binBase j
  have cj:x∈Set.Icc c (c+δ):=chart_inside hM hj
  have dx:|c-x|≤δ:=by apply abs_le.mpr;constructor <;>linarith [cj.1,cj.2,(width_pos hM).le]
  have cx:|c|≤R+δ:=by have v:=abs_add_le (c-x) x;rw [sub_add_cancel] at v;linarith
  have sv:sampledAngle hM w i=shrink N*b c:=by
    unfold sampledAngle;change shrink N*binAngle q binBase (radialX w) i=_
    rw [bin_angle_mem q _ _ j (mem_filter.mpr ⟨mem_univ i,hj⟩)]
  have bc:b c=lineSlope*c:=by rw [b_inside (base_inside j).1 (base_inside j).2];unfold lineSlope;ring
  have bx:b x=lineSlope*x:=by rw [b_inside xint.1 xint.2];unfold lineSlope;ring
  have bb:=clipped_bound c
  have sp:=shrink_mem N;rw [sv]
  constructor
  · rw [abs_mul,abs_of_nonneg sp.1]
    apply (mul_le_mul_of_nonneg_right sp.2.le (abs_nonneg (b c))).trans
    rw [one_mul,bc,abs_mul,abs_of_pos lineSlope_pos,←edge_angle]
    have t:=mul_le_mul_of_nonneg_left cx lineSlope_pos.le
    have g:=mul_le_mul_of_nonneg_left small lineSlope_pos.le;change lineSlope*δ≤_ at g;linarith
  · change |shrink N*b c-b x|≤_;rw [show shrink N*b c-b x=(shrink N-1)*b c+lineSlope*(c-x) by rw [bc,bx];ring]
    apply (abs_add_le ..).trans;rw [abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr sp.2.le),abs_of_pos lineSlope_pos]
    unfold angleMeshError;change _≤(1-shrink N)*(Real.pi/4)+lineSlope*δ
    nlinarith [mul_le_mul_of_nonneg_left bb (sub_nonneg.mpr sp.2.le),mul_le_mul_of_nonneg_left dx lineSlope_pos.le]
theorem fit_to_line {N M:ℕ}(hM:0<M)(hN:0<N)(w:Point N){R:ℝ}(rr:R<Λ)(small:binWidth M≤(Λ-R)/2):
    fitError R w (fun i=>b (radialX w i))≤2*fitError R w (sampledAngle hM w)+2*angleMeshError N M^2:=by
  let x:=radialX w;let a:=apart w;let p:=sampledAngle hM w
  have ep:0≤angleMeshError N M:=by unfold angleMeshError;positivity [(shrink_mem N).2.le,width_pos hM,lineSlope_pos]
  have pt(i:Fin N):(if |x i|≤R then (b (x i)-a i)^2 else 0)≤2*(if |x i|≤R then (p i-a i)^2 else 0)+2*angleMeshError N M^2:=by
    split_ifs with h
    · have q:|p i-b (x i)|≤angleMeshError N M:=(sampled_angle_est hM w rr small i h).2
      have sq:(p i-b (x i))^2≤angleMeshError N M^2:=sq_le_sq.mpr (q.trans (le_abs_self _))
      nlinarith [sq_nonneg ((p i-a i)+(p i-b (x i)))]
    · positivity
  have s:=sum_le_sum (s:=univ) (fun i _=>pt i);simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  have np:0<(N:ℝ):=by exact_mod_cast hN
  unfold fitError;apply (div_le_iff₀ np).mpr;convert s using 1;field_simp [np.ne'] <;>ring
#print axioms fit_to_line
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

