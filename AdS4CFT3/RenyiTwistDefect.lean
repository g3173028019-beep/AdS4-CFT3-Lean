import AdS4CFT3.RenyiBrownThermo
import AdS4CFT3.RenyiStressDictionary
/-! # Twist-line local conformal weight and its Brown–York stress profile
Coordinates of the flat cone are (ρ,τ,y), with period 2πq. Away from the
twist line the Weyl transform is ρ²[dτ²+(dρ²+dy²)/ρ²]. This is the
single-copy convention of arXiv:2203.15028 (9); replicated stresses are
q times this value. Ordinary and SUSY twists have genuinely different
finite-q weights even though their first derivatives at 1 agree. -/
noncomputable section
namespace AdS4CFT3.Renyi.Twist
open Real Filter Set BY
open scoped Topology
def weight(q L G M:ℝ):= -π*q*epsilon L G M
def flatX (i:Fin 2)(r θ:ℝ):=if i=0 then r*cos θ else r*sin θ
def nvec (i:Fin 2)(r θ:ℝ):=deriv (fun s=>flatX i s θ) r
def tvec (i:Fin 2)(r θ:ℝ):=deriv (flatX i r) θ/r
def δ(i j:Fin 2):ℝ:=if i=j then 1 else 0
lemma frame {r:ℝ}(hr:0<r)(θ:ℝ):
    nvec 0 r θ=cos θ ∧ nvec 1 r θ=sin θ ∧ tvec 0 r θ= -sin θ ∧ tvec 1 r θ=cos θ:=by
  have h₁:=((hasDerivAt_id' r).mul_const (cos θ)).deriv
  have h₂:=((hasDerivAt_id' r).mul_const (sin θ)).deriv
  have h₃:=((hasDerivAt_cos θ).const_mul r).deriv
  have h₄:=((hasDerivAt_sin θ).const_mul r).deriv
  have f0:flatX 0 r=(fun s=>r*cos s):=by funext s;simp [flatX]
  have f1:flatX 1 r=(fun s=>r*sin s):=by funext s;simp [flatX]
  refine ⟨?_,?_,?_,?_⟩
  · change deriv (fun s=>s*cos θ) r=_;simpa only [one_mul] using h₁
  · change deriv (fun s=>s*sin θ) r=_;simpa only [one_mul] using h₂
  · rw [tvec,f0,h₃];field_simp [hr.ne'] <;> ring
  · rw [tvec,f1,h₄];field_simp [hr.ne'] <;> ring
lemma normal_decomposition {r:ℝ}(hr:0<r)(θ:ℝ)(i j:Fin 2):
    nvec i r θ*nvec j r θ+tvec i r θ*tvec j r θ=δ i j:=by
  have H:=frame hr θ
  fin_cases i <;> fin_cases j <;> simp [H.1,H.2.1,H.2.2.1,H.2.2.2,δ] <;> nlinarith only [sin_sq_add_cos_sq θ]
def transverse(e p r θ:ℝ)(i j:Fin 2):=(p*nvec i r θ*nvec j r θ-e*tvec i r θ*tvec j r θ)/r^3
def parallel(p r:ℝ):=p/r^3
lemma eqstate(L G M:ℝ):epsilon L G M=2*pressure L G M:=by
  unfold epsilon pressure;by_cases h:G=0
  · simp [h]
  · field_simp [pi_ne_zero,h] <;> ring
theorem native_stress {q r:ℝ}(hq:0<q)(hr:0<r)(L G M Q θ:ℝ)(i j:Fin 2):
    Tendsto (fun R=>transverse (L^2/(8*π*G)*E M Q R) (L^2/(8*π*G)*P M Q R) r θ i j) atTop
      (𝓝 (weight q L G M/(2*π*q*r^3)*(2*δ i j-3*nvec i r θ*nvec j r θ))) ∧
    Tendsto (fun R=>parallel (L^2/(8*π*G)*P M Q R) r) atTop (𝓝 (-weight q L G M/(2*π*q*r^3))):=by
  have H:=boundary_tensor L G M Q
  have t:=((((H.2.mul_const (nvec i r θ)).mul_const (nvec j r θ)).sub ((H.1.mul_const (tvec i r θ)).mul_const (tvec j r θ))).div_const (r^3))
  have z:=normal_decomposition hr θ i j
  have es:=eqstate L G M
  have e:transverse (epsilon L G M) (pressure L G M) r θ i j=weight q L G M/(2*π*q*r^3)*(2*δ i j-3*nvec i r θ*nvec j r θ):=by
    rw [←z];unfold transverse weight;rw [es];field_simp [pi_ne_zero,hq.ne',hr.ne'] <;> ring
  have p:parallel (pressure L G M) r= -weight q L G M/(2*π*q*r^3):=by unfold parallel weight;rw [es];field_simp [pi_ne_zero,hq.ne',hr.ne'] <;> ring
  rw [←e,←p];exact ⟨t,H.2.div_const _⟩
lemma radialD(A:ℝ){r:ℝ}(hr:0<r):HasDerivAt (fun s:ℝ=>A/s^3) (-3*A/r^4) r:=by
  apply ((hasDerivAt_const r A).fun_div ((hasDerivAt_id' r).fun_pow 3) (pow_ne_zero _ hr.ne')).congr_deriv;field_simp [hr.ne'] <;> ring
/-- A,B,C multiply radial, angular and line components at radius ρ. Polar
conservation at one ordinary point together with tracelessness suffices. -/
theorem ward_unique(A B C:ℝ)(ht:A+B+C=0)(hc:deriv (fun r:ℝ=>A/r^3) 1+(A-B)=0):B= -2*A ∧ C=A:=by
  rw [(radialD A (by norm_num:0<(1:ℝ))).deriv] at hc;norm_num at hc;constructor <;> linarith
def neutral(q L G:ℝ):=weight q L G (Ordinary.mass (Ordinary.root q))
def bps(q L G:ℝ):=weight q L G (charge (h q))
theorem weights {q:ℝ}(hq:0<q)(L G:ℝ):neutral q L G=q*L^2/(8*G)*Ordinary.root q*(1-Ordinary.root q^2) ∧
    bps q L G=L^2*(q^2-1)/(16*G*q):=by
  unfold neutral bps weight epsilon Ordinary.mass charge h
  by_cases z:G=0 <;> simp [z];constructor <;> field_simp [z,hq.ne',pi_ne_zero] <;> ring
lemma neutralD(L G:ℝ):HasDerivAt (fun q=>neutral q L G) (L^2/(8*G)) 1:=by
  have h:=Ordinary.root_prime
  have hd:=(((hasDerivAt_id' (1:ℝ)).fun_mul ((h.fun_pow 3).fun_sub h)).mul_const (-(L^2/(8*G))))
  have e:(fun q=>neutral q L G)=(fun q=>q*(Ordinary.root q^3-Ordinary.root q)*(-(L^2/(8*G)))):=by
    funext q;unfold neutral weight epsilon Ordinary.mass;by_cases z:G=0 <;> simp [z];field_simp [z,pi_ne_zero] <;> ring
  rw [e];apply hd.congr_deriv;rw [Ordinary.root_one];ring
lemma bpsD(L G:ℝ):HasDerivAt (fun q=>bps q L G) (L^2/(8*G)) 1:=by
  have e:(fun q=>bps q L G)=ᶠ[𝓝 1] (fun q=>L^2*(q^2-1)/(16*G*q)):=by
    filter_upwards [eventually_gt_nhds (by norm_num:(0:ℝ)<1)] with q hq using (weights hq L G).2
  by_cases z:G=0
  · rw [z];simp [bps,weight,epsilon];exact hasDerivAt_const 1 0
  have d:=(((((hasDerivAt_id' (1:ℝ)).fun_pow 2).sub_const 1).const_mul (L^2)).fun_div ((hasDerivAt_id' (1:ℝ)).const_mul (16*G)) (by simpa using z))
  apply (d.congr_of_eventuallyEq e).congr_deriv;field_simp [z] <;> ring
/-- Local Hamiltonian Ward input is an unintegrated-on-the-second-insertion
energy covariance; its remaining antipodal kernel was integrated separately. -/
def LocalThermalWard(s C:ℝ):Prop:=s=2*π^2*Response.Hcov C
lemma local_ward {s C:ℝ}(h:LocalThermalWard s C):s=π^3*C/24:=by rw [h,Response.hyperbolic_covariance];ring
theorem microscopic {k n:ℕ}{c s:ℝ}(hm:MassGas.MassWard k n c)(hw:LocalThermalWard s (3/(32*π^2)*c)):
    s=deriv (deriv (MassGas.free k n)) 0/(4*π):=by rw [local_ward hw,hm];field_simp [pi_ne_zero] <;> ring
theorem universal {L G:ℝ}(hG:0<G):
    deriv (fun q=>neutral q L G) 1=π^3*CFT.Stress.central L G/24 ∧ deriv (fun q=>bps q L G) 1=deriv (fun q=>neutral q L G) 1:=by
  rw [(neutralD _ _).deriv,(bpsD _ _).deriv];unfold CFT.Stress.central;constructor <;> field_simp [hG.ne',pi_ne_zero] <;> ring
end AdS4CFT3.Renyi.Twist
