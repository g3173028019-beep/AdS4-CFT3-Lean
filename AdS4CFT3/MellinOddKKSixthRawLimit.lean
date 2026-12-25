import AdS4CFT3.MellinOddKKSixthSevenRawBins
import AdS4CFT3.MellinOddKKSixthRawRadialTransport
/-!
# Continuum calibration and finite-shell error of the seven measured bins

No continuum moment is used to fix the charge formula. The exact CFT
stencil, with all seven shifted charge amplitudes, is simplified first.
Its leading finite-twist correction has a sign and a normalization of
its own. The independent bulk side is the sixth inward derivative of
the normalized eleven-dimensional optical cut. A row of Taylor data
still does not identify the full angular distribution.
-/
namespace AdS4CFT3.MellinOddKKSixthRawLimit
open Finset Filter
open scoped Topology
open MellinOddKKSixthSevenRawBins (calibrated)
open MellinOddKKSixthRawRadialTransport (H6 shape shifted)
open MellinOddKKThirdEdgeShape (H1 H2 H3)
open MellinOddKKFourthEdgeDrift (H4)
open MellinOddKKFifthEdgeForecast (H5)
open MellinMixedKKInwardJets (jet h)
open MellinMixedKKAllEdgeOrders (ratio)
noncomputable section

def closed (m:ℚ):ℚ:=15360*(m+2)^6*(4184*m^3+3340*m^2+1018*m-2107)/
 (1001*(2*m-7)*(2*m-5)*(2*m-3)*(2*m-1)^2*(2*m+1)^2*(2*m+3)^2)
theorem raw_formula (b:ℕ):calibrated b=closed ((b:ℚ)+6):=by
  unfold calibrated MellinOddKKSeventhStaggeredReadout.stencil
  have S: (∑j ∈ range (6+1),(-1:ℚ)^(6-j)*((6:ℕ).choose j:ℚ)*
      (MellinOddKKSixthTriangle.table (MellinOddKKChargeValuation.oddCharge (b+(6-j))) j 0*
        MellinOddKKChargeVertexProduct.vertex j ((b+(6-j):ℕ):ℚ)))=
      ∑j ∈ range 7,(-1:ℚ)^(6-j)*((6:ℕ).choose j:ℚ)*shape ((b:ℚ)+6) j:=by
    apply sum_congr rfl;intro j hj
    rw [shifted b j (by have:=mem_range.mp hj;omega)]
  rw [S]
  norm_num [Finset.sum_range_succ,Nat.choose,shape]
  unfold closed H6 H5 H4 H3 H2 H1
  field_simp (disch:=first|positivity|linarith [Nat.cast_nonneg (α:=ℚ) b]) <;> ring

def den (t:ℝ):ℝ:=(2-7*t)*(2-5*t)*(2-3*t)*(2-t)^2*(2+t)^2*(2+3*t)^2
def numerator (t:ℝ):ℝ:=15360*(1+2*t)^6*(4184+3340*t+1018*t^2-2107*t^3)
def chart (t:ℝ):ℝ:=numerator t/(1001*den t)
def driftNum (t:ℝ):ℝ:=
  1111695360+4680038400*t+11877227520*t^2+24061608960*t^3+27874752000*t^4+
  t^5*(12565808640-2524005120*t-5215320480*t^2-1952648880*t^3)
def drift (t:ℝ):ℝ:=driftNum t/(1001*den t)
theorem difference (t:ℝ):numerator t-125520*den t=t*driftNum t:=by
  unfold numerator den driftNum;ring
theorem den_positive {t:ℝ} (h0:0≤t) (h6:t≤1/6):0<den t:=by
  unfold den
  positivity [show 0<2-7*t by linarith,show 0<2-5*t by linarith,
    show 0<2-3*t by linarith,show 0<2-t by linarith]
theorem positive {t:ℝ} (h0:0≤t) (h6:t≤1/6):0<drift t:=by
  have h1:t≤1:=by linarith
  have h2:t^2≤1:=pow_le_one₀ h0 h1
  have h3:t^3≤1:=pow_le_one₀ h0 h1
  have tail:0<12565808640-2524005120*t-5215320480*t^2-1952648880*t^3:=by linarith
  unfold drift driftNum;positivity [den_positive h0 h6]

theorem chart_at (b:ℕ):(calibrated b:ℝ)=chart ((b:ℝ)+6)⁻¹:=by
  rw [raw_formula];unfold closed chart numerator den;push_cast
  have b0:0≤(b:ℝ):=Nat.cast_nonneg _
  have m0:0<(b:ℝ)+6:=by positivity
  have small:((b:ℝ)+6)⁻¹≤1/6:=by rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  field_simp (disch:=first|positivity|linarith [inv_pos.mpr m0,small]) <;> ring

theorem exact_error (b:ℕ):
    (b+6:ℝ)*((calibrated b:ℝ)-125520/1001)=drift ((b:ℝ)+6)⁻¹:=by
  let m:ℝ:=(b:ℝ)+6
  have z:0<m:=by dsimp [m];positivity
  have t:m⁻¹≤1/6:=by rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (by dsimp [m];linarith [Nat.cast_nonneg (α:=ℝ) b])
  have nz:den m⁻¹≠0:=(den_positive (inv_nonneg.mpr z.le) t).ne'
  rw [chart_at]
  change m*(chart m⁻¹-125520/1001)=drift m⁻¹
  calc
    m*(chart m⁻¹-125520/1001)=m*((numerator m⁻¹-125520*den m⁻¹)/(1001*den m⁻¹)):=by
      unfold chart;congr 1;field_simp [nz]
    _=m*((m⁻¹*driftNum m⁻¹)/(1001*den m⁻¹)):=by rw [difference]
    _=drift m⁻¹:=by unfold drift;field_simp [nz,z.ne']

theorem finite_above (b:ℕ):125520/1001<(calibrated b:ℝ):=by
  have e:=exact_error b
  have m:0<(b:ℝ)+6:=by positivity
  have t:((b:ℝ)+6)⁻¹≤1/6:=by rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have pos:0<((b:ℝ)+6)*((calibrated b:ℝ)-125520/1001):=by rw [e];exact positive (inv_nonneg.mpr m.le) t
  exact sub_pos.mp ((mul_pos_iff_of_pos_left m).mp pos)

theorem reciprocal:Tendsto (fun b:ℕ=>((b:ℝ)+6)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(6:ℝ))))
set_option maxHeartbeats 1500000 in
theorem limits:Tendsto (fun b:ℕ=>(calibrated b:ℝ)) atTop (𝓝 (125520/1001)) ∧
    Tendsto (fun b:ℕ=>((b:ℝ)+6)*((calibrated b:ℝ)-125520/1001)) atTop (𝓝 (2171280/1001)) :=by
  have den_regular:(1001:ℝ)*den 0≠0:=by norm_num [den]
  have dd:ContinuousAt (fun t=>(1001:ℝ)*den t) 0:=by unfold den;fun_prop
  have nn:ContinuousAt numerator 0:=by unfold numerator;fun_prop
  have rr:ContinuousAt driftNum 0:=by unfold driftNum;fun_prop
  have A:ContinuousAt chart 0:=nn.div dd den_regular
  have B:ContinuousAt drift 0:=rr.div dd den_regular
  have C:chart 0=125520/1001:=by norm_num [chart,numerator,den]
  have D:drift 0=2171280/1001:=by norm_num [drift,driftNum,den]
  constructor
  · simpa only [Function.comp_def,chart_at,C] using A.tendsto.comp reciprocal
  · simpa only [Function.comp_def,exact_error,D] using B.tendsto.comp reciprocal

def optical (x:ℝ):ℝ:=720*((ratio x/(7/8)-∑j ∈ range 6,jet j*(h x)^j)/(h x)^6)
theorem bulk:Tendsto optical (𝓝[<] 1) (𝓝 (125520/1001)):=by
  have E:=MellinMixedKKPositiveEdgeData.recurrence 5
  norm_num [MellinMixedKKInwardJets.first_six.2.2.2.2.2] at E
  have J:jet 6=523/3003:=by linarith only [E]
  have L:=(MellinMixedKKInwardJets.inward 6).const_mul (720:ℝ)
  rw [J] at L
  convert! L using 1 <;> norm_num [optical]
#print axioms limits
#print axioms bulk
end
end AdS4CFT3.MellinOddKKSixthRawLimit
