import AdS4CFT3.HydroElectricRNFiniteKExtremalEuclideanAllRootUV
/-!
# Genuine Euclidean axial mixed response converges to static matrix

Both normalized physical master UV momentum responses
converge to the genuine static Dirichlet responses. The
exact signed-charge inverse eigenbasis is independent of
frequency, hence the entire actual canonical mixed 2×2
matrix and each arbitrary fixed physical invariant source
converge to the unique static response. No assertion of a
real-time continuation follows merely from this limit.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial

lemma actual_root_Euclidean_canonical_limit {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c)
    {X E P:ℝ→ℂ} (A:AxialStaticRegular K c X E P) (X0:X 0=1)
    {Y D:ℝ→ℝ→ℂ} (B:∀r:ℝ,0<r→RegularEF 3 K c (r:ℂ) (Y r) (D r)∧Y r 0=1):
    Tendsto (fun r:ℝ=>canonical (r:ℂ) (Y r) (D r)) (𝓝[>](0:ℝ)) (𝓝 (P 0)):=by
  obtain ⟨C,C0,M⟩:=actual_all_root_Euclidean_complex_UV_match K0 rt A X0
  rw [axial_static_uvP_eq A]
  apply Metric.tendsto_nhds.2
  intro ε ε0
  have c0:0<C+1:=by linarith
  filter_upwards [Ioo_mem_nhdsGT (show 0<ε/(C+1) by positivity)] with r U
  obtain ⟨J,src⟩:=B r U.1
  have H:=M r U.1 (Y r) (D r) J src
  have R:r*(C+1)<ε:=(lt_div_iff₀ c0).mp U.2
  rw [dist_eq_norm]
  unfold canonical
  rw [src,mul_one]
  calc
    ‖D r 0-(r:ℂ)-E 0‖=‖(D r 0-E 0)-(r:ℂ)‖:=by congr 1;ring
    _≤‖D r 0-E 0‖+‖(r:ℂ)‖:=norm_sub_le _ _
    _≤C*r+r:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg U.1.le];linarith
    _<ε:=by nlinarith

lemma actual_ext_axial_entries_continuity (K m:ℝ) {p q:ℝ→ℂ} {P Q:ℂ}
    (H:Tendsto p (𝓝[>](0:ℝ)) (𝓝 P)) (J:Tendsto q (𝓝[>](0:ℝ)) (𝓝 Q)):
    Tendsto (fun r:ℝ=>extResponseYY K (p r) (q r)) (𝓝[>](0:ℝ)) (𝓝 (extResponseYY K P Q))∧
    Tendsto (fun r:ℝ=>extResponseYA K m (p r) (q r)) (𝓝[>](0:ℝ)) (𝓝 (extResponseYA K m P Q))∧
    Tendsto (fun r:ℝ=>extResponseAA K (p r) (q r)) (𝓝[>](0:ℝ)) (𝓝 (extResponseAA K P Q)):=by
  unfold extResponseYY extResponseYA extResponseAA
  exact ⟨((H.const_mul (rootP 3 K:ℂ)).sub (J.const_mul (rootM 3 K:ℂ))).div_const _,
    ((H.sub J).const_mul (m:ℂ)).div_const _,
    ((J.const_mul (rootP 3 K:ℂ)).sub (H.const_mul (rootM 3 K:ℂ))).div_const _⟩

theorem actual_Euclidean_ext_axial_matrix_limit {K m:ℝ} (K0:0<K) (ch:m^2=4*3*K)
    {Xp Ep Pp Xm Em Pm:ℝ→ℂ}
    (A:AxialStaticRegular K (rootP 3 K) Xp Ep Pp) (As:Xp 0=1)
    (B:AxialStaticRegular K (rootM 3 K) Xm Em Pm) (Bs:Xm 0=1)
    {Yp Dp Ym Dm:ℝ→ℝ→ℂ}
    (U:∀r:ℝ,0<r→RegularEF 3 K (rootP 3 K) (r:ℂ) (Yp r) (Dp r)∧Yp r 0=1)
    (V:∀r:ℝ,0<r→RegularEF 3 K (rootM 3 K) (r:ℂ) (Ym r) (Dm r)∧Ym r 0=1):
    let p:=fun r:ℝ=>canonical (r:ℂ) (Yp r) (Dp r)
    let m0:=fun r:ℝ=>canonical (r:ℂ) (Ym r) (Dm r)
    Tendsto (fun r:ℝ=>extResponseYY K (p r) (m0 r)) (𝓝[>](0:ℝ)) (𝓝 (extResponseYY K (Pp 0) (Pm 0)))∧
    Tendsto (fun r:ℝ=>extResponseYA K m (p r) (m0 r)) (𝓝[>](0:ℝ)) (𝓝 (extResponseYA K m (Pp 0) (Pm 0)))∧
    Tendsto (fun r:ℝ=>extResponseAA K (p r) (m0 r)) (𝓝[>](0:ℝ)) (𝓝 (extResponseAA K (Pp 0) (Pm 0)))∧
    (∀R G:ℂ,∀X DX Z DZ:ℝ→ℝ→ℂ,∀Y P A Q:ℝ→ℂ,
      (∀r:ℝ,0<r→MixedEF 3 K m (r:ℂ) (X r) (DX r) (Z r) (DZ r)∧X r 0=R∧Z r 0=G)→
      StaticMixedPair K m Y P A Q→Y 0=R→A 0=G→
      Tendsto (fun r:ℝ=>canonical (r:ℂ) (X r) (DX r)) (𝓝[>](0:ℝ)) (𝓝 (P 0))∧
      Tendsto (fun r:ℝ=>canonical (r:ℂ) (Z r) (DZ r)) (𝓝[>](0:ℝ)) (𝓝 (Q 0))):=by
  obtain ⟨rp,rm⟩:=roots (by norm_num:0≤(3:ℝ)) K0.le
  have H:=actual_root_Euclidean_canonical_limit K0 rp A As U
  have J:=actual_root_Euclidean_canonical_limit K0 rm B Bs V
  obtain ⟨Lyy,Lya,Laa⟩:=actual_ext_axial_entries_continuity K m H J
  refine ⟨Lyy,Lya,Laa,?_⟩
  intro R G X DX Z DZ Y P A0 Q E C Y0 A00
  obtain ⟨p0,m00,_,_,⟨Y1,D1,P1,Cp,yp,pp⟩,⟨Y2,D2,P2,Cm,ym,mp⟩,Static⟩:=
    actual_static_axial_response_matrix K0 ch
  have pEq:Pp 0=p0:=((axial_static_unique K0 rp A Cp (As.trans yp.symm)).2.2 (by norm_num)).trans pp
  have mEq:Pm 0=m00:=((axial_static_unique K0 rm B Cm (Bs.trans ym.symm)).2.2 (by norm_num)).trans mp
  obtain ⟨S1,S2⟩:=Static Y P A0 Q C
  rw [←pEq,←mEq,Y0,A00] at S1 S2
  have L1: Tendsto (fun r:ℝ=>extResponseYY K (canonical (r:ℂ) (Yp r) (Dp r))
      (canonical (r:ℂ) (Ym r) (Dm r))*R+
    extResponseYA K m (canonical (r:ℂ) (Yp r) (Dp r)) (canonical (r:ℂ) (Ym r) (Dm r))*G)
      (𝓝[>](0:ℝ)) (𝓝 (P 0)):=by
    rw [S1]
    exact (Lyy.mul_const R).add (Lya.mul_const G)
  have L2: Tendsto (fun r:ℝ=>extResponseYA K m (canonical (r:ℂ) (Yp r) (Dp r))
      (canonical (r:ℂ) (Ym r) (Dm r))*R+
    extResponseAA K (canonical (r:ℂ) (Yp r) (Dp r)) (canonical (r:ℂ) (Ym r) (Dm r))*G)
      (𝓝[>](0:ℝ)) (𝓝 (Q 0)):=by
    rw [S2]
    exact (Lya.mul_const R).add (Laa.mul_const G)
  have expr:∀r:ℝ,0<r→
      canonical (r:ℂ) (X r) (DX r)=extResponseYY K (canonical (r:ℂ) (Yp r) (Dp r))
        (canonical (r:ℂ) (Ym r) (Dm r))*R+
        extResponseYA K m (canonical (r:ℂ) (Yp r) (Dp r)) (canonical (r:ℂ) (Ym r) (Dm r))*G∧
      canonical (r:ℂ) (Z r) (DZ r)=extResponseYA K m (canonical (r:ℂ) (Yp r) (Dp r))
        (canonical (r:ℂ) (Ym r) (Dm r))*R+
        extResponseAA K (canonical (r:ℂ) (Yp r) (Dp r)) (canonical (r:ℂ) (Ym r) (Dm r))*G:=by
    intro r r0
    have S:0≤(r:ℂ).re:=by simpa using r0.le
    have s0:(r:ℂ)≠0:=ofReal_ne_zero.mpr r0.ne'
    obtain ⟨G0,hX,hZ⟩:=E r r0
    obtain ⟨p,j,⟨F,D,F0,F1,pe⟩,⟨H,B,H0,H1,je⟩,M⟩:=ext_axial_actual_response_matrix K0 ch S s0
    obtain ⟨P0,P1⟩:=U r r0
    obtain ⟨M0,M1⟩:=V r r0
    have pE:p=canonical (r:ℂ) (Yp r) (Dp r):=by
      rw [pe,ext_axial_unit_response K0.le rp S s0 F0 P0 P1,F1,one_mul]
    have jE:j=canonical (r:ℂ) (Ym r) (Dm r):=by
      rw [je,ext_axial_unit_response K0.le rm S s0 H0 M0 M1,H1,one_mul]
    simpa [pE,jE,hX,hZ] using M (X r) (DX r) (Z r) (DZ r) G0
  refine ⟨L1.congr' ?_,L2.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r U
    exact (expr r U).1.symm
  · filter_upwards [self_mem_nhdsWithin] with r U
    exact (expr r U).2.symm

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremalAxial
