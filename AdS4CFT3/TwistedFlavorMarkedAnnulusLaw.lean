import AdS4CFT3.TwistedFlavorRadialProfileIntegrator
/-! # The original joint two-color Bethe law on any microscopic annulus
The limit of a continuous three-variable observable evaluates both
voltages on the physical profile, weights the macro label by rho²,
and integrates the surviving short distance with Lebesgue weight two.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem radial_fine_mesh {u v γ:ℝ} (uv:u≤v) (gp:0<γ) :
    ∃(M:ℕ) (d:ℝ),0≤d ∧ d<γ ∧ radialEdge u d M=v := by
  obtain ⟨M,L⟩:=exists_nat_gt ((v-u)/γ+1)
  have mp:0<(M:ℝ):=by linarith only [L,div_nonneg (sub_nonneg.mpr uv) gp.le]
  refine ⟨M,(v-u)/M,div_nonneg (sub_nonneg.mpr uv) mp.le,?_,?_⟩
  · apply (div_lt_iff₀ mp).mpr
    have key: (v-u)/γ<M:=by linarith
    linarith only [(div_lt_iff₀ gp).mp key]
  · unfold radialEdge;field_simp [mp.ne'];ring

theorem radial_ladder_profile {D:Charges} (H:D.positive) (ord:D.ordered)
    {k u v d e B:ℝ} (kp:0<k) (uv:u≤v) {M:ℕ} (dp:0≤d) (en:radialEdge u d M=v)
    {F:(ℝ×ℝ)×ℝ→ℝ} (fc:ContinuousOn F (windowBox D u v)) (bd:∀z∈windowBox D u v,|F z|≤B)
    (prox:∀x,∀j<M,∀s∈Set.Icc (radialEdge u d j) (radialEdge u d (j+1)),
      |diagSlice D k F x s-diagSlice D k F x (radialEdge u d j)|≤e) :
    |weightedSquareProfile D k (diagPrimitive D k u v F)-
      ∑j∈range M,d*weightedSquareProfile D k (fun x=>diagSlice D k F x (radialEdge u d j))|≤
      ((v-u)*e)*squaredProfile D k := by
  let G:=diagSlice D k F;let a:=radialEdge u d
  let V:=fun x:ℝ=>∑j∈range M,d*G x (a j)
  have kg(j:ℕ)(hj:j<M):Integrable (fun x=>G x (a j)*rhoLevel D k x^2):=
    weighted_profile_integrable H ord kp (slice_continuous_label H ord kp (radialEdge_mem dp en hj.le) fc)
      (fun x=>bd _ (diagonal_mem H kp x (radialEdge_mem dp en hj.le)))
  have eq(x:ℝ):V x*rhoLevel D k x^2=∑j∈range M,d*(G x (a j)*rhoLevel D k x^2):=by
    dsimp [V];rw [sum_mul];apply sum_congr rfl;intro j _;ring
  have vi:Integrable (fun x=>V x*rhoLevel D k x^2):=by
    simp_rw [eq];exact integrable_finsetSum _ (fun j hj=>(kg j (mem_range.mp hj)).const_mul d)
  have vi':weightedSquareProfile D k V=∑j∈range M,d*weightedSquareProfile D k (fun x=>G x (a j)):=by
    unfold weightedSquareProfile;simp_rw [eq]
    rw [integral_finsetSum _ (fun j hj=>(kg j (mem_range.mp hj)).const_mul d)]
    simp_rw [integral_const_mul]
  change |_ -∑j∈range M,d*weightedSquareProfile D k (fun x=>G x (a j))|≤_
  rw [←vi']
  apply squared_profile_lipschitz H ord kp
    (weighted_profile_integrable H ord kp (primitive_continuous H ord kp uv fc) (primitive_abs_bound H kp uv bd)) vi
  exact fun x=>continuum_radial_ladder dp en (G x) (slice_continuous_radial H kp fc x) (prox x)

theorem genuine_marked_annulus_law {k:ℕ} (hk:0<k) {p:Region} {η u v:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) (up:0<u) (uv:u≤v)
    (w:∀N,Point N) (S:∀N,State p (levelTime k hk) η (w N))
    {F:(ℝ×ℝ)×ℝ→ℝ} (fc:ContinuousOn F (windowBox (sortedD p η) u v)) :
    let D:=sortedD p η
    Tendsto (fun N=>markedBand η u v (w N) F) atTop
      (𝓝 (2*weightedSquareProfile D k (diagPrimitive D k u v F))) := by
  let D:=sortedD p η;let J:=squaredProfile D k;let G:=diagSlice D k F
  let A:=weightedSquareProfile D k (diagPrimitive D k u v F)
  have H:=sorted_pos h;have ord:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨B,bBound⟩:=(window_compact D u v).bddAbove_image fc.abs
  have bd(z)(hz:z∈windowBox D u v):|F z|≤B:=bBound (mem_image_of_mem _ hz)
  have jp:0≤J:=integral_nonneg (fun _=>sq_nonneg _)
  have zc:=actual_signed_shell hk ha hb h up uv w S (f:=fun _=>1) continuous_const (B:=1) (by simp)
  have ez:weightedSquareProfile D k (fun _=>1)=J:=by simp [weightedSquareProfile,J,squaredProfile]
  rw [ez] at zc
  let C:=2*(v-u)*J+1
  have cap:=zc.eventually_lt_const (show 2*(v-u)*J<C by dsimp [C];linarith)
  have frozen:Tendsto (fun N=>frozenBand D k u v (w N) F) atTop (𝓝 (2*A)):=by
    apply Metric.tendsto_nhds.mpr;intro ε ep
    let T:=C+2*(v-u)*J+1
    have zz:0≤(v-u)*J:=mul_nonneg (sub_nonneg.mpr uv) jp
    have tp:0<T:=by dsimp [T,C];linarith only [zz]
    let e:=ε/T
    have em:0<e:=div_pos ep tp
    have eh:e*T=ε:=div_mul_cancel₀ ε tp.ne'
    obtain ⟨γ,gp,un⟩:=slice_uniform_radial H kp fc em
    obtain ⟨M,d,dp,dγ,en⟩:=radial_fine_mesh uv gp
    let a:=radialEdge u d
    have width(j:ℕ):a (j+1)-a j=d:=by dsimp [a,radialEdge];push_cast;ring
    have asc(j:ℕ):a j≤a (j+1):=by linarith only [width j,dp]
    have r(j:ℕ)(mj:j≤M):a j∈Set.Icc u v:=radialEdge_mem dp en mj
    have prox(x:ℝ)(j:ℕ)(jm:j<M)(s:ℝ)(hs:s∈Set.Icc (a j) (a (j+1))):|G x s-G x (a j)|≤e:=by
      apply un x s ⟨(r j jm.le).1.trans hs.1,hs.2.trans (r _ jm).2⟩ _ (r j jm.le)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)];linarith only [hs.2,width j,dγ]
    let V:=∑j∈range M,d*weightedSquareProfile D k (fun x=>G x (a j))
    have ladder:Tendsto (fun N=>ladderBand (w N) G u d M) atTop (𝓝 (2*V)):=by
      have cell(j:ℕ)(hj:j∈range M):Tendsto (fun N=>shellWeight (w N) (fun x=>G x (a j)) (a j) (a (j+1)))
          atTop (𝓝 (2*(d*weightedSquareProfile D k (fun x=>G x (a j))))) := by
        have inr:=r j (mem_range.mp hj).le
        have t:=actual_signed_shell hk ha hb h (up.trans_le inr.1) (asc j) w S
          (slice_continuous_label H ord kp inr fc) (fun x=>bd _ (diagonal_mem H kp x inr))
        change Tendsto _ atTop (𝓝 (2*(a (j+1)-a j)*_)) at t
        rwa [width,mul_assoc] at t
      have L:=tendsto_finsetSum (range M) cell
      simp only [←mul_sum] at L
      simpa only [ladderBand,a,V,←mul_sum] using L
    have theory:=radial_ladder_profile H ord kp uv dp en fc bd prox
    change |A-V|≤_ at theory
    filter_upwards [cap,Metric.tendsto_nhds.mp ladder _ em] with N hn fl
    have grid:=finite_radial_ladder (w N) G dp en
      (fun x j hj s lo hi=>prox x j hj s ⟨lo.le,hi⟩)
    change |frozenBand D k u v (w N) F-ladderBand (w N) G u d M|≤_ at grid
    rw [Real.dist_eq] at fl ⊢
    calc |frozenBand D k u v (w N) F-2*A|
        ≤ |frozenBand D k u v (w N) F-ladderBand (w N) G u d M|+|ladderBand (w N) G u d M-2*V|+|2*V-2*A| :=
          by linarith only [abs_sub_le (frozenBand D k u v (w N) F) (ladderBand (w N) G u d M) (2*A), abs_sub_le (ladderBand (w N) G u d M) (2*V) (2*A)]
      _ ≤ e*C+|ladderBand (w N) G u d M-2*V|+2*((v-u)*e*J) := by
          have bound:=grid.trans (mul_le_mul_of_nonneg_left hn.le em.le)
          rw [←mul_sub,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ)),abs_sub_comm V A]
          exact add_le_add (add_le_add_left bound _) (mul_le_mul_of_nonneg_left theory (by norm_num))
      _ < ε := by dsimp [T] at eh;linarith only [fl,eh]
  have transfer:=frozen_band_transfer hk ha hb h up uv w S fc
  have both:=transfer.add frozen
  simpa only [D,A,sub_add_cancel,zero_add] using both

#print axioms radial_ladder_profile
#print axioms genuine_marked_annulus_law
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
