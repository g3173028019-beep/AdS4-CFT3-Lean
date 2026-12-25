import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinDProduct
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.Compact
/-!
# Compatible Einstein initial values propagate on any regular interval

The actual residual curves C,D solve a homogeneous linear
2×2 ODE with continuous coefficients. On every compact
subinterval, their coefficient norm is bounded and the RHS
is uniformly Lipschitz. Ordinary differential equation
uniqueness relative to the zero curve proves propagation
both to larger and smaller radius, without an assumption
of a uniformly bounded coefficient at the singular endpoints.
-/
noncomputable section
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def pairRHS (a b c d:ℂ) (p:ℂ×ℂ):ℂ×ℂ:=
  (a*p.1+b*p.2,c*p.1+d*p.2)

def coeffNorm (a b c d:ℂ):ℝ:=‖a‖+‖b‖+‖c‖+‖d‖

lemma coeffNorm_nonneg (a b c d:ℂ):0≤coeffNorm a b c d:=by
  unfold coeffNorm;positivity

lemma pairRHS_lipschitz {a b c d:ℂ} {K:ℝ≥0} (H:coeffNorm a b c d≤K):
    LipschitzWith K (pairRHS a b c d):=by
  apply LipschitzWith.of_dist_le_mul
  intro p r
  rw [dist_eq_norm,dist_eq_norm]
  have h1:‖p.1-r.1‖≤‖p-r‖:=norm_fst_le (p-r)
  have h2:‖p.2-r.2‖≤‖p-r‖:=norm_snd_le (p-r)
  have h:∀u v:ℂ, ‖u*(p.1-r.1)+v*(p.2-r.2)‖≤(‖u‖+‖v‖)*‖p-r‖:=by
    intro u v
    calc
      _ ≤ ‖u*(p.1-r.1)‖+‖v*(p.2-r.2)‖:=norm_add_le _ _
      _ = ‖u‖*‖p.1-r.1‖+‖v‖*‖p.2-r.2‖:=by rw [norm_mul,norm_mul]
      _ ≤ ‖u‖*‖p-r‖+‖v‖*‖p-r‖:=
        add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      _ = _:=by ring
  apply norm_prod_le_iff.mpr
  change ‖a*p.1+b*p.2-(a*r.1+b*r.2)‖≤(K:ℝ)*‖p-r‖ ∧
    ‖c*p.1+d*p.2-(c*r.1+d*r.2)‖≤(K:ℝ)*‖p-r‖
  constructor
  · rw [show a*p.1+b*p.2-(a*r.1+b*r.2)=a*(p.1-r.1)+b*(p.2-r.2) by ring]
    refine (h _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold coeffNorm at H
    linarith [norm_nonneg c,norm_nonneg d]
  · rw [show c*p.1+d*p.2-(c*r.1+d*r.2)=c*(p.1-r.1)+d*(p.2-r.2) by ring]
    refine (h _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold coeffNorm at H
    linarith [norm_nonneg a,norm_nonneg b]

/-- Homogeneous 2×2 ODE zero uniqueness on an open interval,
with merely continuous coefficients. -/
theorem homogeneous_pair_zero {a b c d:ℝ→ℂ} {F:ℝ→ℂ×ℂ} {l r t₀:ℝ}
    (A:ContinuousOn a (Ioo l r)) (B:ContinuousOn b (Ioo l r))
    (C:ContinuousOn c (Ioo l r)) (D:ContinuousOn d (Ioo l r))
    (U:t₀∈Ioo l r)
    (H:∀t∈Ioo l r,HasDerivAt F (pairRHS (a t) (b t) (c t) (d t) (F t)) t)
    (Z:F t₀=0):EqOn F (fun _=>0) (Ioo l r):=by
  let v:=fun t=>pairRHS (a t) (b t) (c t) (d t)
  have M:ContinuousOn (fun t=>coeffNorm (a t) (b t) (c t) (d t)) (Ioo l r):=
    ((A.norm.add B.norm).add C.norm).add D.norm
  intro t T
  let lo:=min t₀ t
  let hi:=max t₀ t
  have L:Icc lo hi⊆Ioo l r:=by
    intro x X
    exact ⟨lt_of_lt_of_le (lt_min U.1 T.1) X.1,lt_of_le_of_lt X.2 (max_lt U.2 T.2)⟩
  have L0:Icc lo hi.Nonempty:=⟨lo,le_rfl,min_le_max⟩
  obtain ⟨u,uu,Hu⟩:=isCompact_Icc.exists_isMaxOn L0 (M.mono L)
  let K:ℝ≥0:=⟨coeffNorm (a u) (b u) (c u) (d u),coeffNorm_nonneg _ _ _ _⟩
  have lip:∀x∈Icc lo hi,LipschitzWith K (v x):=fun x X=>pairRHS_lipschitz (Hu X)
  have fcont:ContinuousOn F (Icc lo hi):=fun x X=>(H x (L X)).continuousAt.continuousWithinAt
  have zeroD:∀x:ℝ,HasDerivAt (fun _ : ℝ=> (0:ℂ×ℂ)) (v x 0) x:=by
    intro x
    simpa [v,pairRHS] using (hasDerivAt_const x (0:ℂ×ℂ))
  have zeroC:ContinuousOn (fun _ : ℝ=>(0:ℂ×ℂ)) (Icc lo hi):=continuousOn_const
  rcases le_total t₀ t with le|le
  · have e₁:lo=t₀:=min_eq_left le
    have e₂:hi=t:=max_eq_right le
    have eq:=ODE_solution_unique_of_mem_Icc_right (v:=v) (s:=fun _=>univ)
      (fun x X=>(lip x (Ico_subset_Icc_self X)).lipschitzOnWith)
      fcont (fun x X=>(H x (L (Ico_subset_Icc_self X))).hasDerivWithinAt)
      (fun _ _=>mem_univ _) zeroC (fun x _=>(zeroD x).hasDerivWithinAt)
      (fun _ _=>mem_univ _) (show F lo=0 by rw [e₁,Z])
    exact eq ⟨by rw [e₁];exact le,by rw [e₂]⟩
  · have e₁:lo=t:=min_eq_right le
    have e₂:hi=t₀:=max_eq_left le
    have eq:=ODE_solution_unique_of_mem_Icc_left (v:=v) (s:=fun _=>univ)
      (fun x X=>(lip x (Ioc_subset_Icc_self X)).lipschitzOnWith)
      fcont (fun x X=>(H x (L (Ioc_subset_Icc_self X))).hasDerivWithinAt)
      (fun _ _=>mem_univ _) zeroC (fun x _=>(zeroD x).hasDerivWithinAt)
      (fun _ _=>mem_univ _) (show F hi=0 by rw [e₂,Z])
    exact eq ⟨by rw [e₁],by rw [e₂];exact le⟩

theorem profile_coeff_continuous (A:Profile) {J:Set ℝ}
    (H:∀u∈J,ActualJet A u):
    ContinuousOn (fun u=>cDiag (A.b u)) J ∧
    ContinuousOn (fun u=>cFromD (A.b u)) J ∧
    ContinuousOn (fun u=>dFromC (A.b u)) J ∧
    ContinuousOn (fun u=>dDiag (A.b u)) J:=by
  have f:ContinuousOn A.f J:=fun u U=>(H u U).fd.continuousAt.continuousWithinAt
  have h:ContinuousOn A.H J:=fun u U=>(H u U).Hd.continuousAt.continuousWithinAt
  have fp:ContinuousOn (fun u=>(A.b u).fp) J:=fun u U=>(H u U).fpD.continuousAt.continuousWithinAt
  have Hd:ContinuousOn (fun u=>(A.b u).Hd) J:=fun u U=>(H u U).Hdd.continuousAt.continuousWithinAt
  have x:ContinuousOn (fun u:ℝ=>(u:ℂ)) J:=Complex.continuous_ofReal.continuousOn
  have F:∀u∈J,A.f u≠0:=fun u U=>(H u U).regular.f
  have H0:∀u∈J,A.H u≠0:=fun u U=>(H u U).regular.H
  have twoF:∀u∈J,2*A.f u≠0:=fun u U=>mul_ne_zero (by norm_num) (F u U)
  have fourF:∀u∈J,4*A.f u≠0:=fun u U=>mul_ne_zero (by norm_num) (F u U)
  have qF:∀u∈J,A.q^2*A.f u≠0:=fun u U=>mul_ne_zero (pow_ne_zero 2 (H u U).regular.q) (F u U)
  refine ⟨?_,?_,?_,?_⟩
  · exact ((Hd.div h H0).sub (fp.div f F)).sub
      ((x.const_mul (A.a*A.q^2)).div (f.const_mul 2) twoF)
  · exact continuousOn_const.div f F
  · exact (((x.mul fp).div (f.const_mul 4) fourF).sub continuousOn_const).sub
      ((x.pow 2).const_mul (2/A.q^2)) |>.add
        (continuousOn_const.div (f.const_mul (A.q^2)) qF)
  · exact (Hd.div h H0).sub (fp.div (f.const_mul 2) twoF)

/-- Genuine local/global trajectory of the component transport
with compatible initial data satisfies the five dynamical
Einstein equations throughout its regular interval. -/
theorem propagation_on_interval (A:Profile) {l r t₀:ℝ}
    (H:∀u∈Ioo l r,ActualJet A u) (U:t₀∈Ioo l r)
    (C₀:A.C t₀=0) (D₀:A.D t₀=0):
    ∀u∈Ioo l r,
      eqTT (A.b u) (A.p u)=0 ∧ eqXX (A.b u) (A.p u)=0 ∧
      eqYY (A.b u) (A.p u)=0 ∧ eqTX (A.b u) (A.p u)=0 ∧ eqRR (A.b u) (A.p u)=0:=by
  obtain ⟨c,d,e,f⟩:=profile_coeff_continuous A H
  have J:∀u∈Ioo l r,HasDerivAt (fun t=>(A.C t,A.D t))
    (pairRHS (cDiag (A.b u)) (cFromD (A.b u)) (dFromC (A.b u)) (dDiag (A.b u))
      (A.C u,A.D u)) u:=fun u U=>
    ((H u U).constraint_derivatives.1.prodMk (H u U).constraint_derivatives.2)
  have z:=homogeneous_pair_zero c d e f U J (show (A.C t₀,A.D t₀)=0 by rw [C₀,D₀];rfl)
  intro u U
  have E:=z U
  exact (remaining_einstein_iff _ (H u U).regular _).mpr
    ⟨congrArg Prod.fst E,congrArg Prod.snd E⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
