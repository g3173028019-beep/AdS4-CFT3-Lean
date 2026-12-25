import AdS4CFT3.HydroElectricRNFiniteKPolarRegular
import AdS4CFT3.HydroElectricRNFiniteKThroatStability
/-!
# Horizon uniqueness for the true polar master

The singular EF tip estimate established for near-extremal
matching applies also to the actual rational polar potential.
The causal sign and uniform compact lower bound of f/x are
sufficient. A vanishing regular horizon amplitude implies
the whole field vanishes, even at algebraically special s.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ThroatMatch

theorem regular_zero_tip {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (K0:0<K) (rt:rootEq a K c) (causal:0≤s.re)
    (A:Regular a K c s Y D) (tip:Y 1=0):
    ∀u∈Icc 0 1,Y u=0:=by
  let X:=fun x:ℝ=>Y (1-x)
  let Q:=fun x:ℝ=>-D (1-x)
  let G:=fun x:ℝ=>g a (1-x)
  let Gp:=fun x:ℝ=>-gp a (1-x)
  let W:=fun x:ℝ=>potential a K c (1-x)
  have GC:Continuous G:=by unfold G g;fun_prop
  have GpC:Continuous Gp:=by unfold Gp gp;fun_prop
  have WC:ContinuousOn W (Icc 0 1):=by
    intro x h
    have A:=load_continuous ha hot K0 rt x h
    exact Complex.continuous_re.continuousAt.comp_continuousWithinAt A
  have GN:∀x∈Icc 0 1,0<G x:=fun x h=>
    let B:=g_lower ha hot (reverse_maps h);B.1.trans_le B.2
  have B:ContinuousOn (fun x:ℝ=>|1+W x/G x|) (Icc 0 1):=
    (continuousOn_const.add (WC.div GC.continuousOn (fun x h=>(GN x h).ne'))).abs
  have P:ContinuousOn (fun x:ℝ=>|Gp x/G x|) (Icc 0 1):=
    (GpC.continuousOn.div GC.continuousOn (fun x h=>(GN x h).ne')).abs
  obtain ⟨b,hb⟩:=isCompact_Icc.bddAbove_image B
  obtain ⟨p,hp⟩:=isCompact_Icc.bddAbove_image P
  let C:=2*(max b 0)^2+2*max p 0+1
  have C0:0<C:=by dsimp [C];positivity
  let En:=fun x:ℝ=>energy x (X x) (Q x)
  let Er:=fun x:ℝ=>energyRate x (G x) (Gp x) (W x) s (X x) (Q x) 0
  have XC:ContinuousOn X (Icc 0 1):=A.fieldC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps
  have QC:ContinuousOn Q (Icc 0 1):=(A.slopeC.comp (continuous_const.sub continuous_id).continuousOn reverse_maps).neg
  have EC:ContinuousOn En (Icc 0 1):=(Complex.continuous_normSq.comp_continuousOn XC).add
    (continuousOn_id.mul (Complex.continuous_normSq.comp_continuousOn QC))
  have E0:En 0=0:=by simp [En,energy,X,tip]
  have ED:∀x∈Ioo 0 1,HasDerivAt En (Er x) x:=by
    intro x h
    have u:=reverse_chart_open h
    obtain ⟨Z,y,d,e⟩:=A.equation (1-x) u
    have R:HasDerivAt (fun v:ℝ=>1-v) (-1) x:=((hasDerivAt_const x (1:ℝ)).fun_sub (hasDerivAt_id' x)).congr_deriv (by ring)
    have XC:HasDerivAt X (Q x) x:=by
      apply (y.scomp x R).congr_deriv
      simp [Q,Complex.real_smul]
    have DD:HasDerivAt Q Z x:=by
      apply (((d.scomp x R).neg).congr_deriv (by simp)).congr_of_eventuallyEq
      filter_upwards with z
      rfl
    have G0:=GN x ⟨h.1.le,h.2.le⟩
    apply energyD h.1 G0 XC
    apply DD.congr_deriv
    have F:(f a (1-x):ℂ)=(x:ℂ)*(G x:ℂ):=by
      unfold G;rw [(factored_deriv a (1-x)).1,show 1-(1-x)=x by ring];push_cast;ring
    have Fp:(fp a (1-x):ℂ)= -((G x+x*Gp x:ℝ):ℂ):=by
      unfold G Gp;rw [(factored_deriv a (1-x)).2,show 1-(1-x)=x by ring];push_cast;ring
    rw [F,Fp] at e
    unfold X Q W
    push_cast at e ⊢
    field_simp [ofReal_ne_zero.mpr h.1.ne',ofReal_ne_zero.mpr G0.ne']
    linear_combination (norm:=ring) e
  have GR:∀x∈Ioo 0 1,Er x≤C*En x+0:=by
    intro x h
    have hx:x∈Icc (0:ℝ) 1:=⟨h.1.le,h.2.le⟩
    have q:=rate_bound (B:=max b 0) (P:=max p 0) h.1.le (GN x hx) causal
      ((hb ⟨x,hx,rfl⟩).trans (le_max_left _ _))
      ((hp ⟨x,hx,rfl⟩).trans (le_max_left _ _))
      (le_rfl:|1/G x|≤|1/G x|) (y:=X x) (v:=Q x) (r:=0)
    have n:0≤En x:=add_nonneg (normSq_nonneg _) (mul_nonneg h.1.le (normSq_nonneg _))
    have qq:Er x≤(2*(max b 0)^2+2*max p 0)*En x:=by
      simpa [Er,En] using q
    dsimp [C]
    nlinarith only [qq,n]
  intro u U
  have r:1-u∈Icc (0:ℝ) 1:=reverse_maps U
  have B:=forced_bound (by norm_num:0<(1:ℝ)) C0 le_rfl EC E0 ED GR r
  simp only [mul_zero,zero_div] at B
  have n:=mul_nonneg r.1 (normSq_nonneg (Q (1-u)))
  have e:normSq (X (1-u))=0:=by unfold En energy at B;linarith [normSq_nonneg (X (1-u))]
  apply normSq_eq_zero.mp
  simpa [X,show 1-(1-u)=u by ring] using e

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
