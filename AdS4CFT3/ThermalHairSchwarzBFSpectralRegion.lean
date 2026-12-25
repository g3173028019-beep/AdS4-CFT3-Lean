import AdS4CFT3.ThermalHairSchwarzBFWeylSign
import AdS4CFT3.ThermalHairSchwarzBFThresholdStability
import AdS4CFT3.ThermalHairSchwarzDirichletResponse

/-!
# Possible locations of positive-temperature compact gravitational/BF poles

At arbitrary horizon radius, a real local scalar boundary functional
eliminates oscillatory growth. Dirichlet also restricts any remaining
positive real growth to z²<1/2−λ and the cold angular sector. Both
statements concern the two genuine horizon-normalized incoming sources,
not a scalar Dirichlet condition on the metric master. No implication
that every point of the remaining segment is a pole is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex Window
open scoped Topology ComplexConjugate

theorem mixed_pair_vanish {α β : ℂ} {κ : ℝ} (mixed : β=(κ:ℂ)*α) : (α*conj β).im=0 :=by
  rw [mixed];simp only [mul_im,mul_re,conj_im,conj_re,ofReal_im,ofReal_re];ring

theorem physical_no_off_axis {R lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (mp : 0<μ)
    {γ z α β h j : ℂ} (zp : 0<z.re) (off : z.im≠0) {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (E : Einstein R (f R) (drift R) (fun _=> -(9/4:ℂ)) γ lam z w)
    (I : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w
      (clockFactor (optical R) z) a t) (M : MetricTrace z w 0 h j)
    (V : BFPacket (reField (fun r : ℝ=>Real.log (r/μ))) (reField (fun r : ℝ=>r^(3/2:ℝ))) (reField (f R)) w α β)
    (boundary : (α*conj β).im=0) : ∀r : ℝ,R<r → w r=0 :=by
  have G:=physical_mode_exclusion rp hot lp zp E I M
  have S:=(BF.Weyl.physical_sign rp hot mp zp E I V).2 off boundary
  intro r hr;obtain ⟨h,j,c⟩:=G r hr;obtain ⟨v,p⟩:=S r hr
  funext i;fin_cases i <;> assumption

theorem forbidden_tip {R lam γ μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (mp : 0<μ)
    {z α β h j : ℂ} (zp : 0<z.re) {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (S : TracedMode R γ lam (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (fun _=> -(9/4))
      (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (clockFactor (optical R) z) z 0 h j α β w a t)
    (region : (z.im≠0 ∧ (α*conj β).im=0) ∨
      (α=0 ∧ (1/2≤lam+normSq z ∨ 0≤4*lam+9*R^2-6))) : t.size=0 ∧ t.matter=0 :=by
  have o:reField (fun _ : ℝ=>1)=(fun _ : ℝ=>(1:ℂ)):=by funext r;simp [reField]
  have x:reField (fun _ : ℝ=>0)=(fun _ : ℝ=>(0:ℂ)):=by funext r;simp [reField]
  have m₀:reField (fun _ : ℝ=> -(9/4))=(fun _ : ℝ=> -(9/4:ℂ)):=by funext r;simp [reField]
  have E:=S.physical;rw [o,x,m₀] at E
  have I:=S.horizon;rw [o,x] at I
  apply tip_of_zero_physical_state S.horizon
  rcases region with ⟨off,h⟩|⟨a,b⟩
  · exact physical_no_off_axis rp hot lp mp zp off E I S.geometry S.scalar h
  · subst α;exact full_threshold_exclusion rp hot lp b mp zp E I S.geometry S.scalar

theorem source_pencil_region {R lam γ μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (mp : 0<μ)
    {z : ℂ} (zp : 0<z.re) {P : Sources} (H : VacuumPlane R γ lam μ z P) :
    (∀κ : ℝ,P.robinDet κ=0 → z.im=0) ∧
    (P.dirichletDet=0 → z.im=0 ∧ z.re^2<1/2-lam ∧ 4*lam+9*R^2<6) :=by
  have dk (reg : z.im≠0 ∨ 1/2≤lam+normSq z ∨ 0≤4*lam+9*R^2-6):P.dirichletDet≠0:=by
    apply det_of_trivial_kernel;intro c v me al
    obtain ⟨h,j,w,a,t,tc,tv,W⟩:=H.wave c v
    have m:P.m c v=0:=me;have α:P.α c v=0:=al;rw [m,α] at W
    have b:=(forbidden_tip rp hot lp mp zp W)
    have n:t.size=0 ∧ t.matter=0:=by
      rcases reg with off|bound
      · exact b (Or.inl ⟨off,by simp⟩)
      · exact b (Or.inr ⟨rfl,bound⟩)
    rwa [tc,tv] at n
  constructor
  · intro κ d;by_contra off
    apply (show P.robinDet κ≠0 by
      apply det_of_trivial_kernel;intro c v me j
      obtain ⟨h,k,w,a,t,tc,tv,W⟩:=H.wave c v
      have m:P.m c v=0:=me;rw [m] at W
      have b:P.β c v=(κ:ℂ)*P.α c v:=by dsimp [Sources.β,Sources.α,drive];dsimp [drive] at j;linear_combination (norm:=ring) -j
      have n:=forbidden_tip rp hot lp mp zp W (Or.inl ⟨off,mixed_pair_vanish b⟩)
      rwa [tc,tv] at n) d
  · intro d
    have real:z.im=0:=by by_contra off;exact dk (Or.inl off) d
    have n:¬1/2≤lam+normSq z:=fun b=>dk (Or.inr (Or.inl b)) d
    have l:¬0≤4*lam+9*R^2-6:=fun b=>dk (Or.inr (Or.inr b)) d
    refine ⟨real,?_,by linarith⟩
    simp only [Complex.normSq_apply,real,mul_zero,add_zero] at n
    nlinarith

#print axioms physical_no_off_axis
#print axioms source_pencil_region
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
