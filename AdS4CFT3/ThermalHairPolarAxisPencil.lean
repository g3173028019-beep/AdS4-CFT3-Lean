import AdS4CFT3.ThermalHairPolarPhysicalAxis

/-!
# The two realized incoming sources form an invertible pencil on the real-frequency axis

Only the two regular incoming amplitudes are counted. In particular this
does not assume an arbitrary solution in a weaker horizon class lies on
that two-plane. Real Robin boundary conditions need no sign restriction
on κ for this nonzero-frequency result.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology ComplexConjugate

def drive (a b u v : ℂ) := a*u+b*v

theorem det_of_trivial_kernel (M N A B : ℂ)
    (inj : ∀c s : ℂ,drive M N c s=0 → drive A B c s=0 → c=0 ∧ s=0) : M*B-N*A≠0 := by
  intro zero
  have m:drive M N N (-M)=0:=by dsimp [drive];ring
  have j:drive A B N (-M)=0:=by dsimp [drive];linear_combination -zero
  have h:=inj N (-M) m j
  have m0:M=0:=neg_eq_zero.mp h.2;have n0:=h.1;subst M;subst N
  have e:=inj B (-A) (by simp [drive]) (by dsimp [drive];ring)
  have b0:=e.1;have a0:=neg_eq_zero.mp e.2;subst A;subst B
  exact one_ne_zero (inj 1 0 (by simp [drive]) (by simp [drive])).1

structure Sources where
  metricC : ℂ
  metricV : ℂ
  alphaC : ℂ
  alphaV : ℂ
  betaC : ℂ
  betaV : ℂ

def Sources.m (S : Sources) := drive S.metricC S.metricV
def Sources.α (S : Sources) := drive S.alphaC S.alphaV
def Sources.β (S : Sources) := drive S.betaC S.betaV
def Sources.robinDet (S : Sources) (κ : ℂ) :=
  S.metricC*(κ*S.alphaV-S.betaV)-S.metricV*(κ*S.alphaC-S.betaC)
def Sources.dirichletDet (S : Sources) := S.metricC*S.alphaV-S.metricV*S.alphaC

structure Realized (R γ lam : ℝ) (d s Z p b mass log weight τ : ℝ→ℝ) (z : ℂ) (S : Sources) : Prop where
  wave : ∀c v : ℂ,∃ (h j : ℂ) (w : ℝ→Cell) (a : ℝ→Advanced) (t : Advanced),
    t.size=c ∧ t.matter=v ∧ TracedMode R γ lam d s Z p b mass log weight (fun r=>Complex.exp (z*(τ r:ℂ)))
      z (S.m c v) h j (S.α c v) (S.β c v) w a t

theorem Realized.all_real_Robin_det {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {S : Sources} (M : Realized R γ lam d s Z p b mass log weight τ z S) (κ : ℝ) : S.robinDet κ≠0 := by
  apply det_of_trivial_kernel
  intro c v m j
  obtain ⟨h,k,w,a,t,tc,tv,W⟩:=M.wave c v
  have mz:S.m c v=0:=m
  rw [mz] at W
  have mixed:S.β c v=(κ:ℂ)*S.α c v:=by
    dsimp [Sources.β,Sources.α,drive];dsimp [drive] at j
    linear_combination (norm:=ring) -j
  have H:=W.Robin_no_axis_drive G gp lp iz nz mixed
  rwa [tc,tv] at H

theorem Realized.Dirichlet_det {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {S : Sources} (M : Realized R γ lam d s Z p b mass log weight τ z S) : S.dirichletDet≠0 := by
  apply det_of_trivial_kernel
  intro c v m j
  obtain ⟨h,k,w,a,t,tc,tv,W⟩:=M.wave c v
  have mz:S.m c v=0:=m;have az:S.α c v=0:=j
  rw [mz,az] at W
  have H:=W.Dirichlet_no_axis_drive G gp lp iz nz
  rwa [tc,tv] at H

/-- A unit metric or unit scalar source can now be imposed at every
nonzero real frequency, without an extra det≠0 hypothesis. -/
theorem Realized.Robin_driven {R d₀ k p₀ b₀ γ lam : ℝ} {d s Z p b mass log weight τ : ℝ→ℝ}
    (G : RealBackground R d₀ k p₀ b₀ d s Z p b log weight) (gp : 0<γ) (lp : 0<lam) {z : ℂ} (iz : z.re=0) (nz : z≠0)
    {S : Sources} (M : Realized R γ lam d s Z p b mass log weight τ z S) (κ : ℝ) (m j : ℂ) :
    ∃! q : ℂ × ℂ,S.m q.1 q.2=m ∧ (κ:ℂ)*S.α q.1 q.2-S.β q.1 q.2=j := by
  let a:=(κ:ℂ)*S.alphaC-S.betaC;let b:=(κ:ℂ)*S.alphaV-S.betaV
  let Δ:=S.robinDet κ
  have n:Δ≠0:=M.all_real_Robin_det G gp lp iz nz κ
  let c:=(m*b-S.metricV*j)/Δ;let v:=(S.metricC*j-a*m)/Δ
  have row (x y : ℂ) : (κ:ℂ)*S.α x y-S.β x y=a*x+b*y:=by dsimp [Sources.α,Sources.β,drive,a,b];ring
  have D:Δ=S.metricC*b-S.metricV*a:=rfl
  refine ⟨(c,v),?_,?_⟩
  · constructor
    · change S.metricC*c+S.metricV*v=m;dsimp [c,v];field_simp [n];rw [D];ring
    · change (κ:ℂ)*S.α c v-S.β c v=j;rw [row];dsimp [c,v];field_simp [n];rw [D];ring
  · rintro ⟨x,y⟩ ⟨mx,jy⟩
    change S.metricC*x+S.metricV*y=m at mx
    change (κ:ℂ)*S.α x y-S.β x y=j at jy;rw [row] at jy
    apply Prod.ext
    · change x=(m*b-S.metricV*j)/Δ;apply (eq_div_iff n).mpr;rw [D];linear_combination (norm:=ring) b*mx-S.metricV*jy
    · change y=(S.metricC*j-a*m)/Δ;apply (eq_div_iff n).mpr;rw [D];linear_combination (norm:=ring) S.metricC*jy-a*mx

#print axioms Realized.all_real_Robin_det
#print axioms Realized.Robin_driven
end AdS4CFT3.Scalar.Thermal.Polar.Flux
