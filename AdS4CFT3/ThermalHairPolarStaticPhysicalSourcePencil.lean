import AdS4CFT3.ThermalHairPolarStaticTracedSuperposition

/-!
# The static physical Dirichlet pencil in the positive deformed sector

Given two genuine regular normalized static modes, positivity and
source-free exclusion imply invertibility of their two-source map.
All prescribed static metric/scalar source pairs are then attained
by a true regular static EKG solution with the explicitly Cramer-
solved horizon amplitudes. Existence of the two normalized modes is
explicit in this statement; no frequency limit is substituted for it.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.StaticCore
open Set Filter Complex
open scoped Topology ComplexConjugate

structure SourceMap where
  m₀ : ℂ
  m₁ : ℂ
  j₀ : ℂ
  j₁ : ℂ

def SourceMap.det (S : SourceMap):=S.m₀*S.j₁-S.m₁*S.j₀
def SourceMap.sources (S : SourceMap) (c v : ℂ):= (c*S.m₀+v*S.m₁,c*S.j₀+v*S.j₁)
def SourceMap.size (S : SourceMap) (m j : ℂ):=(m*S.j₁-S.m₁*j)/S.det
def SourceMap.matter (S : SourceMap) (m j : ℂ):=(S.m₀*j-m*S.j₀)/S.det

theorem SourceMap.cramer (S : SourceMap) (n : S.det≠0) (m j : ℂ):
    S.sources (S.size m j) (S.matter m j)=(m,j):=by
  dsimp [SourceMap.det] at n
  have unit:=mul_inv_cancel₀ n
  apply Prod.ext
  · dsimp [SourceMap.sources,SourceMap.size,SourceMap.matter,SourceMap.det];simp only [div_eq_mul_inv]
    linear_combination (norm:=ring) m*unit
  · dsimp [SourceMap.sources,SourceMap.size,SourceMap.matter,SourceMap.det];simp only [div_eq_mul_inv]
    linear_combination (norm:=ring) j*unit

theorem SourceMap.null_det (S : SourceMap)
    (N : ∀c v : ℂ,S.sources c v=(0,0) → c=0 ∧ v=0):S.det≠0:=by
  intro z
  dsimp [SourceMap.det] at z
  have x:S.sources S.m₁ (-S.m₀)=(0,0):=by
    apply Prod.ext
    · dsimp [SourceMap.sources];ring
    · dsimp [SourceMap.sources];linear_combination (norm:=ring) -z
  obtain ⟨a,b⟩:=N _ _ x
  have m:S.m₀=0:=neg_eq_zero.mp b
  have y:S.sources S.j₁ (-S.j₀)=(0,0):=by
    apply Prod.ext <;> simp [SourceMap.sources,a,m] <;> ring
  obtain ⟨c,d⟩:=N _ _ y
  have t:S.j₀=0:=neg_eq_zero.mp d
  exact one_ne_zero (N 1 0 (by simp [SourceMap.sources,m,a,t,c])).1

theorem static_dirichlet_sources_invertible {R : ℝ} {d s Z p b M : ℝ→ℝ} {γ lam : ℝ}
    (H : RealExterior R d s Z p b M γ) (lp : 0<lam) (dp : ∀r>R,0<d r)
    {D K P B : ℂ} (t : Horizon R (lift d) (lift s) (lift Z) (lift p) (lift b) D K P B)
    {L W : ℝ→ℂ} (S : LogScale L W) (wr : ∀ᶠ r in atTop,conj (W r)=W r)
    (G : Falloff (lift d) (lift s) (lift Z) (lift p) (lift b))
    (positive : ∀r>R,0<gravDeformed r (d r) (s r) (Z r) (p r) (b r) γ lam)
    (mix : ∀r>R,(mixingR r (d r) (Z r) (p r) (b r) γ)^2/gravDeformed r (d r) (s r) (Z r) (p r) (b r) γ lam<
      scalarDeformed r (d r) (s r) (Z r) (p r) (M r) γ lam)
    {u w : ℝ→State} {m h a β m' h' a' β' : ℂ}
    (U : Packet R (lift d) (lift s) (lift Z) (lift p) (lift b) (lift M) L W γ lam 1 0 m h a β u)
    (V : Packet R (lift d) (lift s) (lift Z) (lift p) (lift b) (lift M) L W γ lam 0 1 m' h' a' β' w):
    (⟨m,m',a,a'⟩:SourceMap).det≠0:=by
  apply SourceMap.null_det;intro c v q
  have J:=U.combine V c v
  have m₀:c*m+v*m'=0:=congrArg Prod.fst q
  have a₀:c*a+v*a'=0:=congrArg Prod.snd q
  rw [m₀,a₀] at J
  have e:=no_static_dirichlet_mode_of_positive_deformation H lp dp J.radial t J.tip S wr G J.metric J.scalar positive mix
  have tv:=nontrivial_tip J.tip e
  simpa using tv

theorem static_dirichlet_driven {R : ℝ} {d s Z p b M L W : ℝ→ℂ} {γ lam : ℂ} {u w : ℝ→State}
    {m h a β m' h' a' β' : ℂ}
    (U : Packet R d s Z p b M L W γ lam 1 0 m h a β u)
    (V : Packet R d s Z p b M L W γ lam 0 1 m' h' a' β' w)
    (n : (⟨m,m',a,a'⟩:SourceMap).det≠0) (x j : ℂ):
    let S:SourceMap:=⟨m,m',a,a'⟩
    let c:=S.size x j;let v:=S.matter x j
    Packet R d s Z p b M L W γ lam c v x (c*h+v*h') j (c*β+v*β') (blend c v u w):=by
  let S:SourceMap:=⟨m,m',a,a'⟩
  let c:=S.size x j;let v:=S.matter x j
  have q:=S.cramer n x j
  have m₀:c*m+v*m'=x:=congrArg Prod.fst q
  have a₀:c*a+v*a'=j:=congrArg Prod.snd q
  have E:=U.combine V c v
  rw [m₀,a₀] at E
  simpa only [mul_one,mul_zero,add_zero,zero_add] using E

#print axioms static_dirichlet_sources_invertible
#print axioms static_dirichlet_driven
end AdS4CFT3.Scalar.Thermal.Polar.StaticCore
