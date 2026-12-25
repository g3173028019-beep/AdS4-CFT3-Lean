import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinRowsCore
/-!
# The physically compatible local initial-value surface

For any fixed physical invariant data Φ,Φ',V,V' and regular
interior background, the first compatibility C determines
q t+w l, while D determines h^t_t. Four remaining independent
component values S,Y,X,l can be prescribed freely. This makes
the initial-data surface explicit and nonempty at all complex
frequencies, including the exact static problem, without
dividing by w.

This establishes the precise two-dimensional algebraic
restriction on six component initial values, in scaled
Maxwell coordinates. It does not assert the boundary map is
surjective; that separate singular BVP remains.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

def metricSumD (b:Background) (p:State):ℂ:=b.x*b.H/b.f*(b.x*p.Φ-p.Y)

def electricalTarget (b:Background) (p:State):ℂ:=
  b.f/(b.H*b.q)*
    (b.x*(b.Hd*p.Φ+b.H*p.Φd)-b.K/2*metricSumD b p-b.H*p.Vd/b.a+4*b.x*p.V)

def metricTarget (b:Background) (p:State):ℂ:=
  b.w^2/(b.q^2*b.f)*p.S+2*b.w/(b.q*b.f)*p.X+
    2/b.H*(radialFactor b*invCombination b p+2*b.x^2*p.V-
      4*b.f*b.x/b.K*p.Vd+sumFactor b*metricSumD b p)

lemma compatibleC_iff (b:Background) (N:Nonzero b) (p:State):
    compatC b p=0 ↔ p.W b=electricalTarget b p:=by
  have f0:=N.f
  have h0:=N.H
  have q0:=N.q
  have a0:=N.a
  unfold compatC electricalTarget metricSumD
  dsimp [first]
  constructor
  · intro E
    field_simp [f0,h0,q0,a0] at E ⊢
    linear_combination (norm:=ring) -E
  · intro E
    rw [E]
    field_simp [f0,h0,q0,a0] <;>ring

lemma compatibleD_iff (b:Background) (N:Nonzero b) (p:State):
    compatD b p=0 ↔ p.T=metricTarget b p:=by
  have h0:=N.H
  unfold compatD metricTarget metricSumD metricCombination
  dsimp [first]
  constructor
  · intro E
    field_simp [h0] at ⊢
    linear_combination (norm:=skip) -2*E
    field_simp [N.q,N.f]
    ring
  · intro E
    rw [E]
    field_simp [h0,N.q,N.f] <;>ring

/-- Preserve all invariant values and four freely specified
component values. Correct precisely the temporal metric/Maxwell
component values using the two independent residual rows. -/
def compatibleProjection (b:Background) (p:State):State:=
  {p with T:=metricTarget b p,t:=(electricalTarget b p-b.w*p.l)/b.q}

lemma projection_targetC (b:Background) (p:State):
    electricalTarget b (compatibleProjection b p)=electricalTarget b p:=rfl
lemma projection_targetD (b:Background) (p:State):
    metricTarget b (compatibleProjection b p)=metricTarget b p:=rfl

theorem compatibleProjection_spec (b:Background) (N:Nonzero b) (p:State):
    compatC b (compatibleProjection b p)=0 ∧
      compatD b (compatibleProjection b p)=0:=by
  rw [compatibleC_iff b N,compatibleD_iff b N,projection_targetC,projection_targetD]
  constructor
  · unfold compatibleProjection State.W
    dsimp only
    field_simp [N.q]
    ring
  · rfl

theorem compatibleProjection_fixes (b:Background) (N:Nonzero b) (p:State):
    compatC b p=0 ∧ compatD b p=0 ↔ compatibleProjection b p=p:=by
  constructor
  · rintro ⟨C,D⟩
    have s:metricTarget b p=p.T:=((compatibleD_iff b N p).mp D).symm
    have t:(electricalTarget b p-b.w*p.l)/b.q=p.t:=by
      apply (div_eq_iff N.q).mpr
      have e: p.W b=electricalTarget b p:=(compatibleC_iff b N p).mp C
      unfold State.W at e
      linear_combination (norm:=ring) -e
    unfold compatibleProjection
    rw [s,t]
  · intro E
    have H:=compatibleProjection_spec b N p
    rw [E] at H;exact H

theorem compatibleProjection_idempotent (b:Background) (N:Nonzero b) (p:State):
    compatibleProjection b (compatibleProjection b p)=compatibleProjection b p:=
  (compatibleProjection_fixes b N _).mp (compatibleProjection_spec b N p)

/-- Same four free component values and same invariant values imply
the same compatible initial point. -/
theorem compatible_unique (b:Background) (N:Nonzero b) (p r:State)
    (P:compatC b p=0 ∧ compatD b p=0) (R:compatC b r=0 ∧ compatD b r=0)
    (S:p.S=r.S) (Y:p.Y=r.Y) (X:p.X=r.X) (l:p.l=r.l)
    (Φ:p.Φ=r.Φ) (Φd:p.Φd=r.Φd) (V:p.V=r.V) (Vd:p.Vd=r.Vd):p=r:=by
  have c:electricalTarget b p=electricalTarget b r:=by
    unfold electricalTarget metricSumD
    rw [Y,Φ,Φd,V,Vd]
  have d:metricTarget b p=metricTarget b r:=by
    unfold metricTarget metricSumD invCombination
    rw [S,Y,X,Φ,Φd,V,Vd]
  have T:p.T=r.T:=((compatibleD_iff b N p).mp P.2).trans
    (d.trans ((compatibleD_iff b N r).mp R.2).symm)
  have t:p.t=r.t:=by
    have e:=((compatibleC_iff b N p).mp P.1).trans
      (c.trans ((compatibleC_iff b N r).mp R.1).symm)
    unfold State.W at e
    rw [l] at e
    exact mul_left_cancel₀ N.q (add_right_cancel e)
  cases p
  cases r
  simp_all

theorem initial_einstein_solution (b:Background) (N:Nonzero b) (p:State):
    let r:=compatibleProjection b p
    eqTT b r=0 ∧ eqXX b r=0 ∧ eqYY b r=0 ∧ eqTX b r=0 ∧ eqRR b r=0:=
  (remaining_einstein_iff b N _).mpr (compatibleProjection_spec b N p)

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
