import AdS4CFT3.MellinEvenKKThreshold
import AdS4CFT3.MellinD6MixedEdge
/-! # A KK-uniform angular degree bound for the D⁶R⁴ 22pp first shell

For every even p≥4 and *arbitrary* coefficients of a degree-seven local
contact, Ward symmetry kills degrees seven and six of the reflected mixed
polarization. The even Y₁₁ projection therefore has degree at most four,
uniform in p and with no Wilson or OPE input. -/
namespace AdS4CFT3.MellinEvenKKLocality
open Filter Set MellinD6MixedWard MellinEvenKKThreshold
open scoped Topology
noncomputable section
theorem eventual (n:ℕ)(v:ℂ):∀ᶠ t in 𝓝[≠] v,Regular n t:=by
  have ne (a:ℂ):∀ᶠ t in 𝓝[≠] v,t≠a:=by
    by_cases e:v=a
    · subst a;exact self_mem_nhdsWithin
    · exact (continuousAt_id.eventually_ne e).filter_mono nhdsWithin_le_nhds
  filter_upwards [ne (-H n),ne (1-H n),ne (H n+1)] with t h₀ h₁ h₂
  exact ⟨fun e=>h₀ (by linear_combination e),fun e=>h₁ (by linear_combination e),fun e=>h₂ (by linear_combination e)⟩
theorem everywhere (n:ℕ)(a:Fin 4→ℂ)(c:Fin 8→ℂ)
    (eq:∀v:ℂ,Regular n v→JH (H n) (xp a) (yp c) v=0)(v:ℂ):JH (H n) (xp a) (yp c) v=0:=by
  apply MellinD6MixedEdge.continuous_zero _ ((eventual n v).mono (fun t h=>eq t h))
  unfold JH xp yp;fun_prop
set_option maxHeartbeats 2700000 in
theorem highest (n:ℕ)(a:Fin 4→ℂ)(c:Fin 8→ℂ)
    (eq:∀v:ℂ,Regular n v→JH (H n) (xp a) (yp c) v=0):c 6=0 ∧ c 7=0:=by
  have h:=everywhere n a c eq
  have P (d:ℕ)(hd:0<d):4*H n+d≠0:=by
    intro e;have q:=congrArg Complex.re e;norm_num [H,Complex.div_re] at q
    have t:0<(d:ℝ):=by exact_mod_cast hd
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have e2:=h 2;have e3:=h 3;have e4:=h 4;have e5:=h 5;have e6:=h 6
  have e7:=h 7;have e8:=h 8;have e9:=h 9;have e10:=h 10;have e11:=h 11
  have t7:-362880*((4*H n+17)*c 7)=0:=by
    linear_combination (norm:=(norm_num [JH,xp,yp] <;>ring)) -e2+9*e3-36*e4+84*e5-126*e6+126*e7-84*e8+36*e9-9*e10+e11
  have g:c 7=0:=(mul_eq_zero.mp ((mul_eq_zero.mp t7).resolve_left (by norm_num))).resolve_left (P 17 (by decide))
  have t6:-40320*((4*H n+15)*c 6)=0:=by
    linear_combination (norm:=(norm_num [JH,xp,yp,g] <;>ring)) e2-8*e3+28*e4-56*e5+70*e6-56*e7+28*e8-8*e9+e10
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp t6).resolve_left (by norm_num))).resolve_left (P 15 (by decide)),g⟩
theorem selection (n:ℕ){M:Amp}(D:Local (tag n M))(W:Input n M)(v:ℂ)(G:Regular n v):
    MellinRCurrent.R (sh n M v)=D.PY.coeff 0+D.PY.coeff 2*v^2+D.PY.coeff 4*v^4:=by
  let a:Fin 4→ℂ:=fun i=>D.PX.coeff (2*i.val)
  let c:Fin 8→ℂ:=fun i=>D.PY.coeff i
  have x:(fun u=>(sh n M u).xx)=xp a:=funext fun u=>(forms D u).1
  have y:(fun u=>(sh n M u).xy)=yp c:=funext fun u=>(forms D u).2.1
  have T:=highest n a c (fun u g=>by rw [←x,←y];exact MellinEvenKKThreshold.equation W u g)
  have z:=quad W v G;have A:=forms D v
  change D.PY.coeff 6=0 ∧ D.PY.coeff 7=0 at T
  simp only [MellinRCurrent.R,z.1,z.2.1,z.2.2,A.2.1,A.2.2,yp];norm_num [T.1,T.2];ring
theorem extend (n:ℕ)(f g:ℂ→ℂ)(h:Continuous f)(k:Continuous g)(e:∀t,Regular n t→f t=g t)(v:ℂ):f v=g v:=by
  have c:ContinuousAt (fun t=>f t-g t) v:=h.continuousAt.sub k.continuousAt
  have ev:∀ᶠ t in 𝓝[≠] v,f t-g t=0:=(eventual n v).mono fun t ht=>sub_eq_zero.mpr (e t ht)
  exact sub_eq_zero.mp (MellinD6MixedEdge.continuous_zero (f:=fun t=>f t-g t) (z:=v) c ev)
theorem continuous_selection (n:ℕ){M:Amp}(D:Local (tag n M))(W:Input n M)
    (C:Continuous (fun v=>MellinRCurrent.R (sh n M v)))(v:ℂ):
    MellinRCurrent.R (sh n M v)=D.PY.coeff 0+D.PY.coeff 2*v^2+D.PY.coeff 4*v^4:=by
  have pc (c₀ c₂ c₄:ℂ):Continuous (fun t:ℂ=>c₀+c₂*t^2+c₄*t^4):=by fun_prop
  exact extend n _ _ C (pc _ _ _) (selection n D W) v
#print axioms continuous_selection
end
end AdS4CFT3.MellinEvenKKLocality
