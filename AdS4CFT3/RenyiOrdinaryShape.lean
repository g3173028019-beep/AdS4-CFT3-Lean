import AdS4CFT3.RenyiShapeBoundary
/-! # Strict ordinary replica displacement excess at every non-vacuum replica
The boundary equation is the true Euclidean neutral Einstein saddle. The
Dirichlet mode enters via its reduced ODE rather than assuming its asymptotic
coefficient. The FG/shape Ward map is the named physical interface. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.General
open Real Filter
open scoped Topology
def FGgeneral(q L G M β:ℝ):=18*q*(L^2/(8*π*G)*β+Twist.weight q L G M/(2*π*q))
lemma difference {q L G:ℝ}(hq:0<q)(hG:0<G)(M β:ℝ):
    FGgeneral q L G M β-12*Twist.weight q L G M/π = 18*q*L^2/(8*π*G)*(β+M/3):=by
  unfold FGgeneral Twist.weight BY.epsilon;field_simp [hq.ne',pi_ne_zero,hG.ne'] <;> ring
lemma neutral_exterior {q:ℝ}(hq:0<q):Exterior (Ordinary.root q) (Ordinary.mass (Ordinary.root q)) 0:=by
  obtain ⟨bolt,_,out⟩:=Ordinary.smooth hq
  have h:=Ordinary.root_pos hq
  refine ⟨h,bolt,out,?_⟩;unfold Ordinary.mass;nlinarith [pow_pos h 3]
lemma neutral_mass {q:ℝ}(hq:0<q)(h1:q≠1):Ordinary.mass (Ordinary.root q)≠0:=by
  have h:=Ordinary.root_pos hq;have ne:=Ordinary.root_ne hq h1
  unfold Ordinary.mass
  have f:(Ordinary.root q)^3-Ordinary.root q=Ordinary.root q*(Ordinary.root q-1)*(Ordinary.root q+1):=by ring
  rw [f];exact div_ne_zero (mul_ne_zero (mul_ne_zero h.ne' (sub_ne_zero.mpr ne)) (by positivity)) (by norm_num)
theorem any_neutral {q L G:ℝ}(hq:0<q)(h1:q≠1)(hL:L≠0)(hG:0<G){y:ℝ→ℝ}
    (m:Dirichlet (Ordinary.root q) (Ordinary.mass (Ordinary.root q)) 0 y):
    ∃β:ℝ,UVcoefficient y β ∧ ∀CD:ℝ, CD=FGgeneral q L G (Ordinary.mass (Ordinary.root q)) β →
      12*Twist.neutral q L G/π<CD:=by
  let M:=Ordinary.mass (Ordinary.root q)
  obtain ⟨b,uv,lt⟩:=strict_beta (neutral_exterior hq) m (by simpa using sq_pos_of_ne_zero (neutral_mass hq h1))
  refine ⟨b,uv,?_⟩;intro C eq;rw [eq]
  change 12*Twist.weight q L G M/π<FGgeneral q L G M b
  apply sub_pos.mp;rw [difference hq hG];apply mul_pos
  · exact div_pos (mul_pos (mul_pos (by norm_num) hq) (sq_pos_of_ne_zero hL)) (by positivity)
  · dsimp [M];linarith
end AdS4CFT3.Renyi.Shape.General
