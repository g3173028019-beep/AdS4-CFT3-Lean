import AdS4CFT3.TwistedJacobianEnergy
/-! # Explicit polynomial coercivity of the trial logarithmic Bethe Jacobian
A connected chain through the 2N Cartan vertices uses only diagonal and
nearest-neighbour edges. The imaginary energy bounds each link; the
level-one Chern--Simons term controls the remaining constant displacement. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe
open Complex Finset
open scoped Matrix
theorem path_oscillation {N:ℕ}(hN:0<N)(v:Point N){C:ℝ}(hC:0≤C)
    (edge:∀i j:Fin N,|((i:ℕ):ℝ)-(j:ℕ)|≤1→‖v (high j)-v (low i)‖≤C)(i j:Fin N):
    ‖v (high j)-v (low i)‖≤(4*N+1)*C:=by
  let o:Fin N:=⟨0,hN⟩
  have step (a b:Fin N)(ha:(a:ℕ)=(b:ℕ)+1):‖v (low a)-v (low b)‖≤2*C:=by
    have he:=edge a b (by rw [ha,Nat.cast_add_one];simp)
    have hb:=edge b b (by simp)
    exact (norm_sub_le_norm_sub_add_norm_sub (v (low a)) (v (high b)) (v (low b))).trans
      (by rw [norm_sub_rev (v (low a)) (v (high b))];linarith)
  have fromZero (b:ℕ)(hb:b<N):‖v (low ⟨b,hb⟩)-v (low o)‖≤2*(b:ℝ)*C:=by
    induction b with
    | zero=>simp [o]
    | succ a ih=>
      have ha:a<N:=by omega
      have H:=step ⟨a+1,hb⟩ ⟨a,ha⟩ rfl
      have e:=norm_sub_le_norm_sub_add_norm_sub (v (low ⟨a+1,hb⟩)) (v (low ⟨a,ha⟩)) (v (low o))
      push_cast;linarith [ih ha]
  have ii:=fromZero i i.isLt;have jj:=fromZero j j.isLt
  have hj:=edge j j (by simp)
  have rad:‖v (high j)-v (low o)‖≤(2*(j:ℝ)+1)*C:=by
    have e:=norm_sub_le_norm_sub_add_norm_sub (v (high j)) (v (low j)) (v (low o));linarith
  have hr:=norm_sub_le_norm_sub_add_norm_sub (v (high j)) (v (low o)) (v (low i))
  rw [norm_sub_rev (v (low o)) (v (low i))] at hr
  have iN:(i:ℝ)≤N:=by exact_mod_cast i.isLt.le
  have jN:(j:ℝ)≤N:=by exact_mod_cast j.isLt.le
  nlinarith [mul_nonneg (sub_nonneg.mpr iN) hC,mul_nonneg (sub_nonneg.mpr jN) hC]
private theorem unit_offset {N:ℕ}(g:Fin N→Fin N→ℂ)(v:Point N){A L:ℝ}(ha:0≤A)
    (edges:∀i j,‖v (high j)-v (low i)‖≤A)(bound:∀i j,‖g i j‖≤L)(u:Cartan N):
    ‖v u‖≤‖(jMatrix 1 g).mulVec v‖+N*L*A:=by
  have c (i j:Fin N):‖g i j*(v (high j)-v (low i))‖≤L*A:=by
    rw [norm_mul];exact mul_le_mul (bound i j) (edges i j) (norm_nonneg _) ((norm_nonneg _).trans (bound i j))
  have row (f:Fin N→ℂ)(H:∀i,‖f i‖≤L*A):‖∑i,f i‖≤N*L*A:=by
    calc
      _≤∑i,‖f i‖:=norm_sum_le _ _
      _≤∑_i:Fin N,L*A:=sum_le_sum fun i _=>H i
      _=_:=by simp;ring
  let interaction:=tangent 1 g v u-v u
  have h:‖interaction‖≤N*L*A:=by
    cases u with
    | inl i=>simpa [interaction,tangent] using row _ (c i)
    | inr j=>simpa [interaction,tangent] using row _ (fun i=>c i j)
  calc
    _=‖((jMatrix 1 g).mulVec v) u-interaction‖:=by rw [jac_action];dsimp [interaction];abel_nf
    _≤‖((jMatrix 1 g).mulVec v) u‖+‖interaction‖:=norm_sub_le _ _
    _≤_:=add_le_add (norm_le_pi_norm _ _) h
def strength (N:ℕ):ℝ:=2*N/stiff N
def lever (N:ℕ):ℝ:=N*((N:ℝ)+1)*(4*N+1)
def inverseCost (N:ℕ):ℝ:=2+(lever N)^2*strength N
theorem stiff_pos (N:ℕ):0<stiff N:=by unfold stiff;positivity
private theorem young (V W H C:ℝ)(v:0≤V)(w:0≤W)(c:0≤C):
    2*(H*Real.sqrt (C*V*W))≤V+H^2*C*W:=by
  rw [show C*V*W=V*(C*W) by ring,Real.sqrt_mul v]
  have e:=two_mul_le_add_sq (Real.sqrt V) (H*Real.sqrt (C*W))
  rw [mul_pow,Real.sq_sqrt v,Real.sq_sqrt (mul_nonneg c w)] at e
  linarith
theorem inverse_estimate {N:ℕ}(hN:0<N)(v:Point N):
    ‖v‖≤ inverseCost N*‖(jMatrix 1 (G (trialPoint N))).mulVec v‖:=by
  let g:=G (trialPoint N)
  let V:=‖v‖;let W:=‖(jMatrix 1 g).mulVec v‖
  have hV:0≤V:=norm_nonneg _;have hW:0≤W:=norm_nonneg _
  have hst:=stiff_pos N
  have hS:0≤strength N:=by unfold strength;positivity
  let S:=Real.sqrt (strength N*V*W)
  have hS0:0≤S:=Real.sqrt_nonneg _
  have near (i j:Fin N)(h:|((i:ℕ):ℝ)-(j:ℕ)|≤1):‖v (high j)-v (low i)‖≤S:=by
    have H:= (edge_le_energy (fun a b=>(G_dissipative a b).le) v i j).trans (energy_cap 1 g v)
    have v0:=mul_le_mul_of_nonneg_right (G_near i j h) (sq_nonneg ‖v (high j)-v (low i)‖)
    change -(g i j).im*‖v (high j)-v (low i)‖^2≤2*N*V*W at H
    have hq:‖v (high j)-v (low i)‖^2≤strength N*V*W:=by
      have hh:=v0.trans H;unfold strength;rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hst];linarith
    exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr hq
  have hi:=path_oscillation hN v hS0 near
  have Vo:V≤W+lever N*S:=by
    apply (pi_norm_le_iff_of_nonneg (by dsimp [lever];positivity)).mpr
    intro u;have e:=unit_offset g v (by positivity:0≤(4*(N:ℝ)+1)*S) hi G_bound u
    convert e using 1;dsimp only [W,lever];ring
  have Ho:0≤lever N:=by unfold lever;positivity
  have y:=young V W (lever N) (strength N) hV hW hS
  change 2*(lever N*S)≤_ at y
  change V≤(2+(lever N)^2*strength N)*W;linarith
#print axioms path_oscillation
#print axioms inverse_estimate
end AdS4CFT3.Twisted.AlgebraicBethe
