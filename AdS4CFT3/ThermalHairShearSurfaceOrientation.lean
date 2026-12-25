import AdS4CFT3.ThermalHairShearHyperbolicChart

/-!
# Hodge star descends on the compact oriented hyperbolic surface

The orientation assumption is used. For every (not only translational)
deck isometry the rescaled Jacobian is in SO(2). This is derived from
the metric pullback and positive Jacobian, not put in the definitions.
Consequently ⋆ commutes with pulling back covectors. In particular a
descended scalar gradient yields a descended coexact vector mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.HorizonVector

def hodgeStar (L : ℝ) (v : Pair) : Pair := (-v.2/L,L*v.1)

theorem rotation_relations {L M a b c d : ℝ} (l : 0<L) (m : 0<M)
    (Y : a^2+M^2*c^2=1) (X : b^2+M^2*d^2=L^2) (P : a*b+M^2*c*d=0)
    (O : 0<a*d-b*c) : M*(a*d-b*c)=L ∧ M*d=L*a ∧ b= -L*M*c := by
  have sq : (M*(a*d-b*c))^2=L^2 := by
    calc
      _ = (a^2+M^2*c^2)*(b^2+M^2*d^2)-(a*b+M^2*c*d)^2 := by ring
      _ = _ := by rw [X,Y,P]; ring
  have pos:=mul_pos m O
  have det:M*(a*d-b*c)=L:=by
    nlinarith [mul_eq_zero.mp (show (M*(a*d-b*c)-L)*(M*(a*d-b*c)+L)=0 by nlinarith [sq])]
  refine ⟨det,?_,?_⟩
  · calc
      M*d = M*d*(a^2+M^2*c^2) := by rw [Y]; ring
      _ = a*(M*(a*d-b*c))+M*c*(a*b+M^2*c*d) := by ring
      _ = L*a := by rw [det,P]; ring
  · calc
      b = b*(a^2+M^2*c^2) := by rw [Y]; ring
      _ = a*(a*b+M^2*c*d)-M*c*(M*(a*d-b*c)) := by ring
      _ = -L*M*c := by rw [det,P]; ring

theorem DeckMap.volume (T : DeckMap) (y x : ℝ) :
    Real.exp (T.Y y x)*(T.yy y x*T.xx y x-T.yx y x*T.xy y x)=Real.exp y :=
  (rotation_relations (Real.exp_pos _) (Real.exp_pos _) (T.metricY y x) (T.metricX y x)
    (T.orthogonal y x) (T.oriented y x)).1

theorem DeckMap.hodge_equivariant (T : DeckMap) (y x : ℝ) (v : Pair) :
    hodgeStar (Real.exp y) (T.pull y x v) =
      T.pull y x (hodgeStar (Real.exp (T.Y y x)) v) := by
  obtain ⟨_,D,B⟩:=rotation_relations (Real.exp_pos _) (Real.exp_pos _)
    (T.metricY y x) (T.metricX y x) (T.orthogonal y x) (T.oriented y x)
  apply Prod.ext
  · simp only [DeckMap.pull,hodgeStar]
    field_simp [Real.exp_ne_zero]
    linear_combination -(v.1*Real.exp (T.Y y x))*B-v.2*D
  · simp only [DeckMap.pull,hodgeStar]
    field_simp [Real.exp_ne_zero]
    linear_combination v.2*B-(Real.exp (T.Y y x)*v.1)*D

def CovectorDescent {Γ : Type*} (T : Γ→DeckMap) (u : ℝ→ℝ→Pair) :=
  ∀ γ y x,u y x=(T γ).pull y x (u ((T γ).Y y x) ((T γ).X y x))

theorem descend_star {Γ : Type*} {T : Γ→DeckMap} {u : ℝ→ℝ→Pair}
    (G : CovectorDescent T u) :
    CovectorDescent T (fun y x=>hodgeStar (Real.exp y) (u y x)) := by
  intro γ y x; dsimp
  rw [G γ y x,(T γ).hodge_equivariant]

theorem star_square {L : ℝ} (l : L≠0) (v : Pair) :
    hodgeStar L (hodgeStar L v)=mulPair (-1) v := by
  apply Prod.ext <;> simp [hodgeStar,mulPair,l] <;> field_simp <;> ring

theorem star_nondegenerate {L : ℝ} (l : L≠0) (v : Pair) :
    hodgeStar L v=(0,0) ↔ v=(0,0) := by
  constructor
  · intro eq
    have a:=congrArg Prod.fst eq
    have b:=congrArg Prod.snd eq
    exact Prod.ext ((mul_eq_zero.mp b).resolve_left l) (by simpa [hodgeStar,l] using a)
  · rintro rfl; simp [hodgeStar]

#print axioms descend_star
end AdS4CFT3.Scalar.Thermal.HorizonVector
