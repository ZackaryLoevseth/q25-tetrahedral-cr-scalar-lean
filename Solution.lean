module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic
@[expose] public section

namespace Q25

/-- The dual norm calculation in the closing narrow-star estimate,
written as an exact sum of squares over real inputs. -/
theorem dual_bound (x y z : ℝ) :
    (21/100*x+41/100*y+64/100*z)^2 ≤
      (709931/730000)*(x^2+y^2+98/100*z^2-x*z) := by
  nlinarith [sq_nonneg ((41/100)*(x-z/2)-(21/100)*y),
    sq_nonneg ((149/200)*(x-z/2)-(21/100)*z*(73/100)),
    sq_nonneg ((149/200)*y-(41/100)*z*(73/100))]

theorem residual_positive (x y z : ℝ) (hn : x≠0 ∨ y≠0 ∨ z≠0) :
    0 < x^2+y^2+98/100*z^2-x*z := by
  rcases hn with h|h|h
  · by_cases hz : z=0
    · subst z
      nlinarith [sq_pos_of_ne_zero h,sq_nonneg y]
    · nlinarith [sq_nonneg (x-z/2),sq_nonneg y,sq_pos_of_ne_zero hz]
  · nlinarith [sq_nonneg (x-z/2),sq_pos_of_ne_zero h,sq_nonneg z]
  · nlinarith [sq_nonneg (x-z/2),sq_nonneg y,sq_pos_of_ne_zero h]

/-- Exact coefficient bounds used in manuscript Eq.(2). -/
theorem narrow_coefficients (δ π : ℝ) (hδ : 0 < δ) (hu : δ ≤ 1/60)
    (hp : 0 ≤ π) (hp2 : π^2 < 10) :
    π*Real.sqrt δ/(2*Real.sqrt (1-δ)) ≤ 21/100 ∧
    π*Real.sqrt δ ≤ 41/100 ∧
    2*Real.sqrt (6*δ) ≤ 64/100 := by
  have hs := Real.sq_sqrt hδ.le
  have hb : 0 < 1-δ := by linarith
  have hb2 := Real.sq_sqrt hb.le
  have hbs := Real.sqrt_pos.2 hb
  have hs0 := Real.sqrt_nonneg δ
  have h6 := Real.sq_sqrt (show 0 ≤ 6*δ by positivity)
  have h60 := Real.sqrt_nonneg (6*δ)
  have hπδ : π^2*δ ≤ 10*δ := mul_le_mul_of_nonneg_right hp2.le hδ.le
  have hprod : (π*Real.sqrt δ)^2=π^2*δ := by rw [mul_pow,hs]
  have hprod0 : 0 ≤ π*Real.sqrt δ := by positivity
  constructor
  · rw [div_le_iff₀ (show 0 < 2*Real.sqrt (1-δ) by positivity)]
    have hr0 : 0≤(21/100:ℝ)*(2*Real.sqrt (1-δ)) := by positivity
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < π*Real.sqrt δ+(21/100:ℝ)*(2*Real.sqrt (1-δ)) by linarith)
    nlinarith [hprod,hb2]
  constructor
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < π*Real.sqrt δ+41/100 by linarith)
    nlinarith [hprod]
  · by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < 2*Real.sqrt (6*δ)+64/100 by linarith)
    nlinarith [h6]

/-- Algebraic closure of Eq.(1): the energy left after the radial
upper estimate dominates the stated quadratic form. -/
theorem radial_residual (δ π X U Z : ℝ)
    (hδ : 0 < δ) (hu : δ ≤ 1/60) (hp2 : π^2 < 10)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    (Real.sqrt δ*X)^2+U^2+98/100*Z^2-(Real.sqrt δ*X)*Z ≤
      X^2+U^2+Z^2-
        ((Real.sqrt (1-δ)*X+Real.sqrt δ*Z/2)^2+π^2*δ*Z^2/12) := by
  have hs := Real.sq_sqrt hδ.le
  have hb : 0≤1-δ := by linarith
  have hb2 := Real.sq_sqrt hb
  have hs0 := Real.sqrt_nonneg δ
  have hb0 := Real.sqrt_nonneg (1-δ)
  have hb1 : Real.sqrt (1-δ)≤1 := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < Real.sqrt (1-δ)+1 by positivity)]
  have hcoef : δ*(1/4+π^2/12) ≤ 2/100 := by
    have h := mul_le_mul_of_nonneg_left hp2.le hδ.le
    nlinarith
  have hh := mul_nonneg (sub_nonneg.mpr hb1)
      (show 0≤Real.sqrt δ*X*Z by positivity)
  have hz := mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg Z)
  have hx := congrArg (fun k : ℝ => k*X^2) hs
  have hxx := congrArg (fun k : ℝ => k*X^2) hb2
  have hzz := congrArg (fun k : ℝ => k*Z^2) hs
  nlinarith [hx,hxx,hzz]

/-- Strict closure of the manuscript's two slicing bounds, uniformly
including the cutoff δ=1/60 (strict for each δ>0). This is the actual
three-variable scalar estimate, not the derivation of the slicing
inequalities from H^1 geometry. -/
theorem narrow_star_scalar (δ π X U Z : ℝ)
    (hδ : 0 < δ) (hu : δ ≤ 1/60) (hp : 0 ≤ π) (hp2 : π^2 < 10)
    (hX : 0 ≤ X) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (hn : X≠0 ∨ U≠0 ∨ Z≠0) :
    (Real.sqrt (1-δ)*X+Real.sqrt δ*Z/2)^2+π^2*δ*Z^2/12+
    (π*δ*X/(2*Real.sqrt (1-δ))+π*Real.sqrt δ*U+2*Real.sqrt (6*δ)*Z)^2
    < X^2+U^2+Z^2 := by
  let x := Real.sqrt δ*X
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hnx : x≠0 ∨ U≠0 ∨ Z≠0 := by
    rcases hn with h|h|h
    · exact Or.inl (mul_ne_zero (Real.sqrt_pos.2 hδ).ne' h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨ha,hb,hc⟩ := narrow_coefficients δ π hδ hu hp hp2
  have hs := Real.sq_sqrt hδ.le
  have hh : π*δ*X/(2*Real.sqrt (1-δ)) =
      (π*Real.sqrt δ/(2*Real.sqrt (1-δ)))*x := by
    dsimp [x]
    calc
      _ = π*(Real.sqrt δ)^2*X/(2*Real.sqrt (1-δ)) := by rw [hs]
      _ = _ := by ring
  rw [hh]
  have hsum : π*Real.sqrt δ/(2*Real.sqrt (1-δ))*x + π*Real.sqrt δ*U +
       2*Real.sqrt (6*δ)*Z ≤ 21/100*x+41/100*U+64/100*Z := by
    linarith [mul_le_mul_of_nonneg_right ha hx0,
      mul_le_mul_of_nonneg_right hb hU,mul_le_mul_of_nonneg_right hc hZ]
  have hsum0 : 0≤π*Real.sqrt δ/(2*Real.sqrt (1-δ))*x + π*Real.sqrt δ*U +
       2*Real.sqrt (6*δ)*Z := by positivity
  have hsq := pow_le_pow_left₀ hsum0 hsum 2
  have hdual := dual_bound x U Z
  have hpos := residual_positive x U Z hnx
  have hrad := radial_residual δ π X U Z hδ hu hp2 hX hZ
  change x^2+U^2+98/100*Z^2-x*Z≤_ at hrad
  nlinarith [mul_pos (show (0:ℝ) < 1-709931/730000 by norm_num) hpos]
/-- The strict residual test (3) closes the quadratic lower bound
for every nonzero pair of scalar component norms. -/
theorem residual_test (R D c β B s w : ℝ)
    (hR : 0≤R) (hD : 0≤D) (hc : 0≤c) (hβ : 0 < β)
    (htest : 2*(R+c^2*D) < β*B) (hs : 0≤s) (hw : 0≤w)
    (hn : s≠0 ∨ w≠0) :
    0 < B*s^2 - 2*(Real.sqrt R+c*Real.sqrt D)*s*w+β*w^2 := by
  have hr := Real.sq_sqrt hR
  have hd := Real.sq_sqrt hD
  let k := Real.sqrt R+c*Real.sqrt D
  have hk : k^2≤2*(R+c^2*D) := by
    dsimp [k]
    nlinarith [sq_nonneg (Real.sqrt R-c*Real.sqrt D),congrArg (fun t : ℝ => c^2*t) hd]
  have hgap : 0 < β*B-k^2 := by linarith
  change 0 < B*s^2-2*k*s*w+β*w^2
  have hident : β*(B*s^2-2*k*s*w+β*w^2) =
      (β*w-k*s)^2+(β*B-k^2)*s^2 := by ring
  have hpos : 0 < β*(B*s^2-2*k*s*w+β*w^2) := by
    rw [hident]
    by_cases hz : s=0
    · have hw' := hn.resolve_left (not_not.mpr hz)
      rw [hz]
      simp only [mul_zero,sub_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero hβ.ne' hw')
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hgap (sq_pos_of_ne_zero hz))
  exact pos_of_mul_pos_right hpos hβ.le

/-- The edge-Gram determinant for the unit path coordinates
in the independent path cover. -/
theorem path_gram_determinant (a b c : ℝ) :
    1+2*(1-a)*(1-b)*(1-a-b-c)-(1-a)^2-(1-b)^2-(1-a-b-c)^2 =
      a*(2-a)*b*(2-b)-(c+a*b)^2 := by ring

theorem path_factor_monotone (a A : ℝ) (ha : 0≤a) (haa : a≤A)
    (hA : A≤1/2) : a*(2-a)≤A*(2-A) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr haa) (show 0≤2-A-a by linarith)]

/-- The path-cell determinant exclusion is valid throughout the cell,
not merely at a sampled vertex. -/
theorem path_box_exclusion (a b c al bl cl au bu : ℝ)
    (hal : 0≤al) (hbl : 0≤bl) (hcl : 0≤cl)
    (ha : al≤a) (hb : bl≤b) (hc : cl≤c)
    (hau : a≤au) (hbu : b≤bu) (hua : au≤1/2) (hub : bu≤1/2)
    (hex : au*(2-au)*bu*(2-bu)≤(cl+al*bl)^2) :
    a*(2-a)*b*(2-b)-(c+a*b)^2≤0 := by
  have ha0 : 0≤a := hal.trans ha
  have hb0 : 0≤b := hbl.trans hb
  have h1 := path_factor_monotone a au ha0 hau hua
  have h2 := path_factor_monotone b bu hb0 hbu hub
  have h3 : a*(2-a)*(b*(2-b))≤au*(2-au)*(bu*(2-bu)) :=
    mul_le_mul h1 h2 (mul_nonneg hb0 (by linarith)) (mul_nonneg (ha0.trans hau) (by linarith))
  have hab := mul_le_mul ha hb hbl ha0
  have h4 : (cl+al*bl)^2≤(c+a*b)^2 :=
    pow_le_pow_left₀ (add_nonneg hcl (mul_nonneg hal hbl)) (by linarith) 2
  linarith [h3,h4]

/-- Star-cover chord exclusion. For squared half-edge bounds x,y,z,
the exact integer/rational test rules out even the closed box. -/
theorem star_chord_exclusion (a b d : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hd : d>a+b)
    (ht : (d-a-b)^2>4*a*b) :
    Real.sqrt a+Real.sqrt b < Real.sqrt d := by
  have hda : 0≤d := by linarith
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hsd := Real.sq_sqrt hda
  have hprod : (2*Real.sqrt a*Real.sqrt b)^2=4*a*b := by
    calc
      _ = 4*(Real.sqrt a)^2*(Real.sqrt b)^2 := by ring
      _ = _ := by rw [hsa,hsb]
  have hsmall : 2*Real.sqrt a*Real.sqrt b < d-a-b := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (show 0≤d-a-b by linarith) h 2
    linarith
  by_contra! h
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg d) h 2
  nlinarith

#print axioms residual_test
#print axioms path_gram_determinant
#print axioms path_factor_monotone
#print axioms path_box_exclusion
#print axioms star_chord_exclusion
#print axioms dual_bound
#print axioms residual_positive
#print axioms narrow_coefficients
#print axioms radial_residual
#print axioms narrow_star_scalar
end Q25
