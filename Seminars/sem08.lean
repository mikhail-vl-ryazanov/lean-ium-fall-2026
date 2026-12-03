import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Seminar 8
Mathlib: filters and limits

Based on: https://github.com/vasnesterov/public-2026-fall/blob/main/Shad/Lectures/lecture_3_analysis.lean
-/


/- Real numbers -/

#print Real
#print CauSeq.Completion.Cauchy
#check CauSeq.Completion.mk_eq

#synth Field ℝ
#synth LinearOrder ℝ
#synth IsStrictOrderedRing ℝ
#synth ConditionallyCompleteLinearOrder ℝ
#synth TopologicalSpace ℝ
#synth MetricSpace ℝ
#synth MeasurableSpace ℝ
-- etc


/- Arithmetic tactics -/

#check_failure (rfl : (2 : ℝ) + 2 = 4)

theorem real_arithmetic : (2 : ℝ) + 2 = 4 := by
  norm_num

#print axioms real_arithmetic

example (x y : ℝ) : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by
  ring

example (x y : ℝ) (h₁ : x + 2 * y ≤ 3) (h₂ : 1 ≤ y) : x ≤ 1 := by
  linarith

example (x y : ℝ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

example (x : ℝ) : 0 < x ^ 2 + 1 := by
  positivity

example (x : ℝ) (hx : x ≠ 0) : (x + 1) / x = 1 + 1 / x := by
  field


/- Total functions, conditional laws -/

example : (1 : ℝ) / 0 = 0 := by simp
example : Real.sqrt (-1) = 0 := by norm_num

#check Real.sqrt_inj


/- Limits -/
open Filter Topology MeasureTheory

#check Filter
#check Tendsto
#check Tendsto (λ x : ℝ ↦ x / (x + 1)) atTop (𝓝 1)


/- Sets -/

#print Set
#print Set.Mem
#print Set.univ
#print Set.inter

/- Filters -/

#print Filter

#check (atTop : Filter ℕ)        -- n → +∞, sets containing a tail [N, ∞)
#check (atTop : Filter ℝ)        -- x → +∞
#check (atBot : Filter ℝ)        -- x → -∞
#check (𝓝 (2 : ℝ))              -- neighbourhoods of 2
#check (𝓝[≠] (2 : ℝ))           -- punctured neighbourhoods of 2
#check (𝓝[>] (0 : ℝ))           -- x → 0+: from the right
#check (𝓝[Set.Icc 0 1] (0 : ℝ)) -- x → 0 within [0, 1]
#check (𝓟 (Set.Icc (0 : ℝ) 1))  -- supersets of [0, 1]
#check (ae (volume : Measure ℝ)) -- sets with complement of measure zero

example {α : Type*} (s t : Set α) : t ∈ 𝓟 s ↔ s ⊆ t := Iff.rfl


/- Eventually and frequently -/

#print Filter.Eventually
#print Filter.Frequently

#check eventually_atTop
#check frequently_atTop
#check Metric.eventually_nhds_iff

example : ∀ᶠ n : ℕ in atTop, 100 < n := eventually_gt_atTop 100
example : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := eventually_gt_nhds one_pos

example : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := Measure.ae_ne volume 0

example : ∃ᶠ n : ℕ in atTop, Even n := by
  rw [frequently_atTop]
  intro N
  exact ⟨2 * N, by omega, even_two_mul N⟩

example : ¬ ∀ᶠ n : ℕ in atTop, Even n := by
  rw [eventually_atTop]
  rintro ⟨N, hN⟩
  have h := hN (2 * N + 1) (by omega)
  simp at h

#check Filter.Eventually.and
#check Filter.Eventually.mono
#check Filter.Frequently.and_eventually

example {α : Type*} {l : Filter α} {p q : α → Prop}
    (hp : ∀ᶠ x in l, p x) (hq : ∀ᶠ x in l, q x) :
    ∀ᶠ x in l, p x ∧ q x := by
  filter_upwards [hp, hq] with x hx hy
  exact ⟨hx, hy⟩


/- Order and operations -/

example {α : Type*} (l₁ l₂ : Filter α) :
    l₁ ≤ l₂ ↔ ∀ s ∈ l₂, s ∈ l₁ := Iff.rfl

#synth CompleteLattice (Filter ℝ)

example (a : ℝ) (s : Set ℝ) : 𝓝[s] a = 𝓝 a ⊓ 𝓟 s := rfl
example (a : ℝ) (s : Set ℝ) : 𝓝[s] a ≤ 𝓝 a := inf_le_left

#check map

example {α β : Type*} (f : α → β) (l : Filter α) (s : Set β) :
    s ∈ map f l ↔ f ⁻¹' s ∈ l := Iff.rfl

#print Tendsto

example {α β : Type*} (f : α → β) (la : Filter α) (lb : Filter β) :
    Tendsto f la lb ↔ ∀ s ∈ lb, f ⁻¹' s ∈ la := Iff.rfl

#check map_mono

theorem tendsto_comp' {α β γ : Type*} {f : α → β} {g : β → γ}
    {la : Filter α} {lb : Filter β} {lc : Filter γ}
    (hg : Tendsto g lb lc) (hf : Tendsto f la lb) : Tendsto (g ∘ f) la lc := by
  unfold Tendsto at *
  rw [← map_map]
  exact le_trans (map_mono hf) hg

#check nhds_prod_eq
#check Tendsto.prodMk

theorem tendsto_add' {α M : Type*} [TopologicalSpace M] [Add M] [ContinuousAdd M]
    {l : Filter α} {f g : α → M} {a b : M}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (λ x ↦ f x + g x) l (𝓝 (a + b)) := by
  have h₁ : Tendsto (λ x ↦ (f x, g x)) l (𝓝 a ×ˢ 𝓝 b) := hf.prodMk hg
  rw [← nhds_prod_eq] at h₁
  have h₂ : Tendsto (λ p : M × M ↦ p.1 + p.2) (𝓝 (a, b)) (𝓝 (a + b)) :=
    continuous_add.tendsto (a, b)
  exact tendsto_comp' h₂ h₁


/- Epsilon-delta -/

#check Metric.tendsto_atTop     -- ε-N
#check Metric.tendsto_nhds_nhds -- ε-δ

example (u : ℕ → ℝ) (a : ℝ) :
    Tendsto u atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, |u n - a| < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq]

example : Tendsto (λ n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, ?_⟩
  intro n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  apply (one_div_lt (by positivity) hε).2
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith


/- Using the library -/

#check tendsto_one_div_add_atTop_nhds_zero_nat
#check Tendsto.const_mul

example : Tendsto (λ n : ℕ ↦ 3 + 2 / ((n : ℝ) + 1)) atTop (𝓝 3) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h' := (h.const_mul 2).const_add 3
  simpa [div_eq_mul_inv] using h'

example : Tendsto (λ n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
  (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop

example : Tendsto (λ x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop :=
  tendsto_inv_nhdsGT_zero


/- Squeeze theorem -/

#check tendsto_of_tendsto_of_tendsto_of_le_of_le'

example : Tendsto (λ n : ℕ ↦ Real.sin n / n) atTop (𝓝 0) := by
  have h₂ : Tendsto (λ n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h₁ : Tendsto (λ n : ℕ ↦ -(1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using h₂.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simpa only [neg_div] using
      div_le_div_of_nonneg_right (Real.neg_one_le_sin (n : ℝ)) hn'.le
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (Real.sin_le_one (n : ℝ)) hn'.le


/- Uniqueness: which assumptions are really needed? -/

#check tendsto_nhds_unique
#synth T2Space ℝ
#print Filter.NeBot
#synth NeBot (atTop : Filter ℕ)

example {u : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto u atTop (𝓝 a)) (hb : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique ha hb

example : (∅ : Set ℝ) ∈ (⊥ : Filter ℝ) := by simp
example (f : ℕ → ℝ) (a : ℝ) : Tendsto f ⊥ (𝓝 a) := tendsto_bot


/- Continuity -/

#print ContinuousAt
#check continuous_iff_continuousAt
#check Metric.continuous_iff

example : Continuous (λ x : ℝ ↦ Real.sin (x ^ 2) * Real.exp x + 1) := by
  fun_prop

example (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (λ x ↦ f (x ^ 3) - Real.cos (f x)) := by
  fun_prop

example {α : Type*} {l : Filter α} {u : α → ℝ} {a : ℝ}
    (hu : Tendsto u l (𝓝 a)) :
    Tendsto (λ x ↦ Real.sin (u x)) l (𝓝 (Real.sin a)) :=
  Real.continuous_sin.continuousAt.tendsto.comp hu


/-!
# Exercises
-/

section hw
  -- F(x, y) := x²y / (x⁴ + y²)
  noncomputable def F (p : ℝ × ℝ) : ℝ :=
    p.1 ^ 2 * p.2 / (p.1 ^ 4 + p.2 ^ 2)

  example (a b : ℝ) :
      Tendsto (λ t ↦ F (a * t, b * t)) (𝓝 0) (𝓝 0) := by
    -- Разбиваем доказательство на два случая: b = 0 и b ≠ 0 (создается гипотеза hb).
    by_cases hb : b = 0
    -- СЛУЧАЙ 1: b = 0 (движение вдоль оси X)
    · -- Подставляем 0 вместо b во всем текущем контексте и цели.
      subst hb
      -- Формулируем вспомогательное утверждение h0: наша функция тождественно равна константе 0.
      have h0 : (λ t ↦ F (a * t, 0 * t)) = λ _ ↦ 0 := by
        -- Чтобы доказать равенство двух функций, нужно доказать равенство их значений для произвольного аргумента t.
        ext t
        -- Упрощаем выражение, раскрывая определение F (числитель обнуляется, 0 / x = 0).
        simp [F]
      -- Заменяем в нашей главной цели исходную функцию на тождественный ноль (используя h0).
      rw [h0]
      -- Закрываем цель готовой теоремой о том, что предел константы равен самой константе.
      exact tendsto_const_nhds
    -- СЛУЧАЙ 2: b ≠ 0 (движение вдоль любой другой прямой)
    · -- Формулируем гипотезу h_eq: упрощенная формула функции для всех t (сокращенная на t²).
      have h_eq : (λ t ↦ F (a * t, b * t)) = (λ t ↦ a ^ 2 * b * t / (a ^ 4 * t ^ 2 + b ^ 2)) := by
        -- Переходим к поточечному равенству для произвольного t.
        ext t
        -- Снова разбиваем на два подслучая: t = 0 и t ≠ 0 (создается гипотеза ht).
        by_cases ht : t = 0
        -- Подслучай 2.1: t = 0
        · -- Подставляем 0 вместо t.
          subst ht
          -- Упрощаем обе части равенства (обе превращаются в 0 = 0).
          simp [F]
        -- Подслучай 2.2: t ≠ 0
        · -- Раскрываем определение функции F в левой части (бета-редукция).
          dsimp [F]
          -- Доказываем, что t² ≠ 0 (нужно для законного сокращения дроби), используя библиотечную лемму pow_ne_zero.
          have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
          -- Начинаем цепочку алгебраических преобразований (блок calc).
          calc
            -- Исходное выражение:
            (a * t) ^ 2 * (b * t) / ((a * t) ^ 4 + (b * t) ^ 2)
              -- Выносим общий множитель t² в числителе и знаменателе; тактика ring автоматически проверяет алгебраическое тождество.
              = ((a ^ 2 * b * t) * t ^ 2) / ((a ^ 4 * t ^ 2 + b ^ 2) * t ^ 2) := by ring
            -- Сокращаем дробь на t², применяя лемму mul_div_mul_right с доказательством ht2 (t² ≠ 0).
            _ = (a ^ 2 * b * t) / (a ^ 4 * t ^ 2 + b ^ 2) := mul_div_mul_right _ _ ht2
      -- Заменяем в главной цели исходную функцию на ее сокращенную версию (используя h_eq).
      rw [h_eq]
      -- Фиксируем стандартный факт hid: тождественная функция (f(t) = t) стремится к 0 при t → 0.
      have hid : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0) := tendsto_id
      -- Доказываем предел числителя: a² * b * t → 0 при t → 0.
      have h_num : Tendsto (λ t : ℝ ↦ a ^ 2 * b * t) (𝓝 0) (𝓝 0) := by
        -- Перемножаем предел константы (a² * b) и предел t (hid), а тактика simpa упрощает (a² * b) * 0 до 0.
        simpa using (tendsto_const_nhds (x := a ^ 2 * b)).mul hid
      -- Доказываем предел знаменателя: a⁴ * t² + b² → b² при t → 0.
      have h_den : Tendsto (λ t : ℝ ↦ a ^ 4 * t ^ 2 + b ^ 2) (𝓝 0) (𝓝 (b ^ 2)) := by
        -- Сначала доказываем, что первое слагаемое a⁴ * t² → 0:
        have h1 : Tendsto (λ t : ℝ ↦ a ^ 4 * t ^ 2) (𝓝 0) (𝓝 0) := by
          -- Умножаем предел константы a⁴ на квадрат предела t (hid.pow 2), упрощаем a⁴ * 0² = 0.
          simpa using (tendsto_const_nhds (x := a ^ 4)).mul (hid.pow 2)
        -- Складываем предел первого слагаемого (h1) и предел константы b², упрощаем 0 + b² до b².
        simpa using h1.add tendsto_const_nhds
      -- Доказываем, что предел знаменателя не равен нулю (b² ≠ 0), так как b ≠ 0 (гипотеза hb).
      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
      -- Применяем теорему о пределе частного (Tendsto.div): дробь стремится к 0 / b².
      have h_div := h_num.div h_den hb2
      -- Упрощаем предел в гипотезе h_div: заменяем 0 / b² на 0 с помощью леммы zero_div.
      rw [zero_div] at h_div
      -- Предъявляем полученную гипотезу h_div в качестве финального доказательства нашей цели.
      exact h_div


  example : ¬ContinuousAt F (0, 0) := by
    -- Предполагаем от противного (так как ¬P — это P → False), что F непрерывна в (0, 0).
    intro h_cont
    -- Вводим локальное определение параболической кривой g(t) = (t, t²).
    let g : ℝ → ℝ × ℝ := fun t ↦ (t, t ^ 2)
    -- Доказываем, что кривая g стремится к точке (0, 0) при t → 0.
    have hg : Tendsto g (𝓝 0) (𝓝 (0, 0)) := by
      -- Первая координата: тождественная функция t стремится к 0.
      have h1 : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0) := tendsto_id
      -- Вторая координата: t² стремится к 0 (берем квадрат предела h1 и упрощаем 0² = 0).
      have h2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using h1.pow 2
      -- Раскрываем окрестность пары 𝓝 (0, 0) как произведение окрестностей 𝓝 0 ×ˢ 𝓝 0.
      rw [nhds_prod_eq]
      -- Объединяем пределы обеих координат в предел пары.
      exact h1.prodMk h2
    -- Доказываем, что композиция F(g(t)) стремится к 0 при t → 0.
    have h_lim_zero : Tendsto (fun t ↦ F (g t)) (𝓝 0) (𝓝 0) := by
      -- Вычисляем значение функции в самой точке (0, 0): по определению деления на 0 в Lean оно равно 0.
      have hF0 : F (0, 0) = 0 := by simp [F]
      -- Раскрываем определение непрерывности в гипотезе h_cont и подставляем F (0, 0) = 0.
      rw [ContinuousAt, hF0] at h_cont
      -- Берем композицию непрерывной функции F и кривой g, стремящейся к (0, 0).
      exact h_cont.comp hg
    -- Доказываем, что в проколотой окрестности нуля (для всех t ≠ 0) значение F(g(t)) равно 1/2.
    have h_eq_half : ∀ᶠ t in 𝓝[≠] 0, F (g t) = 1 / 2 := by
      -- Извлекаем условие t ≠ 0 из фильтра проколотой окрестности 𝓝[≠] 0.
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      -- Подставляем определения g и F в выражение.
      dsimp [g, F]
      -- Фиксируем, что t⁴ ≠ 0 (так как t ≠ 0), чтобы можно было сократить дробь.
      have ht4 : t ^ 4 ≠ 0 := pow_ne_zero 4 ht
      -- Цепочка алгебраических преобразований:
      calc
        t ^ 2 * t ^ 2 / (t ^ 4 + (t ^ 2) ^ 2)
          -- Упрощаем числитель и знаменатель с помощью тактики ring.
          = (1 * t ^ 4) / (2 * t ^ 4) := by ring
        -- Сокращаем числитель и знаменатель на t⁴ ≠ 0.
        _ = 1 / 2 := mul_div_mul_right 1 2 ht4
    -- Выводим, что предел F(g(t)) по проколотой окрестности 𝓝[≠] 0 равен 1/2.
    have h_lim_half : Tendsto (fun t ↦ F (g t)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      -- Заменяем F(g(t)) под знаком предела на константу 1/2, так как они равны в 𝓝[≠] 0 (гипотеза h_eq_half).
      rw [tendsto_congr' h_eq_half]
      -- Предел константы 1/2 равен 1/2.
      exact tendsto_const_nhds
    -- Сужаем первый предел (h_lim_zero) с полной окрестности 𝓝 0 на проколотую 𝓝[≠] 0.
    have h_lim_zero_punctured : Tendsto (fun t ↦ F (g t)) (𝓝[≠] 0) (𝓝 0) :=
      h_lim_zero.mono_left nhdsWithin_le_nhds
    -- Применяем теорему о единственности предела в ℝ: оба предела одной функции должны совпадать.
    have h_absurd : (0 : ℝ) = 1 / 2 :=
      tendsto_nhds_unique h_lim_zero_punctured h_lim_half
    -- Закрываем цель противоречием: тактика norm_num проверяет, что 0 = 1/2 — ложное числовое равенство.
    norm_num at h_absurd

  example :
      ¬ ∃ a : ℝ, Tendsto (λ n : ℕ ↦ Real.sin n) atTop (𝓝 a) := by
      -- Доказываем от противного: пусть существует a, и ha — гипотеза, что sin(n) → a; цель становится False
      rintro ⟨a, ha⟩

      -- Доказываем вспомогательный факт: sin(1) ≠ 0
      have hsin1 : Real.sin 1 ≠ 0 :=
        -- Из 0 < 1 и 1 < π (так как 2 ≤ π) следует sin(1) > 0, а .ne' превращает a > b в b ≠ a
        (Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])).ne'

      -- Шаг 1: доказываем, что cos(n) → 0
      -- Заявляем, что сдвинутая последовательность sin(n + 2) тоже стремится к a
      have ha2 : Tendsto (fun n : ℕ ↦ Real.sin ((n : ℝ) + 2)) atTop (𝓝 a) := by
        -- Переносим предел ha на сдвиг + 2 (tendsto_add_atTop_iff_nat) и выравниваем приведение типов ↑(n + 2) к ↑n + 2
        simpa using (tendsto_add_atTop_iff_nat 2).mpr ha

      -- Заявляем, что разность sin(n + 2) - sin(n) стремится к 0
      have h_diff_sin : Tendsto (fun n : ℕ ↦ Real.sin ((n : ℝ) + 2) - Real.sin n) atTop (𝓝 0) := by
        -- Вычитаем предел ha из предела ha2 (получаем a - a) и упрощаем a - a до 0
        simpa using ha2.sub ha

      -- Доказываем тригонометрическое тождество для любого натурального n
      have h_id1 : ∀ n : ℕ, Real.sin ((n : ℝ) + 2) - Real.sin n = 2 * Real.sin 1 * Real.cos ((n : ℝ) + 1) := by
        -- Фиксируем произвольное n : ℕ
        intro n
        -- Вспомогательное равенство: записываем n + 2 как (n + 1) + 1
        have h1 : (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 := by ring
        -- Вспомогательное равенство: записываем n как (n + 1) - 1
        have h2 : (n : ℝ) = ((n : ℝ) + 1) - 1 := by ring
        -- Подставляем h1 и h2, затем раскрываем синус суммы и синус разности
        rw [h1, h2, Real.sin_add, Real.sin_sub]
        -- Приводим подобные слагаемые (sin(n+1)cos(1) сокращается), закрывая равенство
        ring_nf

      -- Выводим, что cos(n + 1) → 0
      have hcos1 : Tendsto (fun n : ℕ ↦ Real.cos ((n : ℝ) + 1)) atTop (𝓝 0) := by
        -- Заменяем в гипотезе h_diff_sin левую часть тождества на правую
        simp_rw [h_id1] at h_diff_sin
        -- Умножаем предел на константу (2 * sin(1))⁻¹; получаем предел к (2 * sin(1))⁻¹ * 0
        have h := h_diff_sin.const_mul (2 * Real.sin 1)⁻¹
        -- Упрощаем правую часть предела: (2 * sin(1))⁻¹ * 0 = 0
        rw [mul_zero] at h
        -- Переходим от функции с множителями к чистому cos(n + 1) через поточечное равенство (congr)
        refine h.congr fun n ↦ ?_
        -- Сокращаем (2 * sin(1)) и (2 * sin(1))⁻¹, используя, что sin(1) ≠ 0
        field_simp [hsin1]

      -- Убираем сдвиг + 1, получая предел для cos(n)
      have hcos : Tendsto (fun n : ℕ ↦ Real.cos n) atTop (𝓝 0) := by
        -- Применяем теорему о снятии сдвига на 1 в обратную сторону (.mp)
        apply (tendsto_add_atTop_iff_nat 1).mp
        -- Выравниваем приведение типов ↑(n + 1) и ↑n + 1 с помощью гипотезы hcos1
        simpa using hcos1

      -- Шаг 2: аналогично доказываем, что sin(n) → 0
      -- Заявляем, что сдвинутая последовательность cos(n + 2) стремится к 0
      have hcos2 : Tendsto (fun n : ℕ ↦ Real.cos ((n : ℝ) + 2)) atTop (𝓝 0) := by
        -- Сдвигаем предел hcos на + 2 и выравниваем приведение типов
        simpa using (tendsto_add_atTop_iff_nat 2).mpr hcos

      -- Заявляем, что разность cos(n + 2) - cos(n) стремится к 0
      have h_diff_cos : Tendsto (fun n : ℕ ↦ Real.cos ((n : ℝ) + 2) - Real.cos n) atTop (𝓝 0) := by
        -- Вычитаем предел hcos из предела hcos2 и упрощаем 0 - 0 до 0
        simpa using hcos2.sub hcos

      -- Доказываем второе тригонометрическое тождество для любого n
      have h_id2 : ∀ n : ℕ, Real.cos ((n : ℝ) + 2) - Real.cos n = -2 * Real.sin 1 * Real.sin ((n : ℝ) + 1) := by
        -- Фиксируем произвольное n : ℕ
        intro n
        -- Записываем n + 2 как (n + 1) + 1
        have h1 : (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 := by ring
        -- Записываем n как (n + 1) - 1
        have h2 : (n : ℝ) = ((n : ℝ) + 1) - 1 := by ring
        -- Подставляем h1 и h2, затем раскрываем косинус суммы и косинус разности
        rw [h1, h2, Real.cos_add, Real.cos_sub]
        -- Приводим подобные слагаемые (cos(n+1)cos(1) сокращается), закрывая равенство
        ring_nf

      -- Выводим, что sin(n + 1) → 0
      have hsin_zero1 : Tendsto (fun n : ℕ ↦ Real.sin ((n : ℝ) + 1)) atTop (𝓝 0) := by
        -- Подставляем тождество h_id2 внутрь предела h_diff_cos
        simp_rw [h_id2] at h_diff_cos
        -- Умножаем предел на константу (-2 * sin(1))⁻¹
        have h := h_diff_cos.const_mul (-2 * Real.sin 1)⁻¹
        -- Упрощаем произведение константы на ноль в пределе
        rw [mul_zero] at h
        -- Переходим к чистому sin(n + 1) по поточечному равенству функций
        refine h.congr fun n ↦ ?_
        -- Сокращаем -2 * sin(1) и (-2 * sin(1))⁻¹ при условии sin(1) ≠ 0
        field_simp [hsin1]

      -- Убираем сдвиг + 1, получая, что sin(n) → 0
      have hsin_zero : Tendsto (fun n : ℕ ↦ Real.sin n) atTop (𝓝 0) := by
        -- Снимаем сдвиг на 1 с последовательности
        apply (tendsto_add_atTop_iff_nat 1).mp
        -- Выравниваем приведение типов и закрываем цель гипотезой hsin_zero1
        simpa using hsin_zero1

      -- Шаг 3: получаем противоречие с основным тригонометрическим тождеством
      -- Заявляем, что сумма квадратов sin²(n) + cos²(n) стремится к 0
      have h_one : Tendsto (fun n : ℕ ↦ Real.sin n ^ 2 + Real.cos n ^ 2) atTop (𝓝 0) := by
        -- Возводим оба предела в квадрат, складываем и упрощаем 0 ^ 2 + 0 ^ 2 до 0
        simpa using (hsin_zero.pow 2).add (hcos.pow 2)

      -- Заменяем sin²(n) + cos²(n) на 1; константная последовательность 1 не может стремиться к 0, что закрывает False
      simp only [Real.sin_sq_add_cos_sq] at h_one

      -- Из единственности предела выводим, что 1 = 0 (так как константа 1 стремится к 1)
      have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h_one
      -- Получаем противоречие из неверного числового равенства 1 = 0
      norm_num at h10

end hw
