import Mathlib

/-!
# Seminar 9
Mathlib: additive and multiplicative APIs. Morphisms.
-/

namespace Translation

/- Hierarchy -/

#print Mul
#print Semigroup
#print One
#print MulOneClass
#print NPow
#print Monoid
#print Inv
#print Div
#print ZPow
#print Group

/- to_additive -/

#print AddGroup

example {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ * a = b⁻¹ := by
  group

example {G : Type*} [AddGroup G] (a b : G) : -(a + b) + a = -b := by
  add_group

@[to_additive]
theorem inv_mul_cancel_left_demo {G : Type*} [Group G] (a b : G) :
    (a * b)⁻¹ * a = b⁻¹ := by
  group

#print neg_add_cancel_left_demo
#print axioms neg_add_cancel_left_demo

@[to_additive]
def twiceMul {M : Type*} [Mul M] (x : M) : M := x * x

@[to_additive (attr := simp)]
theorem twiceMul_one {M : Type*} [MulOneClass M] : twiceMul (1 : M) = 1 := by
  simp [twiceMul]

#print twiceAdd
#print twiceAdd_zero
example : twiceAdd (0 : ℤ) = 0 := by simp

/- Exponents -/

@[to_additive]
theorem pow_add_demo {M : Type*} [Monoid M] (x : M) (n m : ℕ) :
    x ^ (n + m) = x ^ n * x ^ m := by
  exact pow_add x n m

#print nsmul_add_demo

@[to_additive]
theorem iterated_pow {M : Type*} [Monoid M] (x : M) (n m : ℕ) :
    x ^ (n * m) = (x ^ n) ^ m := pow_mul x n m

#print iterated_nsmul

-- Dependencies need their own entries in the translation dictionary.
def rawSquare {M : Type*} [Mul M] (x : M) := x * x

theorem rawSquare_eq {M : Type*} [Mul M] (x : M) : rawSquare x = x * x := rfl

-- attribute [to_additive rawDouble_eq] rawSquare_eq
attribute [to_additive rawDouble] rawSquare
attribute [to_additive rawDouble_eq] rawSquare_eq

#print rawDouble_eq

/- Reuse a multiplicative theorem through a type synonym. -/

#synth Group (Multiplicative ℤ)
#synth AddMonoid (Additive ℕ)

example (x y : ℤ) :
    Multiplicative.ofAdd (x + y) = Multiplicative.ofAdd x * Multiplicative.ofAdd y := rfl

example {A : Type*} [AddMonoid A] (x : A) (n : ℕ) :
    (n + 1) • x = n • x + x :=
  pow_succ (Multiplicative.ofAdd x) n

end Translation

/- Bundled morphisms -/

namespace Morphisms

#print MonoidHom
#print AddMonoidHom
#print OneHom
#print MulHom
#check (ℕ →* ℕ)
#check (ℤ →+ ℤ)

#check_failure GroupHom

@[to_additive doubleHom]
def squareHom (M : Type*) [CommMonoid M] : M →* M where
  toFun x := x ^ 2
  map_one' := by simp
  map_mul' x y := mul_pow x y 2

#print doubleHom
#eval doubleHom ℤ 7

example (n : ℤ) : doubleHom ℤ n = n + n := by
  change 2 • n = n + n
  exact two_nsmul n

section
  variable {M N P : Type*} [Monoid M] [Monoid N] [Monoid P]

  example (f : M →* N) (x : M) : (f : M → N) x = f x := rfl

  example (f : M →* N) (x y : M) : f (x * y) = f x * f y := by
    simp

  #check MonoidHom.comp
  example (f : M →* N) (g : N →* P) (x : M) : (g.comp f) x = g (f x) := rfl

  example (f : M →* N) : f.comp (MonoidHom.id M) = f := by
    ext x
    rfl

  example (f g : M →* N) (h : ∀ x, f x = g x) : f = g := by
    ext x
    exact h x
end

section
  variable {G H : Type*} [Group G] [Group H]

  example (f : G →* H) (x : G) : f x⁻¹ = (f x)⁻¹ := map_inv f x

  example (f : G → H) (hf : ∀ x y, f (x * y) = f x * f y) : G →* H :=
    MonoidHom.mk' f hf
end


/- More structure -/

#check (ℤ →+* ℤ)
#check (ℤ ≃* ℤ)
#print RingHom
#print MulEquiv

section
  variable {R S : Type*} [Semiring R] [Semiring S]

  example (f : R →+* S) : ⇑f.toMonoidHom = (f : R → S) := rfl
  example (f : R →+* S) : ⇑f.toAddMonoidHom = (f : R → S) := rfl

  example (f : R →+* S) (x y : R) :
      f (x * y + 1) = f x * f y + 1 := by
    simp
end

example {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (x : M) :
    e.symm (e x) = x := e.symm_apply_apply x


/- One API for several types of morphisms -/

#print FunLike
#print DFunLike
#print MonoidHom.instFunLike

#print MulHomClass
#print MonoidHomClass
#print RingHomClass

#synth FunLike (ℤ →+* ℤ) ℤ ℤ
#synth MonoidHomClass (ℤ →+* ℤ) ℤ ℤ
#synth MonoidHomClass (ℤ ≃* ℤ) ℤ ℤ

#check @map_mul
#check @map_pow

@[to_additive map_repeated_add]
theorem map_powers_demo {F M N : Type*} [Monoid M] [Monoid N]
    [FunLike F M N] [MonoidHomClass F M N] (f : F) (x : M) (n : ℕ) :
    f (x ^ n) = f x ^ n := by
  induction n with
  | zero => simp only [pow_zero, map_one]
  | succ n ih => simp only [pow_succ, map_mul, ih]

#print map_repeated_add

example {M N : Type*} [Monoid M] [Monoid N] (f : M →* N) (x : M) (n : ℕ) :
    f (x ^ n) = f x ^ n := map_powers_demo f x n

example {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : R) (n : ℕ) :
    f (x ^ n) = f x ^ n := map_powers_demo f x n

example {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) (x : M) (n : ℕ) :
    e (x ^ n) = e x ^ n := map_powers_demo e x n

example {A B : Type*} [AddMonoid A] [AddMonoid B] (f : A →+ B) (x : A) (n : ℕ) :
    f (n • x) = n • f x := map_repeated_add f x n

example {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (x : R) (n : ℕ) :
    f (n • x) = n • f x := map_repeated_add f x n


/- Why injectivity is part of FunLike -/

example {F M N : Type*} [FunLike F M N] (f g : F) (h : ∀ x, f x = g x) :
    f = g := DFunLike.ext f g h

structure TaggedHom (M N : Type*) [Monoid M] [Monoid N] where
  hom : M →* N
  tag : Bool

def taggedId (b : Bool) : TaggedHom ℕ ℕ := ⟨MonoidHom.id ℕ, b⟩

example : (taggedId true).hom = (taggedId false).hom := rfl

example : taggedId true ≠ taggedId false := by
  intro h
  have := congrArg TaggedHom.tag h
  contradiction

end Morphisms

/- Quotients -/

namespace Quotients

#print Subgroup
#check MonoidHom.ker
#check MonoidHom.range

section
  variable {G H : Type*} [Group G] [Group H] (N : Subgroup G) [N.Normal]

  #synth Group (G ⧸ N)
  #check QuotientGroup.mk' N

  example (x y : G) :
      QuotientGroup.mk' N (x * y) = QuotientGroup.mk' N x * QuotientGroup.mk' N y := rfl

  example (x : G) : QuotientGroup.mk' N x = 1 ↔ x ∈ N :=
    QuotientGroup.eq_one_iff x

  variable (f : G →* H) (hN : N ≤ f.ker)
  #check QuotientGroup.lift N f hN

  example (x : G) : QuotientGroup.lift N f hN (QuotientGroup.mk' N x) = f x := rfl

  example (g : G ⧸ N →* H) (hg : g.comp (QuotientGroup.mk' N) = f) :
      g = QuotientGroup.lift N f hN := by
    ext x
    exact congrArg (λ k : G →* H ↦ k x) hg
end

section
  variable {G H : Type*} [Group G] [Group H] (f : G →* H)

  #synth f.ker.Normal

  noncomputable def firstIso : G ⧸ f.ker ≃* f.range :=
    QuotientGroup.quotientKerEquivRange f

  example (x : G) : (firstIso f (QuotientGroup.mk' f.ker x) : H) = f x := rfl

  #check QuotientGroup.quotientKerEquivOfSurjective
  #check QuotientAddGroup.quotientKerEquivRange
end

end Quotients

/-!
# Exercises
-/

section hw
  variable {G : Type*} [Group G]

  -- ⊤ denotes G as a subgroup of G
  #check (⊤ : Subgroup G)

 lemma two_cover (A B : Subgroup G) (h : ∀ x : G, x ∈ A ∨ x ∈ B) :
    A = ⊤ ∨ B = ⊤ := by -- Формулируем лемму (если любой элемент G лежит в A или B, то A = G или B = G) и открываем блок тактик

    -- Предполагаем обратное: ¬(A = ⊤ ∨ B = ⊤). Тактика by_contra! сразу проталкивает отрицание внутрь,
    -- создавая в контексте гипотезу h_not : A ≠ ⊤ ∧ B ≠ ⊤, а целью становится False
    by_contra! h_not

    -- Разбиваем конъюнкцию h_not на две независимые гипотезы: hA : A ≠ ⊤ и hB : B ≠ ⊤
    rcases h_not with ⟨hA, hB⟩

    -- Объявляем вспомогательное утверждение (подцель): существует элемент a, не лежащий в A
    have hexA : ∃ a, a ∉ A := by
      -- Снова рассуждаем от противного: отрицание к ∃ a, a ∉ A превращается в гипотезу hall : ∀ (x : G), x ∈ A
      by_contra! hall
      -- Так как hA имеет тип A = ⊤ → False, применение apply hA меняет текущую цель с False на A = ⊤
      apply hA
      -- По аксиоме экстенсиональности (два множества равны, если у них одинаковые элементы)
      -- заменяем цель A = ⊤ на x ∈ A ↔ x ∈ ⊤ для произвольного x
      ext x
      -- Упрощаем эквивалентность: x ∈ A истинно благодаря гипотезе hall x, а x ∈ ⊤ истинно по определению ⊤
      simp [hall x]

    -- Аналогично доказываем существование элемента b, не лежащего в B
    have hexB : ∃ b, b ∉ B := by
      by_contra! hall
      apply hB
      ext x
      simp [hall x]

    -- Извлекаем из доказательства существования hexA конкретный элемент a и факт ha : a ∉ A
    rcases hexA with ⟨a, ha⟩

    -- Извлекаем из hexB конкретный элемент b и факт hb : b ∉ B
    rcases hexB with ⟨b, hb⟩

    -- Подставляем a в условие покрытия h, получая a ∈ A ∨ a ∈ B.
    -- Тактика .resolve_left отбрасывает левую ветку с помощью ha : a ∉ A, оставляя haB : a ∈ B
    have haB : a ∈ B := (h a).resolve_left ha

    -- Подставляем b в условие h (b ∈ A ∨ b ∈ B) и отбрасываем правую ветку через hb : b ∉ B, получая hbA : b ∈ A
    have hbA : b ∈ A := (h b).resolve_right hb

    -- Подставляем произведение (a * b) в условие h и делим доказательство на две ветки:
    -- 1) habA : a * b ∈ A   2) habB : a * b ∈ B
    rcases h (a * b) with habA | habB

    · -- ВЕТКА 1: предполагаем, что a * b ∈ A
      -- Так как b ∈ A (hbA), обратный элемент b⁻¹ также лежит в A (A.inv_mem hbA).
      -- По замкнутости подгруппы A относительно умножения (A.mul_mem), произведение (a * b) * b⁻¹ лежит в A
      have : (a * b) * b⁻¹ ∈ A := A.mul_mem habA (A.inv_mem hbA)
      -- Упрощаем (a * b) * b⁻¹ до a с помощью групповых аксиом; гипотеза this превращается в a ∈ A
      simp at this
      -- Получаем противоречие, применяя ha (a ∈ A → False) к this (a ∈ A)
      exact ha this

    · -- ВЕТКА 2: предполагаем, что a * b ∈ B
      -- Так как a ∈ B (haB), то a⁻¹ ∈ B (B.inv_mem haB).
      -- Перемножая a⁻¹ и (a * b) внутри подгруппы B (B.mul_mem), получаем a⁻¹ * (a * b) ∈ B
      have : a⁻¹ * (a * b) ∈ B := B.mul_mem (B.inv_mem haB) habB
      -- Упрощаем a⁻¹ * (a * b) до b; гипотеза this принимает вид b ∈ B
      simp at this
      -- Закрываем ветку противоречием между hb (b ∉ B) и this (b ∈ B)
      exact hb this

  lemma three_cover_index_two (A B C : Subgroup G)
      (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤)
      (h : ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C) : A.index = 2 := by
    sorry

  abbrev C₂ := Multiplicative (ZMod 2)

  lemma klein_three_cover :
      ∃ A B C : Subgroup (C₂ × C₂),
      A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ x : C₂ × C₂, x ∈ A ∨ x ∈ B ∨ x ∈ C := by

    -- 1. Явно конструируем первую подгруппу A = {(1, 1), (a, 1)} как структуру Subgroup
    let A : Subgroup (C₂ × C₂) :=
      { carrier := {x | x.2 = 1}   -- Носитель (множество элементов): все пары, у которых вторая координата равна 1
        one_mem' := by decide      -- Проверка (1, 1) ∈ A: вычисляется автоматически, так как тип конечен
        mul_mem' := by decide      -- Проверка замкнутости по умножению (x.2 = 1 ∧ y.2 = 1 → (x*y).2 = 1) перебором
        inv_mem' := by decide }    -- Проверка замкнутости по взятию обратного (x.2 = 1 → (x⁻¹).2 = 1) перебором

    -- 2. Аналогично конструируем вторую подгруппу B = {(1, 1), (1, a)}
    let B : Subgroup (C₂ × C₂) :=
      { carrier := {x | x.1 = 1}   -- Носитель: все пары, у которых первая координата равна 1
        one_mem' := by decide      -- Нейтральный элемент (1, 1) лежит в B
        mul_mem' := by decide      -- Замкнутость относительно умножения проверяется перебором всех пар
        inv_mem' := by decide }    -- Замкнутость относительно взятия обратного проверяется перебором

    -- 3. Конструируем третью (диагональную) подгруппу C = {(1, 1), (a, a)}
    let C : Subgroup (C₂ × C₂) :=
      { carrier := {x | x.1 = x.2} -- Носитель: все пары с одинаковыми координатами
        one_mem' := by decide      -- (1, 1) лежит в C, так как 1 = 1
        mul_mem' := by decide      -- Если x.1 = x.2 и y.1 = y.2, то x.1 * y.1 = x.2 * y.2
        inv_mem' := by decide }    -- Если x.1 = x.2, то (x.1)⁻¹ = (x.2)⁻¹

    -- Подставляем построенные A, B и C в квантор существования ∃ A B C и разбиваем конъюнкцию ∧
    -- на 4 отдельные подцели (помеченные заполнителями ?_)
    refine ⟨A, B, C, ?_, ?_, ?_, ?_⟩

    · -- ПОДЦЕЛЬ 1: доказываем A ≠ ⊤ (то есть A = ⊤ → False)
      intro h -- Предполагаем, что h : A = ⊤, и меняем цель на False
      -- Если A = ⊤, то любой элемент (в частности, (1, ofAdd 1)) обязан лежать в A (trivial доказывает x ∈ ⊤)
      have : (1, Multiplicative.ofAdd 1) ∈ A := by rw [h]; trivial
      -- Разворачиваем определение принадлежности подгруппе A в чистое равенство второй координаты: ofAdd 1 = 1
      change (Multiplicative.ofAdd 1 : C₂) = 1 at this
      -- Переносим ложное равенство this обратно в цель (получаем ofAdd 1 = 1 → False) и закрываем вычислением
      revert this; decide

    · -- ПОДЦЕЛЬ 2: доказываем B ≠ ⊤ (то есть B = ⊤ → False)
      intro h -- Предполагаем h : B = ⊤
      -- Берем элемент (ofAdd 1, 1), у которого первая координата не равна 1, и выводим его принадлежность B
      have : (Multiplicative.ofAdd 1, 1) ∈ B := by rw [h]; trivial
      -- Переписываем принадлежность B в равенство первой координаты: ofAdd 1 = 1
      change (Multiplicative.ofAdd 1 : C₂) = 1 at this
      -- Выводим противоречие автоматическим вычислением
      revert this; decide

    · -- ПОДЦЕЛЬ 3: доказываем C ≠ ⊤ (то есть C = ⊤ → False)
      intro h -- Предполагаем h : C = ⊤
      -- Берем элемент (ofAdd 1, 1), у которого координаты не равны, и выводим его принадлежность C
      have : (Multiplicative.ofAdd 1, 1) ∈ C := by rw [h]; trivial
      -- Переписываем принадлежность C в равенство первой и второй координат: ofAdd 1 = 1
      change (Multiplicative.ofAdd 1 : C₂) = (1 : C₂) at this
      -- Выводим противоречие автоматическим вычислением
      revert this; decide

    · -- ПОДЦЕЛЬ 4: доказываем, что каждый элемент x : C₂ × C₂ лежит хотя бы в одной из подгрупп A, B или C
      intro x -- Фиксируем произвольный элемент x группы C₂ × C₂
      -- Заменяем утверждение x ∈ A ∨ x ∈ B ∨ x ∈ C на его определение в терминах координат
      change x.2 = 1 ∨ x.1 = 1 ∨ x.1 = x.2
      -- Возвращаем x обратно в квантор всеобщности (∀ x, ...) и проверяем истинность перебором всех 4 элементов
      revert x; decide


  theorem klein_quot_three_cover (N : Subgroup G) [N.Normal] (f : G ⧸ N ≃* C₂ × C₂) :
      ∃ A B C : Subgroup G,
      A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤ ∧ ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C := by

    -- 1. Применяем доказанную ранее лемму klein_three_cover и распаковываем из неё
    -- три подгруппы A', B', C' группы C₂ × C₂, доказательства их отличия от ⊤ (hA', hB', hC')
    -- и условие покрытия всей группы C₂ × C₂ (hcov)
    rcases klein_three_cover with ⟨A', B', C', hA', hB', hC', hcov⟩

    -- 2. Строим сквозной гомоморфизм групп φ : G →* C₂ × C₂:
    -- берем каноническую проекцию QuotientGroup.mk' N : G →* G ⧸ N (отправляющую g в смежный класс gN),
    -- превращаем изоморфизм f в обычный гомоморфизм (f.toMonoidHom) и берем их композицию (.comp)
    let φ : G →* C₂ × C₂ := f.toMonoidHom.comp (QuotientGroup.mk' N)

    -- Доказываем, что сквозной гомоморфизм φ сюръективен (для любого y из C₂ × C₂ найдется прообраз в G)
    have hφ_surj : Function.Surjective φ := by
      intro y -- Фиксируем произвольный элемент y : C₂ × C₂
      -- Так как f — изоморфизм, он сюръективен (f.surjective). Находим q ∈ G ⧸ N такой, что f q = y,
      -- и сразу заменяем y на f q во всех выражениях (паттерн rfl)
      rcases f.surjective y with ⟨q, rfl⟩
      -- Каждый смежный класс q ∈ G ⧸ N представим в виде (g : G ⧸ N) для некоторого элемента g ∈ G
      -- (QuotientGroup.mk_surjective). Сразу подставляем g вместо q
      rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
      -- Предъявляем найденный элемент g ∈ G в качестве прообраза (так как φ g = f (g : G ⧸ N) по определению)
      exact ⟨g, rfl⟩

    -- 3. Формулируем вспомогательное утверждение: прообраз H.comap φ любой собственной подгруппы H ≠ ⊤
    -- при сюръективном гомоморфизме φ также является собственной подгруппой (≠ ⊤)
    have comap_ne_top : ∀ H : Subgroup (C₂ × C₂), H ≠ ⊤ → H.comap φ ≠ ⊤ := by
      intro H hH h_eq -- Берем подгруппу H, условие hH : H ≠ ⊤ и предполагаем от противного h_eq : H.comap φ = ⊤
      apply hH -- Так как hH имеет тип H = ⊤ → False, сводим цель False к доказательству равенства H = ⊤
      ext y -- По экстенсиональности подгрупп переходим к поэлементному сравнению: y ∈ H ↔ y ∈ ⊤
      simp only [Subgroup.mem_top, iff_true] -- Упрощаем правую часть (y ∈ ⊤ всегда истинно), оставляя цель y ∈ H
      -- По сюръективности φ находим элемент g ∈ G такой, что φ g = y, и заменяем y на φ g
      rcases hφ_surj y with ⟨g, rfl⟩
      -- Из предположения h_eq : H.comap φ = ⊤ следует, что любой элемент g лежит в H.comap φ
      have hg : g ∈ H.comap φ := by rw [h_eq]; trivial
      -- По определению прообраза (Subgroup.comap), запись g ∈ H.comap φ означает в точности φ g ∈ H,
      -- поэтому hg сразу закрывает цель φ g ∈ H
      exact hg

    -- 4. Подставляем три прообраза A'.comap φ, B'.comap φ, C'.comap φ в квантор существования,
    -- сразу закрываем три неравенства ≠ ⊤ с помощью comap_ne_top, а четвертую подцель (покрытие) оставляем под ?_
    refine ⟨A'.comap φ, B'.comap φ, C'.comap φ,
      comap_ne_top A' hA', comap_ne_top B' hB', comap_ne_top C' hC', ?_⟩
    intro x -- Фиксируем произвольный элемент x : G
    -- Применяем покрытие hcov к образу φ x ∈ C₂ × C₂: получаем φ x ∈ A' ∨ φ x ∈ B' ∨ φ x ∈ C',
    -- что дефиниционно совпадает с x ∈ A'.comap φ ∨ x ∈ B'.comap φ ∨ x ∈ C'.comap φ
    exact hcov (φ x)

  -- It may help to first prove A ⊓ B ≤ C
  theorem three_cover_klein_quot (A B C : Subgroup G)
      (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hC : C ≠ ⊤) (h : ∀ x : G, x ∈ A ∨ x ∈ B ∨ x ∈ C) :
      ∃ (hN : (A ⊓ B ⊓ C).Normal),
      Nonempty (G ⧸ (A ⊓ B ⊓ C) ≃* C₂ × C₂) := by
    sorry
end hw
