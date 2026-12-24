# Teorema #226 de MILO — `barrier_residues`

**Español / English**

---

## Español

### Descripción científica

Este paquete autocontenido certifica en **Lean 4.36.0 + Mathlib** y **SymPy 1.14.0** el **Teorema #226** del Índice Maestro de MILO (`barrier_residues`), procedente de `FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean` (Sección Código #1, líneas 312–314), dentro del programa sobre el cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($9/9$, Nivel 3 / $N_3$).

Para la fase gaussiana normalizada $h = (8, 11) \in \mathbb{F}_{23}[i]^\times$ asociada al primo $r = 40\,357 = 129^2 + 154^2 \equiv 15 \pmod{23}$, el teorema establece que en el período fundamental $\mathrm{Fin}\,12$:

$$(\mathrm{gp}\; h\; c)_2 = 0 \iff c \bmod 6 = 0.$$

### Motores estructurales certificados (`Teorema226BarrierResiduesVerificado.lean`)

1. **Motor 1 (`orbita_completa_y_simetria_antipodal_226`):** Norma unitaria $a^2 + b^2 = 1$ en toda la órbita de orden $12$, polos cardinales $h^3 = (0, -1)$, $h^6 = (-1, 0)$, $h^9 = (0, 1)$, $h^{12} = (1, 0)$, y simetría antipodal universal $h^{c + 6} = -h^c$.
2. **Motor 2 (`clasificacion_ejes_y_extension_periodica_226`):** Levantamiento periódico a todo $c \in \mathbb{N}$: $(h^c)_2 = 0 \iff 6 \mid c$, $(h^c)_1 = 0 \iff c \equiv 3 \pmod 6$, y $h^c = (1, 0) \iff 12 \mid c$.
3. **Motor 3 (`exclusion_impar_y_coprimo_con_6_226`):** Exclusión inmediata de todo exponente impar ($c \equiv 1 \pmod 2$) y de todo no múltiplo de $3$ ($3 \nmid c$), más disjunción estricta de ejes.
4. **Motor 4 (`invariancia_conjugacion_y_puente_40357_226`):** Invariancia exacta bajo conjugación gaussiana $\bar{h} = (8, 12)$ (manteniendo $6 \mid c$) y puente aritmético con $r = 40\,357$.
5. **Motor 5 (`necesidad_orden_y_contraste_226`):** Contraste con los subgrupos propios $\langle h^2 \rangle$, $\langle h^3 \rangle$ y $\langle h^4 \rangle$ probando que el orden exacto $12$ es necesario para las obstrucciones simultáneas $2 \mid c$ y $3 \mid c$.
6. **Teorema Maestro (`teorema_226_maestro`):** Síntesis unificada del paquete.

### Alcance honesto

Certifica incondicionalmente el Teorema #226 y sus cinco motores sobre $\mathbb{F}_{23}[i]$ y $\mathbb{N}$. No cierra por sí solo toda la familia $L = 5^a \cdot 17 \cdot 661$, no cierra globalmente Nivel 3 ($N_3$) ni resuelve el problema $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English

### Scientific Overview

This self-contained package formally verifies in **Lean 4.36.0 + Mathlib** and **SymPy 1.14.0** **Theorem #226** of the MILO Master Index (`barrier_residues`), extracted from `FORMAL_N3/Codigo01_MILO661_Bloque1_Mod7_Normas_Barrera.lean` (Code #1, lines 312–314), within the MILO program on the strictly positive $3 \times 3$ magic square of squares ($9/9$, Level 3 / $N_3$).

For the normalized Gaussian phase $h = (8, 11) \in \mathbb{F}_{23}[i]^\times$ associated with the prime $r = 40\,357 = 129^2 + 154^2 \equiv 15 \pmod{23}$, the theorem characterizes vanishing of the imaginary part over $\mathrm{Fin}\,12$:

$$(\mathrm{gp}\; h\; c)_2 = 0 \iff c \bmod 6 = 0.$$

The verified Lake target proves five structural engines—unit norm on the full order-$12$ orbit and antipodal symmetry $h^{c+6} = -h^c$, periodic lifting to all $c \in \mathbb{N}$ ($6 \mid c$, imaginary axis $c \equiv 3 \pmod 6$, exact order $12$), arithmetic exclusion of odd and non-multiple-of-$3$ exponents, Gaussian conjugation invariance and bridge to $r = 40\,357$, and necessity of exact order $12$ against proper subgroups $\langle h^2 \rangle$, $\langle h^3 \rangle$, $\langle h^4 \rangle$—all with `0 sorry`, `0 sorryAx`, no `native_decide`, and standard axioms only.

### Honest Scope

This package unconditionally certifies Theorem #226 and its five engines over $\mathbb{F}_{23}[i]$ and $\mathbb{N}$. It does not globally close Level 3 ($N_3$) or the strictly positive $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_226.pdf` / `Articulo_Cientifico_Teorema_226.tex`
2. `Demostracion_Completa_Teorema_226.pdf` / `Demostracion_Completa_Teorema_226.tex`
3. `README.md`
4. `Teorema226BarrierResidues.lean`
5. `Teorema226BarrierResiduesVerificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)
