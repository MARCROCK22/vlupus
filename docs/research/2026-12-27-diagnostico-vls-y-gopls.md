# Diagnóstico: por qué falló vls y por qué gopls es rápido

Fecha: 2026-12-27. Es la base para diseñar un LSP de V. Todavía no propone un diseño.

**Versiones analizadas**

| Proyecto | Revisión |
|---|---|
| `vlang/vls` (actual) | `eed2269` |
| `vlang/vls`, rama `old_vls` | `dd8c004` |
| `vlang/v-analyzer` (archivado) | `1edcc6f` |
| `golang/tools` (gopls) | `505531a88`; el binario medido es v0.23.0 |
| `plos-clan/vpls` | `317dba8` |
| Compilador de V | 0.5.3 `5257a1d` |

**Cómo leer la evidencia**

- **[M]** medido en esta máquina (Windows 11, 16 hilos).
- **[C]** confirmado leyendo el código.
- **[R]** reportado por mantenedores, documentación o usuarios.
- **[I]** inferencia.

## 1. Conclusión

**vls no tiene un modelo del programa.** Adivina a partir del texto y, cuando no puede, lanza el
compilador entero. Casi todos sus demás problemas salen de ahí.

**gopls es rápido porque evita trabajo.** Al teclear en el cuerpo de una función reanaliza un
archivo y comprueba un paquete. Todo lo demás ya está calculado, es inmutable y está indexado por el
hash de su contenido.

## 2. Mediciones propias

### Diagnóstico de tipos tras una edición [M]

Proyecto equivalente en V y Go: 40 archivos hermanos, 1200 funciones. El tiempo va desde
`didChange` hasta que aparece el error en la línea editada. Mediana de 3 ediciones, en ms.

| Error | gopls | vls | plos-clan/vpls |
|---|---:|---:|---:|
| Nombre sin definir | 3,2 | 831 | 0,3 |
| Tipo de argumento incorrecto | 3,8 | 861 | 0,3 |
| Campo inexistente | 2,8 | 735 | 0,3 |
| Operandos incompatibles | 2,3 | 755 | no lo detecta |

vls es entre 225 y 330 veces más lento que gopls en estos casos. Son 3 muestras por caso: sirven para
el orden de magnitud, no para diferencias finas. vls tiene además un nivel rápido sin compilador que
cubre algunos errores; los tiempos indican que estos cuatro no pasaron por él.

### Por qué vls no puede bajar de ahí [M]

`v -check` sobre un proyecto de un solo archivo tarda 409-449 ms. En cada ejecución vuelve a
analizar 107 archivos y 34.826 líneas, casi todas de `builtin` y sus dependencias. Ese es el suelo de
cualquier diseño que lance un compilador por consulta.

### Tipos inferidos en hover [M]

20 variables locales, comparadas con `typeof(x).name` del compilador.

| | Correctos | Falsos | Sin respuesta | Tiempo |
|---|---:|---:|---:|---|
| vls | 17 | **3** | 0 | <2 ms en unos casos, 28-292 ms en otros |
| plos-clan/vpls | 16 | 0 | 4 | 0,1-0,6 ms |

Los tres errores de vls:

| Código | Tipo real | vls responde |
|---|---|---|
| `n := if is_ready(x) { 1 } else { 2 }` | `int` | `bool` |
| `same := next_id('a') == next_id('b')` | `bool` | `string` |
| `ap := apply(...)`, con `fn apply(cb fn (int) int) string` | `string` | `int) string` |

### Errores que no llegan a quien importa el módulo [M]

Con `main.v` y `lib/lib.v` abiertos, cambié `pub fn f(a int)` por `f(a string)` en `lib`.

- **vls** no reportó el error en `main.v` ni al editar ni al guardar (8 s de espera cada vez).
  Apareció solo al tocar `main.v`.
- **plos-clan/vpls** lo reportó al editar.

Causa probable [I]: `narrow_check_dir` (`interop.v:1755`) comprueba solo el módulo editado si sus
*imports* no cambiaron. Nunca compara lo que el módulo *exporta* [C].

## 3. Los errores de vls

### 3.1 Tres generaciones

| Generación | Enfoque | Qué pasó |
|---|---|---|
| vls original (2020-21) | Parser y checker de V en proceso | Un pánico del checker mataba el servidor ([#85](https://github.com/vlang/vls/issues/85)). El mantenedor lo consideró demasiado pesado ([#118](https://github.com/vlang/vls/issues/118)) |
| vls (2021-23) y v-analyzer (2023-26) | tree-sitter más inferencia propia | Una segunda gramática persiguiendo un lenguaje que cambia. v-analyzer está archivado |
| vls actual (desde agosto de 2025) | Escaneo de texto más compilador externo | Rápido cuando adivina; falso o lento cuando no |

Cada generación corrigió el problema de la anterior y creó otro. No encontré una explicación técnica
publicada para los dos últimos reemplazos.

### 3.2 Errores de fondo, por importancia

**1. No hay lexer, parser ni tipos propios.** [C]
De los módulos `v.*` solo importa `v.pref` y `v.vmod`. Hay al menos 8 escáneres distintos de cadenas
y comentarios, y no coinciden entre sí. Los tipos son texto reescrito
(`expression_types.v:1170-1440`). El 30 y 31 de agosto de 2026 hubo unos 50 commits, casi todos
`fix: track…` o `fix: defer…`: parches caso por caso para imitar un parser.

**2. El compilador es una caja negra.** [C]
Responde solo cinco preguntas: hover, definición, firma, completado e inlay hints
(`vlib/v/types/vls_query.v:9-15`). Los diagnósticos se extraen del texto de la terminal
(`interop.v:584`). El servidor de diagnósticos persistente depende de `fork()`, y vls lo desactiva
por defecto fuera de Linux (`diagnostics_server.v:765`). **En Windows cada chequeo empieza de cero.**

**3. No hay modelo de dependencias entre módulos.** [C]
La unidad de invalidación es el proyecto entero. Su propio `ROADMAP.md` deja abierta la revisión
selectiva de importadores.

**4. Un único estado mutable en un único bucle.** [C]
Referencias, rename y formateo se ejecutan dentro del bucle y lo bloquean. `$/cancelRequest` solo
alcanza a los trabajos asíncronos (`handlers.v:10931`). Hay unas 25 cachés, muchas ligadas a un
contador global que cambia con cada tecla (`index.v:759`).

**5. Se degrada sin avisar.** [C]
Con más de 48 candidatos, "buscar referencias" devuelve coincidencias de texto sin verificar
(`handlers.v:9485`). Un servidor que miente es peor que uno que no responde.

**6. Las pruebas fijan las heurísticas.** [C]
Solo unas 150 de las 703 pruebas de `handlers_test.v` pasan por un handler LSP. Muchas otras
comprueban cuándo rendirse, y eso encarece cambiar el modelo.

### 3.3 Lecciones de las generaciones anteriores

| Error | Evidencia | Regla |
|---|---|---|
| v-analyzer reescribía **todo el índice en disco con cada tecla** | [C] `IndexingRoot.v:298-317`; [M] 83-91 ms por edición, 18 MB en 300 de 300 ediciones | Nunca escribir en disco al editar |
| El parser incremental no era el cuello de botella | [M] el análisis tardaba 2-4 ms de esos 83-91 | Medir antes de optimizar el parser |
| Un índice dañado tumbaba el arranque de v-analyzer | [M] pánico en el segundo inicio; [#186](https://github.com/vlang/v-analyzer/issues/186) | Caché con checksum y reconstruible |
| v-analyzer cargaba todo vlib y `~/.vmodules` | [M] 2,3 GB tras indexar | Cargar dependencias bajo demanda |
| vls antiguo confundía runas con bytes | [M] 151 de 300 ediciones daban un árbol incorrecto con texto no ASCII | Un solo tipo de posición |
| En vls antiguo, un fallo mataba todo el proceso | [C] `cmd/vls/host.v:149-162` informa y sale, sin reiniciar | Aislar fallos por petición |
| Ambos dejaban de compilar con versiones nuevas de V | [M] v-analyzer no compila sin parche en V 0.5.3 | Minimizar el acoplamiento al compilador |

### 3.4 Lo que vls hace bien

- Responde primero desde el índice y no espera a un chequeo completo.
- Cancela el chequeo obsoleto cuando llega otra edición.
- Rechaza un rename si el índice está incompleto.
- Guarda los archivos cerrados en un formato compacto: de 550-704 MB a 74 MB en el repo de V [R].
- No escribe nunca en el proyecto del usuario.

## 4. Por qué gopls es rápido

Rutas relativas a `gopls/internal/`.

### 4.1 Qué ocurre con una tecla [C]

1. `DidChange` guarda el texto en memoria (`server/text_synchronization.go:126`).
2. Se cancela el trabajo del snapshot viejo y se clona (`cache/view.go:791-816`). Clonar es barato
   porque los mapas son persistentes (`util/persistent/map.go`).
3. Si no cambiaron los imports, no se vuelve a llamar a `go list` (`cache/snapshot.go:2325`).
4. **Fase 1, sin espera:** comprueba solo el paquete editado y publica
   (`server/diagnostics.go:226-248`).
5. **Fase 2, tras 1 s:** el resto del workspace y los análisis.

La clave está en el paso 4: los tipos importados ya están en memoria y se reutilizan
(`cache/check.go:1363-1377`). Un comentario del código cifra la comprobación del paquete en
"50us-15ms" (`cache/check.go:1670`).

### 4.2 Mecanismos, por importancia

La importancia es una estimación [I].

| Mecanismo | Qué resuelve | Cuándo |
|---|---|---|
| Snapshots inmutables con mapas persistentes | Lecturas concurrentes seguras y ediciones baratas | Día 1 |
| Claves por hash del contenido | Reutilización correcta | Día 1 |
| Sintaxis tipada solo de paquetes abiertos | Memoria | Día 1 |
| Dependencias comprobadas sin cuerpos de función | Arranque en frío | Día 1 |
| Parser que siempre devuelve un árbol, con reparación de `x.` | Completado en código roto | Día 1 |
| Diagnósticos en dos fases, con cancelación | Latencia percibida | Día 1 |
| Nombres estables `(paquete, ruta)` en vez de punteros | Referencias entre paquetes; difícil de añadir después | Día 1 |
| Presupuesto de completado de 100 ms | Peores casos | Día 1 |
| Índices de referencias, métodos y símbolos por paquete | Consultas globales sin recomprobar | Día 1 en memoria |
| Caché en disco | Segundo arranque | Después, pero previsto |
| Poda con `typerefs` | No recomprobar importadores indirectos | Después |

### 4.3 También se equivocó

- **Antes de v0.12** guardaba la sintaxis tipada de todos los paquetes. Rediseñarlo bajó Kubernetes
  de 3090 a 832 MB, y el arranque de kubelet de 11,5 a 4,4 s
  ([notas de v0.12](https://github.com/golang/tools/releases/tag/gopls%2Fv0.12.0)) [R].
- **Hoy sigue recalculando de más.** El [blog de 2023](https://go.dev/blog/gopls-scalability) dice
  que editar un cuerpo solo recompila su paquete. En el código actual también cambia la clave de los
  importadores directos, porque el hash cubre el archivo entero (`cache/check.go:1296-1302`,
  `:1544-1588`) [C].
- **Atiende casi todas las peticiones de una en una** (`internal/jsonrpc2/handler.go:81`, desde la
  raíz del repo) [C]. Funciona porque cada una es rápida [I].

El segundo punto es una oportunidad: usar como clave un **hash de las declaraciones exportadas**, sin
cuerpos ni posiciones, evitaría ese trabajo.

## 5. ¿Sirve el modelo de gopls para V?

En su mayor parte sí:

- Un módulo es un directorio, igual que un paquete de Go.
- Las funciones declaran su tipo de retorno, así que un cuerpo normal no cambia lo que ven los
  importadores.

Diferencias que hay que tratar:

- **Los ciclos de imports existen en la práctica.** `doc/docs.md:2651` los prohíbe, pero V 0.5.3
  compiló y ejecutó mi prueba con `a` ↔ `b` sin avisar [M]. El grafo debe agrupar ciclos.
- **Las constantes infieren su tipo** del valor, que puede venir de otra función.
- **`$if`, sufijos de archivo (`_windows.c.v`) y `-d`** cambian qué código existe.
- **Genéricos, `$for` y `$tmpl`** dependen del uso concreto o de otros archivos.
- **`builtin` está siempre presente.** Conviene cargarlo una vez y compartirlo.

### Sobre reutilizar el frontend de V

| A favor | En contra |
|---|---|
| Rápido: las ~35.000 líneas base se analizan en unos 60 ms [M] | Tablas globales mutables en `flat` (`flat.v:289`, `source_types.c.v:376`) |
| Sigue al lenguaje automáticamente | 1007 commits en `parser` y `types` desde octubre de 2026 |
| Ya tiene revisión incremental por cuerpo (`types/incremental_check.v`) | Unas 229.000 líneas entre `types`, `flat` y `parser.v`, pruebas incluidas |

No comprobé su recuperación ante errores ni si libera memoria. Es la primera incógnita que habría que
resolver.

## 6. Ya existe un "vpls"

[`plos-clan/vpls`](https://github.com/plos-clan/vpls) se describe como "V's Performant Language
Server": está escrito en V, con licencia MIT y versión v0.2.0 del 2026-12-20. Tiene parser, HIR y
resolución propios, y usa `v` solo para formatear.

- **A favor:** 0,3 ms por diagnóstico y errores correctos en los importadores [M].
- **En contra:** no resolvió `==`, `&&`, `!` ni `it.str()` dentro de `map`, y no detectó operandos
  incompatibles [M]. Tiene un solo autor, 7 estrellas y los PR cerrados.

Demuestra que el enfoque es viable en V. También implica un conflicto de nombre y una pregunta
previa: en qué sería mejor este proyecto.

## 7. Reglas que salen de esto

1. Un solo lexer, parser y sistema de tipos. Nunca inferir tipos del texto.
2. Ante la duda, no responder. Nunca devolver un dato falso.
3. Ningún proceso externo en el camino de una tecla o una consulta.
4. El módulo es la unidad de trabajo, y sus importadores dependen del hash de lo que exporta.
5. Estado inmutable por versión; toda petición se puede cancelar.
6. Windows, macOS y Linux con el mismo diseño. Nada de depender de `fork()`.
7. El compilador sirve de árbitro en las pruebas: comparar contra `v -check` en todo `vlib`.
8. Latencia y memoria con límites en CI desde el primer día.

## 8. Límites de este análisis

- Latencias medidas solo en Windows, con proyectos sintéticos y pocas muestras.
- No medí memoria de vls, gopls ni plos-clan/vpls; las cifras de vls son de sus propios benchmarks.
- Compilé vls y plos-clan/vpls con `v -prod` y gcc. plos-clan/vpls recomienda Clang.
- vls cambia rápido: conviene repetir las mediciones antes de citarlas en público.
