# Complemento formal de «Dominación relativa en productos cartesianos de rangos cuatro y cinco»

**Dominación en productos cartesianos · Artículo II · Preprint 1.0**

Juan Pablo Traverso Gianini · 27 de diciembre de 2026

## Por dónde empezar

El punto de entrada es `lean/PaperII.lean`. La tabla detallada en `02_validation/MANUSCRIPT-COVERAGE.md` identifica los archivos y las declaraciones de cada resultado. Aquí se omite el espacio de nombres `Relative`. Los enunciados exactos se encuentran en `02_validation/lean/signatures.txt`.

### Dos criterios de una columna

**Teorema 1.** Las nueve filas de `Saturation.nineWitness` forman un subconjunto del objetivo. El mínimo de dominación relativa admite centros en todo el grafo. Las variantes `PaperII.extendWitness` y `PaperII.fullProduct` precisan el tamaño requerido para ampliar un testigo menor y la consecuencia para dominación ordinaria, respectivamente.

**Teorema 2(1).** Para perfiles reales simétricos se usa `System.nineCriterion`.

**Teorema 2(2).** Para once filas, `PaperII.indexedFive` da la cota inferior y la existencia de una cubierta de costo cinco. Los proveedores pueden formar un conjunto infinito. Una etiqueta real cuenta una vez en el criterio de una columna, aunque en el producto también pueda servir columnas vecinas.

Conviene distinguir las etiquetas de las máscaras. El resultado auxiliar `FreeFive.indexed` exige representantes exteriores para todas las máscaras de la base. `PaperII.sixExterior` demuestra que el coeficiente cinco equivale a exigir al menos cinco proveedores en toda cubierta de una columna. Las primeras once máscaras pueden usar filas reales. Bastan seis representantes exteriores. Si una lista corta cubriera las filas restantes, su imagen en la unión disjunta de etiquetas daría una cubierta de una columna. Las repeticiones solo pueden reducir el costo.

### Cómo se paga la proyección

**Lema 3 y Teorema 4.** En `Stock.cut` se toma todo el vecindario cerrado, incluida la propia columna. En `Table.Pass` la desigualdad de tamaño se vuelve igualdad por excepcionalidad. Al tomar como conjunto vecino los colores necesarios se obtiene la intersección no vacía. Una misma fila faltante debe escapar a todos los posibles donantes de ese color.

**Lemas 5–7.** Se especializa `Physical.packing` a tres filas. La identidad de complementos `Saturation.coreDual` controla el aislado. La reducción combina `PaperII.reduction` con `Packets.Middle.split80`. El primero es condicional. El segundo resuelve la matriz restante con las hipótesis de incidencia del primero.

## Qué comprueban las pruebas finitas

**Lemas auxiliares A–D.** Una región cerrada con soporte es una traza no vacía que contiene todos los perfiles reales centrados en ella. Una clase protegida tiene una fila interna o induce una clique. Para un aislado, la condición de rango de la cola, las colas cortas y el ciclo son alternativas suficientes. El último intercambio agrupa columnas por un receptor común. Basta pagar los colores con la suma de los costos del grupo. Si el costo es tres, ambos conjuntos retenidos deben ser vacíos.

Los siete árboles ramifican sobre incidencias reales. Las implicaciones terminales siguen cuantificando sobre todas las trazas exteriores admisibles. Los 177 índices se dividen en 48 exclusiones, 128 casos probados y la última matriz. Las hojas pueden cubrir varias clases de isomorfismo.

**Lema 8.** Veinte bits registran nueve elecciones reales y los once bits de la unión exterior. El filtro puede conservar palabras adicionales. Todo estado genuino lo pasa. Para las diecinueve máscaras, `FreeFive.dominated` garantiza la cobertura y `FreeFive.receivers` verifica la paleta. Se consideran once índices, con una condición que restringe las filas elegidas a las primeras nueve.

### Separación y reparación

**Teorema 9.** Cada aparición de un conjunto de prueba pesa un octavo. La prueba primal comprueba selecciones de proveedores. La dual comprueba subconjuntos no vacíos de filas. La selección formada solo por el proveedor 10 aparece dos veces en la lista dual. Su multiplicidad cuenta tanto para la cobertura como para el costo. La cota superior se conserva al añadir proveedores. La igualdad se afirma en la base.

**Lema 10.** En `Reception.liftReception` se fijan de antemano un conjunto horizontal y un conjunto de etiquetas por proveedor. El denominador es entero positivo. Quedan fuera las reglas que cambian la omisión tras observar a los vecinos.

**Corolario 11.** En `System.repaired` las columnas sin servicio dependen de la fila. La reparación toma una unión de colocaciones. En un grafo derecho sin aristas, los ejemplos de agudeza dejan una fila sin servir por objetivo. En once filas, `PaperII.sharpBase` usa los proveedores reales 1 y 7.

### Reproducción

En el directorio de Lean configurado se ejecuta `lake env python3 -B audit.py --all`. El proyecto congelado está en `relative-domination-lean-v1.0.zip`. La auditoría incremental registra 2.258 declaraciones de teoremas en 280 módulos. El control de axiomas y el cotejo matemático son tareas distintas. El certificado opcional de optimización cubre solo los soportes indicados.
