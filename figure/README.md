# Reset-floor example

Use [reset_floor.png](reset_floor.png) at 155 mm wide and approximately 72.3 mm high.
The 2,400 × 1,120 pixel image gives about 393 pixels per inch at that size. The
smallest regular capital letters are approximately 35 pixels high. Keep and Reset
are explicitly labeled so the transitions remain distinguishable in grayscale.
The manuscript supplies the figure number and caption.

## Reproduction

The renderer [reset_floor.py](reset_floor.py) defines all inputs, enumerates the
eight action sequences, checks the displayed trajectories and draws one static
frame. With an existing Manim environment, copy the script to a writable folder
and run the following command there.

```powershell
py -3 -B -X utf8 reset_floor.py
```

The script writes `reset_floor.png`, [render.json](render.json) and a local
`cache` folder. The cache is disposable and is excluded from the figure package.
No external data, model, network access or TeX installation is needed.
The recorded run used Windows x64, CPython 3.12.10, Manim Community 0.19.0,
ManimPango 0.6.0, NumPy 2.5.3, pycairo 1.27.0 and Pillow 12.2.0. Cairo renders
Segoe UI in regular and bold weights. Use a locally installed copy of this font.
Font and graphics library versions may affect rasterization. The receipt records
the source and PNG SHA-256 digests for this rendering.

## Reading the figure

With gain one, the score pairs (7, 0), (5, 0), (1, 0) allow integer radii
at most 3, 2 and 0 respectively for strict victory. The highlighted arrow joins
the reset radii at times 0 and 1. The identity update carries 0 forward, while
the next reset would install 2. Thus η₁ = 2 > U₀(η₀) = 0 violates the floor
condition. Each lower arrow connects the radius before and after the optional
reset. The early reset keeps the carried radius below the next reset radius
and uses one reset in total. Greedy uses two.
