[Rust16](../../README.md) / **Artwork**

# The 8088 on the board

<p align="center">
  <img src="../../docs/assets/rust16-icon.png" width="300" alt="A 40-pin 8088 on a green circuit board">
</p>

[render.cpp](render.cpp) draws the [README banner](../../docs/assets/rust16.png)
and the [square icon](../../docs/assets/rust16-icon.png) from scratch. A C++17
compiler and its standard library are the only build dependencies. The Rust16 build is independent of the artwork generator.

## Render both images

Run from the repository root. On Linux or macOS, use a compiler with C++17
and thread support.

```sh
c++ -std=c++17 -O2 -pthread tools/artwork/render.cpp -o rust16-artwork
./rust16-artwork
```

In an x64 Developer PowerShell for Visual Studio, use MSVC.

```powershell
cl /nologo /std:c++17 /EHsc /O2 /W4 tools\artwork\render.cpp /Fe:render.exe
.\render.exe
```

By default the renderer replaces the two PNGs in `docs/assets/`. Pass an
existing output directory as the only argument to keep the originals.
For example, `./rust16-artwork .` writes the images into the current directory.

| Image | Dimensions | Layout |
| --- | ---: | --- |
| `rust16.png` | 2400 × 640 | Wordmark, command prompt and 8088 |
| `rust16-icon.png` | 512 × 512 | Closer view with a steeper board rotation |

## How it works

1. `circuit` rasterizes copper tracks, vias and through-hole pads in board
   coordinates. `View` projects them into the image.
2. `field` combines distances to a rounded case, the orientation notch,
   two rows of 20 bent leads and their solder joints. `scene` marches a
   ray through the model at each sample. Surface normals, occlusion and
   reflected light give the moulding and metal different finishes.
3. `display` and `small` contain the hand-drawn rows of each character.
   The chip markings use the coordinates of the top face. The wordmark
   and prompt use screen coordinates. No fonts or input images are read.
4. The renderer averages four samples per output pixel. [png.hpp](png.hpp)
   chooses a filter for each row and writes RGB PNG chunks using a sliding
   dictionary and fixed Huffman codes. No graphics or compression library
   is required.

Workers own disjoint rows. Repeated runs of the same build produce the
same bytes. Small differences in floating-point math between compilers
or platforms can affect edge pixels.
