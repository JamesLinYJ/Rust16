// Rust16 artwork. All dimensions below are in scene units.
// A software distance-field renderer for the 8088, plus a 2D rasterizer
// for copper tracks and lettering. No font engine, image inputs or GPU.
#include "png.hpp"
#include <cmath>
#include <future>
#include <iostream>
#include <string_view>
#include <thread>

namespace {
struct V {
    double x, y, z;
    V operator+(V b) const { return {x + b.x, y + b.y, z + b.z}; }
    V operator-(V b) const { return {x - b.x, y - b.y, z - b.z}; }
    V operator*(double k) const { return {x * k, y * k, z * k}; }
};
struct P {
    double x, y;
};
double dot(V a, V b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
}
double norm(double x, double y) {
    return std::sqrt(x * x + y * y);
}
double sat(double x) {
    return std::clamp(x, 0.0, 1.0);
}
V unit(V p) {
    return p * (1.0 / std::sqrt(std::max(1e-20, dot(p, p))));
}
V mix(V a, V b, double t) {
    return a + (b - a) * sat(t);
}
double smooth(double a, double b, double x) {
    const double t = sat((x - a) / (b - a));
    return t * t * (3 - 2 * t);
}

struct View {
    double cx, cy, angle;
    double c = std::cos(angle), s = std::sin(angle);
    static constexpr double pitch = 0.65;
    const double scale = 1.0 / std::sqrt(1 + pitch * pitch);
    P project(double x, double y) const {
        return {cx + c * x + s * y * scale, cy - s * x + c * y * scale};
    }
    V ground(P p) const {
        const double x = p.x - cx, y = p.y - cy;
        return {c * x - s * y, (s * x + c * y) / scale, 0};
    }
};

struct Canvas {
    static constexpr int samples = 2;
    int w, h, zoom;
    std::vector<V> rgb;
    Canvas(int width, int height, int outputScale)
        : w(width * outputScale * samples), h(height * outputScale * samples),
          zoom(outputScale * samples), rgb(std::size_t(w) * h) {}

    P point(int x, int y) const { return {(x + .5) / zoom, (y + .5) / zoom}; }
    V& at(int x, int y) { return rgb[std::size_t(y) * w + x]; }

    template <class F> void shade(F f) {
        // Each row belongs to a single worker. No shared random state.
        const unsigned n = std::clamp(std::thread::hardware_concurrency(), 1u, 12u);
        std::vector<std::future<void>> workers;
        workers.reserve(n);
        for (unsigned i = 0; i < n; ++i) {
            workers.emplace_back(std::async(std::launch::async, [&, i] {
                for (int y = int(i); y < h; y += int(n))
                    for (int x = 0; x < w; ++x)
                        f(at(x, y), point(x, y));
            }));
        }
        for (auto& worker : workers)
            worker.get();
    }

    void line(P a, P b, double diameter, V color) {
        const double r = diameter / 2;
        const double dx = b.x - a.x, dy = b.y - a.y;
        const double inv = 1.0 / std::max(1e-10, dx * dx + dy * dy);
        int x0 = std::max(0, int((std::min(a.x, b.x) - r) * zoom));
        int y0 = std::max(0, int((std::min(a.y, b.y) - r) * zoom));
        int x1 = std::min(w, int((std::max(a.x, b.x) + r) * zoom) + 1);
        int y1 = std::min(h, int((std::max(a.y, b.y) + r) * zoom) + 1);
        for (int y = y0; y < y1; ++y)
            for (int x = x0; x < x1; ++x) {
                const P q = point(x, y);
                const double t = sat(((q.x - a.x) * dx + (q.y - a.y) * dy) * inv);
                const double u = q.x - a.x - t * dx, v = q.y - a.y - t * dy;
                if (u * u + v * v <= r * r)
                    at(x, y) = color;
            }
    }

    void save(const std::string& path) {
        png::Bytes pixels;
        pixels.reserve(std::size_t(w / samples) * (h / samples) * 3);
        for (int y = 0; y < h; y += samples)
            for (int x = 0; x < w; x += samples) {
                V sum{};
                for (int j = 0; j < samples; ++j)
                    for (int i = 0; i < samples; ++i)
                        sum = sum + at(x + i, y + j) * (1.0 / (samples * samples));
                for (double c : {sum.x, sum.y, sum.z})
                    pixels.push_back(png::Byte(std::clamp(c + .5, 0.0, 255.0)));
            }
        png::save(path, w / samples, h / samples, pixels);
        std::cout << path << "  " << w / samples << 'x' << h / samples << '\n';
    }
};

// Hand-drawn scanlines. Each set bit fills one cell, most significant bit first.
struct Glyph {
    char key;
    int width;
    unsigned rows[9];
};
constexpr Glyph display[] = {
    {'R', 7, {126, 127, 99, 99, 126, 124, 110, 103, 99}},
    {'u', 7, {0, 0, 99, 99, 99, 99, 99, 127, 63}},
    {'s', 7, {0, 0, 63, 127, 96, 62, 3, 127, 126}},
    {'t', 6, {24, 24, 63, 63, 24, 24, 24, 31, 15}},
    {'1', 6, {12, 28, 60, 12, 12, 12, 12, 63, 63}},
    {'6', 7, {62, 126, 96, 126, 127, 99, 99, 127, 62}},
};
constexpr Glyph small[] = {
    {' ', 3, {}},
    {'-', 5, {0, 0, 0, 31}},
    {'/', 5, {1, 1, 2, 4, 8, 16, 16}},
    {'>', 5, {16, 8, 4, 2, 4, 8, 16}},
    {'.', 2, {0, 0, 0, 0, 0, 3, 3}},
    {'0', 5, {14, 17, 17, 17, 17, 17, 14}},
    {'1', 5, {4, 12, 4, 4, 4, 4, 14}},
    {'3', 5, {30, 1, 1, 14, 1, 1, 30}},
    {'4', 5, {2, 6, 10, 18, 31, 2, 2}},
    {'6', 5, {14, 16, 16, 30, 17, 17, 14}},
    {'8', 5, {14, 17, 17, 14, 17, 17, 14}},
    {'C', 5, {15, 16, 16, 16, 16, 16, 15}},
    {'D', 5, {30, 17, 17, 17, 17, 17, 30}},
    {'I', 3, {7, 2, 2, 2, 2, 2, 7}},
    {'N', 5, {17, 25, 25, 21, 19, 19, 17}},
    {'O', 5, {14, 17, 17, 17, 17, 17, 14}},
    {'P', 5, {30, 17, 17, 30, 16, 16, 16}},
    {'R', 5, {30, 17, 17, 30, 20, 18, 17}},
    {'S', 5, {15, 16, 16, 14, 1, 1, 30}},
    {'T', 5, {31, 4, 4, 4, 4, 4, 4}},
    {'U', 5, {17, 17, 17, 17, 17, 17, 14}},
    {'W', 7, {65, 65, 65, 73, 73, 85, 34}},
    {'X', 5, {17, 17, 10, 4, 10, 17, 17}},
};

// The small labels are rasterized into local coordinates, including the
// angled labels on the chip surface. No system glyphs are consulted.
struct Label {
    int width = 0, height;
    std::array<std::array<unsigned char, 160>, 9> mask{};
    template <std::size_t N>
    Label(const Glyph (&set)[N], std::string_view text, int h, int gap = 1) : height(h) {
        if (h < 1 || h > int(mask.size()) || gap < 0 || text.empty())
            throw std::logic_error("Invalid label size");
        for (char letter : text) {
            const auto* g =
                std::find_if(set, set + N, [letter](const Glyph& v) { return v.key == letter; });
            if (g == set + N || width + g->width > int(mask[0].size()))
                throw std::logic_error("Invalid lettering");
            for (int y = 0; y < h; ++y)
                for (int x = 0; x < g->width; ++x)
                    mask[y][width + x] = (g->rows[y] >> (g->width - 1 - x)) & 1;
            width += g->width + gap;
        }
        width -= gap;
    }
    bool covers(double x, double y) const {
        return x >= 0 && y >= 0 && x < width && y < height && mask[int(y)][int(x)];
    }
};

const Label word(display, "Rust16", 9);
const Label caption(small, "> DOS / WINDOWS 3.X", 7, 2);
const Label marking(small, "RUST16", 7, 2);
const Label package(small, "DIP-40", 7);
const Label model(small, "8088", 7);

void circuit(Canvas& img, const View& camera, bool icon) {
    img.shade([&](V& color, P p) {
        const V q = camera.ground(p);
        const double glow = 1.0 - norm(q.x / 490, q.y / 440);
        color = mix({8, 36, 41}, {21, 96, 79}, glow);
        if (norm(std::remainder(q.x, 20), std::remainder(q.y, 20)) < 1)
            color = color + V{14, 25, 20};
    });

    auto track = [&](std::initializer_list<P> pts, V color, double width) {
        P a = *pts.begin();
        for (P b : pts) {
            if (a.x != b.x || a.y != b.y)
                img.line(camera.project(a.x, a.y), camera.project(b.x, b.y), width, color);
            a = b;
        }
    };
    auto via = [&](double x, double y) {
        P p = camera.project(x, y);
        img.line(p, p, 10, {10, 46, 46});
        img.line(p, p, 8, {88, 166, 130});
        img.line(p, p, 4.5, {6, 36, 39});
    };
    for (double side : {-1., 1.}) {
        for (int i = 0; i < 20; ++i) {
            double x = i * 20 - 190;
            double dir = i < 10 ? -1 : 1;
            double y = side * (112 + std::min(i, 19 - i) * 9);
            double v = y + side * (29 + (i % 3) * 12);
            double u = x + dir * std::abs(y - v);
            V copper = i == 4 || i == 13 ? V{203, 143, 74}
                       : i % 4 == 0      ? V{66, 157, 123}
                                         : V{29, 108, 92};
            if (i == 3 || i == 7 || i == 16 || i == 10) {
                track({{x, 89 * side}, {x, y}}, copper, 2.8);
                via(x, y);
            } else {
                track({{x, 89 * side}, {x, y}, {u, v}, {u, 460 * side}}, copper, 2.8);
            }
            const P p = camera.project(x, side * 89);
            img.line(p, p, 17, {10, 52, 46});
            img.line(p, p, 14, {195, 143, 73});
            img.line(p, p, 11, {91, 78, 48});
        }
        for (int i = 0; i < 11; ++i) {
            double y = (i - 5) * 18;
            double x = (236 + (5 - std::abs(i - 5)) * 14) * side;
            double v = y + (i < 5 ? -1 : 1) * (30 + (i % 2) * 9);
            double u = x + side * std::abs(y - v);
            V color = i == 6 ? V{219, 151, 73} : i % 3 == 0 ? V{46, 134, 113} : V{24, 95, 86};
            if ((i + int(side)) % 4 == 0) {
                track({{186 * side, y}, {x, y}}, color, 2.6);
                via(x, y);
            } else {
                track({{186 * side, y}, {x, y}, {u, v}, {640 * side, v}}, color, 2.6);
            }
        }
        track({{-212, 100 * side}, {212, 100 * side}}, {126, 181, 142}, 1.35);
        track({{212 * side, -100}, {212 * side, -20}}, {126, 181, 142}, 1.35);
        track({{212 * side, 20}, {212 * side, 100}}, {126, 181, 142}, 1.35);
    }
    if (!icon)
        img.shade([](V& color, P p) {
            const V night = mix({9, 23, 34}, {12, 35, 42}, p.x / 650);
            color = mix(night, color, smooth(527, 808, p.x));
        });
}

// All distances are evaluated in board space. Fold each side down to
// the nearest of its twenty pins. Each lead is a bent strip joining the
// package at z=32 to an annular pad on the board.
double edge(double a, double b) {
    return (a > 0 && b > 0) ? norm(a, b) : std::max(a, b);
}
struct Distance {
    double d;
    bool lead;
};
Distance field(V p) {
    double x = std::abs(p.x), y = std::abs(p.y);
    double body = edge(edge(x - 198, y - 59) - 5.5, std::abs(p.z - 33) - 16.5) - 3.5;
    if (p.x < -185 && y < 22)
        body = std::max(body, 13 - norm(p.x + 207, y));
    const double dx = x - (10 + 20 * std::min(9, int(x / 20)));
    double bend = y < 80     ? std::abs(p.z - 32)
                  : p.z < 23 ? std::abs(y - 89)
                             : std::abs(norm(y - 80, p.z - 23) - 9);
    const double width = 3.6 + 1.9 * smooth(12, 25, p.z);
    double pin = edge(std::abs(dx) - width + .55, bend - 1.12) - .55;
    pin = std::max(pin, y < 64 ? 64 - y : -p.z);
    const double solder = norm(norm(dx, y - 89) - 3.4, p.z + .3) - 2.65;
    pin = std::min(pin, solder);
    return body < pin ? Distance{body, false} : Distance{pin, true};
}
V normal(V p) {
    constexpr double e = .04;
    auto delta = [&](V v) { return field(p + v).d - field(p - v).d; };
    return unit({delta({e, 0, 0}), delta({0, e, 0}), delta({0, 0, e})});
}
const V key = unit({-.73, -.58, 1});
const V bounce = unit({.8, .45, .35});
const V cameraRay = unit({0, View::pitch, 1});

double shadow(V p) {
    double result = 1, t = .8;
    for (int i = 0; i < 48 && t < 112; ++i) {
        V q = p + key * t;
        if (q.z > 69)
            break;
        double d = field(q).d;
        if (d < .025)
            return 0;
        result = std::min(result, 6.0 * d / t);
        t += std::clamp(d, .35, 6.0);
    }
    return sat(result);
}

V shadeChip(V p, bool lead) {
    const V n = normal(p);
    double ao = 0;
    for (double r : {2., 6., 14.})
        ao += sat(1 - field(p + n * r).d / r);
    const double ambient = 1 - .18 * ao;
    const double lit = sat(dot(n, key)) * shadow(p + n * .15);
    const double fill = sat(dot(n, bounce));
    const double highlight = sat(dot(n, unit(key + cameraRay)));
    const double edgeLight = std::pow(1 - sat(dot(n, cameraRay)), 3.);
    if (lead) {
        V reflect = n * (2 * dot(n, cameraRay)) - cameraRay;
        const double sky = smooth(-.6, .4, reflect.z);
        const double stripe = std::pow(sat(1 - std::abs(reflect.y + .2)), 6.);
        V brass = V{101, 57, 24} + V{78, 48, 12} * sky + V{98, 90, 65} * lit;
        brass = brass + V{255, 218, 154} * (.69 * stripe + std::pow(highlight, 30.)) +
                V{84, 61, 28} * fill + V{135, 115, 72} * edgeLight;
        return brass * ambient;
    }

    V base = V{11, 17, 23} + V{31, 41, 43} * lit + V{8, 14, 16} * fill;
    base = base + V{34, 49, 53} * edgeLight + V{46, 47, 41} * std::pow(highlight, 16.);
    if (std::abs(p.z - 30) < 1.4)
        base = base * .5;
    if (p.z > 52.96) {
        const double inset = edge(std::abs(p.x) - 161, std::abs(p.y) - 42) - 5;
        base = base * (1.0 - .16 * p.x / 207 - .09 * p.y / 68);
        if (inset < 0)
            base = base * .78;
        if (std::abs(inset) < .68)
            base = inset > 0 ? V{86, 103, 101} : V{10, 20, 23};
        const double pin1 = norm(p.x + 183, p.y - 45);
        if (pin1 < 7.8)
            base = pin1 > 6.2 ? V{92, 102, 99} : V{10, 18, 27};
        if (marking.covers((p.x + 140) / 2.15, (p.y + 33) / 2.15))
            base = {247, 183, 95};
        if (model.covers((p.x + 140) / 7.1, (p.y + 11) / 6.42))
            base = {233, 235, 211};
        if (package.covers((p.x - 65) / 2.25, (p.y - 13) / 2.25))
            base = {151, 185, 177};
        for (int i = 0; i < 4; ++i)
            if (p.y > -32 && p.y < -18 && std::abs(p.x + .5 * p.y - 93 - 9 * i) < 2.4)
                base = {241, 177, 93};
        // Restrict grain to the moulded surface, independent of thread order.
        unsigned hash =
            unsigned((p.x + 210) * 1.5) * 1597334677u ^ unsigned((p.y + 70) * 1.5) * 3812015801u;
        hash ^= hash >> 15;
        base = base + V{1, 1, 1} * (int(hash % 3) - 1);
    }
    return base * ambient;
}

V scene(V ground, V board) {
    if (ground.x < -231 || ground.x > 273 || ground.y < -142 || ground.y > 141)
        return board;
    double altitude = 54;
    if (std::abs(ground.x) < 210 && ground.y < 99) {
        for (int i = 0; i < 72 && altitude > .01; ++i) {
            V p = ground + V{0, View::pitch * altitude, altitude};
            Distance m = field(p);
            if (m.d < .022)
                return shadeChip(p, m.lead);
            altitude -= m.d * cameraRay.z;
        }
    }
    const double occlusion = sat(1 - field(ground).d / 20);
    return board * ((.39 + .61 * shadow(ground)) * (1 - .36 * occlusion));
}

void lettering(V& color, P p) {
    const double x = (p.x - 64) / 13, y = (p.y - 63) / 13;
    const bool number = x >= 31;
    if (word.covers(x, y - .38))
        color = number ? V{155, 72, 34} : V{53, 102, 98};
    if (word.covers(x, y)) {
        const V top = number ? V{255, 193, 94} : V{241, 250, 239};
        const V bottom = number ? V{255, 153, 55} : V{212, 235, 226};
        color = mix(top, bottom, y / 9);
        if (!word.covers(x, y - .11))
            color = mix(color, {255, 255, 241}, .32);
    }
    const double u = (p.x - 68) / 3.7, v = (p.y - 222) / 3.7;
    if (caption.covers(u, v))
        color = u < 6 ? V{255, 179, 84} : V{118, 223, 183};
    if (u >= caption.width + 4 && u < caption.width + 9 && v >= 0 && v < 7)
        color = {118, 223, 183};
}

void render(const std::string& path, bool icon) {
    Canvas img(icon ? 512 : 1200, icon ? 512 : 320, icon ? 1 : 2);
    const View view = icon ? View{256, 271, .47} : View{923, 174, .20};
    circuit(img, view, icon);
    img.shade([&](V& color, P p) {
        color = scene(view.ground(p), color);
        if (!icon)
            lettering(color, p);
    });
    img.save(path);
}
} // namespace

int main(int argc, char** argv) {
    if (argc > 2) {
        std::cerr << "Usage: render [existing-output-directory]\n";
        return 2;
    }
    try {
        const std::string dir = argc == 2 ? argv[1] : "docs/assets";
        render(dir + "/rust16.png", false);
        render(dir + "/rust16-icon.png", true);
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "render: " << e.what() << '\n';
        return 1;
    }
}
