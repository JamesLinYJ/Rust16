// RGB8 PNG writer for the two project images. A single fixed-code DEFLATE
// block keeps the artwork generator buildable with just a C++17 compiler.
#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace png {
using Byte = std::uint8_t;
using Bytes = std::vector<Byte>;
using U32 = std::uint32_t;

inline void big(Bytes& b, U32 v) {
    for (int i = 24; i >= 0; i -= 8)
        b.push_back(Byte(v >> i));
}

inline void chunk(Bytes& b, const char* tag, const Bytes& data) {
    big(b, U32(data.size()));
    const auto first = b.size();
    b.insert(b.end(), tag, tag + 4);
    b.insert(b.end(), data.begin(), data.end());
    U32 crc = ~0u;
    for (auto i = first; i < b.size(); ++i) {
        crc ^= b[i];
        for (int j = 0; j < 8; ++j)
            crc = (crc >> 1) ^ ((crc & 1) ? 0xedb88320u : 0u);
    }
    big(b, ~crc);
}

class Encoder {
    Bytes data{0x78, 0x01};
    U32 bits = 0;
    unsigned used = 0;

    void put(unsigned v, unsigned count) {
        bits |= v << used;
        used += count;
        while (used >= 8) {
            data.push_back(Byte(bits));
            used -= 8;
            bits >>= 8;
        }
    }

    void code(unsigned value, int width) {
        while (width > 0)
            put((value >> --width) & 1, 1);
    }

    void literal(int n) {
        if (n < 144)
            code(n + 48, 8);
        else if (n < 256)
            code(n + 256, 9);
        else if (n < 280)
            code(n - 256, 7);
        else
            code(n - 88, 8);
    }

    void match(int len, int distance) {
        static constexpr int lengths[] = {3,  4,  5,  6,   7,   8,   9,   10,  11, 13,
                                          15, 17, 19, 23,  27,  31,  35,  43,  51, 59,
                                          67, 83, 99, 115, 131, 163, 195, 227, 258};
        static constexpr int distances[] = {
            1,   2,   3,   4,   5,   7,    9,    13,   17,   25,   33,   49,   65,    97,    129,
            193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577};
        int a = 28, b = 29;
        while (lengths[a] > len)
            --a;
        while (distances[b] > distance)
            --b;
        literal(257 + a);
        if (a >= 8 && a < 28)
            put(len - lengths[a], a / 4 - 1);
        code(b, 5);
        if (b >= 4)
            put(distance - distances[b], b / 2 - 1);
    }

  public:
    Bytes encode(const Bytes& src) {
        put(3, 3); // BFINAL, BTYPE=01
        const int size = int(src.size());
        // Bound the search to the DEFLATE history window. Recent matches
        // are cheaper to encode, so keep the nearest on equal length.
        std::vector<int> last(1 << 16, -1), chain(32768, -1);
        auto hash = [&](int i) {
            const U32 key = (U32(src[i]) << 16) | (U32(src[i + 1]) << 8) | src[i + 2];
            return (key * 2654435761u) >> 16;
        };
        for (int i = 0; i < size;) {
            int prev = i + 2 < size ? last[hash(i)] : -1;
            int len = 0, distance = 0;
            const int limit = std::min(258, size - i);
            for (int n = 0; n < 48 && prev >= 0 && i - prev <= 32768; ++n) {
                if (src[prev + len] == src[i + len]) {
                    int count = 0;
                    while (count < limit && src[prev + count] == src[i + count])
                        ++count;
                    if (count > len) {
                        len = count;
                        distance = i - prev;
                        if (len == limit)
                            break;
                    }
                }
                prev = chain[prev & 32767];
            }
            if (len >= 3)
                match(len, distance);
            else {
                literal(src[i]);
                len = 1;
            }
            const int end = i + len;
            for (; i < end; ++i) {
                if (i + 2 >= size)
                    continue;
                auto& newest = last[hash(i)];
                chain[i & 32767] = newest;
                newest = i;
            }
        }
        literal(256);
        if (used)
            data.push_back(Byte(bits));
        U32 a = 1, b = 0;
        for (Byte c : src) {
            a = (a + c) % 65521;
            b = (b + a) % 65521;
        }
        big(data, (b << 16) | a);
        return data;
    }
};

inline void save(const std::string& path, int w, int h, const Bytes& rgb) {
    if (w <= 0 || h <= 0 || w > 8192 || h > 8192 || rgb.size() != std::size_t(w * h * 3))
        throw std::invalid_argument("Invalid RGB dimensions");
    Bytes raw;
    const int stride = 3 * w;
    raw.reserve(std::size_t(stride + 1) * h);
    for (int y = 0; y < h; ++y) {
        // Select a PNG filter by the sum of absolute signed residuals.
        std::array<int, 5> score{};
        const Byte* row = rgb.data() + stride * y;
        auto delta = [&](int i, int f) {
            const int a = i >= 3 ? row[i - 3] : 0;
            const int b = y > 0 ? row[i - stride] : 0;
            int predictor = 0;
            if (f == 1)
                predictor = a;
            if (f == 2)
                predictor = b;
            if (f == 3)
                predictor = (a + b) / 2;
            if (f == 4) {
                const int c = y > 0 && i >= 3 ? row[i - stride - 3] : 0;
                const int pa = std::abs(b - c), pb = std::abs(a - c);
                const int pc = std::abs(a + b - 2 * c);
                predictor = pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
            }
            return Byte(row[i] - predictor);
        };
        for (int f = 0; f < 5; ++f) {
            for (int i = 0; i < stride; ++i) {
                const int d = delta(i, f);
                score[f] += std::min(d, 256 - d);
            }
        }
        const int mode = int(std::min_element(score.begin(), score.end()) - score.begin());
        raw.push_back(Byte(mode));
        for (int i = 0; i < stride; ++i)
            raw.push_back(delta(i, mode));
    }
    Bytes image{137, 80, 78, 71, 13, 10, 26, 10}, header;
    big(header, U32(w));
    big(header, U32(h));
    header.insert(header.end(), {8, 2, 0, 0, 0});
    chunk(image, "IHDR", header);
    chunk(image, "IDAT", Encoder{}.encode(raw));
    chunk(image, "IEND", {});
    std::ofstream out;
    out.exceptions(std::ios::failbit | std::ios::badbit);
    out.open(path, std::ios::binary);
    out.write(reinterpret_cast<const char*>(image.data()), std::streamsize(image.size()));
    out.close();
}
} // namespace png
