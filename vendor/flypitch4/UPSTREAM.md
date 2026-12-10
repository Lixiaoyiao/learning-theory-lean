# Flypitch4

This directory contains the upstream Lean 4 source at commit
[`ad649f89e9f3107b7e2ea97a58b2eafdfc80b815`](https://github.com/ianklatzco/flypitch/tree/ad649f89e9f3107b7e2ea97a58b2eafdfc80b815/flypitch4),
under the [Apache License 2.0](LICENSE). Original source headers are retained.

The frozen A.4 verification uses Lean and mathlib v4.29.1. `Flypitch4/ToMathlib.lean`
adds `bot_lt_iff_not_le_bot` for that compatibility version. The parent Lake
project supplies the shared toolchain and mathlib pin.
