#!/bin/sh
# Builds the browser playground's module: one ES module with the WebAssembly inlined.
# Needs Emscripten (brew install emscripten). Output: build-wasm/pairing.mjs
set -eu
cd "$(dirname "$0")/.."
mkdir -p build-wasm
# rules_toml.cpp needs toml++ and c_api.cpp is for native callers; the playground uses neither.
em++ -std=c++20 -O3 -fwasm-exceptions -Iinclude \
  src/checker.cpp src/dp.cpp src/greedy.cpp src/margin.cpp src/model.cpp src/money.cpp \
  src/simplex.cpp src/solver.cpp src/spread.cpp wasm/bindings.cpp \
  -lembind -sMODULARIZE -sEXPORT_ES6 -sSINGLE_FILE -sALLOW_MEMORY_GROWTH \
  -sENVIRONMENT=web,node -o build-wasm/pairing.mjs
ls -l build-wasm/pairing.mjs
