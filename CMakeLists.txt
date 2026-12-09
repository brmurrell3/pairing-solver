cmake_minimum_required(VERSION 3.24)
project(pairing_solver VERSION 1.3.0 LANGUAGES C CXX)

set(CMAKE_CXX_STANDARD 20)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
  set(CMAKE_BUILD_TYPE Release)
endif()

option(PAIRING_WARNINGS_AS_ERRORS "Fail the build on compiler warnings (CI sets this)" OFF)
set(PAIRING_WARNINGS -Wall -Wextra -Wpedantic)
if(PAIRING_WARNINGS_AS_ERRORS)
  list(APPEND PAIRING_WARNINGS -Werror)
endif()

# toml++ reads rule files (src/rules_toml.cpp) and the fixtures; nothing else needs it. Off
# gives a library with no dependencies (parse_rules and load_rules are then left out) and
# skips the tests, which read fixtures.
option(PAIRING_ENABLE_TOML "Rule files and tests through toml++" ON)
if(PAIRING_ENABLE_TOML)
  # Installed locally (Homebrew: tomlplusplus 3.4.0); nothing is fetched.
  find_package(tomlplusplus 3.4 REQUIRED)
endif()

add_library(pairing
  src/money.cpp
  src/model.cpp
  src/margin.cpp
  src/spread.cpp
  src/simplex.cpp
  src/solver.cpp
  src/checker.cpp
  src/greedy.cpp
  src/dp.cpp
  src/c_api.cpp
)
target_include_directories(pairing PUBLIC include)
target_compile_options(pairing PRIVATE ${PAIRING_WARNINGS})
set_target_properties(pairing PROPERTIES POSITION_INDEPENDENT_CODE ON)
if(PAIRING_ENABLE_TOML)
  target_sources(pairing PRIVATE src/rules_toml.cpp)
  target_link_libraries(pairing PRIVATE tomlplusplus::tomlplusplus)
  target_compile_definitions(pairing PRIVATE PAIRING_HAS_TOML)
endif()

# The C interface (include/pairing/c_api.h) as a shared library, for ctypes and other FFIs.
add_library(pairing_c SHARED src/c_api.cpp)
target_link_libraries(pairing_c PRIVATE pairing)
target_include_directories(pairing_c PUBLIC include)
target_compile_options(pairing_c PRIVATE ${PAIRING_WARNINGS})
if(PAIRING_ENABLE_TOML)
  target_link_libraries(pairing_c PRIVATE tomlplusplus::tomlplusplus)
  target_compile_definitions(pairing_c PRIVATE PAIRING_HAS_TOML)
endif()

enable_testing()

if(PAIRING_ENABLE_TOML)
  add_executable(pairing_tests
    tests/main.cpp
    tests/unit.cpp
    tests/fixtures.cpp
    tests/solver.cpp
    tests/exhaustive.cpp
  )
  target_link_libraries(pairing_tests PRIVATE pairing tomlplusplus::tomlplusplus)
  target_compile_definitions(pairing_tests PRIVATE PAIRING_DATA_DIR="${CMAKE_SOURCE_DIR}/data")
  target_compile_options(pairing_tests PRIVATE ${PAIRING_WARNINGS})

  add_test(NAME unit COMMAND pairing_tests unit)
  add_test(NAME cboe_manual
    COMMAND pairing_tests fixture ${CMAKE_SOURCE_DIR}/data/fixtures/cboe_manual.toml)
  add_test(NAME cboe_manual_samples
    COMMAND pairing_tests fixture ${CMAKE_SOURCE_DIR}/data/fixtures/cboe_manual_samples.toml)
  add_test(NAME solver COMMAND pairing_tests solver)
  add_test(NAME exhaustive COMMAND pairing_tests exhaustive 1000)
endif()

# Compiled as C11, so the header stays C.
add_executable(pairing_c_api_test tests/c_api_test.c)
set_target_properties(pairing_c_api_test PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON C_EXTENSIONS OFF)
target_link_libraries(pairing_c_api_test PRIVATE pairing_c)
target_compile_options(pairing_c_api_test PRIVATE ${PAIRING_WARNINGS})
add_test(NAME c_api COMMAND pairing_c_api_test)

# The ctypes wrapper (python/pairing_solver) over the shared library. Not in a sanitizer
# build: an uninstrumented Python cannot load the instrumented library.
find_package(Python3 3.9 COMPONENTS Interpreter)
if(Python3_FOUND AND NOT CMAKE_CXX_FLAGS MATCHES "sanitize")
  add_test(NAME python COMMAND Python3::Interpreter ${CMAKE_SOURCE_DIR}/tests/test_python.py)
  set_tests_properties(python PROPERTIES ENVIRONMENT "PAIRING_LIB=$<TARGET_FILE:pairing_c>")
endif()

# Phase 3 benchmarks: build/pairing_bench > docs/benchmarks.md regenerates every table.
add_executable(pairing_bench bench/bench.cpp)
target_include_directories(pairing_bench PRIVATE tests)
target_link_libraries(pairing_bench PRIVATE pairing)
target_compile_options(pairing_bench PRIVATE ${PAIRING_WARNINGS})

# HiGHS is a test-only oracle (spec §3.4): linked into this test binary, never into the library.
find_package(highs 1.16 CONFIG)
if(highs_FOUND)
  add_executable(pairing_highs_tests tests/highs.cpp)
  target_link_libraries(pairing_highs_tests PRIVATE pairing highs::highs)
  target_link_libraries(pairing_bench PRIVATE highs::highs)
  target_compile_definitions(pairing_bench PRIVATE PAIRING_BENCH_HIGHS)
  target_compile_options(pairing_highs_tests PRIVATE ${PAIRING_WARNINGS})
  # Phase 2 criteria (docs/plan.md): 1,000 portfolios of up to 40 series within 1% of HiGHS,
  # and five large ones of 50 to 200 series within 1% and 30 s each. HiGHS is slow on two of
  # the large ones (about 170 s), so that test takes about six minutes.
  add_test(NAME highs COMMAND pairing_highs_tests 1000 40)
  add_test(NAME highs_large COMMAND pairing_highs_tests large)
  set_tests_properties(highs_large PROPERTIES TIMEOUT 900)
else()
  message(STATUS "HiGHS not found: the differential test against it is skipped")
endif()
