set(PROTOCOL "flooding" CACHE STRING "Rust protocol to run")
set(PROTOCOLS
    hello flooding echo aodv consensus leader-election two-phase-commit
    coap-confirmable trickle tag-aggregation g-counter spray-and-wait
    paged-dissemination ctp-collection distributed-snapshot stabilizing-ring push-sum
    ftsp-sync sixp-schedule orw-forwarding beacon-etx bcp-collection
)
if(NOT PROTOCOL IN_LIST PROTOCOLS)
    message(FATAL_ERROR "Unknown PROTOCOL '${PROTOCOL}'. Choose from ${PROTOCOLS}")
endif()

set(WISIM_CHANNEL "1" CACHE STRING "ESP-NOW channel (1-13)")
set(WISIM_RSSI_THRESHOLD "0" CACHE STRING "RSSI cutoff in dBm (0 disables it)")
if(NOT WISIM_CHANNEL MATCHES "^([1-9]|1[0-3])$")
    message(FATAL_ERROR "WISIM_CHANNEL must be an integer from 1 to 13")
endif()
if(NOT WISIM_RSSI_THRESHOLD MATCHES "^(0|-[1-9][0-9]*)$" OR WISIM_RSSI_THRESHOLD LESS -128)
    message(FATAL_ERROR "WISIM_RSSI_THRESHOLD must be an integer from -128 to 0")
endif()

idf_component_register(SRCS "bridge.c" REQUIRES wisim esp_hw_support)
target_compile_definitions(${COMPONENT_LIB} PRIVATE
    WISIM_CHANNEL=${WISIM_CHANNEL} WISIM_RSSI_THRESHOLD=${WISIM_RSSI_THRESHOLD})

get_filename_component(RUST_ROOT "${CMAKE_CURRENT_LIST_DIR}/../../.." ABSOLUTE)
find_program(CARGO NAMES cargo)
if(NOT CARGO)
    message(FATAL_ERROR "cargo is required to build the Rust firmware")
endif()
set(RUST_TARGET riscv32imc-unknown-none-elf)
set(CARGO_DIR "${CMAKE_BINARY_DIR}/cargo")
set(RUST_ARCHIVE "${CARGO_DIR}/${RUST_TARGET}/release/libespnow_firmware.a")

# Let Cargo check its own dependencies every build, including protocol selection.
add_custom_target(espnow_rust_build
    COMMAND "${CMAKE_COMMAND}" -E env "ESPNOW_PROTOCOL=${PROTOCOL}"
        "${CARGO}" build --locked --release -p espnow-firmware
        --target "${RUST_TARGET}" --target-dir "${CARGO_DIR}"
    BYPRODUCTS "${RUST_ARCHIVE}"
    WORKING_DIRECTORY "${RUST_ROOT}"
    VERBATIM
)
add_prebuilt_library(espnow_rust "${RUST_ARCHIVE}" PRIV_REQUIRES wisim esp_hw_support)
add_dependencies(espnow_rust espnow_rust_build)
add_dependencies(${COMPONENT_LIB} espnow_rust_build)
target_link_libraries(${COMPONENT_LIB} PRIVATE espnow_rust)
