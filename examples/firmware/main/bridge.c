#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "node_table.h"
#include "wisim.h"

void rust_firmware_start(uint8_t channel, int8_t rssi_threshold);

void app_main(void)
{
    rust_firmware_start(WISIM_CHANNEL, WISIM_RSSI_THRESHOLD);
}

size_t wisim_rust_peers(uint8_t *out, size_t cap)
{
    static const uint8_t zero_mac[6] = {0};
    const char self = wisim_self();
    size_t count = 0;
    for (size_t i = 0; i < WISIM_PEERS_COUNT && count < cap; ++i) {
        const wisim_peer_t *peer = &WISIM_PEERS[i];
        if (peer->nid != self && memcmp(peer->mac, zero_mac, sizeof(zero_mac)) != 0) {
            out[count++] = (uint8_t)peer->nid;
        }
    }
    return count;
}

void wisim_rust_log(const uint8_t *bytes, size_t len)
{
    wisim_log("%.*s", (int)len, (const char *)bytes);
}
