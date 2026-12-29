#ifndef CSPRNG_H
#define CSPRNG_H
#include <stdint.h>
int csprng_init(void);
void csprng_close(void);
int csprng_bytes(void *buffer, unsigned long length);
int csprng_u32(uint32_t *value);
int csprng_bounded(uint32_t bound, uint32_t *value);
uint32_t csprng_u32_or_die(void);
uint32_t csprng_bounded_or_die(uint32_t bound);
#endif
