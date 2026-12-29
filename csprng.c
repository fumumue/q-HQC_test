#include "csprng.h"
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
static int csprng_fd = -1;
int csprng_init(void)
{
    if (csprng_fd >= 0) return 0;
    csprng_fd = open("/dev/urandom", O_RDONLY);
    return csprng_fd >= 0 ? 0 : -1;
}
void csprng_close(void)
{
    if (csprng_fd >= 0) { (void)close(csprng_fd); csprng_fd = -1; }
}
int csprng_bytes(void *buffer, unsigned long length)
{
    unsigned char *p = (unsigned char *)buffer;
    if (csprng_fd < 0 || (buffer == NULL && length != 0)) { errno = EINVAL; return -1; }
    while (length != 0) {
        ssize_t n = read(csprng_fd, p, (size_t)length);
        if (n < 0) { if (errno == EINTR) continue; return -1; }
        if (n == 0) { errno = EIO; return -1; }
        p += (size_t)n;
        length -= (unsigned long)n;
    }
    return 0;
}
int csprng_u32(uint32_t *value)
{
    if (value == NULL) { errno = EINVAL; return -1; }
    return csprng_bytes(value, (unsigned long)sizeof(*value));
}
int csprng_bounded(uint32_t bound, uint32_t *value)
{
    uint32_t x, threshold;
    if (bound == 0 || value == NULL) { errno = EINVAL; return -1; }
    threshold = (uint32_t)(0U - bound) % bound;
    do { if (csprng_u32(&x) != 0) return -1; } while (x < threshold);
    *value = x % bound;
    return 0;
}
uint32_t csprng_u32_or_die(void)
{
    uint32_t value;
    if (csprng_u32(&value) != 0) { perror("CSPRNG"); exit(EXIT_FAILURE); }
    return value;
}
uint32_t csprng_bounded_or_die(uint32_t bound)
{
    uint32_t value;
    if (csprng_bounded(bound, &value) != 0) { perror("CSPRNG bounded"); exit(EXIT_FAILURE); }
    return value;
}
