#!/usr/bin/env python3
"""Stage 2: deterministic round-count and input-whitening validation.

Run alongside the historical source with SageMath:
    sage -python Validate_Kuz_Rounds.py

No differential sampling or statistical inference is performed.
"""
import hashlib
import random
import time
from pathlib import Path

import Multiproc_cDU_Enhanced_Kuznyechik_R9_validated as kuz

RFC_KEY = int('8899aabbccddeeff0011223344556677'
              'fedcba98765432100123456789abcdef', 16)
RFC_PT = bytes.fromhex('1122334455667700ffeeddccbbaa9988')
RFC_CT = bytes.fromhex('7f679d90bebc24305a468d42b9d4edcd')
EXPECTED_HASH = '96c1cc2280a88c9e8697be3bb3fbf4a80febc9e37e92d604b9304842658a9330'


def require(condition, description):
    if not condition:
        raise AssertionError(description)


def xor_block(a, b):
    require(len(a) == len(b) == 16, 'Expected 16-byte blocks')
    return bytes(x ^ y for x, y in zip(a, b))


def encrypt_standard(block, rounds, keys):
    """Standard round prefix, including the key addition after its last LS."""
    if not isinstance(rounds, int) or not 1 <= rounds <= 9:
        raise ValueError('rounds must be an integer in 1..9')
    state = xor_block(block, keys[0])
    for i in range(1, rounds + 1):
        state = bytes(kuz.SBOX_INT[x] for x in state)
        state = bytes(kuz.L_transformation_optimized(state))
        state = xor_block(state, keys[i])
    return state


def reference_prefixes(block, keys, whitening=True):
    """Independent slow-L reference; returns each of nine round outputs."""
    state = xor_block(block, keys[0]) if whitening else bytes(block)
    outputs = []
    for i in range(1, 10):
        state = bytes(kuz.L_transformation([kuz.SBOX_INT[x] for x in state]))
        state = xor_block(state, keys[i])
        outputs.append(state)
    return outputs


def main():
    start = time.perf_counter()
    source = Path(kuz.__file__)
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    print('SOURCE:', source)
    print('SHA256:', digest)
    require(digest == EXPECTED_HASH, 'Historical source fingerprint changed')
    kuz.setup_kuznyechik_precomputation_tables()
    kuz.key_expansion_kuznyechik_optimized(RFC_KEY)
    require(kuz.validate_implementation(), 'Historical RFC validation failed')
    keys = tuple(bytes(k) for k in kuz.EXPANDED_ROUND_KEYS_INT)
    require(encrypt_standard(RFC_PT, 9, keys) == RFC_CT, 'RFC ciphertext')
    print('PASS: new round-prefix routine matches RFC ciphertext')
    prefixes = reference_prefixes(RFC_PT, keys)
    for r, expected in enumerate(prefixes, 1):
        computed = encrypt_standard(RFC_PT, r, keys)
        require(computed == expected, f'RFC input, prefix {r}')
        print(f'PASS: round {r}: {computed.hex()}')
    require(len(set(prefixes)) == 9, 'RFC round prefixes unexpectedly coincide')
    for invalid in (0, -1, 10, 1.5):
        try:
            encrypt_standard(RFC_PT, invalid, keys)
        except ValueError:
            pass
        else:
            raise AssertionError(f'Accepted invalid round count {invalid}')
    print('PASS: invalid round counts rejected')
    rng = random.Random(20261202)
    comparisons = 0
    translations = 0
    for key in (RFC_KEY, rng.getrandbits(256), rng.getrandbits(256)):
        kuz.key_expansion_kuznyechik_optimized(key)
        keys = tuple(bytes(k) for k in kuz.EXPANDED_ROUND_KEYS_INT)
        blocks = [bytes(16), bytes([255])*16, RFC_PT]
        blocks += [rng.getrandbits(128).to_bytes(16, 'big') for _ in range(9)]
        for block in blocks:
            standard = reference_prefixes(block, keys)
            core = reference_prefixes(block, keys, whitening=False)
            for r in range(1, 10):
                require(encrypt_standard(block, r, keys) == standard[r-1],
                        f'Slow/fast prefix mismatch at round {r}')
                comparisons += 1
                require(encrypt_standard(xor_block(block, keys[0]), r, keys) == core[r-1],
                        f'Input translation mismatch at round {r}')
                translations += 1
    print(f'PASS: {comparisons} slow/fast prefix comparisons')
    print(f'PASS: {translations} known-whitening translation comparisons')
    print('ALL ROUND AND WHITENING VALIDATION TESTS PASSED')
    print(f'Elapsed time: {time.perf_counter()-start:.3f} seconds')


if __name__ == '__main__':
    main()
