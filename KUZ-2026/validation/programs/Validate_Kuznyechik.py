"""Reconstructed from the validation script supplied inline in the conversation.
Deterministic correctness tests; run using sage -python Validate_Kuznyechik.py.
"""
import random
import hashlib
import time
from pathlib import Path
import Multiproc_cDU_Enhanced_Kuznyechik_R9_validated as kuz


def require(condition, description):
    if not condition:
        raise AssertionError(description)
    print(f"PASS: {description}")


def main():
    start = time.perf_counter()
    rng = random.Random(20261202)
    source = Path(kuz.__file__)
    print("SOURCE:", source)
    print("SHA256:", hashlib.sha256(source.read_bytes()).hexdigest())
    print("\nInitializing tables...")
    kuz.setup_kuznyechik_precomputation_tables()
    require(sorted(kuz.SBOX_INT) == list(range(256)), "S-box is a permutation")
    require(all(kuz.INV_SBOX_INT[kuz.SBOX_INT[x]] == x for x in range(256)), "Inverse S-box")
    require(all(kuz._gf256_mul(a, b) == kuz.GF_MULT_TABLE[a][b] for a in range(256) for b in range(256)), "All 65,536 field products agree")
    for i in range(128):
        block = kuz.int_to_block_128(1 << i)
        reference = kuz.L_transformation(block)
        optimized = kuz.L_transformation_optimized(block)
        if reference != optimized:
            raise AssertionError(f"Linear layer mismatch at basis vector {i}")
        if kuz.L_inverse_transformation_optimized(optimized) != block:
            raise AssertionError(f"Inverse mismatch at basis vector {i}")
    print("PASS: Linear layer on all 128 basis vectors")
    print("PASS: Inverse linear layer on all basis vectors")
    for i in range(100):
        block = kuz.int_to_block_128(rng.getrandbits(128))
        reference = kuz.L_transformation(block)
        optimized = kuz.L_transformation_optimized(block)
        if reference != optimized:
            raise AssertionError(f"Random-block mismatch at test {i}")
        if kuz.L_inverse_transformation_optimized(optimized) != block:
            raise AssertionError(f"Random-block inverse mismatch at test {i}")
    print("PASS: 100 deterministic random-block tests")
    key = int("8899aabbccddeeff0011223344556677fedcba98765432100123456789abcdef", 16)
    kuz.key_expansion_kuznyechik_optimized(key)
    require(len(kuz.EXPANDED_ROUND_KEYS_INT) == 10, "Ten expanded round keys")
    plaintext = list(bytes.fromhex("1122334455667700ffeeddccbbaa9988"))
    expected = bytes.fromhex("7f679d90bebc24305a468d42b9d4edcd")
    ciphertext = bytes(kuz.encrypt_n_rounds_kuznyechik_optimized(plaintext, 9))
    require(ciphertext == expected, "RFC 7801 ciphertext")
    print("Expected:", expected.hex())
    print("Computed:", ciphertext.hex())
    print("\nChecking round-count interface...")
    outputs = [bytes(kuz.encrypt_n_rounds_kuznyechik_optimized(plaintext, r)) for r in range(1, 10)]
    for r, result in enumerate(outputs, 1):
        print(f"Requested rounds {r}: {result.hex()}")
    if len(set(outputs)) == 1:
        print("FAIL: Round-count argument is ignored.")
    else:
        print("Round-count outputs differ. Further verification is required.")
    print(f"\nElapsed time: {time.perf_counter()-start:.2f} seconds")


if __name__ == "__main__":
    main()
