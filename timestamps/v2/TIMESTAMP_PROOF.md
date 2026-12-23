# Cryptographic Timestamp Proof — paper_relativistic-vlasov-maxwell-unbounded (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_relativistic-vlasov-maxwell-unbounded (v2)`
- **Proof Package Generated:** `2026-12-23 01:55:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `74000671561bee817e3b29f69b067726655f4f840b69d301e57e4674f2c86183`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 01:55:45 UTC** (signed by DigiCert, serial `0xD3E704ED130F0B9B0B5624279F931D13`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981260 at 2026-12-23 02:16:05 UTC** (block hash `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rvm_unbounded_global_v2_frozen.pdf` | 907,118 | `ca09fcd56189c7122bf9b624a5841ed80bf0e78bb2a493ad25b4901419b2174a` |
| `rvm_unbounded_global_v2.tex` | 154,331 | `be01c960b3e034b1ea924bb54f3532594287ed791ca8d929ed3163996b0fd8c9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `74000671561bee817e3b29f69b067726655f4f840b69d301e57e4674f2c86183`) at **`2026-12-23 01:55:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rvm_unbounded_global_v2_frozen.pdf.tsr` certifies `rvm_unbounded_global_v2_frozen.pdf` (SHA-256 `ca09fcd56189c7122bf9b624a5841ed80bf0e78bb2a493ad25b4901419b2174a`) at **`2026-12-23 01:55:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `74000671561bee817e3b29f69b067726655f4f840b69d301e57e4674f2c86183`) — **Confirmed in Bitcoin block #981260 at `2026-12-23 02:16:05 UTC`** (block `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`).
- **OpenTimestamps (`.ots`):** `rvm_unbounded_global_v2_frozen.pdf.ots` certifies `rvm_unbounded_global_v2_frozen.pdf` (SHA-256 `ca09fcd56189c7122bf9b624a5841ed80bf0e78bb2a493ad25b4901419b2174a`) — **Confirmed in Bitcoin block #981260 at `2026-12-23 02:16:05 UTC`** (block `00000000000000000000e0d7807078bbddbc551c1b5f9ab4f5cfcb76d1c66d15`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25548861
- **GitHub:** https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25548861`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rvm_unbounded_global_v2_frozen.pdf` and `rvm_unbounded_global_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
