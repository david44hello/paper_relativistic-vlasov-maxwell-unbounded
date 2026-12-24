# Cryptographic Timestamp Proof — paper_relativistic-vlasov-maxwell-unbounded (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_relativistic-vlasov-maxwell-unbounded (v3)`
- **Proof Package Generated:** `2026-12-23 22:20:20 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3328f24e688e49d449ee4d8b5386fe0b302505cba48ba1841ad6d32dc68f921a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:20:18 UTC** (signed by DigiCert, serial `0x20AC20C2F06A95A56CEB74F2E0BF9D8D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981359 at 2026-12-23 23:27:11 UTC** (block hash `000000000000000000013ff9104d6d3d62bdad9e7420d5fb944ae2939bc87a40`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rvm_unbounded_global_v3.pdf` | 919,676 | `bf4b1d5f77ed4ae2e13700777e44c0efe767c0cce1d9c09714e96f0071275524` |
| `rvm_unbounded_global_v3.tex` | 161,590 | `4da5777a358d6eac59b51289bde36e7969677efeffda369712aa718f18b5a13e` |
| `rvm_unbounded_global_v3_source.zip` | 152,973 | `205fc445a1cf461bd0f5814f900a5a545fef51c6008ceebff7fce7e28b346457` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3328f24e688e49d449ee4d8b5386fe0b302505cba48ba1841ad6d32dc68f921a`) at **`2026-12-23 22:20:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rvm_unbounded_global_v3.pdf.tsr` certifies `rvm_unbounded_global_v3.pdf` (SHA-256 `bf4b1d5f77ed4ae2e13700777e44c0efe767c0cce1d9c09714e96f0071275524`) at **`2026-12-23 22:20:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3328f24e688e49d449ee4d8b5386fe0b302505cba48ba1841ad6d32dc68f921a`) — **Confirmed in Bitcoin block #981359 at `2026-12-23 23:27:11 UTC`** (block `000000000000000000013ff9104d6d3d62bdad9e7420d5fb944ae2939bc87a40`).
- **OpenTimestamps (`.ots`):** `rvm_unbounded_global_v3.pdf.ots` certifies `rvm_unbounded_global_v3.pdf` (SHA-256 `bf4b1d5f77ed4ae2e13700777e44c0efe767c0cce1d9c09714e96f0071275524`) — **Confirmed in Bitcoin block #981359 at `2026-12-23 23:27:11 UTC`** (block `000000000000000000013ff9104d6d3d62bdad9e7420d5fb944ae2939bc87a40`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582467
- **GitHub:** https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582467`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_relativistic-vlasov-maxwell-unbounded (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rvm_unbounded_global_v3.pdf` and `rvm_unbounded_global_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
