# Cryptographic Timestamp Proof — paper_relativistic-vlasov-maxwell-unbounded (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_relativistic-vlasov-maxwell-unbounded (v4)`
- **Proof Package Generated:** `2026-12-24 17:56:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `392a13d40c82650e16a14cb81457270f539347bed26089368932b389d37899b9`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 17:56:22 UTC** (signed by DigiCert, serial `0x80841C205328562990940E4544225998`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 17:56 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rvm_unbounded_global_v4.pdf` | 921,901 | `ad18498d2336307ea86dd69e20b110407a4d5317fa30e19d2e090e5f2e1f53c7` |
| `rvm_unbounded_global_v4.tex` | 162,619 | `cd3ae4a668609936843327e4c0b8d3cc948038dc98adf49a1b7df6bbde923273` |
| `rvm_unbounded_global_v4_source.zip` | 153,608 | `a63083eece45d157d0fb4fa32668b5178d02126dfb6f0d53db135d1c5df2c79e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `392a13d40c82650e16a14cb81457270f539347bed26089368932b389d37899b9`) at **`2026-12-24 17:56:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rvm_unbounded_global_v4.pdf.tsr` certifies `rvm_unbounded_global_v4.pdf` (SHA-256 `ad18498d2336307ea86dd69e20b110407a4d5317fa30e19d2e090e5f2e1f53c7`) at **`2026-12-24 17:56:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `392a13d40c82650e16a14cb81457270f539347bed26089368932b389d37899b9`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rvm_unbounded_global_v4.pdf.ots` certifies `rvm_unbounded_global_v4.pdf` (SHA-256 `ad18498d2336307ea86dd69e20b110407a4d5317fa30e19d2e090e5f2e1f53c7`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:56 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25608915
- **GitHub:** https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25608915`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_relativistic-vlasov-maxwell-unbounded (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rvm_unbounded_global_v4.pdf` and `rvm_unbounded_global_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
