# Cryptographic Timestamp Proof — paper_relativistic-vlasov-maxwell-unbounded (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_relativistic-vlasov-maxwell-unbounded (v5)`
- **Proof Package Generated:** `2026-12-26 17:30:51 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `966ca59ff27b04f9924724b97b13194dc67ffdbfb4c87e25e3ece38198973410`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 17:30:45 UTC** (signed by DigiCert, serial `0xC10DF5F2B32503EA79050E39C04EAAF3`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 17:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rvm_unbounded_global_v5.pdf` | 956,566 | `f6543518047998784482b06efd8f69cf4941c88304954a7d67ae656d81d18cdc` |
| `rvm_unbounded_global_v5.tex` | 165,198 | `9d48e219896acafc1b1599eb3b3cb2f7ea8a6aea8652924723d3b2fcd477a54f` |
| `rvm_unbounded_global_v5_source.zip` | 154,519 | `573f04a5f19abe7a848dc0961ce8b10814c0ecf4797c108bbb2f3a0fd301fab1` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `966ca59ff27b04f9924724b97b13194dc67ffdbfb4c87e25e3ece38198973410`) at **`2026-12-26 17:30:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rvm_unbounded_global_v5.pdf.tsr` certifies `rvm_unbounded_global_v5.pdf` (SHA-256 `f6543518047998784482b06efd8f69cf4941c88304954a7d67ae656d81d18cdc`) at **`2026-12-26 17:30:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `966ca59ff27b04f9924724b97b13194dc67ffdbfb4c87e25e3ece38198973410`) — **Pending Bitcoin confirmation — submitted 2026-12-26 17:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rvm_unbounded_global_v5.pdf.ots` certifies `rvm_unbounded_global_v5.pdf` (SHA-256 `f6543518047998784482b06efd8f69cf4941c88304954a7d67ae656d81d18cdc`) — **Pending Bitcoin confirmation — submitted 2026-12-26 17:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25662686
- **GitHub:** https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25662686`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_relativistic-vlasov-maxwell-unbounded`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_relativistic-vlasov-maxwell-unbounded (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rvm_unbounded_global_v5.pdf` and `rvm_unbounded_global_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
