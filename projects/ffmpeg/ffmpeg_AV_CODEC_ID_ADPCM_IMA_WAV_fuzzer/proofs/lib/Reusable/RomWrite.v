(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: a write node is robust to a larger read-only backing (write1_rob, write_ch_rob), from the premise lists of YK0i.v's write1_ok_n and write1_ok_inv. *)
From OSSVerify.Common.Reusable Require Export RomWrite.
