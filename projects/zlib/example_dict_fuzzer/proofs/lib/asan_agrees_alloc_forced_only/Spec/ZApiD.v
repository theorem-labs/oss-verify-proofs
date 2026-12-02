(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition Z_NEED_DICT : Z := 2.
Definition Z_STREAM_ERROR : Z := -2.
Definition Z_DATA_ERROR : Z := -3.
Definition Z_BUF_ERROR : Z := -5.

Definition ZD_MAX : Z := 102400.

Definition dlevel (p : Z) : Z := let l := p mod 11 - 1 in if (l =? -1) || (l =? 0) || (l =? 1) then 6 else l.
Definition dlevel_arg (p : Z) : Z := let l := p mod 11 - 1 in if (l =? 0) || (l =? 1) then -1 else l.
Definition dwbits_arg (p : Z) : Z := 8 + p mod 8.
Definition dwbits (p : Z) : Z := let w := 8 + p mod 8 in if w =? 8 then 9 else w.
Definition dmem (p : Z) : Z := 1 + p mod 9.
Definition dstrat (p : Z) : Z := p mod 5.
Definition dictlen (p n : Z) : Z := if n <? p then n else p.

Definition zd_dstate : Z := 5968.
Definition zd_dwin (p : Z) : Z := 2 * 2 ^ dwbits p.
Definition zd_dprev (p : Z) : Z := 2 * 2 ^ dwbits p.
Definition zd_dhead (p : Z) : Z := 2 * 2 ^ (dmem p + 7).
Definition zd_dpend (p : Z) : Z := 4 * 2 ^ (dmem p + 6).
Definition zd_isize : Z := 7176.
Definition zd_wsize : Z := 32768.

Record zapiD : Type := mkZapiD {
  DSD : Type;
  ISD : Type;

  dd_init : Z -> DSD;
  dd_setdict : DSD -> list Z -> DSD * Z;
  dd_bound : DSD -> Z -> Z;
  dd_adler : DSD -> Z;
  dd_deflate : list Z -> DSD -> Z -> Z -> DSD * Z * list Z * Z;

  dd_end : DSD -> Z;

  id_init : ISD;
  id_total_out : ISD -> Z;
  id_adler : ISD -> Z;
  id_wants_window : list Z -> ISD -> Z -> bool;
  id_inflate : list Z -> ISD -> Z -> bool -> ISD * Z * list Z * Z;

  id_setdict_asks : ISD -> list Z -> bool;
  id_setdict : ISD -> list Z -> bool -> ISD * Z;
  id_end : ISD -> Z
}.
