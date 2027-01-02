(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

Definition SA37_ENTRY := (addr! (AddrAUS.f_dsl_step + 0x4f0)).
Definition SA37_RET_HGET := (addr! (AddrAUS.f_dsl_step + 0x500)).
Definition SA37_RET_BYTE := (addr! (AddrAUS.f_dsl_step + 0x50c)).
Definition SA37_LOAD := (addr! (AddrAUS.f_dsl_step + 0x564)).
Definition SA37_RET_GZB := (addr! (AddrAUS.f_dsl_step + 0x588)).
Definition SA37_ERR2 := (addr! (AddrAUS.f_dsl_step + 0x5a0)).
Definition SA37_RET_GZERR := (addr! (AddrAUS.f_dsl_step + 0x5b0)).
Definition SA37_RET_NOTE := (addr! (AddrAUS.f_dsl_step + 0x339c)).
Definition SA37_TAB : Z := AddrAUS.d_dsl_step__sizes.
Definition SA37_FMT : Z := AddrAUS.d___str__91.
