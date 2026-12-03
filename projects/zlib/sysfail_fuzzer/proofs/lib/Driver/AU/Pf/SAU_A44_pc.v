(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

Definition SA44_ENTRY : Z := (addr! (AddrAUS.f_dsl_step + 0x9e0)).
Definition SA44_RET_HGET : Z := (addr! (AddrAUS.f_dsl_step + 0x9f0)).
Definition SA44_RET_STAGE : Z := (addr! (AddrAUS.f_dsl_step + 0xa0c)).
Definition SA44_RET_FLAG : Z := (addr! (AddrAUS.f_dsl_step + 0xa18)).
Definition SA44_RET_GZW : Z := (addr! (AddrAUS.f_dsl_step + 0xa48)).
Definition SA44_ERR2 : Z := (addr! (AddrAUS.f_dsl_step + 0xa54)).
Definition SA44_RET_GZERR : Z := (addr! (AddrAUS.f_dsl_step + 0xa64)).
Definition SA44_RET_NOTE : Z := (addr! (AddrAUS.f_dsl_step + 0xa8c)).
Definition SA44_SCIO : Z := AddrAUS.d_sc_io.
Definition SA44_FMT : Z := AddrAUS.d___str__100.
