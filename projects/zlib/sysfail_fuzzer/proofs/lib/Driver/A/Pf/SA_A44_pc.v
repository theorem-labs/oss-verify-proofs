(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

Definition SA44_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0xa70)).
Definition SA44_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0xa80)).
Definition SA44_RET_STAGE : Z := (addr! (AddrAS.f_dsl_step + 0xa9c)).
Definition SA44_RET_FLAG : Z := (addr! (AddrAS.f_dsl_step + 0xaa8)).
Definition SA44_RET_GZW : Z := (addr! (AddrAS.f_dsl_step + 0xad8)).
Definition SA44_ERR2 : Z := (addr! (AddrAS.f_dsl_step + 0xae4)).
Definition SA44_RET_GZERR : Z := (addr! (AddrAS.f_dsl_step + 0xaf4)).
Definition SA44_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0xb1c)).
Definition SA44_SCIO : Z := AddrAS.d_sc_io.
Definition SA44_FMT : Z := AddrAS.d___str__99.
