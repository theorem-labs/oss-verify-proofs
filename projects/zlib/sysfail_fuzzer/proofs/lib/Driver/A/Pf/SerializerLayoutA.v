(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
Import ListNotations.
Open Scope Z_scope.

Definition A_SER : Z := AddrAS.f_dsl_serialize.
Definition A_SER_SMRET : Z := (addr! (AddrAS.f_dsl_serialize + 0x7c)).   
Definition A_SER_JOIN : Z := (addr! (AddrAS.f_dsl_serialize + 0xac)).    

Definition ser_saves (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Definition A_SER_DISP : Z := (addr! (AddrAS.f_dsl_serialize + 0x154)).
Definition ser_shpatA : list cell :=
  map (fun x => C1 (Z_to_bv 8 x)) [-15;-15;-15;-15;-8;-14;-8;-14;-8;-14;-8;-14;-8;-14;-8;-14;-14;-14;-8;-14;-8;-13;-13;-13].
Definition A_SER_BYTES : Z := (addr! (AddrAS.f_dsl_serialize + 0x174)).
Definition A_SER_REL : Z := (addr! (AddrAS.f_dsl_serialize + 0xb30)).
