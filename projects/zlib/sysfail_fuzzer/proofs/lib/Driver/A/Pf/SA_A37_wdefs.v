(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

Definition SA37_ENTRY : Z := (addr! (AddrAS.f_dsl_step + 0x4f4)).
Definition SA37_RET_HGET : Z := (addr! (AddrAS.f_dsl_step + 0x504)).      
Definition SA37_JOIN : Z := (addr! (AddrAS.f_dsl_step + 0x2bac)).         
Definition SA37_RET_GZB : Z := (addr! (AddrAS.f_dsl_step + 0x2bec)).      
Definition SA37_ERR2 : Z := (addr! (AddrAS.f_dsl_step + 0x2bf8)).         
Definition SA37_RET_GZERR : Z := (addr! (AddrAS.f_dsl_step + 0x2c08)).    
Definition SA37_RET_NOTE : Z := (addr! (AddrAS.f_dsl_step + 0x308c)).     
Definition SA37_TAB : Z := AddrAS.d_dsl_step__sizes.                       
Definition SA37_FMT : Z := AddrAS.d___str__90.
