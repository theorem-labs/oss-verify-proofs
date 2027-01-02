(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

 
Definition S_IB_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0xc2c)).         
Definition S_IB_NOBYTE : Z := (addr! (AddrPS.f_dsl_step + 0x2270)).       
Definition S_IB_J : Z := (addr! (AddrPS.f_dsl_step + 0x2274)).            
Definition S_IB_RET_FLAG : Z := (addr! (AddrPS.f_dsl_step + 0x227c)).     
Definition S_IB_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0x22b4)).    
Definition S_IB_RET_MEMSET : Z := (addr! (AddrPS.f_dsl_step + 0x22c8)).   
Definition S_IB_RET_INIT : Z := (addr! (AddrPS.f_dsl_step + 0x230c)).     
Definition S_IB_RET_NOTE0 : Z := (addr! (AddrPS.f_dsl_step + 0x2328)).    
Definition S_IB_OK : Z := (addr! (AddrPS.f_dsl_step + 0x2a20)).           
Definition S_IB_NOPRE : Z := (addr! (AddrPS.f_dsl_step + 0x32dc)).        
Definition S_IB_CALL : Z := (addr! (AddrPS.f_dsl_step + 0x32e4)).         
Definition S_IB_RET_BACK : Z := (addr! (AddrPS.f_dsl_step + 0x330c)).     
Definition S_IB_RET_END : Z := (addr! (AddrPS.f_dsl_step + 0x3318)).      
Definition S_IB_RET_NOTE1 : Z := (addr! (AddrPS.f_dsl_step + 0x333c)).    
Definition S_IB_RET_NOTE2 : Z := (addr! (AddrPS.f_dsl_step + 0x335c)).    
Definition S_IB_STUB1 : Z := (addr! (AddrPS.f_dsl_step + 0x33d4)).        
Definition S_IB_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).         

 
Definition S_FMT_IB_INIT : Z := AddrPS.a_dsl_step_54.    
Definition S_FMT_IB_WB : Z := AddrPS.a_dsl_step_84.      
Definition S_FMT_IB_OUTN : Z := AddrPS.a_dsl_step_85.    
Definition S_IB_VERSION : Z := AddrPS.a_dsl_step_49.     
Definition S_IB_FNV_CELL : Z := AddrPS.a_dsl_step_67.    
Definition S_IB_FA_READY : Z := (addr! (AddrPS.d_dsl_alloc_armed + 4)).    
Definition S_IB_ZALLOC : Z := AddrPS.f_fa_zalloc_hook.   
Definition S_IB_ZFREE : Z := AddrPS.f_fa_zfree_hook.     

 
Definition S_IB_ST_OFF : Z := 112.     
Definition S_IB_CTX_OFF : Z := 64.     
Definition S_IB_SC_IN : Z := 8192.     
Definition S_IB_K_ZBUF : Z := 2.       

Lemma S_IB_bands : S_IB_CTX_OFF + 48 = S_IB_ST_OFF /\ S_IB_ST_OFF + 112 <= 232.
Proof. unfold S_IB_CTX_OFF, S_IB_ST_OFF. lia. Qed.
