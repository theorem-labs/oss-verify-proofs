(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

 
Definition SU_IB_ENTRY : Z := (addr! (AddrUS.f_dsl_step + 0xe88)).         
Definition SU_IB_RET_U8 : Z := (addr! (AddrUS.f_dsl_step + 0xe90)).        
Definition SU_IB_RET_FLAG : Z := (addr! (AddrUS.f_dsl_step + 0xe9c)).      
Definition SU_IB_SCR2 : Z := (addr! (AddrUS.f_dsl_step + 0xeb8)).          
Definition SU_IB_SCR3 : Z := (addr! (AddrUS.f_dsl_step + 0xec4)).          
Definition SU_IB_RET_STAGE : Z := (addr! (AddrUS.f_dsl_step + 0xedc)).     
Definition SU_IB_RET_MEMSET : Z := (addr! (AddrUS.f_dsl_step + 0xef0)).    
Definition SU_IB_RET_INIT : Z := (addr! (AddrUS.f_dsl_step + 0xf34)).      
Definition SU_IB_FAIL : Z := (addr! (AddrUS.f_dsl_step + 0xf3c)).          
Definition SU_IB_RET_NOTE0 : Z := (addr! (AddrUS.f_dsl_step + 0xf54)).     
Definition SU_IB_OK : Z := (addr! (AddrUS.f_dsl_step + 0x29bc)).           
Definition SU_IB_NOPRE : Z := (addr! (AddrUS.f_dsl_step + 0x2e70)).        
Definition SU_IB_CALL : Z := (addr! (AddrUS.f_dsl_step + 0x2e78)).         
Definition SU_IB_RET_BACK : Z := (addr! (AddrUS.f_dsl_step + 0x2ea0)).     
Definition SU_IB_RET_END : Z := (addr! (AddrUS.f_dsl_step + 0x2eac)).      
Definition SU_IB_RET_NOTE1 : Z := (addr! (AddrUS.f_dsl_step + 0x2ed0)).    
Definition SU_IB_RET_NOTE2 : Z := (addr! (AddrUS.f_dsl_step + 0x2ef0)).    
Definition SU_IB_TAIL : Z := (addr! (AddrUS.f_dsl_step + 0x2ef4)).         
Definition SU_IB_STUB1 : Z := (addr! (AddrUS.f_dsl_step + 0x2c58)).        
Definition SU_IB_EXIT : Z := (addr! (AddrUS.f_dsl_step + 0x2d90)).         

 
Definition SU_FMT_IB_INIT : Z := AddrUS.a_dsl_step_28.    
Definition SU_FMT_IB_WB : Z := AddrUS.a_dsl_step_81.      
Definition SU_FMT_IB_OUTN : Z := AddrUS.a_dsl_step_82.    
Definition SU_IB_VERSION : Z := AddrUS.a_dsl_step_27.     
Definition SU_IB_FNV_CELL : Z := AddrUS.a_dsl_step_72.    
Definition SU_IB_FA_READY : Z := (addr! (AddrUS.d_dsl_alloc_armed + 4)).    
Definition SU_IB_ZALLOC : Z := AddrUS.f_fa_zalloc_hook.   
Definition SU_IB_ZFREE : Z := AddrUS.f_fa_zfree_hook.     

 
Definition SU_IB_ST_OFF : Z := 128.    
Definition SU_IB_CTX_OFF : Z := 80.    
Definition SU_IB_SC_IN : Z := 8192.    
Definition SU_IB_K_ZBUF : Z := 2.      

Lemma SU_IB_bands : SU_IB_CTX_OFF + 48 = SU_IB_ST_OFF /\ SU_IB_ST_OFF + 112 <= 248.
Proof. unfold SU_IB_CTX_OFF, SU_IB_ST_OFF. lia. Qed.
