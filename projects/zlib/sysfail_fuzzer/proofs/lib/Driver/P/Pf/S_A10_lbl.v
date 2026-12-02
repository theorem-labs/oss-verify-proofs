(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

 
Definition S_DP_ENTRY : Z := (addr! (AddrPS.f_dsl_step + 0x1394)).        
Definition S_DP_RET_WANT : Z := (addr! (AddrPS.f_dsl_step + 0x13a4)).     
Definition S_DP_RET_STAGE : Z := (addr! (AddrPS.f_dsl_step + 0x13e4)).    
Definition S_DP_RET_U16 : Z := (addr! (AddrPS.f_dsl_step + 0x13f0)).      
Definition S_DP_CHOICE : Z := (addr! (AddrPS.f_dsl_step + 0x142c)).       
Definition S_DP_NOBYTE : Z := (addr! (AddrPS.f_dsl_step + 0x2828)).       
Definition S_DP_J : Z := (addr! (AddrPS.f_dsl_step + 0x282c)).            
Definition S_DP_RET_DEFL : Z := (addr! (AddrPS.f_dsl_step + 0x2864)).     
Definition S_DP_SCAN : Z := (addr! (AddrPS.f_dsl_step + 0x287c)).         
Definition S_DP_HIT : Z := (addr! (AddrPS.f_dsl_step + 0x2dfc)).          
Definition S_DP_MISS : Z := (addr! (AddrPS.f_dsl_step + 0x2e00)).         
Definition S_DP_RET_NOTE : Z := (addr! (AddrPS.f_dsl_step + 0x2e3c)).     
Definition S_DP_RET_REPORT : Z := (addr! (AddrPS.f_dsl_step + 0x2e58)).   
Definition S_DP_RET_NOTE2 : Z := (addr! (AddrPS.f_dsl_step + 0x2e78)).    
Definition S_DP_RET_NMSG : Z := (addr! (AddrPS.f_dsl_step + 0x2e84)).     
Definition S_DP_RET_KEEP : Z := (addr! (AddrPS.f_dsl_step + 0x2e98)).     
Definition S_DP_STUB1 : Z := (addr! (AddrPS.f_dsl_step + 0x33d4)).        
Definition S_DP_EXIT : Z := (addr! (AddrPS.f_dsl_step + 0x37a4)).         

 
Definition S_DP_STATICS : Z := AddrPS.d_dsl_alloc_armed.    
Definition S_DP_FLUSHES : Z := AddrPS.d_dsl_step__flushes.  
Definition S_FMT_DP_PUSH : Z := AddrPS.a_dsl_step_76.       
Definition S_DP_NAME : Z := AddrPS.a_dsl_step_77.           
Definition S_FMT_DP_CNT : Z := AddrPS.a_dsl_step_63.        
Definition S_DP_RCTAB : Z := AddrPS.a_dsl_step_78.          

 
Definition S_DP_HN_OFF : Z := 112.     
Definition S_DP_SC_IN : Z := 8192.     
Definition S_DP_K_RAW : Z := 1.        
Definition S_DP_K_ZBUF : Z := 2.       
Definition S_DP_SLOTS_OFF : Z := 192.
