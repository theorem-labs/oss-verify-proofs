(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Open Scope Z_scope.

Definition GZUA_FRAME : Z := 192.
Definition GZUA_ENTRY : Z := AddrAS.f_gzungetc.
Definition GZUA_LOOKT : Z := (addr! (AddrAS.f_gzungetc + 0x3c)).        
Definition GZUA_CALL_LOOK : Z := (addr! (AddrAS.f_gzungetc + 0xac)).    
Definition GZUA_RET_LOOK : Z := (addr! (AddrAS.f_gzungetc + 0xb0)).     
Definition GZUA_ERRCLR : Z := (addr! (AddrAS.f_gzungetc + 0x110)).      
Definition GZUA_CALL_ERR0 : Z := (addr! (AddrAS.f_gzungetc + 0x138)).   
Definition GZUA_SEEKT : Z := (addr! (AddrAS.f_gzungetc + 0x13c)).       
Definition GZUA_SKIP_SETUP : Z := (addr! (AddrAS.f_gzungetc + 0x158)).  
Definition GZUA_SKIP_HEAD : Z := (addr! (AddrAS.f_gzungetc + 0x1cc)).   
Definition GZUA_SKIP_BODY : Z := (addr! (AddrAS.f_gzungetc + 0x1d0)).   
Definition GZUA_CALL_FETCH : Z := (addr! (AddrAS.f_gzungetc + 0x270)).  
Definition GZUA_RET_FETCH : Z := (addr! (AddrAS.f_gzungetc + 0x274)).   
Definition GZUA_NOSEEK : Z := (addr! (AddrAS.f_gzungetc + 0x2dc)).      
Definition GZUA_SKIP_EOF : Z := (addr! (AddrAS.f_gzungetc + 0x2e8)).    
Definition GZUA_CALL_ERRBUF : Z := (addr! (AddrAS.f_gzungetc + 0x330)).  
Definition GZUA_RET_ERRBUF : Z := (addr! (AddrAS.f_gzungetc + 0x334)).   
Definition GZUA_SKIP_DONE : Z := (addr! (AddrAS.f_gzungetc + 0x35c)).   
Definition GZUA_MAIN : Z := (addr! (AddrAS.f_gzungetc + 0x36c)).        
Definition GZUA_NOROOM : Z := (addr! (AddrAS.f_gzungetc + 0x3a8)).      
Definition GZUA_CALL_ERRROOM : Z := (addr! (AddrAS.f_gzungetc + 0x3d4)).  
Definition GZUA_RET_ERRROOM : Z := (addr! (AddrAS.f_gzungetc + 0x3d8)).   
Definition GZUA_FAIL : Z := (addr! (AddrAS.f_gzungetc + 0x3e0)).        
Definition GZUA_EPI : Z := (addr! (AddrAS.f_gzungetc + 0x3e4)).         
Definition GZUA_EMPTY : Z := (addr! (AddrAS.f_gzungetc + 0x420)).       
Definition GZUA_ROOM : Z := (addr! (AddrAS.f_gzungetc + 0x4e0)).        
Definition GZUA_SLIDE_HEAD : Z := (addr! (AddrAS.f_gzungetc + 0x544)).  
Definition GZUA_SLIDE_DONE : Z := (addr! (AddrAS.f_gzungetc + 0x5bc)).  
Definition GZUA_INS : Z := (addr! (AddrAS.f_gzungetc + 0x5c8)).         
Definition GZUA_RETC : Z := (addr! (AddrAS.f_gzungetc + 0x638)).
