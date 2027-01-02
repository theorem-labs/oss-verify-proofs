(*                           r2 SITE CONSTANTS of the stage_bytes family (RULING R3; module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.stage_consts_r2 by    ). 11-15                                      
   (P_STAGE_BYTES, STAGE_DEPTHP) and D17b/DP/Sp/A_stageO.v:58 (scr_cap). ONE copy, imported by both the r2 machine walk
   D17b/DP/Tr2/Sp/P_stage.v (           ) and the site statement stage_siteP_stmt_r2 (      ), so the walk needs neither
   PA_model nor ArmKitP. r2 plain pin                       stage_bytes keeps its 48-byte frame and dsl_take its 32
   (dsl_hget, dsl_u16, memcpy are leaves), so STAGE_DEPTHP = 80 as in 11-15. Definitions only. *)
From Stdlib Require Import ZArith NArith.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
Open Scope Z_scope.

Definition P_STAGE_BYTES : Z := AddrP.f_stage_bytes.
Definition STAGE_DEPTHP : Z := 80.          (** own frame 48 + dsl_take's 32 (dsl_hget, dsl_u16, memcpy: leaves) *)

(** the three scratch buffers by index: capacity (the model's [cap] argument of stageD) *)
Definition scr_cap (i : nat) : N := match i with O => SC_IN | 1%nat => SC_OUT | _ => SC_DICT end.
