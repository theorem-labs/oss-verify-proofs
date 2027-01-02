(*                      (                                , for       ;         R3.4,    ,    ,    ,    ): PROOF of the UBSan site
                                         (8070b076, statement unchanged; module
   OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.keep_siteO_stmt_r2_proof). The proof is the     library module
                                     (         's DU twin of            's plain               , i.e. of the 11-15 w2
   D17b/DP/Sp/A_keepO.v), in       's GENERIC form (its message         ,       ): for any librep / hp with the 11-15 Section
   laws LR_FRAME LR_VM LR_CLEAR LR_FILE LR_KINDS LR_ZSTRM LR_HP_SOME LR_HP_NONE LR_ARENA LR_BYTES, the two kill contracts
   AM_KILL_DEF / AM_KILL_INF and MALLOC (rmalloc_stmt), keep_siteO_stmt_r2_stmt librep hp holds.       's     theme files
   discharge the laws at the instance; LR_FILE, AM_KILL_* and MALLOC stay premises. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import keep_siteO_stmt_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import A_keepO.   (* LAST *)

(** THE PROOF, generic in librep / hp (A_keepO.keep_siteO after its Section closes) *)
Definition keep_siteO_stmt_r2_proof := @keep_siteO.

Check keep_siteO_stmt_r2_proof.
