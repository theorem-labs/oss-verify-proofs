(*                              PROOF of the DU site u8_pre_ofA_r2 (                                         ;        R3.4),
   from       's DU frame layer: D17b/DU/Tr2/Sp/PA_lib.u8_pre_ofA (             for       , published
                                                     md5                                 ), whose statement is the site's word
   for word. Tree path D17b/DU/Tr2/Sites/u8_pre_ofA_r2_proof.v. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import u8_pre_ofA_r2.   (* LAST *)

Theorem u8_pre_ofA_r2_proof {rc : runConstT} : forall (hp : option DslZlib.zobj -> BinNums.Z -> Prop), u8_pre_ofA_r2_stmt hp.
Proof. intros hp. unfold u8_pre_ofA_r2_stmt. exact (PA_lib.u8_pre_ofA hp). Qed.
