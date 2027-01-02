(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KillKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
Local Open Scope Z_scope.

Lemma image_shadow {rc:runConstT} F R' (s':PStateA) LA LBL' sp (m m':mem) X' :
 AMalloc_iface.AHEAP AI (ac_L F) R' (psa_m s') (LBa F LA LBL') m' ->
 ZdKillCloseAS.call_X_okLA LA LBL' X' ->
 (forall a,0<=a<2^64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (LBa F LA LBL') sp a ->
  ~X' a -> m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)) ->
 forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
 m' (Mem.wa (shadow_of a))=m (Mem.wa (shadow_of a)) /\
 (wview psegsAUS m (Mem.wa (shadow_of a))<>None -> wview psegsAUS m' (Mem.wa (shadow_of a))<>None).
Proof.
 intros heap valid restricted a inside. assert (a47:0<=a<2^47).
 { destruct inside as (iv & hin & range). pose proof (AMalloc_iface.AI_aci_img AI _ hin).
   pose proof (AMalloc_iface.AI_aci_lo AI _ hin). unfold ABase.AIMG_HI in *;lia. }
 apply restricted.
 - unfold shadow_of,SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations;lia.
 - right;right;right;exists a;split;[right;left;exact inside|symmetry;apply KillKitSA.shad_shadow_of].
 - exact (ZdKillCloseAS.x_not_shadow AI F R' s' LA LBL' m' X' heap valid a a47).
Qed.
