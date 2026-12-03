(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateDictionaryRegionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP A_hsiteS KillKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require InflateBlockKeepA.
From Stdlib Require Import Permutation.
Import ListNotations.
Local Open Scope Z_scope.
Section Geometry.
Context {rc:runConstT}.
Variables (F:actxA) (RNG RNG':footprint) (s s':PStateA) (m m':mem) (LA LBL:list (aptrA*Z*Z)) (d:DS)
 (pv sp:Z) (NL:list (aptrA*Z*Z)) (owned:list N) (bi:aptrA*Z*Z).
Let CI:=AMalloc_iface.aci AI.
Let LBL':=NL++LBL.
Let X a:=fp_strmA pv a \/ fp_blksA (bmapA (d_blocks d) LBL) owned a.
Let client a:=AMalloc_iface.aclient_addr CI (LBa F LA LBL) sp a.
Let hook:=A_hookStmt.hook_XA.
Let fresh a:=exists b,In b NL /\ ab3_addr b<=a<ab3_addr b+ab3_size b.
Let X' a:=(X a \/ hook a) \/ fresh a.
Hypotheses (AOK:actx_siteA F) (SPL:ac_lo F<=sp) (SPS:sp<=ac_sp F)
 (HP:AMalloc_iface.AHEAP AI (ac_L F) RNG (psa_m s) (LBa F LA LBL) m)
 (HP':AMalloc_iface.AHEAP AI (ac_L F) RNG' (psa_m s') (LBa F LA LBL') m')
 (LRL:lbl_relA (d_blocks d) LBL) (NDB:List.NoDup (map fst (d_blocks d)))
 (Hbi:In bi (A_hsiteS.pay_arenaA LA)) (Epv:pv=ab3_addr bi+16) (Hni:16+112<=ab3_size bi)
 (ZP:forall a,0<=a<2^64 -> client a -> ~ (X a \/ hook a) ->
   m' (Mem.wa a)=m (Mem.wa a) /\ (wview psegsAUS m (Mem.wa a)<>None -> wview psegsAUS m' (Mem.wa a)<>None)).
Lemma image_keep iv x : ~ hook x -> In iv CI -> fst iv<=x<snd iv -> m' (Mem.wa x)=m (Mem.wa x) /\ (wview psegsAUS m (Mem.wa x)<>None -> wview psegsAUS m' (Mem.wa x)<>None).
Proof.
 intros safe inrow range. pose proof (AMalloc_iface.AI_aci_img AI iv inrow) as hi. pose proof (AMalloc_iface.AI_aci_lo AI iv inrow) as lo.
 assert (out:~X x).
 { intros touched. destruct (InflateDictionaryRegionA.footprint_source LA LBL d pv owned bi Hbi Epv Hni x touched) as (b & member & addr).
 pose proof (blkA_range AI _ _ _ F LA LBL m b HP (in_or_app _ _ _ (or_intror member))) as (region & _).
 unfold ABase.ablk,ABase.KLS,ABase.AIMG_HI in region,hi;lia. }
 exact (ZP x ltac:(unfold ABase.AIMG_HI in hi;lia) ltac:(right;left;exists iv;tauto) ltac:(tauto)).
Qed.
End Geometry.
