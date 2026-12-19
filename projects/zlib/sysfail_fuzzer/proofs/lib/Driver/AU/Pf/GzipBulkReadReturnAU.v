(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzReadSAUW2 GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipGetcReadTraceAU
  GzipGetcRefillModelAU GzipReadRetryTraceAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Read:=GzipGetcReadTraceAU. Module W:=GzReadSAUW2.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation table d lib:=(bmapA (d_blocks d) lib).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Definition value n (v:list Z*gzst) := let '(bytes,h):=v in (bytes,Loop.finish n bytes h).
Lemma public_handle d lib m p (bytes:list Z) g : hand m d lib p g -> gz_mode g=GZ_READ ->
  W.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p (bytes,g) m (table d lib).
Proof.
  intros held mode. destruct (proj1 (proj2 (proj1 held)) mode) as (rh & wq & ui & wb & copy).
  exact (conj (conj (proj1 (proj1 held)) rh) (conj wq (conj ui copy))).
Qed.

Section Model.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Lemma no_skip R f sf n g d st Q ms : 0<n -> gz_skip g=0 ->
  impl R (lift (Loop.model f f n [] g) d) st (fun v=>Q (value n (fst v),snd v)) ms ->
  impl R (lift (Read.read_n n g f sf) d) st Q ms.
Proof.
  intros width clear native.
  pose proof (GzipGetcRefillModelAU.map_result resv R _ _ (value n) (fun v=>ZIface.sret (value n v))
    (Loop.model f f n [] g) d st ms Q ltac:(reflexivity) native) as mapped.
  unfold ZHooksS.zliftS in mapped |- *. apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in mapped.
  cbv beta in mapped |- *. unfold Read.read_n,GzReadM.gz_read_m.
  rewrite (proj2 (Z.eqb_neq n 0) ltac:(lia)),clear,Z.eqb_refl.
  cbn [ZIface.sbind ZIface.sret Prog.mbind fst snd]. change (0=? -1) with false.
  replace (fun v=>ZIface.sret (value n v)) with (fun '(bytes,h)=>@ZIface.sret ZHooksS.zgS _ (bytes,Loop.finish n bytes h)) in mapped
    by (apply functional_extensionality;intros [bytes h];reflexivity).
  exact mapped.
Qed.

Lemma mode n R m d lib p g f sf st ms Q : 0<=n<=32768 -> hand m d lib p g -> gz_mode g=GZ_READ -> W.rd_f2sA g d ->
  0<=d_alloc_n d -> d_alloc_n d+8<2^31 -> NoDup (map fst (d_blocks d)) ->
  impl R (lift (Read.read_n n g f sf) d) st Q ms ->
  impl R (lift (Read.read_n n g f sf) d) st (fun v sx Rx mx=>Q v sx Rx mx /\ gz_mode (snd (fst v))=GZ_READ) ms.
Proof.
  intros width held opened dpre low room unique native.
  eapply ImplAKit.implMDA_mono;[exact (GzipReadRetryTraceAU.read resv n R m d lib p g f sf st ms Q width held opened dpre low room unique native)|].
  intros [[bytes h] dx] sx Rx mx (done & _ & gh & ran). split;[exact done|].
  destruct (Read.read_facts_at n m d lib p g f sf ltac:(lia) held opened (ZHooksS.gs0 d) (proj1 (proj2 dpre)))
    as (r & last & es & traced & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((rh & _ & _) & _) & _).
  rewrite ran in traced;injection traced as <- _. exact (proj1 (proj1 rh)).
Qed.
End Model.
