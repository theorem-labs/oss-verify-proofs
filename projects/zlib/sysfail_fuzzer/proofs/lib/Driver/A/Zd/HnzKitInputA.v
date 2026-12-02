(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require ZSLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZsPtrsZin0S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require DKBase6a DeflBlkApi6a DeflKitA6a DeflKitF6a DeflKitA6aE DeflKitF6aE.

Local Open Scope Z_scope.
Local Notation ilen ds := (ZIface.arr_len (DeflateState.cs_input (DeflateState.ds_strm ds))).
Local Notation null_in := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZsPtrsZin0S.zin0.

Section EmptyKit.
Context {fx : PropExec.FPState}.

Lemma hnz_shadow_input : forall S p zp ds sp K FR m,
  ilen ds = 0 -> DeflKitA6a.AF6a S p (null_in zp) ds sp K FR m ->
  DeflKitA6aE.AF6a S p zp ds sp K FR m.
Proof.
  intros S p zp ds sp K FR m EMPTY
    (RT & ST & W & PV & HD & PB & ZS & OUT & STACK & TABS & _ & WW & WP & WO & _).
  split; [exact RT|]. split; [exact ST|]. split; [exact W|]. split; [exact PV|].
  split; [exact HD|]. split; [exact PB|]. split; [exact ZS|]. split; [exact OUT|].
  split; [exact STACK|]. split; [exact TABS|].
  split.
  - intros a n LO HI POS. rewrite EMPTY in HI. exfalso. clear - LO HI POS. lia.
  - split; [exact WW|]. split; [exact WP|]. split; [exact WO|].
    rewrite EMPTY. intros H. discriminate H.
Qed.

Lemma hnz_footprint_input : forall RNG K S sp p zp ds,
  ilen ds = 0 -> DeflKitF6a.DKF RNG K S sp p (null_in zp) ds ->
  DeflKitF6aE.DKF RNG K S sp p zp ds.
Proof.
  intros RNG K S sp p zp ds EMPTY (IMG & REGS & SHADOW & _ & _ & IMGSH).
  split; [exact IMG|]. split; [exact REGS|]. split; [exact SHADOW|].
  split; [rewrite EMPTY; intros H; discriminate H|].
  split; [rewrite EMPTY; intros H; discriminate H|exact IMGSH].
Qed.



Lemma hnz_heap_input : forall (ROM : (word -> option byte) -> Prop) m S p zp ds flush ra sp K FR,
  ilen ds = 0 -> 0 <= ZSLayout.zp_in zp < 2^64 ->
  DeflBlkApi6a.ZRH6a K m S sp p (null_in zp) ds ->
  DeflBlkApi6a.ZR6a m S p zp ds -> DeflKitA6a.AF6a S p (null_in zp) ds sp K FR m ->
  Hoare.ret_ok ra -> 0 <= flush <= 5 -> DeflSlow6_1_free.DWF ds ->
  ROM m -> DKBase6a.rom_local6a ROM -> 0 <= FR <= K ->
  (sp mod 16 = 0 /\ K mod 16 = 0 /\ FR mod 16 = 0) -> FR < K ->
  (LayoutA.HIGHMEM_LO <= sp - K /\ sp <= 2^47) ->
  DeflKitA6aE.DKHA ROM m S p zp ds flush ra sp K FR.
Proof.
  intros ROM m S p zp ds flush ra sp K FR EMPTY WORD GEO MEM AF RET FL WF HR HL FK ALIGN LT BAND.
  constructor.
  - constructor; [exact (conj GEO (conj EMPTY WORD)) | exact RET | exact MEM | exact FL |
                  exact WF | exact HR | exact HL | exact FK].
  - exact (hnz_shadow_input S p zp ds sp K FR m EMPTY AF).
  - exact ALIGN.
  - exact LT.
  - exact BAND.
Qed.
End EmptyKit.
