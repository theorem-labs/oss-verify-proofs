(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ASF_store to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ASF_store.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Exec Step Frame Arr Tac ITree Nodes Decode InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ABytes. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AQConst. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKitQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADepot_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepQ. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepQP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ALayout. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AHeapP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ARepFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AKit2. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import AModelFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASecFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import AFreeModel. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeGeo. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeRead. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_tail. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_icpt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import F_afree_arep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeStoreK. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFreeStore. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AFrameD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASF_kit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASF_read. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ASF_fast. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AQDrainKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AQDrainKit2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import FrameShA.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.StoreFast.lia3 ::= lia3_u.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
 
 
 
Notation WfS sp t UB gq nodes store lst eb gl :=
  ([(sp - 4096, sp); ((addr! (AddrAS.d__ZN6__asanL8instanceE + 0x370)), (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x398))); (AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE, (addr! (AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81030))); (AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE, (addr! (AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4))); (ADEPOT_LO, ADEPOT_HI);
    (t + 80, t + 112); (t + 2128, t + 2132); (t + 2784, t + 2792); (t + 2800, t + 3169);
    (UB - 16, UB + 8); (shad UB, shad UB + gq);
    (nodes, nodes + 1048576); (store, store + 8388608);
    (lst, lst + qsz lst); (eb, eb + qsz eb); (gl, gl + 8)]%Z) (only parsing).    

 
Local Lemma sclr_int : forall a n, sclr a n -> 0 <= a -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof. intros a n H G1 G2. unfold sclr, KLS in H. destruct H; [exists 0 | exists 1]; lia. Qed.
Local Lemma iclr_int : forall a n, iclr a n -> a + n <= 18446744073709551616 ->
  exists k, 0 <= k <= 1 /\ 4096 <= a /\ a + n <= 65536 + k * 18446744073709551616 /\ AddrAS.img_hi * k <= a.
Proof. intros a n H G2. unfold iclr, AIMG_LO, AIMG_HI in H. destruct H as [? [?|?]]; [exists 0 | exists 1]; lia. Qed.
Local Lemma ablk_int {rc : runConstT} : forall lo hi, ablk lo hi ->
  exists k, 0 <= k <= 1 /\ AddrAS.img_hi <= lo /\ 17594333495296 * k <= lo /\ hi <= 2147446784 + k * 18446744073709551616 /\ hi <= ATOP.
Proof. intros lo hi H. unfold ablk, KLS, AIMG_HI in H. pose proof atop_range. destruct H as [[? ?]|[? ?]]; [exists 0 | exists 1]; lia. Qed.
Local Ltac band_int H :=
  let k := fresh "k" H in let A := fresh "KA" H in let B := fresh "KB" H in let C := fresh "KC" H in let D := fresh "KD" H in
  let G1 := fresh "G" in let G2 := fresh "G" in
  lazymatch type of H with
  | sclr ?a ?n =>
      assert (G1 : 0 <= a) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia); assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (sclr_int a n H G1 G2) as (k & A & B & C); clear G1 G2
  | iclr ?a ?n =>
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | 4096 <= ?a /\ (?a + ?n <= _ \/ _ <= ?a) =>       
      assert (G2 : a + n <= 18446744073709551616) by (atop_facts; unfold AIMG_HI, AIMG_LO, KLS in *; lia);
      destruct (iclr_int a n H G2) as (k & A & B & C & D); clear G2
  | ablk ?lo ?hi => let E := fresh "KE" H in destruct (ablk_int lo hi H) as (k & A & B & E & C & D)
  end.

Section CANSEC1. Context {rc : runConstT}.
 
Local Lemma aobj_int : forall a n, aobj a n -> AddrAS.img_lo <= n ->
  AddrAS.img_hi <= a /\ a + n <= ATOP /\ exists k, 0 <= k <= 1 /\ a + n <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a.
Proof.
  intros a n H Hn. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. destruct H4; [exists 0 | exists 1]; lia.
Qed.
Local Lemma aobj4_int : forall a, aobj a 4096 ->
  4096 <= a /\ a + 4096 <= ATOP
  /\ (exists k, 0 <= k <= 1 /\ a + 4096 <= 2147446784 + k * 18446744073709551616 /\ 17594333495296 * k <= a)
  /\ (exists j, 0 <= j <= 1 /\ a + 4096 <= 65536 + j * 18446744073709551616 /\ AddrAS.img_hi * j <= a).
Proof.
  intros a H. unfold aobj, sclr, iclr, KLS, AIMG_LO, AIMG_HI in H. pose proof atop_range. destruct H as (H1 & H2 & H3 & H4 & H5).
  split; [lia|]. split; [lia|]. split; [destruct H4; [exists 0 | exists 1]; lia | destruct H5 as [_ [H5|H5]]; [exists 0 | exists 1]; lia].
Qed.

Section Kinds.
Variables (sp t mb msz UB gq nodes store res ctx lo lst eb gl : Z).
 
Definition kfactsS : Prop :=
     (ATOP <= lo /\ lo <= sp - 4096)
  /\ (sclr t 4096 /\ iclr t 4096 /\ 4096 <= t /\ t + 4096 <= ATOP)
  /\ (17594333495296 <= res /\ res + 137439023104 <= ATOP)
  /\ (ablk mb (mb + msz) /\ mb + 6144 = UB /\ UB + 8 <= mb + msz /\ mb + msz <= ATOP
      /\ (mb + msz <= t \/ t + 4096 <= mb) /\ (mb + msz <= res \/ res + 137439023104 <= mb)
      /\ (mb + msz <= nodes \/ nodes + 1048576 <= mb) /\ (mb + msz <= store \/ store + 8388608 <= mb))
  /\ ((addr! (shad AddrAS.img_hi)) <= shad mb /\ shad UB = shad mb + 768 /\ 1 <= gq /\ shad UB + gq <= shad mb + msz / 8
      /\ shad mb + msz / 8 <= 17594332446720)
  /\ (sclr nodes 1048576 /\ AddrAS.img_hi <= nodes /\ nodes + 1048576 <= ATOP /\ sclr store 8388608 /\ AddrAS.img_hi <= store /\ store + 8388608 <= ATOP)
  /\ (sclr ctx 65536 /\ AddrAS.img_hi <= ctx /\ ctx + 65536 <= ATOP)
  /\ ((lst = 0 /\ qsz lst = 8) \/ (res + 4096 <= lst /\ lst + 8192 <= res + 137439023104 /\ qsz lst = 8192))
  /\ ((eb = 0 /\ qsz eb = 8) \/ (res + 4096 <= eb /\ eb + 8192 <= res + 137439023104 /\ qsz eb = 8192))    
  /\ (gl = 0 \/ (res + 4096 <= gl /\ gl + 8192 <= res + 137439023104)).
Hypothesis KF : kfactsS.

 
Ltac kind16 tstack timg tt tch tsh tns tlst teb tgl :=
  cbn [disjoint_from];
  split; [tstack|]; split; [timg|]; split; [timg|]; split; [timg|]; split; [timg|];
  split; [tt|]; split; [tt|]; split; [tt|]; split; [tt|];
  split; [tch|]; split; [tsh|]; split; [tns|]; split; [tns|]; split; [tlst|]; split; [teb|]; split; [tgl|]; exact I.
Ltac kfacts := pose proof KF as KF'; unfold kfactsS, AIMG_HI in *;
  destruct KF' as (F_lo & (Ft1 & Ft2 & Ft3 & Ft4) & F_res & (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8) & F_sh & (Fn1 & Fn2 & Fn3 & Fs1 & Fs2 & Fs3) & (Fc1 & Fc2 & Fc3) & F_lst & F_eb & F_gl);
  band_int Ft1; band_int Ft2; band_int Fn1; band_int Fs1; band_int Fc1; band_int C1; clear Ft1 Ft2 Fn1 Fs1 Fc1 C1.    

Lemma KS_img : forall A k, AddrAS.img_lo <= A -> 0 <= k ->
  (A + k <= ADEPOT_LO /\ (A + k <= (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x370)) \/ (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x398)) <= A) /\ (A + k <= AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ (addr! (AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81030)) <= A) /\ (A + k <= AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE \/ (addr! (AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4)) <= A))
  \/ (ADEPOT_HI <= A /\ A + k <= AIMG_HI) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros A k HA HK HD. kfacts.
  kind16 ltac:(clear -HA HK HD F_lo; lia) ltac:(clear -HA HK HD; lia) ltac:(clear -HA HK HD Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2; lia) ltac:(clear -HA HK HD C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia)
         ltac:(clear -HA HK HD C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia) ltac:(clear -HA HK HD Fn2 Fn3 KAFn1 KBFn1 KCFn1 Fs2 Fs3 KAFs1 KBFs1 KCFs1; lia)
         ltac:(clear -HA HK HD F_lst F_res; lia) ltac:(clear -HA HK HD F_eb F_res; lia) ltac:(clear -HA HK HD F_gl F_res; lia).
Qed.

Lemma KS_low : forall A k, 2147450880 <= A -> A + k <= (addr! (shad AddrAS.img_hi)) -> 0 <= k ->       
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros A k HA HB HK. kfacts.
  kind16 ltac:(clear -HA HB HK F_lo; lia) ltac:(clear -HA HB HK; lia) ltac:(clear -HA HB HK Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2; lia) ltac:(clear -HA HB HK C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia)
         ltac:(clear -HA HB HK C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia) ltac:(clear -HA HB HK Fn2 Fn3 KAFn1 KBFn1 KCFn1 Fs2 Fs3 KAFs1 KBFs1 KCFs1; lia)
         ltac:(clear -HA HB HK F_lst F_res; lia) ltac:(clear -HA HB HK F_eb F_res; lia) ltac:(clear -HA HB HK F_gl F_res; lia).
Qed.

Lemma KS_hi : forall A k, sp <= A -> 0 <= k ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros A k HA HK. kfacts.
  kind16 ltac:(clear -HA HK; lia) ltac:(clear -HA HK F_lo; lia) ltac:(clear -HA HK F_lo Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2; lia) ltac:(clear -HA HK F_lo C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia)
         ltac:(clear -HA HK F_lo C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia) ltac:(clear -HA HK F_lo Fn2 Fn3 KAFn1 KBFn1 KCFn1 Fs2 Fs3 KAFs1 KBFs1 KCFs1; lia)
         ltac:(clear -HA HK F_lo F_lst F_res; lia) ltac:(clear -HA HK F_lo F_eb F_res; lia) ltac:(clear -HA HK F_lo F_gl F_res; lia).
Qed.

Lemma KS_shad : forall A k, 2147446784 <= A -> A + k <= 17594333495296 -> 0 <= k ->       
  (A + k <= shad UB \/ shad UB + gq <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros A k HA HB HK HD. kfacts.
  kind16 ltac:(clear -HA HB HK F_lo; lia) ltac:(clear -HA HB HK; lia) ltac:(clear -HA HB HK Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2; lia) ltac:(clear -HA HB HK C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia)
         ltac:(clear -HA HB HK HD; lia) ltac:(clear -HA HB HK Fn2 Fn3 KAFn1 KBFn1 KCFn1 Fs2 Fs3 KAFs1 KBFs1 KCFs1; lia)
         ltac:(clear -HA HB HK F_lst F_res; lia) ltac:(clear -HA HB HK F_eb F_res; lia) ltac:(clear -HA HB HK F_gl F_res; lia).
Qed.

Lemma KS_ctx :
  (ctx + 65536 <= t \/ t + 4096 <= ctx) -> (ctx + 65536 <= res \/ res + 137439023104 <= ctx) ->
  (ctx + 65536 <= nodes \/ nodes + 1048576 <= ctx) -> (ctx + 65536 <= store \/ store + 8388608 <= ctx) ->
  (mb + msz <= ctx \/ ctx + 65536 <= mb) ->
  forall A k, ctx <= A -> A + k <= ctx + 65536 -> 0 <= k ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros D1 D2 D3 D4 D5 A k HA HB HK. kfacts.
  kind16 ltac:(clear -HA HB HK F_lo Fc2 Fc3 KAFc1 KBFc1 KCFc1; lia) ltac:(clear -HA HB HK Fc2 Fc3 KAFc1 KBFc1 KCFc1; lia) ltac:(clear -HA HB HK D1; lia) ltac:(clear -HA HB HK D5 C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia)
         ltac:(clear -HA HB HK Fc2 Fc3 KAFc1 KBFc1 KCFc1 C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia) ltac:(clear -HA HB HK D3 D4; lia)
         ltac:(clear -HA HB HK Fc2 Fc3 KAFc1 KBFc1 KCFc1 F_lst D2; lia) ltac:(clear -HA HB HK Fc2 Fc3 KAFc1 KBFc1 KCFc1 F_eb D2; lia) ltac:(clear -HA HB HK Fc2 Fc3 KAFc1 KBFc1 KCFc1 F_gl D2; lia).
Qed.

Lemma KS_t :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (t + 4096 <= nodes \/ nodes + 1048576 <= t) -> (t + 4096 <= store \/ store + 8388608 <= t) ->
  forall A k, t <= A -> A + k <= t + 4096 -> 0 <= k ->
  (A + k <= t + 80 \/ t + 112 <= A) -> (A + k <= t + 2128 \/ t + 2132 <= A) -> (A + k <= t + 2784 \/ t + 2792 <= A) -> (A + k <= t + 2800 \/ t + 3169 <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros D1 D2 D3 A k HA HB HK E1 E2 E3 E4. kfacts.
  cbn [disjoint_from].
  split; [clear -HA HB HK F_lo Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2; lia|]. do 4 (split; [clear -HA HB HK Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2; lia|]).
  split; [clear -HA HB HK E1; lia|]. split; [clear -HA HB HK E2; lia|]. split; [clear -HA HB HK E3; lia|]. split; [clear -HA HB HK E4; lia|].
  split; [clear -HA HB HK C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia|]. split; [clear -HA HB HK Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2 C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia|]. split; [clear -HA HB HK D2; lia|]. split; [clear -HA HB HK D3; lia|].
  split; [clear -HA HB HK Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2 F_lst D1; lia|]. split; [clear -HA HB HK Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2 F_eb D1; lia|]. split; [clear -HA HB HK Ft3 Ft4 KAFt1 KBFt1 KCFt1 KAFt2 KBFt2 KCFt2 KDFt2 F_gl D1; lia|]. exact I.
Qed.

Lemma KS_res :
  (t + 4096 <= res \/ res + 137439023104 <= t) -> (nodes + 1048576 <= res \/ res + 137439023104 <= nodes) ->
  (store + 8388608 <= res \/ res + 137439023104 <= store) ->
  forall A k, res <= A -> A + k <= res + 137439023104 -> 0 <= k ->
  (A + k <= lst \/ lst + 8192 <= A) -> (A + k <= eb \/ eb + 8192 <= A) -> (A + k <= gl \/ gl + 8 <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros D1 D2 D3 A k HA HB HK E1 E2 E3. kfacts.
  kind16 ltac:(clear -HA HB HK F_lo F_res; lia) ltac:(clear -HA HB HK F_res; lia) ltac:(clear -HA HB HK D1; lia) ltac:(clear -HA HB HK C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia)
         ltac:(clear -HA HB HK F_res C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia) ltac:(clear -HA HB HK D2 D3; lia)
         ltac:(clear -HA HB HK E1 F_lst; lia) ltac:(clear -HA HB HK E2 F_eb; lia) ltac:(clear -HA HB HK E3; lia).
Qed.

 
Lemma KS_obj : forall A k, ((AddrAS.img_hi <= A /\ A + k <= 2147446784) \/ 17594333495296 <= A) -> A + k <= ATOP -> 0 <= k ->       
  (A + k <= t \/ t + 4096 <= A) -> (A + k <= res \/ res + 137439023104 <= A) ->
  (A + k <= nodes \/ nodes + 1048576 <= A) -> (A + k <= store \/ store + 8388608 <= A) ->
  (A + k <= mb \/ mb + msz <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros A k HA HB HK E1 E2 E3 E4 E5. kfacts.
  kind16 ltac:(clear -HA HB HK F_lo; lia) ltac:(clear -HA HB HK; lia) ltac:(clear -HA HB HK E1; lia) ltac:(clear -HA HB HK E5 C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1; lia)
         ltac:(clear -HA HB HK C2 C3 C4 C5 C6 C7 C8 KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia) ltac:(clear -HA HB HK E3 E4; lia)
         ltac:(clear -HA HB HK F_lst E2; lia) ltac:(clear -HA HB HK F_eb E2; lia) ltac:(clear -HA HB HK F_gl E2; lia).
Qed.

 
Lemma KS_chunk : forall A k, mb <= A -> A + k <= mb + msz -> 0 <= k -> (A + k <= UB - 16 \/ UB + 8 <= A) ->
  disjoint_from (WfS sp t UB gq nodes store lst eb gl) A k.
Proof.
  intros A k HA HB HK E1. kfacts.
  kind16 ltac:(clear -HA HB HK F_lo C4; lia) ltac:(clear -HA HB HK KAC1 KBC1 KEC1 KCC1 KDC1; lia) ltac:(clear -HA HB HK C5; lia) ltac:(clear -HA HB HK E1; lia)
         ltac:(clear -HA HB HK KAC1 KBC1 KEC1 KCC1 KDC1 F_sh; lia) ltac:(clear -HA HB HK C7 C8; lia)
         ltac:(clear -HA HB HK F_lst KAC1 KBC1 KEC1 KCC1 KDC1 C6; lia) ltac:(clear -HA HB HK F_eb KAC1 KBC1 KEC1 KCC1 KDC1 C6; lia) ltac:(clear -HA HB HK F_gl KAC1 KBC1 KEC1 KCC1 KDC1 C6; lia).
Qed.
End Kinds.

 
Lemma aheap_pres_freeS : forall (CI : list (Z * Z)) sp t mb msz UB gq nodes store res ctx lo lst eb gl (LB : list ablock) m m',
  kfactsS sp t mb msz UB gq nodes store res ctx lo lst eb gl ->
  Forall (fun iv => AddrAS.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
                 /\ (snd iv <= (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x2d8)) \/ (addr! (AddrAS.d__ZN6__asanL8instanceE + 0x398)) <= fst iv)
                 /\ (snd iv <= AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ (addr! (AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE +0x81030)) <= fst iv)
                 /\ (snd iv <= AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE \/ (addr! (AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4)) <= fst iv)) CI ->
  munch (WfS sp t UB gq nodes store lst eb gl) m m' -> wmono asegs m m' ->
  (forall b, In b LB -> disjoint_from (WfS sp t UB gq nodes store lst eb gl) (ab_addr b) (ab_size b)) ->
  (forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> forall a', FA <= a' < FA + sz ->
       disjoint_from (WfS sp t UB gq nodes store lst eb gl) (shad a') 1) ->
  aheap_pres CI LB sp m m'.
Proof.
  intros CI sp t mb msz UB gq nodes store res ctx lo lst eb gl LB m m' KF CIOK MU WM HBK HFK a Ha CL.
  split; [| intros Hw; apply WM; exact Hw].
  apply MU. rewrite wa_unsigned by exact Ha.
  pose proof KF as KF'. destruct KF' as (F_lo & F_t & F_res & F_ch & F_sh & F_ns & F_ctx & F_lst & F_eb & F_gl).
  destruct CL as [ST | [CIa | [BLK | SH]]].
  - eapply disjoint_outside; [eapply (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); lia | lia].
  - destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6). cbn [fst snd] in *.
    eapply disjoint_outside; [eapply (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF a 1); first [clear -Q1 Q2 Q3 Q4 Q5 Q6 R Ha; unfold AIMG_HI in *; lia | unfold AIMG_HI in *; lia] | first [clear; lia | lia]].    
  - destruct BLK as (b & Hb & R). eapply disjoint_outside; [exact (HBK b Hb) | lia].
  - destruct SH as (a' & Ha' & ->).
    pose proof (shad_div a') as SD. pose proof (shad_div ATOP) as SDs. pose proof (shad_div mb) as SDm. unfold ASHOFF in *.
    destruct Ha' as [ST | [CIa | FK]].
    + eapply disjoint_outside; [eapply (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
      all: unfold AIMG_HI in *; clear -ST SD SDs SDm F_sh F_lo F_ch; Z.div_mod_to_equations; lia.    
    + destruct CIa as (iv & Hiv & R). pose proof (proj1 (Forall_forall _ _) CIOK iv Hiv) as (Q1 & Q2 & Q3 & _). cbn [fst snd] in *.
      eapply disjoint_outside; [eapply (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (shad a') 1) | lia].
      all: unfold AIMG_HI in *; clear -R SD Q1 Q3; Z.div_mod_to_equations; lia.
    + destruct FK as (cls & FA & sz & Hin & R). eapply disjoint_outside; [exact (HFK cls FA sz Hin a' R) | lia].
Qed.

 
 
 
Definition xfreeS (X : aconc) (app : bool) (k24 : Z) : aconc := if app then X else xbatch X k24.

Lemma xfreeS_free : forall X app k24 c', xc_free (x_cls (xfreeS X app k24) c') = xc_free (x_cls X c').
Proof. intros. unfold xfreeS, xbatch. destruct app; cbn; [reflexivity|]. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity. Qed.
Lemma xfreeS_cache : forall X app k24 c',
  xc_cache (x_cls (xfreeS X app k24) c') =
  if (negb app) && (c' =? K_BATCH_CLASS) then removelast (xc_cache (x_cls X K_BATCH_CLASS)) else xc_cache (x_cls X c').
Proof.
  intros. unfold xfreeS, xbatch. destruct app; cbn; [reflexivity|]. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [->|]; reflexivity.
Qed.
Lemma busy_of_xfreeS : forall X app k24 c' k',
  busy_of (xfreeS X app k24) c' k' = if (negb app) && (K_BATCH_CLASS =? c') && (k24 =? k') then Some (bbatch k24) else busy_of X c' k'.
Proof.
  intros. unfold xfreeS. destruct app; cbn [negb andb]; [reflexivity|]. apply busy_of_xbatch'.
Qed.
Lemma In_xfreeS : forall X app k24 y, In y (x_busy X) -> In y (x_busy (xfreeS X app k24)).
Proof. intros X app k24 y Hy. unfold xfreeS. destruct app; [exact Hy|]. apply In_xbatch. right. exact Hy. Qed.

 
 
 
Section S.
Variable DI : ADepotIface.
Variable AFK : alayout -> list ablock -> amem -> Prop.
Hypothesis HL : ahole_laws (AHQ DI ASEC_of AFK).
Variable CI : list (Z * Z).
Hypothesis CI_OK : Forall (fun iv => AddrAS.img_lo <= fst iv /\ (snd iv <= ADEPOT_LO \/ ADEPOT_HI <= fst iv) /\ snd iv <= AIMG_HI
  /\ (snd iv <= AINSTANCE + 728 \/ AINSTANCE + 920 <= fst iv)
  /\ (snd iv <= AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE \/ AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE + (AddrAS.dz__ZN11__sanitizerL26internal_alloc_placeholderE - 16) <= fst iv)
  /\ (snd iv <= AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE \/ AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE + 4 <= fst iv)) CI.



   
  Local Lemma asf_store_avl :
    forall (qmb : Z),
    forall (B : forall _ : astate, Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : bv 64),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (p : aptr),
    forall (mb ms n b1 ctx A lo k24 : Z),
    forall (stj : bv 64),
    forall (chunks : list (bv 64)),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (AQ : AQUAR_at L st X Q m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : AFK L LB m),
    let ch : achunk := CSec mb ms n in
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (NQM : Z.le n Q_MAX),
    let UB : Z := Z.add mb 6144 in
    forall (HDR : rw_cells asegs m (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B13 : @eq Z (Z.land b1 3) 1),
    forall (CTX : and (Z.le 0 ctx) (Z.lt ctx (Z.pow 2 31))),
    forall (NEWF : forall _ : @eq bool (enq_is_app st) false, and (@eq (option Z) (@nth_error Z (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1))) (@Some Z k24)) (and (@eq (option xbusy) (busy_of X K_BATCH_CLASS k24) (@None xbusy)) (and (and (Z.le 0 k24) (Z.lt k24 (ndist st K_BATCH_CLASS))) (and (not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))) (and (junk_at m (abatch_addr L k24) 8192) (and (fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250) (and (@eq bool (a_cinit st) true) (Z.lt 0 (c_count (get_cls st K_BATCH_CLASS)))))))))),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    let st2 : astate := st_enq st1 ch in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : @ek_pre rc ek RNG (al_t L) (Z.of_nat (@length abatch (a_qloc st))) lst n (Z.sub UB 16) m),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    forall (id : Z),
    forall (sj' : list (bv 64)),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (HDR' : rw_cells asegs m' (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (FC' : rw_cells asegs m' UB (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH' : rw_cells asegs m' (shad UB) (@cons cell (CB (Z.to_nat gq) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat gq))) (@nil cell))),
    forall (QC' : rw_cells asegs m' (Z.add (al_t L) 80) (tcache_post g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (EKP : ek_post ek (al_t L) lst (Z.sub UB 16) n m'),
    forall (DKP : dk_post_mb qmb g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)) m'),
    forall (STATS' : u64arr asegs m' (Z.add (al_t L) 2800) sj'),
    forall (LSJ' : @eq nat (@length (bv 64) sj') 46%nat),
    forall (UW' : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (FL' : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAM' : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (DEP' : @ADEPOT rc DI L m'),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (STATS0 : @ex (list (bv 64)) (fun sj : list (bv 64) => and (u64arr asegs m (Z.add (al_t L) 2800) sj) (@eq nat (@length (bv 64) sj) ASTATS_WORDS))),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : AQUAR L st X m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n AREQMAX)),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb)),
    forall (SC_c : or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb)),
    forall (SC_r : or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb)),
    forall (SC_p : or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb)),
    forall (SC_n : or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb)),
    forall (SC_st : or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb)),
    forall (SC_f : or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb)),
    forall (SC_d : or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb)),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (SINST : asec_inst L m),
    forall (PZ : aprim0 L m),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1r cxr : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    forall (H5 : rw_cells asegs m (Z.add mb 6128) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1r)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cxr)) (@nil cell))))))),
    forall (HUW : rw_cells asegs m (Z.add (Z.add mb 6128) 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add (Z.add mb 6128) 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add (Z.add mb 6128) 16)) (@cons cell (CB (Z.to_nat gq) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add (Z.add mb 6128) 16)) gq) (Z.sub (Z.sub (Z.div ms 8) 768) gq) 250),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (OT : and (@eq Z (Z.modulo (al_t L) 4096) 0) (and (Z.le 4096 (al_t L)) (and (Z.le (Z.add (al_t L) 4096) (@ATOP rc)) (and (sclr (al_t L) 4096) (iclr (al_t L) 4096))))),
    forall (OC : and (@eq Z (Z.modulo (al_ctx L) 4096) 0) (and (Z.le 4096 (al_ctx L)) (and (Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)) (and (sclr (al_ctx L) 65536) (iclr (al_ctx L) 65536))))),
    forall (ON : and (@eq Z (Z.modulo (al_nodes L) 4096) 0) (and (Z.le 4096 (al_nodes L)) (and (Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)) (and (sclr (al_nodes L) 1048576) (iclr (al_nodes L) 1048576))))),
    forall (OS : and (@eq Z (Z.modulo (al_store L) 4096) 0) (and (Z.le 4096 (al_store L)) (and (Z.le (Z.add (al_store L) 8388608) (@ATOP rc)) (and (sclr (al_store L) 8388608) (iclr (al_store L) 8388608))))),
    forall (kT : Z),
    forall (TBND : and (and (Z.le 0 kT) (Z.le kT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))) (Z.le (Z.mul 17594333495296 kT) (al_t L)))),
    forall (jT : Z),
    forall (TIMG : and (and (Z.le 0 jT) (Z.le jT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jT) (al_t L)))),
    forall (Ci : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (and (Z.le 0 kC) (Z.le kC 1)) (and (Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))) (Z.le (Z.mul 17594333495296 kC) (al_ctx L)))),
    forall (Ni : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (and (Z.le 0 kN) (Z.le kN 1)) (and (Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))) (Z.le (Z.mul 17594333495296 kN) (al_nodes L)))),
    forall (Si : Z.le AddrAS.img_hi (al_store L)),
    forall (kS : Z),
    forall (SBND : and (and (Z.le 0 kS) (Z.le kS 1)) (and (Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kS 18446744073709551616))) (Z.le (Z.mul 17594333495296 kS) (al_store L)))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (D_t_res : boxed (or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L)))),
    forall (D_n_res : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_nodes L)))),
    forall (D_s_res : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_store L)))),
    forall (D_c_res : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ctx L)))),
    forall (D_c_n : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (D_c_s : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (D_c_t : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (EUB : @eq Z UB (Z.add mb 6144)),
    forall (EHM : @eq Z (Z.add mb 6128) (Z.sub UB 16)),
    forall (UB16' : @eq Z (Z.modulo UB 8) 0),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z gq (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad UB) (Z.add (shad mb) 768)),
    forall (SHL : Z.le gq (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 gq),
    forall (UBS : Z.le (Z.add UB (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) Q_CACHE),
    forall (NM : Z.le (a_qglob_bytes st) Q_MAX),
    forall (LN1 : @eq nat (@length qbatchc (q_loc Q)) (@length abatch (a_qloc st))),
    forall (LN2 : @eq nat (@length qbatchc (q_glob Q)) (@length abatch (a_qglob st))),
    forall (ND2 : @List.NoDup Z (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))),
    forall (BSI : forall k : Z, iff (@In Z k (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))) (@ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) BBatch) (and (@eq Z (xb_class b) K_BATCH_CLASS) (@eq Z (xb_slot b) k)))))),
    forall (SB1 : @eq Z (a_qloc_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (Z.add (a_qloc_bytes st) (ek_delta ek n))),
    forall (SB2 : @eq Z (a_qglob_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob_bytes st)),
    forall (SB3 : @eq (list abatch) (a_qglob (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob st)),
    forall (CNT : forall _ : @eq (option astate) (enq_app st1 ch) (@None astate), Z.lt 0 (c_count (get_cls st K_BATCH_CLASS))),
    forall (ED0 : and (Z.le 0 (ek_delta ek n)) (Z.le (ek_delta ek n) (Z.add n 8192))),
    forall (EBK : or (@eq Z eb lst) (and (@eq bool (enq_is_app st) false) (@eq Z eb (abatch_addr L k24)))),
    forall (EBB : or (@eq Z eb lst) (@ex Z (fun kk : Z => and (@eq Z eb (abatch_addr L kk)) (and (and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))) (not (@In Z kk (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))))))),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add (Z.sub UB 16) 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) (Z.sub UB 16))),
    forall (GL : @eq Z (g_lst g) (qlast L (q_glob Q))),
    forall (GLST : @eq Z gl (if Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)) then qlast L (q_glob Q) else lst)),
    forall (BGEO : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le (aregion L K_BATCH_CLASS) (abatch_addr L (qb_slot q))) (and (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (al_res L) 137439023104))))),
    forall (A24 : Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF),
    forall (LSTF : or (@eq Z lst 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_loc Q)) (@eq Z lst (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) lst) (and (Z.le (Z.add lst 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) lst) (Z.le (Z.add lst 8192) (Z.add (al_res L) 137439023104))))))),
    forall (GDR : @eq bool (g_drain g) (Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (GLF : or (and (@eq bool (g_drain g) false) (@eq Z gl lst)) (and (@eq bool (g_drain g) true) (and (@eq Z gl (qlast L (q_glob Q))) (or (@eq Z gl 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_glob Q)) (@eq Z gl (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) gl) (and (Z.le (Z.add gl 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) gl) (Z.le (Z.add gl 8192) (Z.add (al_res L) 137439023104)))))))))),
    forall (EBF : or (@eq Z eb 0) (and (Z.le (aregion L K_BATCH_CLASS) eb) (and (Z.le (Z.add eb 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) eb) (Z.le (Z.add eb 8192) (Z.add (al_res L) 137439023104)))))),
    forall (ELST : @eq Z lst (qlast L (q_loc Q))),
    forall (EEB : @eq Z eb (ek_b ek lst)),
    forall (EGL : @eq Z gl (dk_glst g lst)),
    forall (EGQ : @eq Z gq (shlen (rup n 8))),
    forall (EBNZ : Z.le 17594333495296 eb),
    forall (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m'),
    forall (KF : kfactsS (@bv_unsigned 64 sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl),
    forall (SC : same_core st1 st'),
    forall (ECIN : @eq bool (a_cinit st') (a_cinit st)),
    forall (ELIVE : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st') (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st))),
    forall (ENEXT : @eq N (a_next st') (a_next st)),
    forall (ESB : @eq Z (a_space_beg st') (a_space_beg st)),
    forall (EPA : @eq Z (a_ptr_array st') (a_ptr_array st)),
    forall (CLa : forall _ : @eq bool (enq_is_app st) true, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (a_cls st)),
    forall (CLb : forall _ : @eq bool (enq_is_app st) false, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (@insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@map_insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@gmap_partial_alter Z numbers.Z.eq_dec Z_countable aclass)) K_BATCH_CLASS (cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS)) (a_cls st))),
    forall (ENRES : @eq Z (a_nres st') (a_nres st1)),
    forall (ENSEC : @eq Z (a_nsec st') (a_nsec st1)),
    forall (GCo : forall (c : Z) (_ : not (@eq Z c K_BATCH_CLASS)), @eq aclass (get_cls st' c) (get_cls st1 c)),
    forall (M24a : @eq Z (c_mapped_user (get_cls st' K_BATCH_CLASS)) (c_mapped_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24b : @eq Z (c_allocated_user (get_cls st' K_BATCH_CLASS)) (c_allocated_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24c : @eq Z (c_num_freed (get_cls st' K_BATCH_CLASS)) (c_num_freed (get_cls st1 K_BATCH_CLASS))),
    forall (M24d : @eq Z (c_mapped_free_array (get_cls st' K_BATCH_CLASS)) (c_mapped_free_array (get_cls st1 K_BATCH_CLASS))),
    let X' : aconc := xfreeS X (enq_is_app st) k24 in
    forall (GC24 : @eq aclass (get_cls st' K_BATCH_CLASS) (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st' c') (get_cls st c')),
    forall (NDS : forall c' : Z, @eq Z (ndist st' c') (ndist st c')),
    forall (MC' : forall c' : Z, @eq Z (max_count st' c') (max_count st c')),
    forall (WFst1 : @awf rc L st1 X),
    forall (WF' : @awf rc L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : @athread rc L st' X' m'),
    forall (BDIS : forall (q1 q2 : qbatchc) (_ : @In qbatchc q1 (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @In qbatchc q2 (@app qbatchc (q_loc Q) (q_glob Q))), or (@eq Z (abatch_addr L (qb_slot q1)) (abatch_addr L (qb_slot q2))) (or (Z.le (Z.add (abatch_addr L (qb_slot q1)) 8192) (abatch_addr L (qb_slot q2))) (Z.le (Z.add (abatch_addr L (qb_slot q2)) 8192) (abatch_addr L (qb_slot q1))))),
    forall (KDIS : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @eq bool (enq_is_app st) false), or (Z.le (Z.add (abatch_addr L k24) 8192) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (abatch_addr L k24))),
    forall (RC : forall (c1 c2 : Z) (_ : Z.lt c1 c2), Z.le (Z.add (aregion L c1) K_REGION) (aregion L c2)),
    forall (CLS' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), and (aregion_cells L st' m' c'') (and (afreearray L st' X' m' c'') (and (aslots L st' X' m' c'') (aslot_shadow L st' X' m' c'')))),
    forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), ashadow_avail L st' m' c''.
  Proof.
    intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK ch LIVE HIN NQM UB HDR B1 B13 CTX NEWF st1 st2 st' NUMB ek lst EK CEIL LO m' g id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS'.
    pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
    pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
    pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
    pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
    pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
    pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
    pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
    pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
    pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    intros c'' Hc''. pose proof WF as WF0. destruct WF0 as (_ & _ & SAL & _ & _ & PERC & _).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & _). pose proof (aregion_mod L c'' SAL) as RM''.
    assert (EC2 : c_mapped_free_array (get_cls st' c'') = c_mapped_free_array (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24d| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC4 : c_mapped_user (get_cls st' c'') = c_mapped_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24a| rewrite (GCo' c'' NE); reflexivity]).
    unfold K_NUM_CLASSES in Hc''.
    assert (RI : al_res L + 4096 <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104).
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3).
    eapply ashadow_avail_frame; [exact MUn | exact WM | exact (AVL c'' ltac:(unfold K_NUM_CLASSES; exact Hc'')) | exact EC4 | exact EC2 | |].
    - intros POS''. set (AU := aregion L c'' + c_mapped_user (get_cls st c'')) in *.
      assert (U0 : aregion L c'' <= AU /\ AU + (K_FREEARR_OFF - c_mapped_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
      destruct U0 as [U0 U0'].
      assert (AM : AU mod 8 = 0) by (subst AU; generalize Q4 RM''; clear; unfold K_USER_MAP; intros; Z.div_mod_to_equations; lia).
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -U0 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *. clear -U0' RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + rewrite SHE. destruct SC_r as [D|D].
        * right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
          pose proof (shad_mono (al_res L) AU ltac:(clear -U0 RI1; lia)) as MM. clear -HH MM SHL. lia.
        * left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D U0' RI2 RI3; unfold K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *; lia| exact AM] | clear; lia].
    - intros POS''. set (AU := afreearr L c'' + c_mapped_free_array (get_cls st c'')) in *.
      assert (FA : aregion L c'' + K_FREEARR_OFF <= AU /\ AU + (K_FREEARR_MAX - c_mapped_free_array (get_cls st c'')) <= aregion L c'' + K_REGION).
      { subst AU. unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q5 Q6. lia. }
      destruct FA as [FA1 FA2].
      assert (AM : AU mod 8 = 0) by (subst AU; generalize Q7 RM''; clear; unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAP; intros; Z.div_mod_to_equations; lia).
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF, AIMG_HI, K_FREEARR_OFF in *. clear -FA1 RI1 RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF, K_SPACE_SIZE in *. clear -FA2 RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
      + clear -POS''; lia.
      + rewrite SHE. destruct SC_r as [D|D].
        * right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
          pose proof (shad_mono (al_res L) AU ltac:(clear -FA1 RI1; unfold K_FREEARR_OFF in *; lia)) as MM. clear -HH MM SHL. lia.
        * left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D FA2 RI2 RI3; unfold K_REGION, K_SPACE_SIZE in *; lia| exact AM] | clear; lia].
  Qed.

   
  Local Lemma asf_store_hs :
    forall (qmb : Z),
    forall (B : forall _ : astate, Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : bv 64),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (p : aptr),
    forall (mb ms n b1 ctx A lo k24 : Z),
    forall (stj : bv 64),
    forall (chunks : list (bv 64)),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (AQ : AQUAR_at L st X Q m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : AFK L LB m),
    let ch : achunk := CSec mb ms n in
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (NQM : Z.le n Q_MAX),
    let UB : Z := Z.add mb 6144 in
    forall (HDR : rw_cells asegs m (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B13 : @eq Z (Z.land b1 3) 1),
    forall (CTX : and (Z.le 0 ctx) (Z.lt ctx (Z.pow 2 31))),
    forall (NEWF : forall _ : @eq bool (enq_is_app st) false, and (@eq (option Z) (@nth_error Z (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1))) (@Some Z k24)) (and (@eq (option xbusy) (busy_of X K_BATCH_CLASS k24) (@None xbusy)) (and (and (Z.le 0 k24) (Z.lt k24 (ndist st K_BATCH_CLASS))) (and (not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))) (and (junk_at m (abatch_addr L k24) 8192) (and (fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250) (and (@eq bool (a_cinit st) true) (Z.lt 0 (c_count (get_cls st K_BATCH_CLASS)))))))))),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    let st2 : astate := st_enq st1 ch in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : @ek_pre rc ek RNG (al_t L) (Z.of_nat (@length abatch (a_qloc st))) lst n (Z.sub UB 16) m),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    forall (id : Z),
    forall (sj' : list (bv 64)),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (HDR' : rw_cells asegs m' (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (FC' : rw_cells asegs m' UB (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH' : rw_cells asegs m' (shad UB) (@cons cell (CB (Z.to_nat gq) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat gq))) (@nil cell))),
    forall (QC' : rw_cells asegs m' (Z.add (al_t L) 80) (tcache_post g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (EKP : ek_post ek (al_t L) lst (Z.sub UB 16) n m'),
    forall (DKP : dk_post_mb qmb g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)) m'),
    forall (STATS' : u64arr asegs m' (Z.add (al_t L) 2800) sj'),
    forall (LSJ' : @eq nat (@length (bv 64) sj') 46%nat),
    forall (UW' : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (FL' : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAM' : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (DEP' : @ADEPOT rc DI L m'),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (STATS0 : @ex (list (bv 64)) (fun sj : list (bv 64) => and (u64arr asegs m (Z.add (al_t L) 2800) sj) (@eq nat (@length (bv 64) sj) ASTATS_WORDS))),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : AQUAR L st X m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n AREQMAX)),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb)),
    forall (SC_c : or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb)),
    forall (SC_r : or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb)),
    forall (SC_p : or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb)),
    forall (SC_n : or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb)),
    forall (SC_st : or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb)),
    forall (SC_f : or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb)),
    forall (SC_d : or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb)),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (SINST : asec_inst L m),
    forall (PZ : aprim0 L m),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1r cxr : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    forall (H5 : rw_cells asegs m (Z.add mb 6128) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1r)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cxr)) (@nil cell))))))),
    forall (HUW : rw_cells asegs m (Z.add (Z.add mb 6128) 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add (Z.add mb 6128) 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add (Z.add mb 6128) 16)) (@cons cell (CB (Z.to_nat gq) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add (Z.add mb 6128) 16)) gq) (Z.sub (Z.sub (Z.div ms 8) 768) gq) 250),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (OT : and (@eq Z (Z.modulo (al_t L) 4096) 0) (and (Z.le 4096 (al_t L)) (and (Z.le (Z.add (al_t L) 4096) (@ATOP rc)) (and (sclr (al_t L) 4096) (iclr (al_t L) 4096))))),
    forall (OC : and (@eq Z (Z.modulo (al_ctx L) 4096) 0) (and (Z.le 4096 (al_ctx L)) (and (Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)) (and (sclr (al_ctx L) 65536) (iclr (al_ctx L) 65536))))),
    forall (ON : and (@eq Z (Z.modulo (al_nodes L) 4096) 0) (and (Z.le 4096 (al_nodes L)) (and (Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)) (and (sclr (al_nodes L) 1048576) (iclr (al_nodes L) 1048576))))),
    forall (OS : and (@eq Z (Z.modulo (al_store L) 4096) 0) (and (Z.le 4096 (al_store L)) (and (Z.le (Z.add (al_store L) 8388608) (@ATOP rc)) (and (sclr (al_store L) 8388608) (iclr (al_store L) 8388608))))),
    forall (kT : Z),
    forall (TBND : and (and (Z.le 0 kT) (Z.le kT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))) (Z.le (Z.mul 17594333495296 kT) (al_t L)))),
    forall (jT : Z),
    forall (TIMG : and (and (Z.le 0 jT) (Z.le jT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jT) (al_t L)))),
    forall (Ci : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (and (Z.le 0 kC) (Z.le kC 1)) (and (Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))) (Z.le (Z.mul 17594333495296 kC) (al_ctx L)))),
    forall (Ni : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (and (Z.le 0 kN) (Z.le kN 1)) (and (Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))) (Z.le (Z.mul 17594333495296 kN) (al_nodes L)))),
    forall (Si : Z.le AddrAS.img_hi (al_store L)),
    forall (kS : Z),
    forall (SBND : and (and (Z.le 0 kS) (Z.le kS 1)) (and (Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kS 18446744073709551616))) (Z.le (Z.mul 17594333495296 kS) (al_store L)))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (D_t_res : boxed (or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L)))),
    forall (D_n_res : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_nodes L)))),
    forall (D_s_res : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_store L)))),
    forall (D_c_res : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ctx L)))),
    forall (D_c_n : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (D_c_s : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (D_c_t : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (EUB : @eq Z UB (Z.add mb 6144)),
    forall (EHM : @eq Z (Z.add mb 6128) (Z.sub UB 16)),
    forall (UB16' : @eq Z (Z.modulo UB 8) 0),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z gq (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad UB) (Z.add (shad mb) 768)),
    forall (SHL : Z.le gq (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 gq),
    forall (UBS : Z.le (Z.add UB (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) Q_CACHE),
    forall (NM : Z.le (a_qglob_bytes st) Q_MAX),
    forall (LN1 : @eq nat (@length qbatchc (q_loc Q)) (@length abatch (a_qloc st))),
    forall (LN2 : @eq nat (@length qbatchc (q_glob Q)) (@length abatch (a_qglob st))),
    forall (ND2 : @List.NoDup Z (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))),
    forall (BSI : forall k : Z, iff (@In Z k (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))) (@ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) BBatch) (and (@eq Z (xb_class b) K_BATCH_CLASS) (@eq Z (xb_slot b) k)))))),
    forall (SB1 : @eq Z (a_qloc_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (Z.add (a_qloc_bytes st) (ek_delta ek n))),
    forall (SB2 : @eq Z (a_qglob_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob_bytes st)),
    forall (SB3 : @eq (list abatch) (a_qglob (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob st)),
    forall (CNT : forall _ : @eq (option astate) (enq_app st1 ch) (@None astate), Z.lt 0 (c_count (get_cls st K_BATCH_CLASS))),
    forall (ED0 : and (Z.le 0 (ek_delta ek n)) (Z.le (ek_delta ek n) (Z.add n 8192))),
    forall (EBK : or (@eq Z eb lst) (and (@eq bool (enq_is_app st) false) (@eq Z eb (abatch_addr L k24)))),
    forall (EBB : or (@eq Z eb lst) (@ex Z (fun kk : Z => and (@eq Z eb (abatch_addr L kk)) (and (and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))) (not (@In Z kk (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))))))),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add (Z.sub UB 16) 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) (Z.sub UB 16))),
    forall (GL : @eq Z (g_lst g) (qlast L (q_glob Q))),
    forall (GLST : @eq Z gl (if Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)) then qlast L (q_glob Q) else lst)),
    forall (BGEO : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le (aregion L K_BATCH_CLASS) (abatch_addr L (qb_slot q))) (and (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (al_res L) 137439023104))))),
    forall (A24 : Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF),
    forall (LSTF : or (@eq Z lst 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_loc Q)) (@eq Z lst (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) lst) (and (Z.le (Z.add lst 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) lst) (Z.le (Z.add lst 8192) (Z.add (al_res L) 137439023104))))))),
    forall (GDR : @eq bool (g_drain g) (Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (GLF : or (and (@eq bool (g_drain g) false) (@eq Z gl lst)) (and (@eq bool (g_drain g) true) (and (@eq Z gl (qlast L (q_glob Q))) (or (@eq Z gl 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_glob Q)) (@eq Z gl (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) gl) (and (Z.le (Z.add gl 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) gl) (Z.le (Z.add gl 8192) (Z.add (al_res L) 137439023104)))))))))),
    forall (EBF : or (@eq Z eb 0) (and (Z.le (aregion L K_BATCH_CLASS) eb) (and (Z.le (Z.add eb 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) eb) (Z.le (Z.add eb 8192) (Z.add (al_res L) 137439023104)))))),
    forall (ELST : @eq Z lst (qlast L (q_loc Q))),
    forall (EEB : @eq Z eb (ek_b ek lst)),
    forall (EGL : @eq Z gl (dk_glst g lst)),
    forall (EGQ : @eq Z gq (shlen (rup n 8))),
    forall (EBNZ : Z.le 17594333495296 eb),
    forall (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m'),
    forall (KF : kfactsS (@bv_unsigned 64 sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl),
    forall (SC : same_core st1 st'),
    forall (ECIN : @eq bool (a_cinit st') (a_cinit st)),
    forall (ELIVE : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st') (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st))),
    forall (ENEXT : @eq N (a_next st') (a_next st)),
    forall (ESB : @eq Z (a_space_beg st') (a_space_beg st)),
    forall (EPA : @eq Z (a_ptr_array st') (a_ptr_array st)),
    forall (CLa : forall _ : @eq bool (enq_is_app st) true, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (a_cls st)),
    forall (CLb : forall _ : @eq bool (enq_is_app st) false, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (@insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@map_insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@gmap_partial_alter Z numbers.Z.eq_dec Z_countable aclass)) K_BATCH_CLASS (cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS)) (a_cls st))),
    forall (ENRES : @eq Z (a_nres st') (a_nres st1)),
    forall (ENSEC : @eq Z (a_nsec st') (a_nsec st1)),
    forall (GCo : forall (c : Z) (_ : not (@eq Z c K_BATCH_CLASS)), @eq aclass (get_cls st' c) (get_cls st1 c)),
    forall (M24a : @eq Z (c_mapped_user (get_cls st' K_BATCH_CLASS)) (c_mapped_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24b : @eq Z (c_allocated_user (get_cls st' K_BATCH_CLASS)) (c_allocated_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24c : @eq Z (c_num_freed (get_cls st' K_BATCH_CLASS)) (c_num_freed (get_cls st1 K_BATCH_CLASS))),
    forall (M24d : @eq Z (c_mapped_free_array (get_cls st' K_BATCH_CLASS)) (c_mapped_free_array (get_cls st1 K_BATCH_CLASS))),
    let X' : aconc := xfreeS X (enq_is_app st) k24 in
    forall (GC24 : @eq aclass (get_cls st' K_BATCH_CLASS) (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st' c') (get_cls st c')),
    forall (NDS : forall c' : Z, @eq Z (ndist st' c') (ndist st c')),
    forall (MC' : forall c' : Z, @eq Z (max_count st' c') (max_count st c')),
    forall (WFst1 : @awf rc L st1 X),
    forall (WF' : @awf rc L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : @athread rc L st' X' m'),
    forall (BDIS : forall (q1 q2 : qbatchc) (_ : @In qbatchc q1 (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @In qbatchc q2 (@app qbatchc (q_loc Q) (q_glob Q))), or (@eq Z (abatch_addr L (qb_slot q1)) (abatch_addr L (qb_slot q2))) (or (Z.le (Z.add (abatch_addr L (qb_slot q1)) 8192) (abatch_addr L (qb_slot q2))) (Z.le (Z.add (abatch_addr L (qb_slot q2)) 8192) (abatch_addr L (qb_slot q1))))),
    forall (KDIS : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @eq bool (enq_is_app st) false), or (Z.le (Z.add (abatch_addr L k24) 8192) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (abatch_addr L k24))),
    forall (RC : forall (c1 c2 : Z) (_ : Z.lt c1 c2), Z.le (Z.add (aregion L c1) K_REGION) (aregion L c2)),
    forall (CLS' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), and (aregion_cells L st' m' c'') (and (afreearray L st' X' m' c'') (and (aslots L st' X' m' c'') (aslot_shadow L st' X' m' c'')))),
    forall (AVL' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), ashadow_avail L st' m' c''),
    forall (PD : @Permutation achunk (sec_chunks_of st') (sec_chunks_of st)),
    forall (NOTL : not (sec_live st' ch)),
    forall (LVE : forall (j : nat) (c : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk c)) (_ : not (@eq nat j i)), iff (sec_live st' c) (sec_live st c)),
    forall (D_t_p : or (Z.le (Z.add (al_t L) 4096) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_t L))),
    forall (D_p_r : or (Z.le (Z.add (al_ptr_array L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ptr_array L))),
    forall (D_n_p : or (Z.le (Z.add (al_nodes L) 1048576) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_nodes L))),
    forall (D_s_p : or (Z.le (Z.add (al_store L) 8388608) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_store L))),
    forall (OP : and (@eq Z (Z.modulo (al_ptr_array L) 4096) 0) (and (Z.le 4096 (al_ptr_array L)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)) (and (sclr (al_ptr_array L) 8388608) (iclr (al_ptr_array L) 8388608))))),
    forall (OPi : Z.le AddrAS.img_hi (al_ptr_array L)),
    forall (OPa : Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)),
    forall (kP : Z),
    forall (OPs : and (and (Z.le 0 kP) (Z.le kP 1)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (Z.add 2147446784 (Z.mul kP 18446744073709551616))) (Z.le (Z.mul 17594333495296 kP) (al_ptr_array L)))),
    @ASEC_of rc L st' X' m'.
  Proof.
    intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK ch LIVE HIN NQM UB HDR B1 B13 CTX NEWF st1 st2 st' NUMB ek lst EK CEIL LO m' g id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs.
    pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
    pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
    pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
    pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
    pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
    pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
    pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
    pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
    pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    unfold ASEC_of, ASECc.
    pose proof HS as HS1. destruct HS1 as (_ & _ & _ & _ & SHZ0).
    split; [| split; [| split; [| split]]].
    -   unfold asec_wf. rewrite EPA, WP, ENRES, ENSEC. change (a_nres st1) with (a_nres st). change (a_nsec st1) with (a_nsec st).
      split; [exact ALO|]. split; [reflexivity|]. split; [exact WR|]. split; [rewrite (Permutation_length PD); exact WL|]. split; [exact WB|].
      split; [rewrite Forall_forall in WF1 |- *; intros c Hc; apply WF1; eapply Permutation_in; [exact PD| exact Hc]|].
      eapply sec_disjoint_perm; [apply Permutation_sym; exact PD| exact WD].
    -   exists order. rewrite ?ENRES, ?ENSEC. change (a_nres st1) with (a_nres st). change (a_nsec st1) with (a_nsec st).
      split; [eapply Permutation_trans; [exact PO| apply Permutation_sym; exact PD]|].
      unfold K_HIGH_MEM in *.
      split; [| split].
      + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARepFrame.u64arr_frame; [exact U64| exact MUn| exact WM|]. rewrite length_map, LENO.
        apply Kobj; [clear -OP OPi OPs WB WR LENO; lia| clear -OP OPi OPs WB WR; lia| clear -WB; lia| clear -D_t_p WB WR; lia| clear -D_p_r WB WR; lia| clear -D_n_p WB WR; lia| clear -D_s_p WB WR; lia| clear -SC_p WB WR; lia].
      + eapply junk_frame; [exact JK| exact MUn| exact WM|]. intros POS.
        apply Kobj; [clear -OP OPi OPs WB WR POS; lia| clear -OP OPi OPs WB WR; lia| clear -WB POS; lia| clear -D_t_p WB WR; lia| clear -D_p_r WB WR; lia| clear -D_n_p WB WR; lia| clear -D_s_p WB WR; lia| clear -SC_p WB WR; lia].
      + intros j c Hj. destruct (Nat.eq_dec j i) as [->|NEji].
        *  
          rewrite NTH in Hj. injection Hj as <-. exists false. split; [split; [discriminate| intros Hl; exfalso; exact (NOTL Hl)]|].
          unfold ch. cbn [asec_chunk]. pose proof CH as CH0. cbn [asec_chunk] in CH0.
          destruct CH0 as (G1 & G2 & G3 & G4 & _ & _ & _ & _ & _). unfold SEC_UOFF in *. rewrite <- ?EUB in *.
          replace (UB - 16 + 16) with UB in FC' by (clear; lia).
          split; [eapply cells_frame; [exact G1| exact MUn| exact WM| cbn; apply Kchunk; clear -EUB MSB; lia]|].
          split; [eapply junk_frame; [exact G2| exact MUn| exact WM| intros _; apply Kchunk; clear -EUB MSB; lia]|].
          split; [eapply cells_frame; [exact G3| exact MUn| exact WM| cbn; apply Kchunk; clear -EUB MSB; lia]|].
          split; [eapply junk_frame; [exact G4| exact MUn| exact WM| intros _; apply Kchunk; clear -EUB MSB; lia]|].
          split; [exists b1, ctx; split; [exact HDR'| split; [exact B1| split; [exact B13| exact CTX]]]|].
          split. { replace (ms - 6144) with (8 + (ms - 6144 - 8)) by (clear; lia). apply junk_merge; [| | clear; lia| clear -NMS N6 NB; lia].
                   - pose proof (junk_of_cells m' _ _ FC') as J. cbn in J. exact J.
                   - eapply junk_frame; [| exact MUn| exact WM| intros POS; apply Kchunk; clear -EUB MSB POS; lia].
                     replace (mb + 6128 + 24) with (UB + 8) in UJ by (rewrite EUB; clear; lia). exact UJ. }
          split; [eapply fill_frame; [exact S1| exact MUn| exact WM| intros _; apply Kshad; clear -SHLO SHHI SHE MSB; unfold AIMG_HI; Z.div_mod_to_equations; lia]|].
          rewrite (granules_rup n) by (clear -NB; lia). rewrite <- EGQ. unfold sec_user_shadow.
          split; [rewrite (granules_rup n) by (clear -NB; lia); rewrite <- EGQ; exact SH'|].
          replace (mb + 6128 + 16) with UB in S3 by (rewrite EUB; clear; lia).
          eapply fill_frame; [exact S3| exact MUn| exact WM| intros POS; apply Kshad; clear -SHLO SHHI SHE SHL SHP POS MSB; unfold AIMG_HI; Z.div_mod_to_equations; lia].
        *  
          destruct (PER j c Hj) as (lvj & LVj & CHj). exists lvj. split; [rewrite (LVE j c Hj NEji); exact LVj|].
          assert (INj : In c order) by (eapply nth_error_In; exact Hj).
          pose proof (proj1 (Forall_forall _ _) WF1o c INj) as Wc. destruct c as [cc ck|mb' ms' n']; [destruct Wc|].
          destruct (sec_wf1_facts' L mb' ms' n' Wc) as (JAL & JLO & JCE & _ & _ & _ & JMSB & _ & _ & _ & (JC_t & _ & JC_r & _ & JC_n & JC_st & _) & _).
          assert (NEc : CSec mb' ms' n' <> ch).
          { intros E. apply NEji. destruct WDo as [ND _]. apply (proj1 (NoDup_nth_error order) ND j i); [apply (proj1 (nth_error_Some order j)); rewrite Hj; discriminate|]. rewrite Hj, NTH, E. reflexivity. }
          destruct WDo as [_ DJ]. assert (INo : In ch order) by (eapply nth_error_In; exact NTH).
          destruct (DJ _ _ INj INo NEc) as [Dc|Dc]; unfold ch in Dc; cbn [sec_mb sec_ms] in Dc.
          all: assert (JAL8 : mb' mod 8 = 0) by (clear -JAL; Z.div_mod_to_equations; lia).
          all: unfold K_HIGH_MEM in JLO, JCE.
          all: pose proof (ablk_lin _ _ JLO) as (JL1 & JL2 & JL3 & JL4); unfold AIMG_HI in JL1; pose proof (ablk_int _ _ JLO) as (kJ & KAJ & KBJ & KEJ & KCJ & KDJ).    
          all: eapply asec_chunk_frameD'; [exact MUn| exact Wc| | | | exists (Z.of_nat j); exact CHj].
          all: try (intros Ad kk Z1 Z2 Z3; apply Kobj; [clear -Z1 Z3 JLO JL1 KAJ KBJ KEJ KCJ KDJ; lia| clear -Z3 JCE; lia| clear -Z2; lia| clear -Z1 Z3 JC_t; lia| clear -Z1 Z3 JC_r; lia| clear -Z1 Z3 JC_n; lia| clear -Z1 Z3 JC_st; lia| clear -Z1 Z3 Dc; lia]).
          all: try (pose proof CHj as CH1; cbn [asec_chunk] in CH1; destruct CH1 as (Hh & _);
                    eapply cells_frame; [exact Hh| exact MUn| exact WM| cbn; apply Kobj; [clear -JLO JL1 JMSB KAJ KBJ KEJ KCJ KDJ; lia| clear -JCE JMSB; lia| clear; lia| clear -JC_t JMSB; lia| clear -JC_r JMSB; lia| clear -JC_n JMSB; lia| clear -JC_st JMSB; lia| clear -Dc JMSB; lia]]).
          -- intros Ad kk Z1 Z2 Z3. apply Kshad; [rewrite shad_div in Z1; unfold ASHOFF, AIMG_HI in *; clear -Z1 JLO JL1; Z.div_mod_to_equations; lia| rewrite shad_div in Z3; unfold ASHOFF in *; clear -Z3 JCE JAL8; Z.div_mod_to_equations; lia| clear -Z2; lia|].
             left. rewrite SHE. pose proof (shad_sep _ _ _ Dc JAL8) as HH. rewrite shlen_div in HH. clear -HH Z3. lia.
          -- intros Ad kk Z1 Z2 Z3. apply Kshad; [rewrite shad_div in Z1; unfold ASHOFF, AIMG_HI in *; clear -Z1 JLO JL1; Z.div_mod_to_equations; lia| rewrite shad_div in Z3; unfold ASHOFF in *; clear -Z3 JCE JAL8; Z.div_mod_to_equations; lia| clear -Z2; lia|].
             right. rewrite SHE. pose proof (shad_sep _ _ _ Dc MAL8) as HH. rewrite shlen_div in HH. clear -HH Z1 SHL. lia.
    -   destruct SINST as (I1 & [srt I2] & I3 & I4 & I5 & I6). unfold asec_inst. unfold AINSTANCE in *.
      split; [eapply cells_frame; [exact I1| exact MUn| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [exists srt; eapply cells_frame; [exact I2| exact MUn| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [eapply junk_frame; [exact I3| exact MUn| exact WM| intros _; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [eapply junk_frame; [exact I4| exact MUn| exact WM| intros _; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      split; [eapply cells_frame; [exact I5| exact MUn| exact WM| cbn; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia]|].
      eapply junk_frame; [exact I6| exact MUn| exact WM| intros _; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia].
    -   unfold aprim0 in *. eapply azero_frame; [exact PZ| exact MUn| exact WM|]. intros POS.
      apply Kshad.
      + rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -RSP RES RHI. Z.div_mod_to_equations. lia.
      + rewrite shad_div, shlen_div. unfold ASHOFF. clear -SP2. unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *. change (2^37) with 137438953472 in *. change (2^32) with 4294967296 in *. Z.div_mod_to_equations. lia.
      + clear -POS; lia.
      + rewrite SHE. destruct SC_r as [D|D].
        * right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
          pose proof (shad_mono (al_res L) (al_space_beg L) ltac:(clear -RSP; lia)) as MM. clear -HH MM SHL. lia.
        * left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D SP2 RSP; unfold K_REGION, K_SPACE_SIZE, K_SPACE_EXTRA in *; lia| clear -SP3; unfold K_ALIGN in SP3; Z.div_mod_to_equations; lia] | clear; lia].
    -   intros x Hx HFh HC.
      assert (HC0 : Forall (fun c => ~ (sec_mb c <= x < sec_mb c + sec_ms c)) (sec_chunks_of st)).
      { rewrite Forall_forall in HC |- *. intros c Hin. apply HC. eapply Permutation_in; [apply Permutation_sym; exact PD| exact Hin]. }
      assert (INst : In ch (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact NTH]).
      pose proof (proj1 (Forall_forall _ _) HC0 ch INst) as NX. unfold ch in NX. cbn [sec_mb sec_ms] in NX.
      unfold K_HIGH_MEM, AIMG_HI, KLS in Hx.    
      assert (SX : 0 <= shad x < 2^64) by (rewrite shad_div; unfold ASHOFF, K_HIGH_MEM in *; unfold AIMG_HI, KLS in Hx; clear -Hx; Z.div_mod_to_equations; lia).    
      rewrite <- (SHZ0 x ltac:(unfold K_HIGH_MEM; exact Hx) HFh HC0). apply MUn. rewrite wa_unsigned by exact SX.
      eapply (disjoint_outside _ (shad x) 1); [| clear; lia]. apply Kshad; [rewrite shad_div; unfold ASHOFF, AIMG_HI; clear -Hx; Z.div_mod_to_equations; lia| rewrite shad_div; unfold ASHOFF; pose proof atop_range as AR8; clear -Hx AR8; Z.div_mod_to_equations; lia| clear; lia|].    
      rewrite SHE. destruct (Z_lt_le_dec x mb) as [LT|GE].
      + left. rewrite !shad_div. clear -LT MAL8. Z.div_mod_to_equations. lia.
      + right. rewrite !shad_div in *. clear -GE NX SHL MAL8 MSAL. Z.div_mod_to_equations. lia.
  Qed.

   
  Local Lemma asf_store_hq :
    forall (qmb : Z),
    forall (B : forall _ : astate, Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : bv 64),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (p : aptr),
    forall (mb ms n b1 ctx A lo k24 : Z),
    forall (stj : bv 64),
    forall (chunks : list (bv 64)),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (AQ : AQUAR_at L st X Q m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : AFK L LB m),
    let ch : achunk := CSec mb ms n in
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (NQM : Z.le n Q_MAX),
    let UB : Z := Z.add mb 6144 in
    forall (HDR : rw_cells asegs m (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B13 : @eq Z (Z.land b1 3) 1),
    forall (CTX : and (Z.le 0 ctx) (Z.lt ctx (Z.pow 2 31))),
    forall (NEWF : forall _ : @eq bool (enq_is_app st) false, and (@eq (option Z) (@nth_error Z (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1))) (@Some Z k24)) (and (@eq (option xbusy) (busy_of X K_BATCH_CLASS k24) (@None xbusy)) (and (and (Z.le 0 k24) (Z.lt k24 (ndist st K_BATCH_CLASS))) (and (not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))) (and (junk_at m (abatch_addr L k24) 8192) (and (fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250) (and (@eq bool (a_cinit st) true) (Z.lt 0 (c_count (get_cls st K_BATCH_CLASS)))))))))),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    let st2 : astate := st_enq st1 ch in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : @ek_pre rc ek RNG (al_t L) (Z.of_nat (@length abatch (a_qloc st))) lst n (Z.sub UB 16) m),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    forall (id : Z),
    forall (sj' : list (bv 64)),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (HDR' : rw_cells asegs m' (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (FC' : rw_cells asegs m' UB (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH' : rw_cells asegs m' (shad UB) (@cons cell (CB (Z.to_nat gq) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat gq))) (@nil cell))),
    forall (QC' : rw_cells asegs m' (Z.add (al_t L) 80) (tcache_post g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (EKP : ek_post ek (al_t L) lst (Z.sub UB 16) n m'),
    forall (MX' : rw_cells asegs m' (Z.add AddrAS.d__ZN6__asanL8instanceE 880) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 qmb)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (DKP' : if g_drain g then and (rw_cells asegs m' (Z.add AddrAS.d__ZN6__asanL8instanceE 888) (@cons cell (C8 (Z_to_bv 64 (Z.add (g_nb g) (ek_nb ek (Z.of_nat (@length abatch (a_qloc st))))))) (@cons cell (C8 (Z_to_bv 64 (if g_full g then g_fst g else ek_fst ek (qfirst L (q_loc Q))))) (@cons cell (C8 (Z_to_bv 64 (ek_lst ek lst))) (@cons cell (C8 (Z_to_bv 64 (Z.add (g_qb g) (Z.add (a_qloc_bytes st) (ek_delta ek n))))) (@nil cell)))))) (if g_full g then rw_cells asegs m' (g_lst g) (@cons cell (C8 (Z_to_bv 64 (ek_fst ek (qfirst L (q_loc Q))))) (@nil cell)) else True) else rw_cells asegs m' (Z.add AddrAS.d__ZN6__asanL8instanceE 888) (@cons cell (C8 (Z_to_bv 64 (g_nb g))) (@cons cell (C8 (Z_to_bv 64 (g_fst g))) (@cons cell (C8 (Z_to_bv 64 (g_lst g))) (@cons cell (C8 (Z_to_bv 64 (g_qb g))) (@nil cell)))))),
    forall (STATS' : u64arr asegs m' (Z.add (al_t L) 2800) sj'),
    forall (LSJ' : @eq nat (@length (bv 64) sj') 46%nat),
    forall (UW' : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (FL' : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAM' : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (DEP' : @ADEPOT rc DI L m'),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (STATS0 : @ex (list (bv 64)) (fun sj : list (bv 64) => and (u64arr asegs m (Z.add (al_t L) 2800) sj) (@eq nat (@length (bv 64) sj) ASTATS_WORDS))),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : AQUAR L st X m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n AREQMAX)),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb)),
    forall (SC_c : or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb)),
    forall (SC_r : or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb)),
    forall (SC_p : or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb)),
    forall (SC_n : or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb)),
    forall (SC_st : or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb)),
    forall (SC_f : or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb)),
    forall (SC_d : or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb)),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (SINST : asec_inst L m),
    forall (PZ : aprim0 L m),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1r cxr : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    forall (H5 : rw_cells asegs m (Z.add mb 6128) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1r)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cxr)) (@nil cell))))))),
    forall (HUW : rw_cells asegs m (Z.add (Z.add mb 6128) 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add (Z.add mb 6128) 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add (Z.add mb 6128) 16)) (@cons cell (CB (Z.to_nat gq) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add (Z.add mb 6128) 16)) gq) (Z.sub (Z.sub (Z.div ms 8) 768) gq) 250),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (OT : and (@eq Z (Z.modulo (al_t L) 4096) 0) (and (Z.le 4096 (al_t L)) (and (Z.le (Z.add (al_t L) 4096) (@ATOP rc)) (and (sclr (al_t L) 4096) (iclr (al_t L) 4096))))),
    forall (OC : and (@eq Z (Z.modulo (al_ctx L) 4096) 0) (and (Z.le 4096 (al_ctx L)) (and (Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)) (and (sclr (al_ctx L) 65536) (iclr (al_ctx L) 65536))))),
    forall (ON : and (@eq Z (Z.modulo (al_nodes L) 4096) 0) (and (Z.le 4096 (al_nodes L)) (and (Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)) (and (sclr (al_nodes L) 1048576) (iclr (al_nodes L) 1048576))))),
    forall (OS : and (@eq Z (Z.modulo (al_store L) 4096) 0) (and (Z.le 4096 (al_store L)) (and (Z.le (Z.add (al_store L) 8388608) (@ATOP rc)) (and (sclr (al_store L) 8388608) (iclr (al_store L) 8388608))))),
    forall (kT : Z),
    forall (TBND : and (and (Z.le 0 kT) (Z.le kT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))) (Z.le (Z.mul 17594333495296 kT) (al_t L)))),
    forall (jT : Z),
    forall (TIMG : and (and (Z.le 0 jT) (Z.le jT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jT) (al_t L)))),
    forall (Ci : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (and (Z.le 0 kC) (Z.le kC 1)) (and (Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))) (Z.le (Z.mul 17594333495296 kC) (al_ctx L)))),
    forall (Ni : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (and (Z.le 0 kN) (Z.le kN 1)) (and (Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))) (Z.le (Z.mul 17594333495296 kN) (al_nodes L)))),
    forall (Si : Z.le AddrAS.img_hi (al_store L)),
    forall (kS : Z),
    forall (SBND : and (and (Z.le 0 kS) (Z.le kS 1)) (and (Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kS 18446744073709551616))) (Z.le (Z.mul 17594333495296 kS) (al_store L)))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (D_t_res : boxed (or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L)))),
    forall (D_n_res : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_nodes L)))),
    forall (D_s_res : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_store L)))),
    forall (D_c_res : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ctx L)))),
    forall (D_c_n : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (D_c_s : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (D_c_t : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (EUB : @eq Z UB (Z.add mb 6144)),
    forall (EHM : @eq Z (Z.add mb 6128) (Z.sub UB 16)),
    forall (UB16' : @eq Z (Z.modulo UB 8) 0),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z gq (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad UB) (Z.add (shad mb) 768)),
    forall (SHL : Z.le gq (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 gq),
    forall (UBS : Z.le (Z.add UB (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) Q_CACHE),
    forall (NM : Z.le (a_qglob_bytes st) Q_MAX),
    forall (LN1 : @eq nat (@length qbatchc (q_loc Q)) (@length abatch (a_qloc st))),
    forall (LN2 : @eq nat (@length qbatchc (q_glob Q)) (@length abatch (a_qglob st))),
    forall (ND2 : @List.NoDup Z (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))),
    forall (BSI : forall k : Z, iff (@In Z k (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))) (@ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) BBatch) (and (@eq Z (xb_class b) K_BATCH_CLASS) (@eq Z (xb_slot b) k)))))),
    forall (SB1 : @eq Z (a_qloc_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (Z.add (a_qloc_bytes st) (ek_delta ek n))),
    forall (SB2 : @eq Z (a_qglob_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob_bytes st)),
    forall (SB3 : @eq (list abatch) (a_qglob (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob st)),
    forall (CNT : forall _ : @eq (option astate) (enq_app st1 ch) (@None astate), Z.lt 0 (c_count (get_cls st K_BATCH_CLASS))),
    forall (ED0 : and (Z.le 0 (ek_delta ek n)) (Z.le (ek_delta ek n) (Z.add n 8192))),
    forall (EBK : or (@eq Z eb lst) (and (@eq bool (enq_is_app st) false) (@eq Z eb (abatch_addr L k24)))),
    forall (EBB : or (@eq Z eb lst) (@ex Z (fun kk : Z => and (@eq Z eb (abatch_addr L kk)) (and (and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))) (not (@In Z kk (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))))))),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add (Z.sub UB 16) 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) (Z.sub UB 16))),
    forall (GL : @eq Z (g_lst g) (qlast L (q_glob Q))),
    forall (GLST : @eq Z gl (if Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)) then qlast L (q_glob Q) else lst)),
    forall (BGEO : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le (aregion L K_BATCH_CLASS) (abatch_addr L (qb_slot q))) (and (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (al_res L) 137439023104))))),
    forall (A24 : Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF),
    forall (LSTF : or (@eq Z lst 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_loc Q)) (@eq Z lst (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) lst) (and (Z.le (Z.add lst 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) lst) (Z.le (Z.add lst 8192) (Z.add (al_res L) 137439023104))))))),
    forall (GDR : @eq bool (g_drain g) (Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (GLF : or (and (@eq bool (g_drain g) false) (@eq Z gl lst)) (and (@eq bool (g_drain g) true) (and (@eq Z gl (qlast L (q_glob Q))) (or (@eq Z gl 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_glob Q)) (@eq Z gl (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) gl) (and (Z.le (Z.add gl 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) gl) (Z.le (Z.add gl 8192) (Z.add (al_res L) 137439023104)))))))))),
    forall (EBF : or (@eq Z eb 0) (and (Z.le (aregion L K_BATCH_CLASS) eb) (and (Z.le (Z.add eb 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) eb) (Z.le (Z.add eb 8192) (Z.add (al_res L) 137439023104)))))),
    forall (ELST : @eq Z lst (qlast L (q_loc Q))),
    forall (EEB : @eq Z eb (ek_b ek lst)),
    forall (EGL : @eq Z gl (dk_glst g lst)),
    forall (EGQ : @eq Z gq (shlen (rup n 8))),
    forall (EBNZ : Z.le 17594333495296 eb),
    forall (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m'),
    forall (KF : kfactsS (@bv_unsigned 64 sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl),
    forall (SC : same_core st1 st'),
    forall (ECIN : @eq bool (a_cinit st') (a_cinit st)),
    forall (ELIVE : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st') (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st))),
    forall (ENEXT : @eq N (a_next st') (a_next st)),
    forall (ESB : @eq Z (a_space_beg st') (a_space_beg st)),
    forall (EPA : @eq Z (a_ptr_array st') (a_ptr_array st)),
    forall (CLa : forall _ : @eq bool (enq_is_app st) true, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (a_cls st)),
    forall (CLb : forall _ : @eq bool (enq_is_app st) false, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (@insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@map_insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@gmap_partial_alter Z numbers.Z.eq_dec Z_countable aclass)) K_BATCH_CLASS (cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS)) (a_cls st))),
    forall (ENRES : @eq Z (a_nres st') (a_nres st1)),
    forall (ENSEC : @eq Z (a_nsec st') (a_nsec st1)),
    forall (GCo : forall (c : Z) (_ : not (@eq Z c K_BATCH_CLASS)), @eq aclass (get_cls st' c) (get_cls st1 c)),
    forall (M24a : @eq Z (c_mapped_user (get_cls st' K_BATCH_CLASS)) (c_mapped_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24b : @eq Z (c_allocated_user (get_cls st' K_BATCH_CLASS)) (c_allocated_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24c : @eq Z (c_num_freed (get_cls st' K_BATCH_CLASS)) (c_num_freed (get_cls st1 K_BATCH_CLASS))),
    forall (M24d : @eq Z (c_mapped_free_array (get_cls st' K_BATCH_CLASS)) (c_mapped_free_array (get_cls st1 K_BATCH_CLASS))),
    let X' : aconc := xfreeS X (enq_is_app st) k24 in
    forall (GC24 : @eq aclass (get_cls st' K_BATCH_CLASS) (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st' c') (get_cls st c')),
    forall (NDS : forall c' : Z, @eq Z (ndist st' c') (ndist st c')),
    forall (MC' : forall c' : Z, @eq Z (max_count st' c') (max_count st c')),
    forall (WFst1 : @awf rc L st1 X),
    forall (WF' : @awf rc L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : @athread rc L st' X' m'),
    forall (BDIS : forall (q1 q2 : qbatchc) (_ : @In qbatchc q1 (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @In qbatchc q2 (@app qbatchc (q_loc Q) (q_glob Q))), or (@eq Z (abatch_addr L (qb_slot q1)) (abatch_addr L (qb_slot q2))) (or (Z.le (Z.add (abatch_addr L (qb_slot q1)) 8192) (abatch_addr L (qb_slot q2))) (Z.le (Z.add (abatch_addr L (qb_slot q2)) 8192) (abatch_addr L (qb_slot q1))))),
    forall (KDIS : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @eq bool (enq_is_app st) false), or (Z.le (Z.add (abatch_addr L k24) 8192) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (abatch_addr L k24))),
    forall (RC : forall (c1 c2 : Z) (_ : Z.lt c1 c2), Z.le (Z.add (aregion L c1) K_REGION) (aregion L c2)),
    forall (CLS' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), and (aregion_cells L st' m' c'') (and (afreearray L st' X' m' c'') (and (aslots L st' X' m' c'') (aslot_shadow L st' X' m' c'')))),
    forall (AVL' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), ashadow_avail L st' m' c''),
    forall (PD : @Permutation achunk (sec_chunks_of st') (sec_chunks_of st)),
    forall (NOTL : not (sec_live st' ch)),
    forall (LVE : forall (j : nat) (c : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk c)) (_ : not (@eq nat j i)), iff (sec_live st' c) (sec_live st c)),
    forall (D_t_p : or (Z.le (Z.add (al_t L) 4096) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_t L))),
    forall (D_p_r : or (Z.le (Z.add (al_ptr_array L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ptr_array L))),
    forall (D_n_p : or (Z.le (Z.add (al_nodes L) 1048576) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_nodes L))),
    forall (D_s_p : or (Z.le (Z.add (al_store L) 8388608) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_store L))),
    forall (OP : and (@eq Z (Z.modulo (al_ptr_array L) 4096) 0) (and (Z.le 4096 (al_ptr_array L)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)) (and (sclr (al_ptr_array L) 8388608) (iclr (al_ptr_array L) 8388608))))),
    forall (OPi : Z.le AddrAS.img_hi (al_ptr_array L)),
    forall (OPa : Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)),
    forall (kP : Z),
    forall (OPs : and (and (Z.le 0 kP) (Z.le kP 1)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (Z.add 2147446784 (Z.mul kP 18446744073709551616))) (Z.le (Z.mul 17594333495296 kP) (al_ptr_array L)))),
    forall (HS' : @ASEC_of rc L st' X' m'),
    forall (BL' : @ablocks rc L st' X' (lb_remove p LB)),
    forall (FKD : forall (cls FA sz : Z) (_ : @In ablock {| ab_kind := ABFake cls; ab_addr := FA; ab_size := sz |} LB), and (Z.le (al_fake L) FA) (and (Z.le 0 sz) (Z.le (Z.add FA sz) (Z.add (al_fake L) 11571200)))),
    forall (FKO : and (@eq Z (Z.modulo (al_fake L) 4096) 0) (and (Z.le 4096 (al_fake L)) (and (Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)) (and (sclr (al_fake L) 11571200) (iclr (al_fake L) 11571200))))),
    forall (FKi : Z.le AddrAS.img_hi (al_fake L)),
    forall (FKa : Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)),
    forall (kF : Z),
    forall (FBND : and (and (Z.le 0 kF) (Z.le kF 1)) (and (Z.le (Z.add (al_fake L) 11571200) (Z.add 2147446784 (Z.mul kF 18446744073709551616))) (Z.le (Z.mul 17594333495296 kF) (al_fake L)))),
    forall (D_t_f : boxed (or (Z.le (Z.add (al_t L) 4096) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_t L)))),
    forall (D_f_res : boxed (or (Z.le (Z.add (al_fake L) 11571200) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_fake L)))),
    forall (D_n_f : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_nodes L)))),
    forall (D_s_f : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_store L)))),
    forall (SHB : and (Z.le 2148429312 (shad UB)) (Z.le (Z.add (shad UB) gq) 17594333495296)),
    forall (HFK' : AFK L (lb_remove p LB) m'),
    forall (QH : @eq Z (qhdr L ch 0) (Z.sub UB 16)),
    forall (GNB : @eq Z (g_nb g) (Z.of_nat (@length abatch (a_qglob st)))),
    forall (GFST : @eq Z (g_fst g) (qfirst L (q_glob Q))),
    forall (GQB : @eq Z (g_qb g) (a_qglob_bytes st)),
    forall (GFU : @eq bool (g_full g) match a_qglob st with | @nil _ => false | @cons _ _ _ => true end),
    forall (NUM' : B st'),
    forall (DRN : forall _ : Z.lt Q_CACHE (a_qloc_bytes st2), and (@eq (list abatch) (a_qloc st') (@nil abatch)) (and (@eq Z (a_qloc_bytes st') 0) (and (@eq (list abatch) (a_qglob st') (@app abatch (a_qglob st2) (a_qloc st2))) (@eq Z (a_qglob_bytes st') (Z.add (a_qglob_bytes st2) (a_qloc_bytes st2)))))),
    forall (NDR : forall _ : Z.le (a_qloc_bytes st2) Q_CACHE, @eq astate st' st2),
    forall (QK' : aquar_glob_const_mb qmb m'),
    forall (IA' : aintal true m'),
    forall (BLST : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : not (@eq Z (abatch_addr L (qb_slot q)) lst)), or (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) lst) (or (Z.le (Z.add lst 8192) (abatch_addr L (qb_slot q))) (@eq Z lst 0))),
    forall (BFR : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst -> abatch_addr L (qb_slot q) <> gl -> disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (abatch_addr L (qb_slot q)) 8192),
    @ex qconc (fun Q' : qconc => AQUAR_mb qmb B L st' X' Q' m').
  Proof.
    intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK ch LIVE HIN NQM UB HDR B1 B13 CTX NEWF st1 st2 st' NUMB ek lst EK CEIL LO m' g id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP MX' DKP' STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f SHB HFK' QH GNB GFST GQB GFU NUM' DRN NDR QK' IA' BLST BFR.
    pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
    pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
    pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
    pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
    pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
    pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
    pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
    pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
    pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    subst ek. unfold ek_of in EKP, EK, QC', DKP', EEB, SB1, GDR, GL, GLST.
    destruct (enq_is_app st) eqn:EA; cbn [ek_nb ek_fst ek_lst ek_delta ek_b ek_post ek_pre] in EKP, EK, QC', DKP', EEB, SB1, GDR, GL, GLST.
    -  
      destruct EKP as (LB' & LA' & [bs LJ'] & _). destruct EK as (_ & _ & CNT' & _ & _ & _ & _ & LEN & _).
       
      pose proof EA as EA0. unfold enq_is_app in EA0. destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [discriminate|].
      assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
      destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [|NFULL]; [discriminate|]. clear EA0.
      set (l := rev rl) in *. set (bl := blr) in *.
      assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; clear; lia).
      assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]) by (apply app_removelast_last; destruct (q_loc Q); [cbn in LQ; clear -LQ; lia| discriminate]).
      set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
      assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; clear -LN1; lia).
      assert (LST : List.last (a_qloc st) dummy_batch = bl) by (rewrite QL; apply last_app1). rewrite LST in *.
      assert (QLST : lst = abatch_addr L (qb_slot qz)) by (rewrite ELST, QQ; apply qlast_app1).
      set (bl' := mkABatch (b_count bl + 1) (b_size bl + n) (ch :: b_chunks bl)) in *.
      set (qz' := mkQB (qb_slot qz) (0 :: qb_ks qz)) in *.
      assert (EAPP : enq_app st1 ch = Some (set_qloc (l ++ [bl']) (a_qloc_bytes st1 + n) st1)).
      { unfold enq_app. change (a_qloc st1) with (a_qloc st). rewrite RV. fold bl. replace (b_count bl =? Q_BATCH) with false by (symmetry; apply Z.eqb_neq; exact NFULL).
        subst bl'. reflexivity. }
      assert (Q2 : a_qloc st2 = l ++ [bl'] /\ a_qloc_bytes st2 = a_qloc_bytes st + n /\ a_qglob st2 = a_qglob st /\ a_qglob_bytes st2 = a_qglob_bytes st).
      { subst st2. unfold st_enq. rewrite EAPP. subst st1. cbn. repeat split; reflexivity. }
      destruct Q2 as (QL2 & QB2 & QG2 & QGB2).
       
      unfold abatches in ABL, ABG. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
      cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
      assert (ABl' : abatches_to L m' l ql (hd 0 (qaddrs L [qz']))).
      { cbn [qaddrs map hd qz' qb_slot]. cbn [qaddrs map hd] in ABl. eapply abatches_to_frame; [exact MUn | exact WM | exact ABl |].
        intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; left; exact Hq).
        assert (NEq : abatch_addr L (qb_slot q) <> lst).
        { rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
          apply (bslots_nodup_split L st X Q CP qs1 q qs2 qz (q_glob Q)); [rewrite QQ, EQl; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
          pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qz ltac:(apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity)).
          unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
        apply BFR; [exact INq | exact NEq |].
        destruct GLF as [[_ E]|(GD & GQL & [Z0|((qg & Hqg & Eqg) & _)])]; [rewrite E; exact NEq| rewrite Z0; destruct (BGEO q INq) as (_ & _ & F3 & _); clear -F3 RES RHI; lia|].
        rewrite Eqg. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl). apply in_split in Hqg. destruct Hqg as (gs1 & gs2 & EQg).
        apply (bslots_nodup_split L st X Q CP qs1 q (qs2 ++ [qz] ++ gs1) qg gs2); [rewrite QQ, EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
        pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qg ltac:(apply in_or_app; right; rewrite EQg; apply in_or_app; right; left; reflexivity)).
        unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
      assert (ABz' : abatch_cells L m' bl' qz' 0).
      { unfold abatch_cells. cbv zeta. cbn [qb_slot qb_ks b_size b_count b_chunks bl' qz']. rewrite <- QLST. rewrite qhdrs_cons, map_app. cbn [map qhdr]. rewrite QH.
        split; [exact LB'|]. split; [exact LA'|]. split; [| split; [cbn [length]; rewrite Z4; clear; lia| split; [cbn [length]; rewrite Z5; reflexivity| unfold Q_BATCH in *; clear -CNT' Z6; lia]]].
        exists bs. unfold Q_BATCH_BYTES. exact LJ'. }
      assert (ABL' : abatches_to L m' (l ++ [bl']) (ql ++ [qz']) 0).
      { apply abatches_to_app; [exact LNl|]. split; [exact ABl'|]. cbn. split; [exact ABz'| exact I]. }
      assert (CP2 : qcoupled L st2 X' (mkQConc (ql ++ [qz']) (q_glob Q) true (q_pend Q))).
      { subst X'. unfold xfreeS. apply (qcoupled_app_sec L st X Q mb ms n CP st2 l bl ql qz true 0 QL QQ QL2 QG2). }
      subst qz'.
      destruct (Z.lt_ge_cases Q_CACHE (a_qloc_bytes st2)) as [DR|NDRN].
      +  
        destruct (DRN DR) as (QL3 & QB3 & QG3 & QGB3).
        assert (GD : g_drain g = true) by (rewrite GDR; apply Z.ltb_lt; rewrite <- QB2; exact DR).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        destruct DKP' as [GC' GLN].
         
        exists (mkQConc [] (q_glob Q ++ (ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}])) true (q_pend Q)).
        apply (aquar_drain qmb B L st2 st' X' (mkQConc (ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}]) (q_glob Q) true (q_pend Q)) m');
          cbn [q_loc q_glob q_ia q_pend].
        * exact QL3.
        * exact QB3.
        * exact QG3.
        * exact QGB3.
        * rewrite QG2. exact LN2.
        * exact QK'.
        * exact QC'.
        * rewrite QG2, QL2, QGB2, QB2.
          rewrite length_app, Nat2Z.inj_add, <- GNB. rewrite length_app. cbn [length].
          replace (Z.of_nat (length l + 1)) with (Z.of_nat (length (a_qloc st))) by (rewrite QL, length_app; cbn; reflexivity).
          rewrite qlast_app by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate). rewrite qlast_reslot, <- QQ, <- ELST.
          assert (FE : qfirst L (q_glob Q ++ ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}]) = (if g_full g then g_fst g else qfirst L (q_loc Q))).
          { rewrite GFU, GFST. destruct (a_qglob st) eqn:QG0.
            - replace (q_glob Q) with (@nil qbatchc) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). cbn [app]. rewrite qfirst_reslot, <- QQ. reflexivity.
            - apply qfirst_app. destruct (q_glob Q); [cbn in LN2; discriminate| discriminate]. }
          rewrite FE, <- GQB. exact GC'.
        *  
          rewrite QG2. rewrite hd_qaddrs by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate). rewrite qfirst_reslot, <- QQ.
          apply (abatches_relink L _ m m' (a_qglob st) (q_glob Q) (qfirst L (q_loc Q)) MUn WM LN2 ABG).
          -- exact (qaddrs_nodup_r L (q_loc Q) (q_glob Q) ND2).
          -- intros q Hq NE. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
             apply BFR; [exact INq | | rewrite EGL; unfold dk_glst; rewrite GD, GL; exact NE].
             rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (gs1 & gs2 & EQg).
             apply (bslots_nodup_split L st X Q CP ql qz gs1 q gs2); [rewrite QQ, EQg; rewrite <- ?app_assoc; cbn [app]; reflexivity|].
             unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia.
          -- intros GNE A8 kk HA HK KK0.
             assert (QQg : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]) by (apply app_removelast_last; exact GNE).
             set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
             assert (QGLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQg; apply qlast_app1).
             rewrite QGLST in HA, HK. unfold Q_BATCH_BYTES in HK.
             assert (GLS : gl = abatch_addr L (qb_slot qgz)) by (rewrite EGL; unfold dk_glst; rewrite GD, GL, QGLST; reflexivity).
             assert (NGL : abatch_addr L (qb_slot qgz) <> lst).
             { rewrite QLST. intros E. apply (bslots_nodup_split L st X Q CP ql qz qg qgz []); [rewrite QQ, QQg; rewrite <- ?app_assoc; cbn [app]; reflexivity|].
               unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
             assert (INgz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; rewrite QQg; apply in_or_app; right; left; reflexivity).
             destruct (BGEO qgz INgz) as (_ & _ & F3 & F4). pose proof (BLST qgz INgz NGL) as DL.
             assert (DE : eb = lst \/ abatch_addr L (qb_slot qgz) + 8192 <= eb \/ eb + 8192 <= abatch_addr L (qb_slot qgz)).
             { destruct EBK as [E|[EA' E]]; [left; exact E| discriminate]. }
             apply Kres; clear -F3 F4 RES RHI DL DE GLS HA HK KK0; lia.
          -- intros GNE. rewrite GFU in GLN.
             destruct (a_qglob st) as [|bg0 lg0] eqn:QG0; [exfalso; destruct (q_glob Q); [apply GNE; reflexivity| cbn in LN2; discriminate]|].
             cbv iota beta in GLN. rewrite GL in GLN. exact GLN.
        * rewrite QL2. exact ABL'.
        * exact IA'.
        * exact CP2.
        * exact NUM'.
      +  
        pose proof (NDR NDRN) as EST. 
        assert (GD : g_drain g = false) by (rewrite GDR; apply Z.ltb_ge; rewrite <- QB2; exact NDRN).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        exists (mkQConc (ql ++ [{| qb_slot := qb_slot qz; qb_ks := 0 :: qb_ks qz |}]) (q_glob Q) true (q_pend Q)). unfold AQUAR_mb. cbn [q_loc q_glob q_ia].
        rewrite EST, QL2, QG2, QB2, QGB2.
        split; [exact QK'|]. split; [| split; [| split; [exact IA'| split]]].
        * split; [| exact ABL'].
          rewrite length_app, qfirst_reslot, qlast_reslot, <- QQ, <- ELST. cbn [length].
          replace (Z.of_nat (length l + 1)) with (Z.of_nat (length (a_qloc st))) by (rewrite QL, length_app; cbn; reflexivity). exact QC'.
        * split; [rewrite <- GNB, <- GFST, <- GL, <- GQB; exact DKP'|].
          unfold abatches. eapply abatches_to_frame; [exact MUn | exact WM | exact ABG |].
          intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
          assert (NEq : abatch_addr L (qb_slot q) <> lst).
          { rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (gs1 & gs2 & EQg).
            apply (bslots_nodup_split L st X Q CP ql qz gs1 q gs2); [rewrite QQ, EQg; rewrite <- ?app_assoc; cbn [app]; reflexivity|].
            pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qz ltac:(apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity)).
            unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
          apply BFR; [exact INq | exact NEq | rewrite EGL; unfold dk_glst; rewrite GD; exact NEq].
        * first [rewrite EST | idtac]. exact CP2.
        * first [rewrite <- EST | idtac]. exact NUM'.
    -  
      destruct (NEWF eq_refl) as (NK24 & NB24 & KK24 & NIB & JK24 & FK & CIN & POS).
      destruct EKP as (C24' & [stj' SJ'] & NBc & NAc & [bs NJc] & OLDc).
      assert (EAPP : enq_app st1 ch = None).
      { destruct (enq_app st1 ch) as [sx|] eqn:EAPP; [exfalso| reflexivity].
        assert (EA1 : enq_is_app st1 = true) by (apply (proj2 (enq_is_app_spec st1 ch)); eexists; exact EAPP).
        change (enq_is_app st1) with (enq_is_app st) in EA1. congruence. }
      set (nbt := mkABatch 1 (n + 8192) [ch]) in *.
      set (qn := mkQB k24 [0]) in *.
      assert (Q2 : a_qloc st2 = a_qloc st ++ [nbt] /\ a_qloc_bytes st2 = a_qloc_bytes st + (n + 8192) /\ a_qglob st2 = a_qglob st /\ a_qglob_bytes st2 = a_qglob_bytes st).
      { subst st2. unfold st_enq. rewrite EAPP. pose proof (enq_new_core ch st1) as (_ & E1 & E2 & _ & E3 & E4 & _).
        rewrite E1, E2, E3, E4. subst st1 nbt. unfold ch. cbn [a_qloc a_qloc_bytes a_qglob a_qglob_bytes set_live chunk_size]. fold ch. unfold Q_BATCH_BYTES.
        split; [reflexivity|]. split; [clear; lia|]. split; reflexivity. }
      destruct Q2 as (QL2 & QB2 & QG2 & QGB2).
      assert (FSTE : (if match a_qloc st with [] => false | _ :: _ => true end then qfirst L (q_loc Q) else abatch_addr L k24) = qfirst L (q_loc Q ++ [qn])).
      { rewrite qfirst_app_r. subst qn; cbn [qb_slot]. generalize LN1. clear. generalize (a_qloc st) (q_loc Q).
        intros [|x1 r1] [|x2 r2] LL; cbn in LL; first [reflexivity | discriminate]. }
      rewrite FSTE in QC'. rewrite FSTE in DKP'.
      assert (QLST' : qlast L (q_loc Q ++ [qn]) = abatch_addr L k24) by (subst qn; apply qlast_app1).
       
      assert (GNL : forall q, In q (q_glob Q) -> abatch_addr L (qb_slot q) <> lst).
      { intros q Hq E. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
        destruct LSTF as [Z0|((q' & Hq' & Eq') & _)].
        - destruct (BGEO q INq) as (_ & _ & F3 & _). clear -F3 RES RHI E Z0. lia.
        - apply in_split in Hq. destruct Hq as (gs1 & gs2 & EQg). apply in_split in Hq'. destruct Hq' as (qs1 & qs2 & EQl).
          apply (bslots_nodup_split L st X Q CP qs1 q' (qs2 ++ gs1) q gs2); [rewrite EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
          pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP q' ltac:(apply in_or_app; left; rewrite EQl; apply in_or_app; right; left; reflexivity)).
          rewrite Eq' in E. unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
       
      assert (ABO' : abatches_to L m' (a_qloc st) (q_loc Q) (abatch_addr L k24)).
      { destruct (a_qloc st) as [|b0 l0] eqn:QL0.
        - replace (q_loc Q) with (@nil qbatchc) by (destruct (q_loc Q); [reflexivity| cbn in LN1; discriminate]). exact I.
        - cbv iota beta in OLDc. destruct OLDc as [OLD1 OLD2]. rewrite <- QL0 in *.
          assert (LNE : a_qloc st <> []) by (rewrite QL0; discriminate).
          assert (QL : a_qloc st = removelast (a_qloc st) ++ [List.last (a_qloc st) dummy_batch]) by (apply app_removelast_last; exact LNE).
          assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL0; cbn; clear; lia).
          assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]) by (apply app_removelast_last; destruct (q_loc Q); [cbn in LQ; clear -LQ; lia| discriminate]).
          set (l := removelast (a_qloc st)) in *. set (bl := List.last (a_qloc st) dummy_batch) in *.
          set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
          assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; clear -LN1; lia).
          assert (QLST : lst = abatch_addr L (qb_slot qz)) by (rewrite ELST, QQ; apply qlast_app1).
          assert (FULL : b_count bl = Q_BATCH).
          { pose proof EA as EA0. unfold enq_is_app in EA0. rewrite QL, rev_unit in EA0. cbv iota beta in EA0.
            revert EA0. destruct (Z.eqb_spec (b_count bl) Q_BATCH) as [E|NE]; intros EA0; [exact E| discriminate]. }
          unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
          cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
          rewrite QL, QQ. apply abatches_to_app; [exact LNl|]. split.
          + cbn [qaddrs map hd]. eapply abatches_to_frame; [exact MUn | exact WM | exact ABl |].
            intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; left; exact Hq).
            assert (NEq : abatch_addr L (qb_slot q) <> lst).
            { rewrite QLST. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
              apply (bslots_nodup_split L st X Q CP qs1 q qs2 qz (q_glob Q)); [rewrite QQ, EQl; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
              pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qz ltac:(apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity)).
              unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia. }
            apply BFR; [exact INq | exact NEq |].
            destruct GLF as [[_ E]|(GD & GQL & [Z0|((qg & Hqg & Eqg) & _)])]; [rewrite E; exact NEq| rewrite Z0; destruct (BGEO q INq) as (_ & _ & F3 & _); clear -F3 RES RHI; lia|].
            rewrite Eqg. intros E. apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl). apply in_split in Hqg. destruct Hqg as (gs1 & gs2 & EQg).
            apply (bslots_nodup_split L st X Q CP qs1 q (qs2 ++ [qz] ++ gs1) qg gs2); [rewrite QQ, EQl, EQg; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity|].
            pose proof (bslot_range L st X Q WF CP q INq). pose proof (bslot_range L st X Q WF CP qg ltac:(apply in_or_app; right; rewrite EQg; apply in_or_app; right; left; reflexivity)).
            unfold abatch_addr, aslot_addr in E. rewrite size_of_class_24 in E. clear -E. lia.
          + cbn [abatches_to]. split; [| exact I].
            unfold abatch_cells. cbv zeta. change (hd (abatch_addr L k24) (qaddrs L [])) with (abatch_addr L k24). rewrite <- QLST.
            split; [rewrite FULL; exact OLD1|]. split; [exact OLD2|]. split; [| split; [exact Z4| split; [exact Z5| exact Z6]]].
            rewrite FULL. replace (Q_BATCH_BYTES - 24 - 8 * Q_BATCH) with 0 by reflexivity. unfold Q_BATCH. apply junk_nil; (destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [clear -Z0; lia | atop_facts; clear -F3 F4 RES RHI; lia]). }
       
      assert (ABN' : abatch_cells L m' nbt qn 0).
      { unfold abatch_cells. cbv zeta. subst nbt qn. cbn [qb_slot qb_ks b_size b_count b_chunks]. rewrite qhdrs_cons. cbn [qhdrs app map qhdr]. rewrite QH.
        split; [exact NBc|]. split; [exact NAc|]. split; [exists bs; unfold Q_BATCH_BYTES; exact NJc|]. split; [reflexivity|]. split; [reflexivity| unfold Q_BATCH; clear; lia]. }
      assert (ABL' : abatches_to L m' (a_qloc st ++ [nbt]) (q_loc Q ++ [qn]) 0).
      { apply abatches_to_app; [exact LN1|]. split; [cbn [qaddrs map hd]; subst qn; cbn [qb_slot]; exact ABO'|]. cbn [abatches_to]. split; [exact ABN'| exact I]. }
      assert (CP2 : qcoupled L st2 X' (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true (q_pend Q))).
      { subst X' qn nbt. rewrite ?EA. unfold xfreeS. cbv iota beta.
        apply (qcoupled_new_sec L st X Q mb ms n WF CP st2 k24 (c_count (get_cls st K_BATCH_CLASS)) (n + 8192) true 0 eq_refl POS NK24 QL2 QG2). }
      destruct (Z.lt_ge_cases Q_CACHE (a_qloc_bytes st2)) as [DR|NDRN].
      +  
        destruct (DRN DR) as (QL3 & QB3 & QG3 & QGB3).
        assert (GD : g_drain g = true) by (rewrite GDR; apply Z.ltb_lt; rewrite <- QB2; exact DR).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        destruct DKP' as [GC' GLN].
         
        exists (mkQConc [] (q_glob Q ++ (q_loc Q ++ [qn])) true (q_pend Q)).
        apply (aquar_drain qmb B L st2 st' X' (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true (q_pend Q)) m'); cbn [q_loc q_glob q_ia q_pend].
        * exact QL3.
        * exact QB3.
        * exact QG3.
        * exact QGB3.
        * rewrite QG2. exact LN2.
        * exact QK'.
        * exact QC'.
        * rewrite QG2, QL2, QGB2, QB2.
          rewrite length_app, Nat2Z.inj_add, <- GNB. rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1.
          rewrite qlast_app by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate). rewrite QLST'.
          assert (FE : qfirst L (q_glob Q ++ q_loc Q ++ [qn]) = (if g_full g then g_fst g else qfirst L (q_loc Q ++ [qn]))).
          { rewrite GFU, GFST. destruct (a_qglob st) eqn:QG0.
            - replace (q_glob Q) with (@nil qbatchc) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). reflexivity.
            - apply qfirst_app. destruct (q_glob Q); [cbn in LN2; discriminate| discriminate]. }
          rewrite FE, <- GQB. exact GC'.
        *  
          rewrite QG2. rewrite hd_qaddrs by (intros Enil; apply app_eq_nil in Enil; destruct Enil as [_ Enil]; discriminate).
          apply (abatches_relink L _ m m' (a_qglob st) (q_glob Q) (qfirst L (q_loc Q ++ [qn])) MUn WM LN2 ABG).
          -- exact (qaddrs_nodup_r L (q_loc Q) (q_glob Q) ND2).
          -- intros q Hq NE. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
             apply BFR; [exact INq | exact (GNL q Hq) | rewrite EGL; unfold dk_glst; rewrite GD, GL; exact NE].
          -- intros GNE A8 kk HA HK KK0.
             assert (QQg : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]) by (apply app_removelast_last; exact GNE).
             set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
             assert (QGLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQg; apply qlast_app1).
             rewrite QGLST in HA, HK. unfold Q_BATCH_BYTES in HK.
             assert (GLS : gl = abatch_addr L (qb_slot qgz)) by (rewrite EGL; unfold dk_glst; rewrite GD, GL, QGLST; reflexivity).
             assert (INgzg : In qgz (q_glob Q)) by (rewrite QQg; apply in_or_app; right; left; reflexivity).
             assert (INgz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact INgzg).
             pose proof (GNL qgz INgzg) as NGL.
             destruct (BGEO qgz INgz) as (_ & _ & F3 & F4). pose proof (BLST qgz INgz NGL) as DL.
             pose proof (KDIS qgz INgz eq_refl) as DE.
             apply Kres; clear -F3 F4 RES RHI DL DE EEB GLS HA HK KK0; lia.
          -- intros GNE. rewrite GFU in GLN.
             destruct (a_qglob st) as [|bg0 lg0] eqn:QG0; [exfalso; destruct (q_glob Q); [apply GNE; reflexivity| cbn in LN2; discriminate]|].
             cbv iota beta in GLN. rewrite GL in GLN. exact GLN.
        * rewrite QL2. exact ABL'.
        * exact IA'.
        * exact CP2.
        * exact NUM'.
      +  
        pose proof (NDR NDRN) as EST.
        assert (GD : g_drain g = false) by (rewrite GDR; apply Z.ltb_ge; rewrite <- QB2; exact NDRN).
        unfold tcache_post in QC'. rewrite GD in DKP', QC'.
        exists (mkQConc (q_loc Q ++ [qn]) (q_glob Q) true (q_pend Q)). unfold AQUAR_mb. cbn [q_loc q_glob q_ia].
        rewrite EST, QL2, QG2, QB2, QGB2.
        split; [exact QK'|]. split; [| split; [| split; [exact IA'| split]]].
        * split; [| exact ABL'].
          rewrite length_app. cbn [length]. rewrite Nat2Z.inj_add. change (Z.of_nat 1) with 1. rewrite QLST'. exact QC'.
        * split; [rewrite <- GNB, <- GFST, <- GL, <- GQB; exact DKP'|].
          unfold abatches. eapply abatches_to_frame; [exact MUn | exact WM | exact ABG |].
          intros q Hq. assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
          apply BFR; [exact INq | exact (GNL q Hq) | rewrite EGL; unfold dk_glst; rewrite GD; exact (GNL q Hq)].
        * first [rewrite EST | idtac]. exact CP2.
        * first [rewrite <- EST | idtac]. exact NUM'.
  Qed.

   
  Local Lemma asf_store_hfk :
    forall (qmb : Z),
    forall (B : forall _ : astate, Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : bv 64),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (p : aptr),
    forall (mb ms n b1 ctx A lo k24 : Z),
    forall (stj : bv 64),
    forall (chunks : list (bv 64)),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (AQ : AQUAR_at L st X Q m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : AFK L LB m),
    let ch : achunk := CSec mb ms n in
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (NQM : Z.le n Q_MAX),
    let UB : Z := Z.add mb 6144 in
    forall (HDR : rw_cells asegs m (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B13 : @eq Z (Z.land b1 3) 1),
    forall (CTX : and (Z.le 0 ctx) (Z.lt ctx (Z.pow 2 31))),
    forall (NEWF : forall _ : @eq bool (enq_is_app st) false, and (@eq (option Z) (@nth_error Z (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1))) (@Some Z k24)) (and (@eq (option xbusy) (busy_of X K_BATCH_CLASS k24) (@None xbusy)) (and (and (Z.le 0 k24) (Z.lt k24 (ndist st K_BATCH_CLASS))) (and (not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))) (and (junk_at m (abatch_addr L k24) 8192) (and (fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250) (and (@eq bool (a_cinit st) true) (Z.lt 0 (c_count (get_cls st K_BATCH_CLASS)))))))))),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    let st2 : astate := st_enq st1 ch in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : @ek_pre rc ek RNG (al_t L) (Z.of_nat (@length abatch (a_qloc st))) lst n (Z.sub UB 16) m),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    forall (id : Z),
    forall (sj' : list (bv 64)),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (HDR' : rw_cells asegs m' (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (FC' : rw_cells asegs m' UB (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH' : rw_cells asegs m' (shad UB) (@cons cell (CB (Z.to_nat gq) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat gq))) (@nil cell))),
    forall (QC' : rw_cells asegs m' (Z.add (al_t L) 80) (tcache_post g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (EKP : ek_post ek (al_t L) lst (Z.sub UB 16) n m'),
    forall (DKP : dk_post_mb qmb g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)) m'),
    forall (STATS' : u64arr asegs m' (Z.add (al_t L) 2800) sj'),
    forall (LSJ' : @eq nat (@length (bv 64) sj') 46%nat),
    forall (UW' : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (FL' : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAM' : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (DEP' : @ADEPOT rc DI L m'),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (STATS0 : @ex (list (bv 64)) (fun sj : list (bv 64) => and (u64arr asegs m (Z.add (al_t L) 2800) sj) (@eq nat (@length (bv 64) sj) ASTATS_WORDS))),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : AQUAR L st X m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n AREQMAX)),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb)),
    forall (SC_c : or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb)),
    forall (SC_r : or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb)),
    forall (SC_p : or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb)),
    forall (SC_n : or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb)),
    forall (SC_st : or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb)),
    forall (SC_f : or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb)),
    forall (SC_d : or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb)),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (SINST : asec_inst L m),
    forall (PZ : aprim0 L m),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1r cxr : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    forall (H5 : rw_cells asegs m (Z.add mb 6128) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1r)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cxr)) (@nil cell))))))),
    forall (HUW : rw_cells asegs m (Z.add (Z.add mb 6128) 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add (Z.add mb 6128) 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add (Z.add mb 6128) 16)) (@cons cell (CB (Z.to_nat gq) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add (Z.add mb 6128) 16)) gq) (Z.sub (Z.sub (Z.div ms 8) 768) gq) 250),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (OT : and (@eq Z (Z.modulo (al_t L) 4096) 0) (and (Z.le 4096 (al_t L)) (and (Z.le (Z.add (al_t L) 4096) (@ATOP rc)) (and (sclr (al_t L) 4096) (iclr (al_t L) 4096))))),
    forall (OC : and (@eq Z (Z.modulo (al_ctx L) 4096) 0) (and (Z.le 4096 (al_ctx L)) (and (Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)) (and (sclr (al_ctx L) 65536) (iclr (al_ctx L) 65536))))),
    forall (ON : and (@eq Z (Z.modulo (al_nodes L) 4096) 0) (and (Z.le 4096 (al_nodes L)) (and (Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)) (and (sclr (al_nodes L) 1048576) (iclr (al_nodes L) 1048576))))),
    forall (OS : and (@eq Z (Z.modulo (al_store L) 4096) 0) (and (Z.le 4096 (al_store L)) (and (Z.le (Z.add (al_store L) 8388608) (@ATOP rc)) (and (sclr (al_store L) 8388608) (iclr (al_store L) 8388608))))),
    forall (kT : Z),
    forall (TBND : and (and (Z.le 0 kT) (Z.le kT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))) (Z.le (Z.mul 17594333495296 kT) (al_t L)))),
    forall (jT : Z),
    forall (TIMG : and (and (Z.le 0 jT) (Z.le jT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jT) (al_t L)))),
    forall (Ci : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (and (Z.le 0 kC) (Z.le kC 1)) (and (Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))) (Z.le (Z.mul 17594333495296 kC) (al_ctx L)))),
    forall (Ni : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (and (Z.le 0 kN) (Z.le kN 1)) (and (Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))) (Z.le (Z.mul 17594333495296 kN) (al_nodes L)))),
    forall (Si : Z.le AddrAS.img_hi (al_store L)),
    forall (kS : Z),
    forall (SBND : and (and (Z.le 0 kS) (Z.le kS 1)) (and (Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kS 18446744073709551616))) (Z.le (Z.mul 17594333495296 kS) (al_store L)))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (D_t_res : boxed (or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L)))),
    forall (D_n_res : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_nodes L)))),
    forall (D_s_res : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_store L)))),
    forall (D_c_res : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ctx L)))),
    forall (D_c_n : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (D_c_s : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (D_c_t : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (EUB : @eq Z UB (Z.add mb 6144)),
    forall (EHM : @eq Z (Z.add mb 6128) (Z.sub UB 16)),
    forall (UB16' : @eq Z (Z.modulo UB 8) 0),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z gq (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad UB) (Z.add (shad mb) 768)),
    forall (SHL : Z.le gq (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 gq),
    forall (UBS : Z.le (Z.add UB (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) Q_CACHE),
    forall (NM : Z.le (a_qglob_bytes st) Q_MAX),
    forall (LN1 : @eq nat (@length qbatchc (q_loc Q)) (@length abatch (a_qloc st))),
    forall (LN2 : @eq nat (@length qbatchc (q_glob Q)) (@length abatch (a_qglob st))),
    forall (ND2 : @List.NoDup Z (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))),
    forall (BSI : forall k : Z, iff (@In Z k (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))) (@ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) BBatch) (and (@eq Z (xb_class b) K_BATCH_CLASS) (@eq Z (xb_slot b) k)))))),
    forall (SB1 : @eq Z (a_qloc_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (Z.add (a_qloc_bytes st) (ek_delta ek n))),
    forall (SB2 : @eq Z (a_qglob_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob_bytes st)),
    forall (SB3 : @eq (list abatch) (a_qglob (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob st)),
    forall (CNT : forall _ : @eq (option astate) (enq_app st1 ch) (@None astate), Z.lt 0 (c_count (get_cls st K_BATCH_CLASS))),
    forall (ED0 : and (Z.le 0 (ek_delta ek n)) (Z.le (ek_delta ek n) (Z.add n 8192))),
    forall (EBK : or (@eq Z eb lst) (and (@eq bool (enq_is_app st) false) (@eq Z eb (abatch_addr L k24)))),
    forall (EBB : or (@eq Z eb lst) (@ex Z (fun kk : Z => and (@eq Z eb (abatch_addr L kk)) (and (and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))) (not (@In Z kk (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))))))),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add (Z.sub UB 16) 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) (Z.sub UB 16))),
    forall (GL : @eq Z (g_lst g) (qlast L (q_glob Q))),
    forall (GLST : @eq Z gl (if Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)) then qlast L (q_glob Q) else lst)),
    forall (BGEO : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le (aregion L K_BATCH_CLASS) (abatch_addr L (qb_slot q))) (and (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (al_res L) 137439023104))))),
    forall (A24 : Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF),
    forall (LSTF : or (@eq Z lst 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_loc Q)) (@eq Z lst (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) lst) (and (Z.le (Z.add lst 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) lst) (Z.le (Z.add lst 8192) (Z.add (al_res L) 137439023104))))))),
    forall (GDR : @eq bool (g_drain g) (Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (GLF : or (and (@eq bool (g_drain g) false) (@eq Z gl lst)) (and (@eq bool (g_drain g) true) (and (@eq Z gl (qlast L (q_glob Q))) (or (@eq Z gl 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_glob Q)) (@eq Z gl (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) gl) (and (Z.le (Z.add gl 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) gl) (Z.le (Z.add gl 8192) (Z.add (al_res L) 137439023104)))))))))),
    forall (EBF : or (@eq Z eb 0) (and (Z.le (aregion L K_BATCH_CLASS) eb) (and (Z.le (Z.add eb 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) eb) (Z.le (Z.add eb 8192) (Z.add (al_res L) 137439023104)))))),
    forall (ELST : @eq Z lst (qlast L (q_loc Q))),
    forall (EEB : @eq Z eb (ek_b ek lst)),
    forall (EGL : @eq Z gl (dk_glst g lst)),
    forall (EGQ : @eq Z gq (shlen (rup n 8))),
    forall (EBNZ : Z.le 17594333495296 eb),
    forall (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m'),
    forall (KF : kfactsS (@bv_unsigned 64 sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl),
    forall (SC : same_core st1 st'),
    forall (ECIN : @eq bool (a_cinit st') (a_cinit st)),
    forall (ELIVE : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st') (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st))),
    forall (ENEXT : @eq N (a_next st') (a_next st)),
    forall (ESB : @eq Z (a_space_beg st') (a_space_beg st)),
    forall (EPA : @eq Z (a_ptr_array st') (a_ptr_array st)),
    forall (CLa : forall _ : @eq bool (enq_is_app st) true, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (a_cls st)),
    forall (CLb : forall _ : @eq bool (enq_is_app st) false, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (@insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@map_insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@gmap_partial_alter Z numbers.Z.eq_dec Z_countable aclass)) K_BATCH_CLASS (cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS)) (a_cls st))),
    forall (ENRES : @eq Z (a_nres st') (a_nres st1)),
    forall (ENSEC : @eq Z (a_nsec st') (a_nsec st1)),
    forall (GCo : forall (c : Z) (_ : not (@eq Z c K_BATCH_CLASS)), @eq aclass (get_cls st' c) (get_cls st1 c)),
    forall (M24a : @eq Z (c_mapped_user (get_cls st' K_BATCH_CLASS)) (c_mapped_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24b : @eq Z (c_allocated_user (get_cls st' K_BATCH_CLASS)) (c_allocated_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24c : @eq Z (c_num_freed (get_cls st' K_BATCH_CLASS)) (c_num_freed (get_cls st1 K_BATCH_CLASS))),
    forall (M24d : @eq Z (c_mapped_free_array (get_cls st' K_BATCH_CLASS)) (c_mapped_free_array (get_cls st1 K_BATCH_CLASS))),
    let X' : aconc := xfreeS X (enq_is_app st) k24 in
    forall (GC24 : @eq aclass (get_cls st' K_BATCH_CLASS) (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st' c') (get_cls st c')),
    forall (NDS : forall c' : Z, @eq Z (ndist st' c') (ndist st c')),
    forall (MC' : forall c' : Z, @eq Z (max_count st' c') (max_count st c')),
    forall (WFst1 : @awf rc L st1 X),
    forall (WF' : @awf rc L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : @athread rc L st' X' m'),
    forall (BDIS : forall (q1 q2 : qbatchc) (_ : @In qbatchc q1 (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @In qbatchc q2 (@app qbatchc (q_loc Q) (q_glob Q))), or (@eq Z (abatch_addr L (qb_slot q1)) (abatch_addr L (qb_slot q2))) (or (Z.le (Z.add (abatch_addr L (qb_slot q1)) 8192) (abatch_addr L (qb_slot q2))) (Z.le (Z.add (abatch_addr L (qb_slot q2)) 8192) (abatch_addr L (qb_slot q1))))),
    forall (KDIS : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @eq bool (enq_is_app st) false), or (Z.le (Z.add (abatch_addr L k24) 8192) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (abatch_addr L k24))),
    forall (RC : forall (c1 c2 : Z) (_ : Z.lt c1 c2), Z.le (Z.add (aregion L c1) K_REGION) (aregion L c2)),
    forall (CLS' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), and (aregion_cells L st' m' c'') (and (afreearray L st' X' m' c'') (and (aslots L st' X' m' c'') (aslot_shadow L st' X' m' c'')))),
    forall (AVL' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), ashadow_avail L st' m' c''),
    forall (PD : @Permutation achunk (sec_chunks_of st') (sec_chunks_of st)),
    forall (NOTL : not (sec_live st' ch)),
    forall (LVE : forall (j : nat) (c : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk c)) (_ : not (@eq nat j i)), iff (sec_live st' c) (sec_live st c)),
    forall (D_t_p : or (Z.le (Z.add (al_t L) 4096) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_t L))),
    forall (D_p_r : or (Z.le (Z.add (al_ptr_array L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ptr_array L))),
    forall (D_n_p : or (Z.le (Z.add (al_nodes L) 1048576) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_nodes L))),
    forall (D_s_p : or (Z.le (Z.add (al_store L) 8388608) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_store L))),
    forall (OP : and (@eq Z (Z.modulo (al_ptr_array L) 4096) 0) (and (Z.le 4096 (al_ptr_array L)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)) (and (sclr (al_ptr_array L) 8388608) (iclr (al_ptr_array L) 8388608))))),
    forall (OPi : Z.le AddrAS.img_hi (al_ptr_array L)),
    forall (OPa : Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)),
    forall (kP : Z),
    forall (OPs : and (and (Z.le 0 kP) (Z.le kP 1)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (Z.add 2147446784 (Z.mul kP 18446744073709551616))) (Z.le (Z.mul 17594333495296 kP) (al_ptr_array L)))),
    forall (HS' : @ASEC_of rc L st' X' m'),
    forall (BL' : @ablocks rc L st' X' (lb_remove p LB)),
    forall (FKD : forall (cls FA sz : Z) (_ : @In ablock {| ab_kind := ABFake cls; ab_addr := FA; ab_size := sz |} LB), and (Z.le (al_fake L) FA) (and (Z.le 0 sz) (Z.le (Z.add FA sz) (Z.add (al_fake L) 11571200)))),
    forall (FKO : and (@eq Z (Z.modulo (al_fake L) 4096) 0) (and (Z.le 4096 (al_fake L)) (and (Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)) (and (sclr (al_fake L) 11571200) (iclr (al_fake L) 11571200))))),
    forall (FKi : Z.le AddrAS.img_hi (al_fake L)),
    forall (FKa : Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)),
    forall (kF : Z),
    forall (FBND : and (and (Z.le 0 kF) (Z.le kF 1)) (and (Z.le (Z.add (al_fake L) 11571200) (Z.add 2147446784 (Z.mul kF 18446744073709551616))) (Z.le (Z.mul 17594333495296 kF) (al_fake L)))),
    forall (D_t_f : boxed (or (Z.le (Z.add (al_t L) 4096) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_t L)))),
    forall (D_f_res : boxed (or (Z.le (Z.add (al_fake L) 11571200) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_fake L)))),
    forall (D_n_f : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_nodes L)))),
    forall (D_s_f : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_store L)))),
    forall (SHB : and (Z.le 2148429312 (shad UB)) (Z.le (Z.add (shad UB) gq) 17594333495296)),
    AFK L (lb_remove p LB) m'.
  Proof.
    intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK ch LIVE HIN NQM UB HDR B1 B13 CTX NEWF st1 st2 st' NUMB ek lst EK CEIL LO m' g id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f SHB.
    pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
    pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
    pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
    pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
    pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
    pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
    pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
    pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
    pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    eapply (hf_blocks _ HL L LB); [eapply (hf_frame _ HL L LB m m'); [exact HFK | exact MUn | exact WM |] |].
    - pose proof (ao_dtls L ALO) as DTO. pose proof (aobj4_int _ DTO) as (_ & _ & [kD DBND] & [jD DIMG]). unfold aobj in DTO.    
      pose proof (ad_t_dtls L ALO) as D1. pose proof (ad_dtls_res L ALO) as D2. pose proof (ad_nodes_dtls L ALO) as D3. pose proof (ad_store_dtls L ALO) as D4.
      unfold adisj in D1, D2, D3, D4.
      unfold fake_untouched. unfold K_SPACE_SIZE, K_HIGH_MEM in *. change (2^37) with 137438953472 in *.
      assert (SHF : (shad (al_fake L) + shlen 11571200 <= shad UB \/ shad UB + gq <= shad (al_fake L))
                    /\ (addr! (shad AddrAS.img_hi)) <= shad (al_fake L) /\ shad (al_fake L) + shlen 11571200 <= 17594333495296).    
      { split; [| rewrite shad_div, shlen_div; unfold ASHOFF; pose proof atop_range as AR8; clear -FKO FKi FBND AR8; Z.div_mod_to_equations; lia].
        rewrite SHE. destruct SC_f as [D|D].
        - right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH. clear -HH SHL. lia.
        - left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [exact D| clear -FKO FKi FBND; Z.div_mod_to_equations; lia] | clear; lia]. }
      destruct SHF as (SHF1 & SHF2 & SHF3).
      pose proof D_t_f as DTF; unbox DTF. pose proof D_f_res as DFR; unbox DFR. pose proof D_n_f as DNF; unbox DNF. pose proof D_s_f as DSF; unbox DSF.
      assert (LSTR : (lst = 0 /\ qsz lst = 8) \/ (al_res L + 4096 <= lst /\ lst + 8192 <= al_res L + 137439023104 /\ qsz lst = 8192))    
        by (destruct LSTF as [Z0|(_ & _ & _ & F3 & F4)]; [left; split; [exact Z0| apply qsz_eq0; exact Z0]| right; split; [exact F3| split; [exact F4| apply qsz_pos; clear -F3 RES RHI; lia]]]).
      assert (EBR : al_res L + 4096 <= eb /\ eb + 8192 <= al_res L + 137439023104 /\ qsz eb = 8192) by (destruct EBF as [Z0|(_ & _ & F3 & F4)]; [exfalso; clear -Z0 EBNZ; lia| split; [assumption| split; [assumption| apply qsz_pos; clear -EBNZ; lia]]]).    
      assert (GLRR : gl = lst \/ gl = 0 \/ (al_res L + 4096 <= gl /\ gl + 8192 <= al_res L + 137439023104))
        by (destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & _ & _ & H3 & H4)])]; [left; exact Z2| right; left; exact Z2| right; right; split; assumption]).
       
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      do 2 (apply Forall_cons; [cbn [fst snd]; unfold AIMG_HI in *;
        first [ solve [clear -CEIL LO OT TBND TIMG RES RHI FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -OT TBND TIMG FKO FKi FBND DTO DBND DIMG DTF D1 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -ON NBND Ni OS SBND Si FKO FKi FBND DTO DBND DIMG DNF DSF D3 D4 SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -SHB SHF1 SHF2 SHF3 FKO FKi FBND DTO DBND DIMG; repeat (split; [lia|]); lia]
              | solve [clear -SC_f SC_d EUB UBS NB RUP MLO ML1 ML3 KAM KBM KEM KCM KDM MCE FKO FKi FBND DTO DBND DIMG SHF2 SHF3; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 EBR; repeat (split; [lia|]); lia]
              | solve [clear -RES RHI DFR D2 FKO FKi FBND DTO DBND DIMG SHF2 SHF3 LSTR GLRR; repeat (split; [lia|]); lia]
              | match goal with |- ?G => idtac "FAKELEFT" G end ] |]).
      apply Forall_nil.
    - intros cls FA sz. rewrite (In_lb_remove p LB). cbn. split; [intros [Hin _]; exact Hin| intros Hin; split; [exact Hin| discriminate]].
  Qed.

   
  Local Lemma asf_store_hbk :
    forall (qmb : Z),
    forall (B : forall _ : astate, Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : bv 64),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (p : aptr),
    forall (mb ms n b1 ctx A lo k24 : Z),
    forall (stj : bv 64),
    forall (chunks : list (bv 64)),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (AQ : AQUAR_at L st X Q m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : AFK L LB m),
    let ch : achunk := CSec mb ms n in
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (NQM : Z.le n Q_MAX),
    let UB : Z := Z.add mb 6144 in
    forall (HDR : rw_cells asegs m (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B13 : @eq Z (Z.land b1 3) 1),
    forall (CTX : and (Z.le 0 ctx) (Z.lt ctx (Z.pow 2 31))),
    forall (NEWF : forall _ : @eq bool (enq_is_app st) false, and (@eq (option Z) (@nth_error Z (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1))) (@Some Z k24)) (and (@eq (option xbusy) (busy_of X K_BATCH_CLASS k24) (@None xbusy)) (and (and (Z.le 0 k24) (Z.lt k24 (ndist st K_BATCH_CLASS))) (and (not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))) (and (junk_at m (abatch_addr L k24) 8192) (and (fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250) (and (@eq bool (a_cinit st) true) (Z.lt 0 (c_count (get_cls st K_BATCH_CLASS)))))))))),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    let st2 : astate := st_enq st1 ch in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : @ek_pre rc ek RNG (al_t L) (Z.of_nat (@length abatch (a_qloc st))) lst n (Z.sub UB 16) m),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    forall (id : Z),
    forall (sj' : list (bv 64)),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (HDR' : rw_cells asegs m' (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (FC' : rw_cells asegs m' UB (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH' : rw_cells asegs m' (shad UB) (@cons cell (CB (Z.to_nat gq) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat gq))) (@nil cell))),
    forall (QC' : rw_cells asegs m' (Z.add (al_t L) 80) (tcache_post g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (EKP : ek_post ek (al_t L) lst (Z.sub UB 16) n m'),
    forall (MX' : rw_cells asegs m' (Z.add AddrAS.d__ZN6__asanL8instanceE 880) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 qmb)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (DKP' : if g_drain g then and (rw_cells asegs m' (Z.add AddrAS.d__ZN6__asanL8instanceE 888) (@cons cell (C8 (Z_to_bv 64 (Z.add (g_nb g) (ek_nb ek (Z.of_nat (@length abatch (a_qloc st))))))) (@cons cell (C8 (Z_to_bv 64 (if g_full g then g_fst g else ek_fst ek (qfirst L (q_loc Q))))) (@cons cell (C8 (Z_to_bv 64 (ek_lst ek lst))) (@cons cell (C8 (Z_to_bv 64 (Z.add (g_qb g) (Z.add (a_qloc_bytes st) (ek_delta ek n))))) (@nil cell)))))) (if g_full g then rw_cells asegs m' (g_lst g) (@cons cell (C8 (Z_to_bv 64 (ek_fst ek (qfirst L (q_loc Q))))) (@nil cell)) else True) else rw_cells asegs m' (Z.add AddrAS.d__ZN6__asanL8instanceE 888) (@cons cell (C8 (Z_to_bv 64 (g_nb g))) (@cons cell (C8 (Z_to_bv 64 (g_fst g))) (@cons cell (C8 (Z_to_bv 64 (g_lst g))) (@cons cell (C8 (Z_to_bv 64 (g_qb g))) (@nil cell)))))),
    forall (STATS' : u64arr asegs m' (Z.add (al_t L) 2800) sj'),
    forall (LSJ' : @eq nat (@length (bv 64) sj') 46%nat),
    forall (UW' : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (FL' : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAM' : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (DEP' : @ADEPOT rc DI L m'),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (STATS0 : @ex (list (bv 64)) (fun sj : list (bv 64) => and (u64arr asegs m (Z.add (al_t L) 2800) sj) (@eq nat (@length (bv 64) sj) ASTATS_WORDS))),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : AQUAR L st X m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n AREQMAX)),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb)),
    forall (SC_c : or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb)),
    forall (SC_r : or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb)),
    forall (SC_p : or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb)),
    forall (SC_n : or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb)),
    forall (SC_st : or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb)),
    forall (SC_f : or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb)),
    forall (SC_d : or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb)),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (SINST : asec_inst L m),
    forall (PZ : aprim0 L m),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1r cxr : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    forall (H5 : rw_cells asegs m (Z.add mb 6128) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1r)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cxr)) (@nil cell))))))),
    forall (HUW : rw_cells asegs m (Z.add (Z.add mb 6128) 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add (Z.add mb 6128) 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add (Z.add mb 6128) 16)) (@cons cell (CB (Z.to_nat gq) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add (Z.add mb 6128) 16)) gq) (Z.sub (Z.sub (Z.div ms 8) 768) gq) 250),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (OT : and (@eq Z (Z.modulo (al_t L) 4096) 0) (and (Z.le 4096 (al_t L)) (and (Z.le (Z.add (al_t L) 4096) (@ATOP rc)) (and (sclr (al_t L) 4096) (iclr (al_t L) 4096))))),
    forall (OC : and (@eq Z (Z.modulo (al_ctx L) 4096) 0) (and (Z.le 4096 (al_ctx L)) (and (Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)) (and (sclr (al_ctx L) 65536) (iclr (al_ctx L) 65536))))),
    forall (ON : and (@eq Z (Z.modulo (al_nodes L) 4096) 0) (and (Z.le 4096 (al_nodes L)) (and (Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)) (and (sclr (al_nodes L) 1048576) (iclr (al_nodes L) 1048576))))),
    forall (OS : and (@eq Z (Z.modulo (al_store L) 4096) 0) (and (Z.le 4096 (al_store L)) (and (Z.le (Z.add (al_store L) 8388608) (@ATOP rc)) (and (sclr (al_store L) 8388608) (iclr (al_store L) 8388608))))),
    forall (kT : Z),
    forall (TBND : and (and (Z.le 0 kT) (Z.le kT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))) (Z.le (Z.mul 17594333495296 kT) (al_t L)))),
    forall (jT : Z),
    forall (TIMG : and (and (Z.le 0 jT) (Z.le jT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jT) (al_t L)))),
    forall (Ci : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (and (Z.le 0 kC) (Z.le kC 1)) (and (Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))) (Z.le (Z.mul 17594333495296 kC) (al_ctx L)))),
    forall (Ni : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (and (Z.le 0 kN) (Z.le kN 1)) (and (Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))) (Z.le (Z.mul 17594333495296 kN) (al_nodes L)))),
    forall (Si : Z.le AddrAS.img_hi (al_store L)),
    forall (kS : Z),
    forall (SBND : and (and (Z.le 0 kS) (Z.le kS 1)) (and (Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kS 18446744073709551616))) (Z.le (Z.mul 17594333495296 kS) (al_store L)))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (D_t_res : boxed (or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L)))),
    forall (D_n_res : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_nodes L)))),
    forall (D_s_res : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_store L)))),
    forall (D_c_res : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ctx L)))),
    forall (D_c_n : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (D_c_s : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (D_c_t : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (EUB : @eq Z UB (Z.add mb 6144)),
    forall (EHM : @eq Z (Z.add mb 6128) (Z.sub UB 16)),
    forall (UB16' : @eq Z (Z.modulo UB 8) 0),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z gq (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad UB) (Z.add (shad mb) 768)),
    forall (SHL : Z.le gq (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 gq),
    forall (UBS : Z.le (Z.add UB (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) Q_CACHE),
    forall (NM : Z.le (a_qglob_bytes st) Q_MAX),
    forall (LN1 : @eq nat (@length qbatchc (q_loc Q)) (@length abatch (a_qloc st))),
    forall (LN2 : @eq nat (@length qbatchc (q_glob Q)) (@length abatch (a_qglob st))),
    forall (ND2 : @List.NoDup Z (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))),
    forall (BSI : forall k : Z, iff (@In Z k (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))) (@ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) BBatch) (and (@eq Z (xb_class b) K_BATCH_CLASS) (@eq Z (xb_slot b) k)))))),
    forall (SB1 : @eq Z (a_qloc_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (Z.add (a_qloc_bytes st) (ek_delta ek n))),
    forall (SB2 : @eq Z (a_qglob_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob_bytes st)),
    forall (SB3 : @eq (list abatch) (a_qglob (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob st)),
    forall (CNT : forall _ : @eq (option astate) (enq_app st1 ch) (@None astate), Z.lt 0 (c_count (get_cls st K_BATCH_CLASS))),
    forall (ED0 : and (Z.le 0 (ek_delta ek n)) (Z.le (ek_delta ek n) (Z.add n 8192))),
    forall (EBK : or (@eq Z eb lst) (and (@eq bool (enq_is_app st) false) (@eq Z eb (abatch_addr L k24)))),
    forall (EBB : or (@eq Z eb lst) (@ex Z (fun kk : Z => and (@eq Z eb (abatch_addr L kk)) (and (and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))) (not (@In Z kk (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))))))),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add (Z.sub UB 16) 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) (Z.sub UB 16))),
    forall (GL : @eq Z (g_lst g) (qlast L (q_glob Q))),
    forall (GLST : @eq Z gl (if Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)) then qlast L (q_glob Q) else lst)),
    forall (BGEO : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le (aregion L K_BATCH_CLASS) (abatch_addr L (qb_slot q))) (and (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (al_res L) 137439023104))))),
    forall (A24 : Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF),
    forall (LSTF : or (@eq Z lst 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_loc Q)) (@eq Z lst (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) lst) (and (Z.le (Z.add lst 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) lst) (Z.le (Z.add lst 8192) (Z.add (al_res L) 137439023104))))))),
    forall (GDR : @eq bool (g_drain g) (Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (GLF : or (and (@eq bool (g_drain g) false) (@eq Z gl lst)) (and (@eq bool (g_drain g) true) (and (@eq Z gl (qlast L (q_glob Q))) (or (@eq Z gl 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_glob Q)) (@eq Z gl (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) gl) (and (Z.le (Z.add gl 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) gl) (Z.le (Z.add gl 8192) (Z.add (al_res L) 137439023104)))))))))),
    forall (EBF : or (@eq Z eb 0) (and (Z.le (aregion L K_BATCH_CLASS) eb) (and (Z.le (Z.add eb 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) eb) (Z.le (Z.add eb 8192) (Z.add (al_res L) 137439023104)))))),
    forall (ELST : @eq Z lst (qlast L (q_loc Q))),
    forall (EEB : @eq Z eb (ek_b ek lst)),
    forall (EGL : @eq Z gl (dk_glst g lst)),
    forall (EGQ : @eq Z gq (shlen (rup n 8))),
    forall (EBNZ : Z.le 17594333495296 eb),
    forall (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m'),
    forall (KF : kfactsS (@bv_unsigned 64 sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl),
    forall (SC : same_core st1 st'),
    forall (ECIN : @eq bool (a_cinit st') (a_cinit st)),
    forall (ELIVE : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st') (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st))),
    forall (ENEXT : @eq N (a_next st') (a_next st)),
    forall (ESB : @eq Z (a_space_beg st') (a_space_beg st)),
    forall (EPA : @eq Z (a_ptr_array st') (a_ptr_array st)),
    forall (CLa : forall _ : @eq bool (enq_is_app st) true, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (a_cls st)),
    forall (CLb : forall _ : @eq bool (enq_is_app st) false, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (@insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@map_insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@gmap_partial_alter Z numbers.Z.eq_dec Z_countable aclass)) K_BATCH_CLASS (cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS)) (a_cls st))),
    forall (ENRES : @eq Z (a_nres st') (a_nres st1)),
    forall (ENSEC : @eq Z (a_nsec st') (a_nsec st1)),
    forall (GCo : forall (c : Z) (_ : not (@eq Z c K_BATCH_CLASS)), @eq aclass (get_cls st' c) (get_cls st1 c)),
    forall (M24a : @eq Z (c_mapped_user (get_cls st' K_BATCH_CLASS)) (c_mapped_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24b : @eq Z (c_allocated_user (get_cls st' K_BATCH_CLASS)) (c_allocated_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24c : @eq Z (c_num_freed (get_cls st' K_BATCH_CLASS)) (c_num_freed (get_cls st1 K_BATCH_CLASS))),
    forall (M24d : @eq Z (c_mapped_free_array (get_cls st' K_BATCH_CLASS)) (c_mapped_free_array (get_cls st1 K_BATCH_CLASS))),
    let X' : aconc := xfreeS X (enq_is_app st) k24 in
    forall (GC24 : @eq aclass (get_cls st' K_BATCH_CLASS) (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st' c') (get_cls st c')),
    forall (NDS : forall c' : Z, @eq Z (ndist st' c') (ndist st c')),
    forall (MC' : forall c' : Z, @eq Z (max_count st' c') (max_count st c')),
    forall (WFst1 : @awf rc L st1 X),
    forall (WF' : @awf rc L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : @athread rc L st' X' m'),
    forall (BDIS : forall (q1 q2 : qbatchc) (_ : @In qbatchc q1 (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @In qbatchc q2 (@app qbatchc (q_loc Q) (q_glob Q))), or (@eq Z (abatch_addr L (qb_slot q1)) (abatch_addr L (qb_slot q2))) (or (Z.le (Z.add (abatch_addr L (qb_slot q1)) 8192) (abatch_addr L (qb_slot q2))) (Z.le (Z.add (abatch_addr L (qb_slot q2)) 8192) (abatch_addr L (qb_slot q1))))),
    forall (KDIS : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @eq bool (enq_is_app st) false), or (Z.le (Z.add (abatch_addr L k24) 8192) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (abatch_addr L k24))),
    forall (RC : forall (c1 c2 : Z) (_ : Z.lt c1 c2), Z.le (Z.add (aregion L c1) K_REGION) (aregion L c2)),
    forall (CLS' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), and (aregion_cells L st' m' c'') (and (afreearray L st' X' m' c'') (and (aslots L st' X' m' c'') (aslot_shadow L st' X' m' c'')))),
    forall (AVL' : forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), ashadow_avail L st' m' c''),
    forall (PD : @Permutation achunk (sec_chunks_of st') (sec_chunks_of st)),
    forall (NOTL : not (sec_live st' ch)),
    forall (LVE : forall (j : nat) (c : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk c)) (_ : not (@eq nat j i)), iff (sec_live st' c) (sec_live st c)),
    forall (D_t_p : or (Z.le (Z.add (al_t L) 4096) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_t L))),
    forall (D_p_r : or (Z.le (Z.add (al_ptr_array L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ptr_array L))),
    forall (D_n_p : or (Z.le (Z.add (al_nodes L) 1048576) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_nodes L))),
    forall (D_s_p : or (Z.le (Z.add (al_store L) 8388608) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) (al_store L))),
    forall (OP : and (@eq Z (Z.modulo (al_ptr_array L) 4096) 0) (and (Z.le 4096 (al_ptr_array L)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)) (and (sclr (al_ptr_array L) 8388608) (iclr (al_ptr_array L) 8388608))))),
    forall (OPi : Z.le AddrAS.img_hi (al_ptr_array L)),
    forall (OPa : Z.le (Z.add (al_ptr_array L) 8388608) (@ATOP rc)),
    forall (kP : Z),
    forall (OPs : and (and (Z.le 0 kP) (Z.le kP 1)) (and (Z.le (Z.add (al_ptr_array L) 8388608) (Z.add 2147446784 (Z.mul kP 18446744073709551616))) (Z.le (Z.mul 17594333495296 kP) (al_ptr_array L)))),
    forall (HS' : @ASEC_of rc L st' X' m'),
    forall (BL' : @ablocks rc L st' X' (lb_remove p LB)),
    forall (FKD : forall (cls FA sz : Z) (_ : @In ablock {| ab_kind := ABFake cls; ab_addr := FA; ab_size := sz |} LB), and (Z.le (al_fake L) FA) (and (Z.le 0 sz) (Z.le (Z.add FA sz) (Z.add (al_fake L) 11571200)))),
    forall (FKO : and (@eq Z (Z.modulo (al_fake L) 4096) 0) (and (Z.le 4096 (al_fake L)) (and (Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)) (and (sclr (al_fake L) 11571200) (iclr (al_fake L) 11571200))))),
    forall (FKi : Z.le AddrAS.img_hi (al_fake L)),
    forall (FKa : Z.le (Z.add (al_fake L) 11571200) (@ATOP rc)),
    forall (kF : Z),
    forall (FBND : and (and (Z.le 0 kF) (Z.le kF 1)) (and (Z.le (Z.add (al_fake L) 11571200) (Z.add 2147446784 (Z.mul kF 18446744073709551616))) (Z.le (Z.mul 17594333495296 kF) (al_fake L)))),
    forall (D_t_f : boxed (or (Z.le (Z.add (al_t L) 4096) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_t L)))),
    forall (D_f_res : boxed (or (Z.le (Z.add (al_fake L) 11571200) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_fake L)))),
    forall (D_n_f : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_nodes L)))),
    forall (D_s_f : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) (al_store L)))),
    forall (SHB : and (Z.le 2148429312 (shad UB)) (Z.le (Z.add (shad UB) gq) 17594333495296)),
    forall (HFK' : AFK L (lb_remove p LB) m'),
    forall (QH : @eq Z (qhdr L ch 0) (Z.sub UB 16)),
    forall (GNB : @eq Z (g_nb g) (Z.of_nat (@length abatch (a_qglob st)))),
    forall (GFST : @eq Z (g_fst g) (qfirst L (q_glob Q))),
    forall (GQB : @eq Z (g_qb g) (a_qglob_bytes st)),
    forall (GFU : @eq bool (g_full g) match a_qglob st with | @nil _ => false | @cons _ _ _ => true end),
    forall (NUM' : B st'),
    forall (DRN : forall _ : Z.lt Q_CACHE (a_qloc_bytes st2), and (@eq (list abatch) (a_qloc st') (@nil abatch)) (and (@eq Z (a_qloc_bytes st') 0) (and (@eq (list abatch) (a_qglob st') (@app abatch (a_qglob st2) (a_qloc st2))) (@eq Z (a_qglob_bytes st') (Z.add (a_qglob_bytes st2) (a_qloc_bytes st2)))))),
    forall (NDR : forall _ : Z.le (a_qloc_bytes st2) Q_CACHE, @eq astate st' st2),
    forall (QK' : aquar_glob_const_mb qmb m'),
    forall (IA' : aintal true m'),
    forall (BLST : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : not (@eq Z (abatch_addr L (qb_slot q)) lst)), or (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) lst) (or (Z.le (Z.add lst 8192) (abatch_addr L (qb_slot q))) (@eq Z lst 0))),
    forall (BFR : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst -> abatch_addr L (qb_slot q) <> gl -> disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (abatch_addr L (qb_slot q)) 8192),
    forall (HQ' : @ex qconc (fun Q' : qconc => AQUAR_mb qmb B L st' X' Q' m')),
    forall blk, In blk (lb_remove p LB) -> disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (ab_addr blk) (ab_size blk).
  Proof.
    intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK ch LIVE HIN NQM UB HDR B1 B13 CTX NEWF st1 st2 st' NUMB ek lst EK CEIL LO m' g id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP MX' DKP' STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f SHB HFK' QH GNB GFST GQB GFU NUM' DRN NDR QK' IA' BLST BFR HQ'.
    pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
    pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
    pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
    pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
    pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
    pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
    pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
    pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
    pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    intros [[q|cls] A' n'] Hin; cbn [ab_addr ab_size]; apply (proj1 (In_lb_remove p LB _)) in Hin; destruct Hin as [Hin NEp]; cbn [ab_kind] in NEp.
    - destruct (proj1 BL q A' n' Hin) as [(b & Hb & Sb & Ub & Nb)|(mb' & msz' & Lp & EUA & Gs)].
      + destruct (busy_slot_range L st X b WF Hb) as [HCb HKb].
        pose proof (awf_fits L st X b WF Hb) as FIT. unfold xb_fits in FIT. rewrite Sb in FIT.
        pose proof (busy_of_In_nodup L st X b WF Hb) as BOF.
        unfold xb_user, xb_alloc in Ub. subst A' n'.
        set (cb := xb_class b) in *. set (kb := xb_slot b) in *.
        pose proof (slot_geo L st X cb kb ALO WF HCb HKb) as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        assert (DQ : forall q', In q' (q_loc Q ++ q_glob Q) ->
            aslot_addr L cb kb + size_of_class cb <= abatch_addr L (qb_slot q') \/ abatch_addr L (qb_slot q') + 8192 <= aslot_addr L cb kb).
        { intros q' Hq'. destruct (bslot_busy L st X Q CP q' Hq') as (yq & Hyq & Syq & Cyq & Kyq).
          assert (NE : cb <> K_BATCH_CLASS \/ kb <> qb_slot q').
          { destruct (Z.eq_dec cb K_BATCH_CLASS) as [E1|NE0]; [| left; exact NE0]. right. intros E2.
            pose proof (busy_of_In_nodup L st X yq WF Hyq) as BY. rewrite Cyq, Kyq, <- E1, <- E2, BOF in BY. injection BY as EE. subst yq. rewrite Sb in Syq. discriminate. }
          pose proof (slots_sep_any L st X cb kb K_BATCH_CLASS (qb_slot q') ALO WF HCb (K24) HKb (bslot_range L st X Q WF CP q' Hq') NE) as D.
          rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
        assert (DK24 : enq_is_app st = false -> aslot_addr L cb kb + size_of_class cb <= abatch_addr L k24 \/ abatch_addr L k24 + 8192 <= aslot_addr L cb kb).
        { intros EAx. destruct (NEWF EAx) as (_ & NBk & KK & _).
          assert (NE : cb <> K_BATCH_CLASS \/ kb <> k24).
          { destruct (Z.eq_dec cb K_BATCH_CLASS) as [E1|NE0]; [| left; exact NE0]. right. intros E2. rewrite <- E1, <- E2, BOF in NBk. discriminate. }
          pose proof (slots_sep_any L st X cb kb K_BATCH_CLASS k24 ALO WF HCb (K24) HKb KK NE) as D.
          rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
        assert (DL : lst = 0 \/ aslot_addr L cb kb + size_of_class cb <= lst \/ lst + 8192 <= aslot_addr L cb kb).
        { destruct LSTF as [Z0|((q' & Hq' & Eq') & _)]; [left; exact Z0| right]. rewrite Eq'. apply DQ. apply in_or_app; left; exact Hq'. }
        assert (DE : eb = lst \/ aslot_addr L cb kb + size_of_class cb <= eb \/ eb + 8192 <= aslot_addr L cb kb).
        { destruct EBK as [E|[EAx E]]; [left; exact E| right]. rewrite E. exact (DK24 EAx). }
        assert (DG : gl = lst \/ gl = 0 \/ aslot_addr L cb kb + size_of_class cb <= gl \/ gl + 8192 <= aslot_addr L cb kb).
        { destruct GLF as [[_ E]|(_ & _ & [Z0|((q' & Hq' & Eq') & _)])]; [left; exact E| right; left; exact Z0| right; right].
          rewrite Eq'. apply DQ. apply in_or_app; right; exact Hq'. }
        apply Kres; [clear -P5 RSP FIT; lia | clear -P6 RSP FIT; unfold K_SPACE_SIZE in *; lia | clear -FIT; lia
                    | clear -DL FIT P5 RSP RES RHI; lia | clear -DE DL FIT P5 RSP RES RHI; lia | clear -DG DL FIT P5 RSP RES RHI; lia].
      +  
        assert (NEq : q <> p) by (intros ->; apply NEp; reflexivity).
        assert (NEc : CSec mb' msz' n' <> ch).
        { intros E. apply NOTL. exists q. rewrite ELIVE, lookup_delete_ne by (intros E'; exact (NEq (eq_sym E'))). rewrite <- E. exact Lp. }
        assert (INc : In (CSec mb' msz' n') (sec_chunks_of st)) by (eapply live_sec_in; exact Lp).
        assert (INs : In ch (sec_chunks_of st)) by (eapply Permutation_in; [exact PO| eapply nth_error_In; exact NTH]).
        destruct WD as [_ DJ]. destruct (DJ _ _ INc INs NEc) as [Dc|Dc]; unfold ch in Dc; cbn [sec_mb sec_ms] in Dc.
        all: cbn [sec_wf1] in Gs; destruct Gs as (Gs1 & Gs2 & Gs3 & Gs4 & Gs5 & Gs6 & (Ct & Cc & Cr & Cp & Cn & Cs & Cf & Cd)).
        all: pose proof (sec_facts n' ltac:(clear -Gs5; lia) Gs6) as SF; subst A'; unfold SEC_UOFF, K_HIGH_MEM in *.
        all: unfold ablk, KLS, AIMG_HI in Gs2.    
        all: apply Kobj; [clear -Gs2 Gs4 Gs5 SF; lia| clear -Gs3 Gs4 Gs5 SF; lia| clear -Gs5; lia| clear -Gs4 Gs5 SF Ct; lia| clear -Gs4 Gs5 SF Cr; lia| clear -Gs4 Gs5 SF Cn; lia| clear -Gs4 Gs5 SF Cs; lia| clear -Gs4 Gs5 SF Dc; lia].
    - destruct (FKD cls A' n' Hin) as (K1 & K2 & K3). unfold K_HIGH_MEM in *.
      pose proof D_t_f as DTF; unbox DTF. pose proof D_f_res as DFR; unbox DFR. pose proof D_n_f as DNF; unbox DNF. pose proof D_s_f as DSF; unbox DSF.
      apply Kobj; [clear -K1 K3 FKO FKi FBND; lia | clear -K3 FKO FKi FBND; lia | exact K2 | clear -K1 K3 DTF; lia
                  | clear -K1 K3 DFR; lia | clear -K1 K3 DNF; lia | clear -K1 K3 DSF; lia | clear -K1 K3 SC_f; lia].
  Qed.

   
  Local Lemma asf_store_thr :
    forall (qmb : Z),
    forall (B : forall _ : astate, Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : bv 64),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (p : aptr),
    forall (mb ms n b1 ctx A lo k24 : Z),
    forall (stj : bv 64),
    forall (chunks : list (bv 64)),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (AQ : AQUAR_at L st X Q m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : AFK L LB m),
    let ch : achunk := CSec mb ms n in
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (NQM : Z.le n Q_MAX),
    let UB : Z := Z.add mb 6144 in
    forall (HDR : rw_cells asegs m (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B13 : @eq Z (Z.land b1 3) 1),
    forall (CTX : and (Z.le 0 ctx) (Z.lt ctx (Z.pow 2 31))),
    forall (NEWF : forall _ : @eq bool (enq_is_app st) false, and (@eq (option Z) (@nth_error Z (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1))) (@Some Z k24)) (and (@eq (option xbusy) (busy_of X K_BATCH_CLASS k24) (@None xbusy)) (and (and (Z.le 0 k24) (Z.lt k24 (ndist st K_BATCH_CLASS))) (and (not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))) (and (junk_at m (abatch_addr L k24) 8192) (and (fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250) (and (@eq bool (a_cinit st) true) (Z.lt 0 (c_count (get_cls st K_BATCH_CLASS)))))))))),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    let st2 : astate := st_enq st1 ch in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : @ek_pre rc ek RNG (al_t L) (Z.of_nat (@length abatch (a_qloc st))) lst n (Z.sub UB 16) m),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    forall (id : Z),
    forall (sj' : list (bv 64)),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (HDR' : rw_cells asegs m' (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (FC' : rw_cells asegs m' UB (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH' : rw_cells asegs m' (shad UB) (@cons cell (CB (Z.to_nat gq) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat gq))) (@nil cell))),
    forall (QC' : rw_cells asegs m' (Z.add (al_t L) 80) (tcache_post g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (EKP : ek_post ek (al_t L) lst (Z.sub UB 16) n m'),
    forall (DKP : dk_post_mb qmb g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)) m'),
    forall (STATS' : u64arr asegs m' (Z.add (al_t L) 2800) sj'),
    forall (LSJ' : @eq nat (@length (bv 64) sj') 46%nat),
    forall (UW' : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (FL' : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAM' : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (DEP' : @ADEPOT rc DI L m'),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (STATS0 : @ex (list (bv 64)) (fun sj : list (bv 64) => and (u64arr asegs m (Z.add (al_t L) 2800) sj) (@eq nat (@length (bv 64) sj) ASTATS_WORDS))),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : AQUAR L st X m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n AREQMAX)),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb)),
    forall (SC_c : or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb)),
    forall (SC_r : or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb)),
    forall (SC_p : or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb)),
    forall (SC_n : or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb)),
    forall (SC_st : or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb)),
    forall (SC_f : or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb)),
    forall (SC_d : or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb)),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (SINST : asec_inst L m),
    forall (PZ : aprim0 L m),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1r cxr : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    forall (H5 : rw_cells asegs m (Z.add mb 6128) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1r)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cxr)) (@nil cell))))))),
    forall (HUW : rw_cells asegs m (Z.add (Z.add mb 6128) 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add (Z.add mb 6128) 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add (Z.add mb 6128) 16)) (@cons cell (CB (Z.to_nat gq) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add (Z.add mb 6128) 16)) gq) (Z.sub (Z.sub (Z.div ms 8) 768) gq) 250),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (OT : and (@eq Z (Z.modulo (al_t L) 4096) 0) (and (Z.le 4096 (al_t L)) (and (Z.le (Z.add (al_t L) 4096) (@ATOP rc)) (and (sclr (al_t L) 4096) (iclr (al_t L) 4096))))),
    forall (OC : and (@eq Z (Z.modulo (al_ctx L) 4096) 0) (and (Z.le 4096 (al_ctx L)) (and (Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)) (and (sclr (al_ctx L) 65536) (iclr (al_ctx L) 65536))))),
    forall (ON : and (@eq Z (Z.modulo (al_nodes L) 4096) 0) (and (Z.le 4096 (al_nodes L)) (and (Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)) (and (sclr (al_nodes L) 1048576) (iclr (al_nodes L) 1048576))))),
    forall (OS : and (@eq Z (Z.modulo (al_store L) 4096) 0) (and (Z.le 4096 (al_store L)) (and (Z.le (Z.add (al_store L) 8388608) (@ATOP rc)) (and (sclr (al_store L) 8388608) (iclr (al_store L) 8388608))))),
    forall (kT : Z),
    forall (TBND : and (and (Z.le 0 kT) (Z.le kT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))) (Z.le (Z.mul 17594333495296 kT) (al_t L)))),
    forall (jT : Z),
    forall (TIMG : and (and (Z.le 0 jT) (Z.le jT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jT) (al_t L)))),
    forall (Ci : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (and (Z.le 0 kC) (Z.le kC 1)) (and (Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))) (Z.le (Z.mul 17594333495296 kC) (al_ctx L)))),
    forall (Ni : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (and (Z.le 0 kN) (Z.le kN 1)) (and (Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))) (Z.le (Z.mul 17594333495296 kN) (al_nodes L)))),
    forall (Si : Z.le AddrAS.img_hi (al_store L)),
    forall (kS : Z),
    forall (SBND : and (and (Z.le 0 kS) (Z.le kS 1)) (and (Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kS 18446744073709551616))) (Z.le (Z.mul 17594333495296 kS) (al_store L)))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (D_t_res : boxed (or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L)))),
    forall (D_n_res : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_nodes L)))),
    forall (D_s_res : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_store L)))),
    forall (D_c_res : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ctx L)))),
    forall (D_c_n : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (D_c_s : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (D_c_t : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (EUB : @eq Z UB (Z.add mb 6144)),
    forall (EHM : @eq Z (Z.add mb 6128) (Z.sub UB 16)),
    forall (UB16' : @eq Z (Z.modulo UB 8) 0),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z gq (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad UB) (Z.add (shad mb) 768)),
    forall (SHL : Z.le gq (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 gq),
    forall (UBS : Z.le (Z.add UB (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) Q_CACHE),
    forall (NM : Z.le (a_qglob_bytes st) Q_MAX),
    forall (LN1 : @eq nat (@length qbatchc (q_loc Q)) (@length abatch (a_qloc st))),
    forall (LN2 : @eq nat (@length qbatchc (q_glob Q)) (@length abatch (a_qglob st))),
    forall (ND2 : @List.NoDup Z (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))),
    forall (BSI : forall k : Z, iff (@In Z k (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))) (@ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) BBatch) (and (@eq Z (xb_class b) K_BATCH_CLASS) (@eq Z (xb_slot b) k)))))),
    forall (SB1 : @eq Z (a_qloc_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (Z.add (a_qloc_bytes st) (ek_delta ek n))),
    forall (SB2 : @eq Z (a_qglob_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob_bytes st)),
    forall (SB3 : @eq (list abatch) (a_qglob (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob st)),
    forall (CNT : forall _ : @eq (option astate) (enq_app st1 ch) (@None astate), Z.lt 0 (c_count (get_cls st K_BATCH_CLASS))),
    forall (ED0 : and (Z.le 0 (ek_delta ek n)) (Z.le (ek_delta ek n) (Z.add n 8192))),
    forall (EBK : or (@eq Z eb lst) (and (@eq bool (enq_is_app st) false) (@eq Z eb (abatch_addr L k24)))),
    forall (EBB : or (@eq Z eb lst) (@ex Z (fun kk : Z => and (@eq Z eb (abatch_addr L kk)) (and (and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))) (not (@In Z kk (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))))))),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add (Z.sub UB 16) 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) (Z.sub UB 16))),
    forall (GL : @eq Z (g_lst g) (qlast L (q_glob Q))),
    forall (GLST : @eq Z gl (if Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)) then qlast L (q_glob Q) else lst)),
    forall (BGEO : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le (aregion L K_BATCH_CLASS) (abatch_addr L (qb_slot q))) (and (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (al_res L) 137439023104))))),
    forall (A24 : Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF),
    forall (LSTF : or (@eq Z lst 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_loc Q)) (@eq Z lst (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) lst) (and (Z.le (Z.add lst 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) lst) (Z.le (Z.add lst 8192) (Z.add (al_res L) 137439023104))))))),
    forall (GDR : @eq bool (g_drain g) (Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (GLF : or (and (@eq bool (g_drain g) false) (@eq Z gl lst)) (and (@eq bool (g_drain g) true) (and (@eq Z gl (qlast L (q_glob Q))) (or (@eq Z gl 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_glob Q)) (@eq Z gl (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) gl) (and (Z.le (Z.add gl 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) gl) (Z.le (Z.add gl 8192) (Z.add (al_res L) 137439023104)))))))))),
    forall (EBF : or (@eq Z eb 0) (and (Z.le (aregion L K_BATCH_CLASS) eb) (and (Z.le (Z.add eb 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) eb) (Z.le (Z.add eb 8192) (Z.add (al_res L) 137439023104)))))),
    forall (ELST : @eq Z lst (qlast L (q_loc Q))),
    forall (EEB : @eq Z eb (ek_b ek lst)),
    forall (EGL : @eq Z gl (dk_glst g lst)),
    forall (EGQ : @eq Z gq (shlen (rup n 8))),
    forall (EBNZ : Z.le 17594333495296 eb),
    forall (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m'),
    forall (KF : kfactsS (@bv_unsigned 64 sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl),
    forall (SC : same_core st1 st'),
    forall (ECIN : @eq bool (a_cinit st') (a_cinit st)),
    forall (ELIVE : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st') (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st))),
    forall (ENEXT : @eq N (a_next st') (a_next st)),
    forall (ESB : @eq Z (a_space_beg st') (a_space_beg st)),
    forall (EPA : @eq Z (a_ptr_array st') (a_ptr_array st)),
    forall (CLa : forall _ : @eq bool (enq_is_app st) true, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (a_cls st)),
    forall (CLb : forall _ : @eq bool (enq_is_app st) false, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (@insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@map_insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@gmap_partial_alter Z numbers.Z.eq_dec Z_countable aclass)) K_BATCH_CLASS (cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS)) (a_cls st))),
    forall (ENRES : @eq Z (a_nres st') (a_nres st1)),
    forall (ENSEC : @eq Z (a_nsec st') (a_nsec st1)),
    forall (GCo : forall (c : Z) (_ : not (@eq Z c K_BATCH_CLASS)), @eq aclass (get_cls st' c) (get_cls st1 c)),
    forall (M24a : @eq Z (c_mapped_user (get_cls st' K_BATCH_CLASS)) (c_mapped_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24b : @eq Z (c_allocated_user (get_cls st' K_BATCH_CLASS)) (c_allocated_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24c : @eq Z (c_num_freed (get_cls st' K_BATCH_CLASS)) (c_num_freed (get_cls st1 K_BATCH_CLASS))),
    forall (M24d : @eq Z (c_mapped_free_array (get_cls st' K_BATCH_CLASS)) (c_mapped_free_array (get_cls st1 K_BATCH_CLASS))),
    let X' : aconc := xfreeS X (enq_is_app st) k24 in
    forall (GC24 : @eq aclass (get_cls st' K_BATCH_CLASS) (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st' c') (get_cls st c')),
    forall (NDS : forall c' : Z, @eq Z (ndist st' c') (ndist st c')),
    forall (MC' : forall c' : Z, @eq Z (max_count st' c') (max_count st c')),
    forall (WFst1 : @awf rc L st1 X),
    forall (WF' : @awf rc L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    @athread rc L st' X' m'.
  Proof.
    intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK ch LIVE HIN NQM UB HDR B1 B13 CTX NEWF st1 st2 st' NUMB ek lst EK CEIL LO m' g id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3'.
    pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
    pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
    pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
    pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
    pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
    pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
    pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
    pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
    pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    unfold athread. split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
    - eapply cells_frame; [exact T0 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - eapply cells_frame; [exact T40 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - intros c' Hc'. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE].
      + destruct (CACHES K_BATCH_CLASS Hc') as [tail (CR & CHc & LCH)]. unfold acache_cells. cbv zeta.
        rewrite GC24, MC', ECIN. subst X'. rewrite xfreeS_cache, Z.eqb_refl, andb_true_r.
        replace (acache_addr L K_BATCH_CLASS) with (al_t L + 2128) in CR, CHc |- * by (unfold acache_addr, K_BATCH_CLASS; clear; lia).
        subst ek. unfold ek_of in EKP. destruct (enq_is_app st) eqn:EAx; cbn [ek_post negb] in EKP |- *.
        * destruct EKP as (_ & _ & _ & CR' & _). exists tail. split; [exact CR'|]. split; [| exact LCH].
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARepFrame.u32arr_frame; [exact CHc | exact MUn | exact WM |]. rewrite length_app, length_map. apply Kt; clear -LCH; lia.
        * destruct EKP as (CR' & _). destruct (NEWF eq_refl) as (NK & NBk & KK & NIB & JKb & FSH & CIN & POS).
          cbn [c_count cls_set_count]. exists (Z_to_bv 64 (acompact K_BATCH_CLASS k24) :: tail).
          pose proof (cache24_split L st X k24 (c_count (get_cls st K_BATCH_CLASS)) WF eq_refl POS NK) as [CACHE LRL].
          split; [exact CR'|]. split.
          -- eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ARepFrame.u32arr_frame; [| exact MUn | exact WM |].
             ++ rewrite CACHE, map_app in CHc. cbn [map] in CHc. rewrite <- app_assoc in CHc. cbn [app] in CHc. exact CHc.
             ++ rewrite length_app, length_map. cbn [length].
                replace (length (removelast (xc_cache (x_cls X K_BATCH_CLASS))) + Datatypes.S (length tail))%nat with 16%nat
                  by (rewrite CACHE, length_app in LCH; cbn [length] in LCH; clear -LCH; lia).
                apply Kt; clear; lia.
          -- cbn [length]. rewrite CACHE, length_app in LCH. cbn [length] in LCH. clear -LCH. lia.
      + eapply acache_cells_frame; [exact MUn | exact WM | exact (CACHES c' Hc') | rewrite (GCo' c' NE); reflexivity | exact ECIN | |].
        * subst X'. rewrite xfreeS_cache. destruct (Z.eqb_spec c' K_BATCH_CLASS) as [E|_]; [exfalso; exact (NE E)|]. rewrite andb_false_r. reflexivity.
        * unfold acache_addr. unfold K_NUM_CLASSES, K_BATCH_CLASS in *. apply Kt; clear -Hc' NE; lia.
    - apply (junk_merge m' (al_t L + 2768) 16 16); [| | clear; lia | clear; lia].
      + eapply junk_frame; [exact (proj1 (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(clear; lia) ltac:(clear; lia))) | exact MUn | exact WM | intros _; apply Kt; clear; lia].
      + apply (junk_merge m' (al_t L + 2768 + 16) 8 8); [| | clear; lia | clear; lia].
        * replace (al_t L + 2768 + 16) with (al_t L + 2784) by (clear; lia).
          assert (STJ' : exists w : word, rw_cells asegs m' (al_t L + 2784) [C8 w]).
          { subst ek. unfold ek_of in EKP. destruct (enq_is_app st); cbn [ek_post] in EKP.
            - destruct EKP as (_ & _ & _ & _ & STS'). exists stj. exact STS'.
            - destruct EKP as (_ & STS' & _). exact STS'. }
          destruct STJ' as [w STS']. pose proof (junk_of_cells m' _ _ STS') as J. cbn in J. exact J.
        * replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) by (clear; lia).
          eapply junk_frame; [| exact MUn | exact WM | intros _; apply Kt; clear; lia].
          pose proof (junk_split m (al_t L + 2768) 16 16 CSTATS ltac:(clear; lia) ltac:(clear; lia)) as [_ CSb].
          pose proof (junk_split m (al_t L + 2768 + 16) 8 8 CSb ltac:(clear; lia) ltac:(clear; lia)) as [_ CSc].
          replace (al_t L + 2768 + 16 + 8) with (al_t L + 2792) in CSc by (clear; lia). exact CSc.
    - exists sj'. split; [exact STATS' | exact LSJ'].
    - exact UW'.
    - destruct TFS as (fs & TF1 & TF2). exists fs. split; [| exact TF2]. eapply cells_frame; [exact TF1 | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kt; clear; lia.
    - eapply wr_at_transport; [exact TSH | exact WM].
  Qed.

   
  Local Lemma asf_store_cls :
    forall (qmb : Z),
    forall (B : forall _ : astate, Prop),
    forall (L : alayout),
    forall (RNG : footprint),
    forall (sp : bv 64),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (st : astate),
    forall (LB : list ablock),
    forall (X : aconc),
    forall (Q : qconc),
    forall (p : aptr),
    forall (mb ms n b1 ctx A lo k24 : Z),
    forall (stj : bv 64),
    forall (chunks : list (bv 64)),
    forall (ALO : @alayout_ok rc L),
    forall (ARNG : arng L RNG st),
    forall (AR : @AREP rc (@AHQ rc DI (@ASEC_of rc) AFK) L st X m),
    forall (AQ : AQUAR_at L st X Q m),
    forall (BL : @ablocks rc L st X LB),
    forall (HFK : AFK L LB m),
    let ch : achunk := CSec mb ms n in
    forall (LIVE : @eq (option achunk) (@lookup aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_lookup N numbers.N.eq_dec N_countable achunk) p (a_live st)) (@Some achunk ch)),
    forall (HIN : @In ablock {| ab_kind := ABHeap p; ab_addr := A; ab_size := n |} LB),
    forall (NQM : Z.le n Q_MAX),
    let UB : Z := Z.add mb 6144 in
    forall (HDR : rw_cells asegs m (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (B1 : and (Z.le 0 b1) (Z.lt b1 256)),
    forall (B13 : @eq Z (Z.land b1 3) 1),
    forall (CTX : and (Z.le 0 ctx) (Z.lt ctx (Z.pow 2 31))),
    forall (NEWF : forall _ : @eq bool (enq_is_app st) false, and (@eq (option Z) (@nth_error Z (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1))) (@Some Z k24)) (and (@eq (option xbusy) (busy_of X K_BATCH_CLASS k24) (@None xbusy)) (and (and (Z.le 0 k24) (Z.lt k24 (ndist st K_BATCH_CLASS))) (and (not (@In Z k24 (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))) (and (junk_at m (abatch_addr L k24) 8192) (and (fill_at m (shad (abatch_addr L k24)) (shlen 8192) 250) (and (@eq bool (a_cinit st) true) (Z.lt 0 (c_count (get_cls st K_BATCH_CLASS)))))))))),
    let st1 : astate := set_live (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st in
    let st2 : astate := st_enq st1 ch in
    let st' : astate := st_after st2 in
    forall (NUMB : B st'),
    let ek : enq_kind := ek_of L st X Q n k24 stj chunks in
    forall (lst : Z),
    forall (EK : @ek_pre rc ek RNG (al_t L) (Z.of_nat (@length abatch (a_qloc st))) lst n (Z.sub UB 16) m),
    forall (CEIL : Z.le (@ATOP rc) lo),
    forall (LO : Z.le lo (Z.sub (@bv_unsigned 64 sp) 8192)),
    forall (m' : forall _ : bv 64, option (bv 8)),
    let g : gqd := g_of L st Q (ek_delta ek n) in
    forall (id : Z),
    forall (sj' : list (bv 64)),
    forall (eb gl gq : Z),
    forall (WM : wmono asegs m m'),
    forall (MI' : mem_inv asegs m'),
    forall (IDR : and (Z.lt 0 id) (Z.lt id (Z.pow 2 31))),
    forall (HDR' : rw_cells asegs m' (Z.sub UB 16) (@cons cell (C1 (Z_to_bv 8 3)) (@cons cell (C1 (Z_to_bv 8 b1)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 ctx)) (@nil cell))))))),
    forall (FC' : rw_cells asegs m' UB (@cons cell (C8 (Z_to_bv 64 id)) (@nil cell))),
    forall (SH' : rw_cells asegs m' (shad UB) (@cons cell (CB (Z.to_nat gq) (@repeat (bv 8) (Z_to_bv 8 253) (Z.to_nat gq))) (@nil cell))),
    forall (QC' : rw_cells asegs m' (Z.add (al_t L) 80) (tcache_post g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (EKP : ek_post ek (al_t L) lst (Z.sub UB 16) n m'),
    forall (DKP : dk_post_mb qmb g (ek_nb ek (Z.of_nat (@length abatch (a_qloc st)))) (ek_fst ek (qfirst L (q_loc Q))) (ek_lst ek lst) (Z.add (a_qloc_bytes st) (ek_delta ek n)) m'),
    forall (STATS' : u64arr asegs m' (Z.add (al_t L) 2800) sj'),
    forall (LSJ' : @eq nat (@length (bv 64) sj') 46%nat),
    forall (UW' : rw_cells asegs m' (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (FL' : rw_cells asegs m' AddrAS.d__ZN11__sanitizerL30internal_allocator_initializedE (@cons cell (C1 (Z_to_bv 8 1)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAM' : forall (j : Z) (_ : and (Z.le 0 j) (Z.lt j 32768)), bytes_at asegs m' (Z.add (Z.add AddrAS.d__ZN11__sanitizerL26internal_alloc_placeholderE 8) (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (DEP' : @ADEPOT rc DI L m'),
    forall (WF : @awf rc L st X),
    forall (RT : arep_rt L m),
    forall (INST : ainstance L st m),
    forall (T0 : rw_cells asegs m (al_t L) (@cons cell (C8 (Z_to_bv 64 (al_ctx L))) (@cons cell (C8 (Z_to_bv 64 (al_top L))) (@cons cell (C8 (Z_to_bv 64 (al_bot L))) (@nil cell))))),
    forall (T40 : rw_cells asegs m (Z.add (al_t L) 40) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (CACHES : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), acache_cells L st X m c),
    forall (CSTATS : junk_at m (Z.add (al_t L) 2768) 32),
    forall (STATS0 : @ex (list (bv 64)) (fun sj : list (bv 64) => and (u64arr asegs m (Z.add (al_t L) 2800) sj) (@eq nat (@length (bv 64) sj) ASTATS_WORDS))),
    forall (UNW : rw_cells asegs m (Z.add (al_t L) 3168) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell))),
    forall (TFS : @ex Z (fun fs : Z => and (rw_cells asegs m (Z.add (al_t L) 72) (@cons cell (C8 (Z_to_bv 64 fs)) (@nil cell))) (or (@eq Z fs 0) (@eq Z fs (al_fake L))))),
    forall (TSH : wr_at asegs m (shad (@ATOP rc)) (shlen (Z.sub (al_top L) (@ATOP rc)))),
    forall (CLS : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), and (aregion_cells L st m c) (and (afreearray L st X m c) (and (aslots L st X m c) (aslot_shadow L st X m c)))),
    forall (HQ : AQUAR L st X m),
    forall (HS : @ASEC_of rc L st X m),
    forall (HD : @ADEPOT rc DI L m),
    forall (HRO : arelro m),
    forall (HRT2 : arep_rt2 m),
    forall (AVL : forall (c : Z) (_ : and (Z.le 1 c) (Z.lt c K_NUM_CLASSES)), ashadow_avail L st m c),
    forall (RT3 : arep_rt3 m),
    forall (EAu : @eq Z A (Z.add mb SEC_UOFF)),
    forall (WFch : @sec_wf1 rc L (CSec mb ms n)),
    forall (MAL : @eq Z (Z.modulo mb 4096) 0),
    forall (MLO : @ablk rc mb (Z.add mb ms)),
    forall (MCE : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (MSE : @eq Z ms (sec_map_size n)),
    forall (NB : and (Z.lt 64512 n) (Z.le n AREQMAX)),
    forall (RZ : @eq Z (rz_size n) 2048),
    forall (MSAL : @eq Z (Z.modulo ms 4096) 0),
    forall (NMS : Z.le (Z.add (needed_size n) 4096) ms),
    forall (NS0 : Z.le 0 (needed_size n)),
    forall (SCL : sec_clear L mb ms),
    forall (NPR : @eq bool (is_primary n) false),
    forall (N6 : Z.le (Z.add n 6144) (Z.add (needed_size n) 4096)),
    forall (ML1 : Z.le AddrAS.img_hi mb),
    forall (ML2 : Z.le 0 mb),
    forall (ML3 : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (ML4 : Z.le (Z.add (Z.add mb ms) 8) (Z.pow 2 47)),
    forall (kM : Z),
    forall (KAM : and (Z.le 0 kM) (Z.le kM 1)),
    forall (KBM : Z.le AddrAS.img_hi mb),
    forall (KEM : Z.le (Z.mul 17594333495296 kM) mb),
    forall (KCM : Z.le (Z.add mb ms) (Z.add 2147446784 (Z.mul kM 18446744073709551616))),
    forall (KDM : Z.le (Z.add mb ms) (@ATOP rc)),
    forall (SC_t : or (Z.le (Z.add mb ms) (al_t L)) (Z.le (Z.add (al_t L) 4096) mb)),
    forall (SC_c : or (Z.le (Z.add mb ms) (al_ctx L)) (Z.le (Z.add (al_ctx L) 65536) mb)),
    forall (SC_r : or (Z.le (Z.add mb ms) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) mb)),
    forall (SC_p : or (Z.le (Z.add mb ms) (al_ptr_array L)) (Z.le (Z.add (al_ptr_array L) 8388608) mb)),
    forall (SC_n : or (Z.le (Z.add mb ms) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) mb)),
    forall (SC_st : or (Z.le (Z.add mb ms) (al_store L)) (Z.le (Z.add (al_store L) 8388608) mb)),
    forall (SC_f : or (Z.le (Z.add mb ms) (al_fake L)) (Z.le (Z.add (al_fake L) 11571200) mb)),
    forall (SC_d : or (Z.le (Z.add mb ms) (al_dtls L)) (Z.le (Z.add (al_dtls L) 4096) mb)),
    forall (WFS : @asec_wf rc L st (sec_chunks_of st)),
    forall (SINST : asec_inst L m),
    forall (PZ : aprim0 L m),
    forall (SHZ : @ashz rc L (sec_chunks_of st) m),
    forall (WP : @eq Z (a_ptr_array st) (al_ptr_array L)),
    forall (WR : and (@eq Z (Z.modulo (a_nres st) 16384) 0) (and (Z.le 0 (a_nres st)) (Z.le (a_nres st) 1048576))),
    forall (WL : @eq Z (Z.of_nat (@length achunk (sec_chunks_of st))) (a_nsec st)),
    forall (WB : and (Z.le 0 (a_nsec st)) (Z.le (a_nsec st) (a_nres st))),
    forall (WF1 : @Forall achunk (@sec_wf1 rc L) (sec_chunks_of st)),
    forall (WD : sec_disjoint (sec_chunks_of st)),
    forall (order : list achunk),
    forall (i : nat),
    forall (b1r cxr : Z),
    forall (uw : bv 64),
    forall (PO : @Permutation achunk order (sec_chunks_of st)),
    forall (NTH : @eq (option achunk) (@nth_error achunk order i) (@Some achunk (CSec mb ms n))),
    forall (IL : lt i (@length achunk order)),
    forall (LENO : @eq Z (Z.of_nat (@length achunk order)) (a_nsec st)),
    forall (WF1o : @Forall achunk (@sec_wf1 rc L) order),
    forall (WDo : sec_disjoint order),
    forall (U64 : u64arr asegs m (al_ptr_array L) (@map achunk (bv 64) (fun ch : achunk => Z_to_bv 64 (sec_mb ch)) order)),
    forall (JK : junk_at m (Z.add (al_ptr_array L) (Z.mul 8 (a_nsec st))) (Z.mul 8 (Z.sub (a_nres st) (a_nsec st)))),
    forall (PER : forall (j : nat) (ch : achunk) (_ : @eq (option achunk) (@nth_error achunk order j) (@Some achunk ch)), @ex bool (fun lv : bool => and (iff (@eq bool lv true) (sec_live st ch)) (asec_chunk m ch (Z.of_nat j) lv))),
    forall (CH : asec_chunk m (CSec mb ms n) (Z.of_nat i) true),
    forall (H1 : rw_cells asegs m mb (@cons cell (C8 (Z_to_bv 64 mb)) (@cons cell (C8 (Z_to_bv 64 ms)) (@cons cell (C8 (Z_to_bv 64 (needed_size n))) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat i))) (@nil cell)))))),
    forall (H5 : rw_cells asegs m (Z.add mb 6128) (@cons cell (C1 (Z_to_bv 8 2)) (@cons cell (C1 (Z_to_bv 8 b1r)) (@cons cell (C2 (Z_to_bv 64 0)) (@cons cell (C4 (Z_to_bv 64 n)) (@cons cell (C8 (Z_to_bv 64 cxr)) (@nil cell))))))),
    forall (HUW : rw_cells asegs m (Z.add (Z.add mb 6128) 16) (@cons cell (C8 uw) (@nil cell))),
    forall (UJ : junk_at m (Z.add (Z.add mb 6128) 24) (Z.sub (Z.sub ms SEC_UOFF) 8)),
    forall (S1 : fill_at m (shad mb) 768 250),
    forall (S2 : rw_cells asegs m (shad (Z.add (Z.add mb 6128) 16)) (@cons cell (CB (Z.to_nat gq) (block_shadow_bytes n)) (@nil cell))),
    forall (S3 : fill_at m (Z.add (shad (Z.add (Z.add mb 6128) 16)) gq) (Z.sub (Z.sub (Z.div ms 8) 768) gq) 250),
    forall (TL1 : sclr (al_t L) 4096),
    forall (TL2 : Z.le (Z.add (al_t L) 4096) (@ATOP rc)),
    forall (TL3 : @eq Z (Z.modulo (al_t L) 4096) 0),
    forall (TL4 : iclr (al_t L) 4096),
    forall (CL1 : sclr (al_ctx L) 65536),
    forall (CL2 : Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)),
    forall (CL3 : Z.le AIMG_HI (al_ctx L)),
    forall (CL4 : Z.lt 0 (al_ctx L)),
    forall (CL5 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (DL1 : sclr (al_nodes L) 1048576),
    forall (DL2 : Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)),
    forall (DL3 : Z.le AIMG_HI (al_nodes L)),
    forall (DL4 : sclr (al_store L) 8388608),
    forall (DL5 : Z.le (Z.add (al_store L) 8388608) (@ATOP rc)),
    forall (DL6 : Z.le AIMG_HI (al_store L)),
    forall (DL7 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_t L)))),
    forall (DL8 : boxed (or (Z.le (Z.add (al_t L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_t L)))),
    forall (DL9 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (DL10 : boxed (or (Z.le (Z.add (al_ctx L) 4096) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (STK1 : @eq Z (Z.add (al_bot L) 8388608) (al_top L)),
    forall (STK2 : Z.le (al_top L) (Z.pow 2 47)),
    forall (STK3 : and (Z.le (Z.sub (@ATOP rc) 160) (al_bot L)) (Z.le (al_bot L) (Z.add (@ATOP rc) 3936))),
    forall (SP1 : Z.le 17594333495296 (al_space_beg L)),
    forall (SP2 : Z.le (Z.add (Z.add (al_space_beg L) K_SPACE_SIZE) K_SPACE_EXTRA) (@ATOP rc)),
    forall (SP3 : @eq Z (Z.modulo (al_space_beg L) K_ALIGN) 0),
    forall (SP4 : and (Z.le 0 (al_space_beg L)) (Z.lt (al_space_beg L) (Z.pow 2 47))),
    forall (RES : and (@eq Z (Z.modulo (al_res L) 4096) 0) (and (Z.le 4096 (al_res L)) (and (Z.le (Z.add (al_res L) 137439023104) (@ATOP rc)) (and (sclr (al_res L) 137439023104) (iclr (al_res L) 137439023104))))),
    forall (OT : and (@eq Z (Z.modulo (al_t L) 4096) 0) (and (Z.le 4096 (al_t L)) (and (Z.le (Z.add (al_t L) 4096) (@ATOP rc)) (and (sclr (al_t L) 4096) (iclr (al_t L) 4096))))),
    forall (OC : and (@eq Z (Z.modulo (al_ctx L) 4096) 0) (and (Z.le 4096 (al_ctx L)) (and (Z.le (Z.add (al_ctx L) 65536) (@ATOP rc)) (and (sclr (al_ctx L) 65536) (iclr (al_ctx L) 65536))))),
    forall (ON : and (@eq Z (Z.modulo (al_nodes L) 4096) 0) (and (Z.le 4096 (al_nodes L)) (and (Z.le (Z.add (al_nodes L) 1048576) (@ATOP rc)) (and (sclr (al_nodes L) 1048576) (iclr (al_nodes L) 1048576))))),
    forall (OS : and (@eq Z (Z.modulo (al_store L) 4096) 0) (and (Z.le 4096 (al_store L)) (and (Z.le (Z.add (al_store L) 8388608) (@ATOP rc)) (and (sclr (al_store L) 8388608) (iclr (al_store L) 8388608))))),
    forall (kT : Z),
    forall (TBND : and (and (Z.le 0 kT) (Z.le kT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 2147446784 (Z.mul kT 18446744073709551616))) (Z.le (Z.mul 17594333495296 kT) (al_t L)))),
    forall (jT : Z),
    forall (TIMG : and (and (Z.le 0 jT) (Z.le jT 1)) (and (Z.le (Z.add (al_t L) 4096) (Z.add 65536 (Z.mul jT 18446744073709551616))) (Z.le (Z.mul AddrAS.img_hi jT) (al_t L)))),
    forall (Ci : Z.le AddrAS.img_hi (al_ctx L)),
    forall (kC : Z),
    forall (CBND : and (and (Z.le 0 kC) (Z.le kC 1)) (and (Z.le (Z.add (al_ctx L) 65536) (Z.add 2147446784 (Z.mul kC 18446744073709551616))) (Z.le (Z.mul 17594333495296 kC) (al_ctx L)))),
    forall (Ni : Z.le AddrAS.img_hi (al_nodes L)),
    forall (kN : Z),
    forall (NBND : and (and (Z.le 0 kN) (Z.le kN 1)) (and (Z.le (Z.add (al_nodes L) 1048576) (Z.add 2147446784 (Z.mul kN 18446744073709551616))) (Z.le (Z.mul 17594333495296 kN) (al_nodes L)))),
    forall (Si : Z.le AddrAS.img_hi (al_store L)),
    forall (kS : Z),
    forall (SBND : and (and (Z.le 0 kS) (Z.le kS 1)) (and (Z.le (Z.add (al_store L) 8388608) (Z.add 2147446784 (Z.mul kS 18446744073709551616))) (Z.le (Z.mul 17594333495296 kS) (al_store L)))),
    forall (RHI : Z.le 17594333495296 (al_res L)),
    forall (RSP : and (Z.le (Z.add (al_res L) 4096) (al_space_beg L)) (Z.le (al_space_beg L) (Z.add (al_res L) 65536))),
    forall (D_t_res : boxed (or (Z.le (Z.add (al_t L) 4096) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_t L)))),
    forall (D_n_res : boxed (or (Z.le (Z.add (al_nodes L) 1048576) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_nodes L)))),
    forall (D_s_res : boxed (or (Z.le (Z.add (al_store L) 8388608) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_store L)))),
    forall (D_c_res : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_res L)) (Z.le (Z.add (al_res L) 137439023104) (al_ctx L)))),
    forall (D_c_n : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_nodes L)) (Z.le (Z.add (al_nodes L) 1048576) (al_ctx L)))),
    forall (D_c_s : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_store L)) (Z.le (Z.add (al_store L) 8388608) (al_ctx L)))),
    forall (D_c_t : boxed (or (Z.le (Z.add (al_ctx L) 65536) (al_t L)) (Z.le (Z.add (al_t L) 4096) (al_ctx L)))),
    forall (SPR : and (Z.le 0 (@bv_unsigned 64 sp)) (Z.lt (@bv_unsigned 64 sp) (Z.pow 2 64))),
    forall (EUB : @eq Z UB (Z.add mb 6144)),
    forall (EHM : @eq Z (Z.add mb 6128) (Z.sub UB 16)),
    forall (UB16' : @eq Z (Z.modulo UB 8) 0),
    forall (MAL8 : @eq Z (Z.modulo mb 8) 0),
    forall (RUP : and (Z.le n (rup n 8)) (Z.le (rup n 8) (Z.add n 7))),
    forall (RUP8 : @eq Z (Z.modulo (rup n 8) 8) 0),
    forall (RUPS : @eq Z gq (Z.div (rup n 8) 8)),
    forall (SHE : @eq Z (shad UB) (Z.add (shad mb) 768)),
    forall (SHL : Z.le gq (Z.sub (Z.div ms 8) 768)),
    forall (SHP : Z.lt 0 gq),
    forall (UBS : Z.le (Z.add UB (rup n 8)) (Z.add mb ms)),
    forall (SHLO : Z.le 2148429312 (shad mb)),
    forall (SHHI : Z.le (Z.add (shad mb) (Z.div ms 8)) 17594332446720),
    forall (QK : rw_cells asegs m AQ_MAX (@cons cell (C8 (Z_to_bv 64 Q_MAX)) (@cons cell (C8 (Z_to_bv 64 Q_MIN)) (@cons cell (C8 (Z_to_bv 64 Q_CACHE)) (@nil cell))))),
    forall (MX : rw_cells asegs m AQ_MUTEX (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (QC : rw_cells asegs m (aq_tcache L) (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qloc st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_loc Q)))) (@cons cell (C8 (Z_to_bv 64 lst)) (@cons cell (C8 (Z_to_bv 64 (a_qloc_bytes st))) (@nil cell)))))),
    forall (ABL : abatches L m (a_qloc st) (q_loc Q)),
    forall (GCQ : rw_cells asegs m AQ_GCACHE (@cons cell (C8 (Z_to_bv 64 (Z.of_nat (@length abatch (a_qglob st))))) (@cons cell (C8 (Z_to_bv 64 (qfirst L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (qlast L (q_glob Q)))) (@cons cell (C8 (Z_to_bv 64 (a_qglob_bytes st))) (@nil cell)))))),
    forall (ABG : abatches L m (a_qglob st) (q_glob Q)),
    forall (FL : rw_cells asegs m AIA_FLAG (@cons cell (C1 (Z_to_bv 8 (if q_ia Q then 1 else 0))) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@cons cell (C1 (Z_to_bv 8 0)) (@nil cell)))))),
    forall (IAS : stk asegs m AIA_BASE (Z.add AIA_BASE AIA_SIZE)),
    forall (IAM : forall (_ : @eq bool (q_ia Q) true) (j : Z) (_ : and (Z.le 0 j) (Z.lt j (Z.div AIA_MAP1_LEN 8))), bytes_at asegs m (Z.add AIA_MAP1 (Z.mul 8 j)) (le8 (Z_to_bv 64 0))),
    forall (CP : qcoupled L st X Q),
    forall (NUM : qnum st),
    forall (NB1 : @eq Z (a_qloc_bytes st) (batches_bytes (a_qloc st))),
    forall (NB2 : @eq Z (a_qglob_bytes st) (batches_bytes (a_qglob st))),
    forall (NF : @Forall abatch (fun b : abatch => Z.le Q_BATCH_BYTES (b_size b)) (@app abatch (a_qloc st) (a_qglob st))),
    forall (NC : Z.le (a_qloc_bytes st) Q_CACHE),
    forall (NM : Z.le (a_qglob_bytes st) Q_MAX),
    forall (LN1 : @eq nat (@length qbatchc (q_loc Q)) (@length abatch (a_qloc st))),
    forall (LN2 : @eq nat (@length qbatchc (q_glob Q)) (@length abatch (a_qglob st))),
    forall (ND2 : @List.NoDup Z (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))),
    forall (BSI : forall k : Z, iff (@In Z k (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q)))) (@ex xbusy (fun b : xbusy => and (@In xbusy b (x_busy X)) (and (@eq bstate (xb_st b) BBatch) (and (@eq Z (xb_class b) K_BATCH_CLASS) (@eq Z (xb_slot b) k)))))),
    forall (SB1 : @eq Z (a_qloc_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (Z.add (a_qloc_bytes st) (ek_delta ek n))),
    forall (SB2 : @eq Z (a_qglob_bytes (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob_bytes st)),
    forall (SB3 : @eq (list abatch) (a_qglob (st_enq (set_live (@delete N (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete N achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st)) st) ch)) (a_qglob st)),
    forall (CNT : forall _ : @eq (option astate) (enq_app st1 ch) (@None astate), Z.lt 0 (c_count (get_cls st K_BATCH_CLASS))),
    forall (ED0 : and (Z.le 0 (ek_delta ek n)) (Z.le (ek_delta ek n) (Z.add n 8192))),
    forall (EBK : or (@eq Z eb lst) (and (@eq bool (enq_is_app st) false) (@eq Z eb (abatch_addr L k24)))),
    forall (EBB : or (@eq Z eb lst) (@ex Z (fun kk : Z => and (@eq Z eb (abatch_addr L kk)) (and (and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))) (not (@In Z kk (@map qbatchc Z qb_slot (@app qbatchc (q_loc Q) (q_glob Q))))))))),
    forall (HMSEP : forall (kk : Z) (_ : and (Z.le 0 kk) (Z.lt kk (ndist st K_BATCH_CLASS))), or (Z.le (Z.add (Z.sub UB 16) 24) (abatch_addr L kk)) (Z.le (Z.add (abatch_addr L kk) 8192) (Z.sub UB 16))),
    forall (GL : @eq Z (g_lst g) (qlast L (q_glob Q))),
    forall (GLST : @eq Z gl (if Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)) then qlast L (q_glob Q) else lst)),
    forall (BGEO : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))), and (Z.le (aregion L K_BATCH_CLASS) (abatch_addr L (qb_slot q))) (and (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (Z.add (al_res L) 137439023104))))),
    forall (A24 : Z.le (c_allocated_user (get_cls st K_BATCH_CLASS)) K_FREEARR_OFF),
    forall (LSTF : or (@eq Z lst 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_loc Q)) (@eq Z lst (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) lst) (and (Z.le (Z.add lst 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) lst) (Z.le (Z.add lst 8192) (Z.add (al_res L) 137439023104))))))),
    forall (GDR : @eq bool (g_drain g) (Z.ltb Q_CACHE (Z.add (a_qloc_bytes st) (ek_delta ek n)))),
    forall (GLF : or (and (@eq bool (g_drain g) false) (@eq Z gl lst)) (and (@eq bool (g_drain g) true) (and (@eq Z gl (qlast L (q_glob Q))) (or (@eq Z gl 0) (and (@ex qbatchc (fun q : qbatchc => and (@In qbatchc q (q_glob Q)) (@eq Z gl (abatch_addr L (qb_slot q))))) (and (Z.le (aregion L K_BATCH_CLASS) gl) (and (Z.le (Z.add gl 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) gl) (Z.le (Z.add gl 8192) (Z.add (al_res L) 137439023104)))))))))),
    forall (EBF : or (@eq Z eb 0) (and (Z.le (aregion L K_BATCH_CLASS) eb) (and (Z.le (Z.add eb 8192) (Z.add (aregion L K_BATCH_CLASS) (c_allocated_user (get_cls st K_BATCH_CLASS)))) (and (Z.le (Z.add (al_res L) 4096) eb) (Z.le (Z.add eb 8192) (Z.add (al_res L) 137439023104)))))),
    forall (ELST : @eq Z lst (qlast L (q_loc Q))),
    forall (EEB : @eq Z eb (ek_b ek lst)),
    forall (EGL : @eq Z gl (dk_glst g lst)),
    forall (EGQ : @eq Z gq (shlen (rup n 8))),
    forall (EBNZ : Z.le 17594333495296 eb),
    forall (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m'),
    forall (KF : kfactsS (@bv_unsigned 64 sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl),
    forall (SC : same_core st1 st'),
    forall (ECIN : @eq bool (a_cinit st') (a_cinit st)),
    forall (ELIVE : @eq (@gmap N numbers.N.eq_dec N_countable achunk) (a_live st') (@delete aptr (@gmap N numbers.N.eq_dec N_countable achunk) (@map_delete aptr achunk (@gmap N numbers.N.eq_dec N_countable achunk) (@gmap_partial_alter N numbers.N.eq_dec N_countable achunk)) p (a_live st))),
    forall (ENEXT : @eq N (a_next st') (a_next st)),
    forall (ESB : @eq Z (a_space_beg st') (a_space_beg st)),
    forall (EPA : @eq Z (a_ptr_array st') (a_ptr_array st)),
    forall (CLa : forall _ : @eq bool (enq_is_app st) true, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (a_cls st)),
    forall (CLb : forall _ : @eq bool (enq_is_app st) false, @eq (@gmap Z numbers.Z.eq_dec Z_countable aclass) (a_cls st') (@insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@map_insert Z aclass (@gmap Z numbers.Z.eq_dec Z_countable aclass) (@gmap_partial_alter Z numbers.Z.eq_dec Z_countable aclass)) K_BATCH_CLASS (cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS)) (a_cls st))),
    forall (ENRES : @eq Z (a_nres st') (a_nres st1)),
    forall (ENSEC : @eq Z (a_nsec st') (a_nsec st1)),
    forall (GCo : forall (c : Z) (_ : not (@eq Z c K_BATCH_CLASS)), @eq aclass (get_cls st' c) (get_cls st1 c)),
    forall (M24a : @eq Z (c_mapped_user (get_cls st' K_BATCH_CLASS)) (c_mapped_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24b : @eq Z (c_allocated_user (get_cls st' K_BATCH_CLASS)) (c_allocated_user (get_cls st1 K_BATCH_CLASS))),
    forall (M24c : @eq Z (c_num_freed (get_cls st' K_BATCH_CLASS)) (c_num_freed (get_cls st1 K_BATCH_CLASS))),
    forall (M24d : @eq Z (c_mapped_free_array (get_cls st' K_BATCH_CLASS)) (c_mapped_free_array (get_cls st1 K_BATCH_CLASS))),
    let X' : aconc := xfreeS X (enq_is_app st) k24 in
    forall (GC24 : @eq aclass (get_cls st' K_BATCH_CLASS) (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (Z.sub (c_count (get_cls st K_BATCH_CLASS)) 1) (get_cls st K_BATCH_CLASS))),
    forall (GCo' : forall (c' : Z) (_ : not (@eq Z c' K_BATCH_CLASS)), @eq aclass (get_cls st' c') (get_cls st c')),
    forall (NDS : forall c' : Z, @eq Z (ndist st' c') (ndist st c')),
    forall (MC' : forall c' : Z, @eq Z (max_count st' c') (max_count st c')),
    forall (WFst1 : @awf rc L st1 X),
    forall (WF' : @awf rc L st' X'),
    forall (RT' : arep_rt L m'),
    forall (INST' : ainstance L st' m'),
    forall (HRO' : arelro m'),
    forall (HRT2' : arep_rt2 m'),
    forall (RT3' : arep_rt3 m'),
    forall (THR' : @athread rc L st' X' m'),
    forall (BDIS : forall (q1 q2 : qbatchc) (_ : @In qbatchc q1 (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @In qbatchc q2 (@app qbatchc (q_loc Q) (q_glob Q))), or (@eq Z (abatch_addr L (qb_slot q1)) (abatch_addr L (qb_slot q2))) (or (Z.le (Z.add (abatch_addr L (qb_slot q1)) 8192) (abatch_addr L (qb_slot q2))) (Z.le (Z.add (abatch_addr L (qb_slot q2)) 8192) (abatch_addr L (qb_slot q1))))),
    forall (KDIS : forall (q : qbatchc) (_ : @In qbatchc q (@app qbatchc (q_loc Q) (q_glob Q))) (_ : @eq bool (enq_is_app st) false), or (Z.le (Z.add (abatch_addr L k24) 8192) (abatch_addr L (qb_slot q))) (Z.le (Z.add (abatch_addr L (qb_slot q)) 8192) (abatch_addr L k24))),
    forall (RC : forall (c1 c2 : Z) (_ : Z.lt c1 c2), Z.le (Z.add (aregion L c1) K_REGION) (aregion L c2)),
    forall (c'' : Z) (_ : and (Z.le 1 c'') (Z.lt c'' K_NUM_CLASSES)), and (aregion_cells L st' m' c'') (and (afreearray L st' X' m' c'') (and (aslots L st' X' m' c'') (aslot_shadow L st' X' m' c''))).
  Proof.
    intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK ch LIVE HIN NQM UB HDR B1 B13 CTX NEWF st1 st2 st' NUMB ek lst EK CEIL LO m' g id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d X' GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC.
    pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
    pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
    pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
    pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
    pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
    pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
    pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
    pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
    pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
    pose proof (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & _ & _ & MSB & _).
    intros c'' Hc''. destruct (CLS c'' Hc'') as (REG & FARR & SLOTS & SHADOW).
    pose proof WF as WF0. destruct WF0 as (_ & _ & SAL & _ & _ & PERC & _).
    destruct (PERC c'' Hc'') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & QLENF & QLENC & QCNTB & QND & QRANGE).
    pose proof (size_of_class_facts c'' Hc'') as [QS QS16].
    pose proof (aregion_mod L c'' SAL) as RM''.
    assert (EC1 : c_num_freed (get_cls st' c'') = c_num_freed (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24c| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC2 : c_mapped_free_array (get_cls st' c'') = c_mapped_free_array (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24d| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC3 : c_allocated_user (get_cls st' c'') = c_allocated_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24b| rewrite (GCo' c'' NE); reflexivity]).
    assert (EC4 : c_mapped_user (get_cls st' c'') = c_mapped_user (get_cls st c'')) by (destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NE]; [exact M24a| rewrite (GCo' c'' NE); reflexivity]).
    unfold K_NUM_CLASSES in Hc''.
    assert (RI : al_res L <= aregion L c'' /\ aregion L c'' + K_REGION <= al_space_beg L + K_SPACE_SIZE
                 /\ al_space_beg L + K_SPACE_SIZE + 4096 <= al_res L + 137439023104 /\ al_res L + 4096 <= aregion L c'').
    { unfold aregion, K_REGION, K_SPACE_SIZE. change (2^37) with 137438953472. clear -Hc'' RSP. lia. }
    destruct RI as (RI1 & RI2 & RI3 & RI4).
    split; [| split; [| split]].
    - eapply aregion_cells_frame; [exact MUn | exact WM | exact REG | exact EC1 | exact EC2 | exact EC3 | exact EC4 |].
      unfold aregion_info, ARI_STRIDE, K_SPACE_SIZE in *. change (2^37) with 137438953472 in *.
      apply Kres; try (clear -Hc'' RSP; lia).
      + destruct LSTF as [Z0|(_ & F1 & F2 & F3 & F4)]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
      + destruct EBF as [Z0|(F1 & F2 & F3 & F4)]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
      + assert (GLR : gl = 0 \/ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)).
        { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; exact F2].
          destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; exact F2]. }
        destruct GLR as [Z0|F2]; [rewrite Z0; right; clear -RSP RES RHI Hc''; lia| right].
        clear -F2 A24 Hc''. unfold aregion, K_REGION, K_BATCH_CLASS, K_FREEARR_OFF in *. change (2^32) with 4294967296 in *. lia.
    - eapply afreearray_frame; [exact MUn | exact WM | exact FARR | exact EC1 | exact EC2 | | exact QLENF | exact Q5 | | clear -Q6; lia |].
      + subst X'. apply xfreeS_free.
      + assert (FA1 : aregion L c'' + K_FREEARR_OFF <= afreearr L c'' /\ afreearr L c'' + c_mapped_free_array (get_cls st c'') <= aregion L c'' + K_REGION).
        { unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q6. lia. }
        destruct FA1 as [FA1 FA2].
        apply Kres; [clear -RI1 FA1; unfold K_FREEARR_OFF in *; lia | clear -RI2 RI3 FA2; lia | clear -Q5 Q6; lia | | |].
        * destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          exact (farr_vs_user L c'' K_BATCH_CLASS _ _ lst 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2).
        * destruct EBF as [Z0|(F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          exact (farr_vs_user L c'' K_BATCH_CLASS _ _ eb 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2).
        * assert (GLR : gl = 0 \/ (aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS))).
          { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; split; [exact F1| exact F2]].
            destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; split; [exact F1| exact F2]]. }
          destruct GLR as [Z0|[F1 F2]]; [rewrite Z0; right; clear -RI4 FA1 RES RHI; unfold K_FREEARR_OFF in *; lia|].
          pose proof (farr_vs_user L c'' K_BATCH_CLASS _ _ gl 8192 F1 ltac:(clear -F2 A24; lia) FA1 FA2) as D. clear -D. lia.
      + assert (FA1 : aregion L c'' + K_FREEARR_OFF <= afreearr L c'' /\ afreearr L c'' + c_mapped_free_array (get_cls st c'') <= aregion L c'' + K_REGION).
        { unfold afreearr, K_FREEARR_OFF, K_FREEARR_MAX, K_REGION in *. clear -Q6. lia. }
        destruct FA1 as [FA1 FA2].
        apply Kshad.
        * rewrite shad_div. unfold ASHOFF, AIMG_HI, K_FREEARR_OFF in *. clear -RI1 FA1 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, K_SPACE_SIZE in *. clear -RI2 RI3 FA2 RES RHI. Z.div_mod_to_equations. lia.
        * apply shlen_nonneg. clear -Q5 Q6. lia.
        * assert (AM : afreearr L c'' mod 8 = 0) by (unfold afreearr, K_FREEARR_OFF; clear -RM''; Z.div_mod_to_equations; lia).
          rewrite SHE. destruct SC_r as [D|D].
          -- right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
             pose proof (shad_mono (al_res L) (afreearr L c'') ltac:(clear -RI1 FA1; unfold K_FREEARR_OFF in *; lia)) as MM. clear -HH MM SHL. lia.
          -- left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D RI2 RI3 FA2; lia| exact AM] | clear; lia].
    -  
      eapply (aslots_update_gen L _ m m' MUn WM st st' X X' c''); [exact SLOTS | apply NDS | exact EC3 | exact EC4 | |].
      + intros k'' Hk''.
        pose proof (slot_geo L st X c'' k'' ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) Hk'') as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        assert (D2 : (enq_is_app st = false /\ c'' = K_BATCH_CLASS /\ k'' = k24) \/ (enq_is_app st = true \/ c'' <> K_BATCH_CLASS \/ k'' <> k24))
          by (destruct (enq_is_app st); clear; lia).
        destruct D2 as [(EAx & E24 & EK24)|NE2].
        *  
          subst c'' k''. right.
          subst X'. rewrite (busy_of_xfreeS X (enq_is_app st) k24 K_BATCH_CLASS k24), EAx. cbn [negb andb]. rewrite !Z.eqb_refl. cbn [andb].
          unfold aslot_busy, bbatch. cbn [xb_st xb_class xb_slot]. unfold xb_alloc. cbn [xb_class xb_slot]. rewrite size_of_class_24.
          subst ek. unfold ek_of in EKP. rewrite EAx in EKP. cbn [ek_post] in EKP. destruct EKP as (_ & _ & BC & BA & [bsb BJ] & _).
          fold (abatch_addr L k24) in BC, BA, BJ |- *. change (aslot_addr L K_BATCH_CLASS k24) with (abatch_addr L k24).
          replace 8192 with (24 + (8 * Z.of_nat (length [Z_to_bv 64 (UB - 16)]) + (8192 - 24 - 8 * 1))) by (cbn; lia).
          apply junk_merge; [| | clear; lia| cbn; clear; lia].
          -- pose proof (junk_of_cells m' _ _ BC) as J. cbn in J. exact J.
          -- apply junk_merge; [apply junk_of_u64arr; exact BA | | cbn; clear; lia | clear; lia].
             cbn [length Z.of_nat Pos.of_succ_nat]. eexists. exact BJ.
        * assert (T1 : negb (enq_is_app st) && (K_BATCH_CLASS =? c'') && (k24 =? k'') = false).
          { destruct (enq_is_app st); cbn [negb andb]; [reflexivity|].
            destruct (Z.eqb_spec K_BATCH_CLASS c'') as [E|]; [| reflexivity]. destruct (Z.eqb_spec k24 k'') as [E'|]; [| reflexivity]. exfalso.
            destruct NE2 as [NE|[NE|NE]]; [discriminate| apply NE; symmetry; exact E| apply NE; symmetry; exact E']. }
          assert (BX : busy_of X' c'' k'' = busy_of X c'' k'').
          { subst X'. rewrite (busy_of_xfreeS X (enq_is_app st) k24 c'' k''), T1. reflexivity. }
           
          assert (BQ : forall q, In q (q_loc Q ++ q_glob Q) -> c'' = K_BATCH_CLASS -> aslot_addr L c'' k'' = abatch_addr L (qb_slot q) ->
              exists yq, busy_of X c'' k'' = Some yq /\ xb_st yq = BBatch /\ xb_class yq = K_BATCH_CLASS /\ xb_slot yq = k''
                         /\ junk_at m (abatch_addr L (qb_slot q)) 8192 /\ k'' = qb_slot q).
          { intros q Hq -> EQA. destruct (bslot_busy L st X Q CP q Hq) as (yq & Hyq & Syq & Cyq & Kyq).
            assert (EK' : k'' = qb_slot q) by (unfold abatch_addr, aslot_addr in EQA; rewrite size_of_class_24 in EQA; clear -EQA; lia). subst k''.
            exists yq. pose proof (busy_of_In_nodup L st X yq WF Hyq) as BY. rewrite Cyq, Kyq in BY.
            split; [exact BY|]. split; [exact Syq|]. split; [exact Cyq|]. split; [exact Kyq|]. split; [| reflexivity].
            destruct SLOTS as [SLK _]. specialize (SLK (qb_slot q) Hk''). rewrite BY in SLK. unfold aslot_busy in SLK. rewrite Syq in SLK.
            unfold xb_alloc in SLK. rewrite Cyq, Kyq, size_of_class_24 in SLK. exact SLK. }
          assert (D3 : (c'' = K_BATCH_CLASS /\ lst <> 0 /\ aslot_addr L c'' k'' = lst) \/ (c'' <> K_BATCH_CLASS \/ lst = 0 \/ aslot_addr L c'' k'' <> lst)) by (clear; lia).
          destruct D3 as [(E24 & LNZ & EL)|NE3].
          --  
             right. rewrite BX. destruct LSTF as [Z0|((q & Hq & Eq) & F1 & F2 & F3 & F4)]; [exfalso; exact (LNZ Z0)|].
             destruct (BQ q ltac:(apply in_or_app; left; exact Hq) E24 ltac:(rewrite EL; exact Eq)) as (yq & BY & Syq & Cyq & Kyq & JQ & EKQ).
             rewrite BY. unfold aslot_busy. rewrite Syq. unfold xb_alloc. rewrite Cyq, Kyq, size_of_class_24, <- E24, EL.
             assert (QNE : a_qloc st <> []) by (intros QL0; apply LNZ; rewrite ELST; replace (q_loc Q) with (@nil qbatchc) by (destruct (q_loc Q); [reflexivity| rewrite QL0 in LN1; cbn in LN1; discriminate]); reflexivity).
             subst ek. unfold ek_of in EKP, EK. destruct (enq_is_app st) eqn:EAx; cbn [ek_post ek_pre] in EKP, EK.
             ** destruct EKP as (LB' & LA' & [bs LJ'] & _). destruct EK as (_ & _ & CNT' & _ & _ & _ & _ & LEN & _).
                rewrite ELST in LB', LA', LJ' |- *.
                set (cnt := b_count (List.last (a_qloc st) dummy_batch)) in *.
                replace 8192 with (24 + (8 * Z.of_nat (length (map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb))) ++ [Z_to_bv 64 (UB - 16)])) + (8192 - 24 - 8 * (cnt + 1))))
                  by (rewrite length_app, LEN; cbn [length]; clear -CNT'; lia).
                apply junk_merge; [| | clear; lia| rewrite length_app, LEN; cbn [length]; clear -CNT'; lia].
                +++ pose proof (junk_of_cells m' _ _ LB') as J. cbn in J. exact J.
                +++ apply junk_merge; [apply junk_of_u64arr; exact LA' | | rewrite length_app, LEN; cbn [length]; clear -CNT'; lia | clear -CNT'; lia].
                    rewrite length_app, LEN. cbn [length]. replace (8 * Z.of_nat (Z.to_nat cnt + 1)) with (8 * (cnt + 1)) by (clear -CNT'; lia). eexists. exact LJ'.
             ** destruct (a_qloc st) as [|b0 bs0] eqn:QL0; [exfalso; exact (QNE eq_refl)|]. rewrite <- QL0 in *.
                destruct EKP as (_ & _ & _ & _ & _ & [LB' LA']). destruct EK as ((_ & _ & _ & _ & _ & _ & _ & LEN0 & _) & _).
                rewrite ELST in LB', LA' |- *.
                replace 8192 with (24 + 8 * Z.of_nat (length (map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb))))))
                  by (rewrite LEN0; clear; lia).
                apply junk_merge; [| apply junk_of_u64arr; exact LA' | clear; lia| rewrite LEN0; clear; lia].
                pose proof (junk_of_cells m' _ _ LB') as J. cbn in J. exact J.
          -- assert (D4 : (g_drain g = true /\ c'' = K_BATCH_CLASS /\ gl <> 0 /\ aslot_addr L c'' k'' = gl /\ gl <> lst)
                        \/ (g_drain g = false \/ c'' <> K_BATCH_CLASS \/ gl = 0 \/ aslot_addr L c'' k'' <> gl \/ gl = lst)) by (destruct (g_drain g); clear; lia).
             destruct D4 as [(GD & E24 & GNZ & EG & GNL)|NE4].
             **  
                right. rewrite BX. destruct GLF as [[GD' _]|(_ & GQL & [Z0|((q & Hq & Eq) & F1 & F2 & F3 & F4)])]; [congruence| exfalso; exact (GNZ Z0)|].
                destruct (BQ q ltac:(apply in_or_app; right; exact Hq) E24 ltac:(rewrite EG; exact Eq)) as (yq & BY & Syq & Cyq & Kyq & JQ & EKQ).
                rewrite BY. unfold aslot_busy. rewrite Syq. unfold xb_alloc. rewrite Cyq, Kyq, size_of_class_24, <- E24, EG.
                assert (GNE : a_qglob st <> []) by (intros QG0; destruct (q_glob Q) eqn:QQ0; [destruct Hq| rewrite QG0 in LN2; cbn in LN2; discriminate]).
                unfold dk_post_mb in DKP. rewrite GD in DKP. destruct DKP as (_ & _ & GLN).
                assert (GF : g_full g = true) by (subst g; unfold g_of; cbn [g_full]; destruct (a_qglob st); [exfalso; exact (GNE eq_refl)| reflexivity]).
                rewrite GF, GL, <- GQL in GLN.
                replace 8192 with (8 + 8184) by (clear; lia). apply junk_merge; [| | clear; lia | clear; lia].
                +++ pose proof (junk_of_cells m' _ _ GLN) as J. cbn in J. exact J.
                +++ rewrite <- Eq in JQ. destruct (junk_split m gl 8 8184 JQ ltac:(clear; lia) ltac:(clear; lia)) as [_ J2].
                    eapply junk_frame; [exact J2 | exact MUn | exact WM |]. intros _.
                    assert (DL : lst = 0 \/ lst + 8192 <= gl \/ gl + 8192 <= lst).
                    { destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [left; exact Z0| right]. rewrite Eql, Eq.
                      destruct (BDIS ql q ltac:(apply in_or_app; left; exact Hql) ltac:(apply in_or_app; right; exact Hq)) as [E|E]; [| exact E].
                      exfalso. apply GNL. rewrite Eq, Eql. symmetry. exact E. }
                    assert (DE : eb = lst \/ eb + 8192 <= gl \/ gl + 8192 <= eb).
                    { destruct EBK as [E|[EAx E]]; [left; exact E| right]. rewrite E, Eq. exact (KDIS q ltac:(apply in_or_app; right; exact Hq) EAx). }
                    apply Kres; clear -F3 F4 RES RHI GNZ DL DE; lia.
             **  
                left. split; [exact BX|]. split.
                +++ assert (DQ : forall q, In q (q_loc Q ++ q_glob Q) -> (c'' <> K_BATCH_CLASS \/ aslot_addr L c'' k'' <> abatch_addr L (qb_slot q)) ->
                        aslot_addr L c'' k'' + size_of_class c'' <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= aslot_addr L c'' k'').
                    { intros q Hq NE. pose proof (slots_sep_any L st X c'' k'' K_BATCH_CLASS (qb_slot q) ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) (K24) Hk''
                                    (bslot_range L st X Q WF CP q Hq) ltac:(destruct NE as [NE|NE]; [left; exact NE| destruct (Z.eq_dec c'' K_BATCH_CLASS) as [->|NC']; [right| left; exact NC']];
                                                                                 intros EKK; apply NE; rewrite EKK; reflexivity)) as D.
                      rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
                    assert (DW13 : lst = 0 \/ aslot_addr L c'' k'' + size_of_class c'' <= lst \/ lst + 8192 <= aslot_addr L c'' k'').
                    { destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [left; exact Z0| right]. rewrite Eql. apply DQ; [apply in_or_app; left; exact Hql|].
                      destruct NE3 as [NE|[Z0|NE]]; [left; exact NE| exfalso| right; rewrite <- Eql; exact NE].
                      rewrite Eql in Z0. destruct (BGEO ql ltac:(apply in_or_app; left; exact Hql)) as (_ & _ & B3 & _). clear -Z0 B3 RES RHI. lia. }
                    assert (DW14 : eb = lst \/ aslot_addr L c'' k'' + size_of_class c'' <= eb \/ eb + 8192 <= aslot_addr L c'' k'').
                    { destruct EBK as [E|[EAx E]]; [left; exact E| right]. rewrite E. destruct (NEWF EAx) as (_ & _ & KK & _).
                      pose proof (slots_sep_any L st X c'' k'' K_BATCH_CLASS k24 ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) (K24) Hk'' KK
                                    ltac:(destruct NE2 as [NE|[NE|NE]]; [rewrite EAx in NE; discriminate| left; exact NE| right; exact NE])) as D.
                      rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
                    assert (DW15 : gl = lst \/ gl = 0 \/ aslot_addr L c'' k'' + size_of_class c'' <= gl \/ gl + 8192 <= aslot_addr L c'' k'').
                    { destruct GLF as [[_ E]|(GD & GQL & [Z0|((q & Hq & Eq) & _)])]; [left; exact E| right; left; exact Z0| right; right].
                      rewrite Eq. apply DQ; [apply in_or_app; right; exact Hq|].
                      destruct NE4 as [NE|[NE|[NE|[NE|NE]]]]; [congruence| left; exact NE| | right; rewrite <- Eq; exact NE| ].
                      - exfalso. rewrite Eq in NE. destruct (BGEO q ltac:(apply in_or_app; right; exact Hq)) as (_ & _ & B3 & _). clear -NE B3 RES RHI. lia.
                      - rewrite NE in *. destruct NE3 as [NE'|[Z0|NE']]; [left; exact NE'| exfalso| right; rewrite <- Eq; exact NE'].
                        rewrite Eq in Z0. destruct (BGEO q ltac:(apply in_or_app; right; exact Hq)) as (_ & _ & B3 & _). clear -Z0 B3 RES RHI. lia. }
                    apply Kres; [clear -P5 RSP; lia | clear -P6 RSP; unfold K_SPACE_SIZE in *; lia | clear -T16; lia
                                | clear -DW13 P5 RSP RES RHI; lia | clear -DW14 DW13 P5 RSP RES RHI; lia | clear -DW15 DW13 P5 RSP RES RHI; lia].
                +++ intros b Hb. destruct (busy_of_Some_facts X c'' k'' b Hb) as (IB & CB' & KB'). split; [exact CB'|]. split; [exact KB'|]. exact (awf_fits L st X b WF IB).
      + intros POS''.
        set (AU := aregion L c'' + c_allocated_user (get_cls st c'')) in *.
        assert (U0 : aregion L c'' <= AU /\ AU + (c_mapped_user (get_cls st c'') - c_allocated_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
        destruct U0 as [U0 U0'].
        assert (U2 : c'' = K_BATCH_CLASS -> aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS) <= AU) by (intros E; subst AU; rewrite <- E; clear; lia).
        apply Kres; [clear -RI4 Q1 U0; lia | subst AU; clear -Q1 Q2 RI2 RI3; unfold K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *; lia | clear -POS''; lia | | |].
        * destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          exact (undist_vs_user L c'' K_BATCH_CLASS _ _ lst 8192 _ F1 F2 A24 U2 U0 U0').
        * destruct EBF as [Z0|(F1 & F2 & _)]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          exact (undist_vs_user L c'' K_BATCH_CLASS _ _ eb 8192 _ F1 F2 A24 U2 U0 U0').
        * assert (GLR : gl = 0 \/ (aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS))).
          { destruct GLF as [[_ ->]|(_ & _ & [Z0|(_ & F1 & F2 & _)])]; [| left; exact Z0| right; split; [exact F1| exact F2]].
            destruct LSTF as [Z0|(_ & F1 & F2 & _)]; [left; exact Z0| right; split; [exact F1| exact F2]]. }
          destruct GLR as [Z0|[F1 F2]]; [rewrite Z0; right; clear -RI4 RES RHI Q1 U0; lia|].
          pose proof (undist_vs_user L c'' K_BATCH_CLASS _ _ gl 8192 _ F1 F2 A24 U2 U0 U0') as D. clear -D. lia.
    -  
      eapply (aslot_shadow_update_gen L _ m m' MUn WM st st' X X' c''); [exact SHADOW | apply NDS | exact EC3 | exact EC4 | | | apply shlen_nonneg; clear -QS; lia].
      + intros k'' Hk''. left.
        pose proof (slot_geo L st X c'' k'' ALO WF ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia) Hk'') as (T16 & TM16 & TAL & P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & _).
        split.
        -- subst X'. rewrite (busy_of_xfreeS X (enq_is_app st) k24 c'' k'').
           destruct (negb (enq_is_app st) && (K_BATCH_CLASS =? c'') && (k24 =? k'')) eqn:T1; [| reflexivity].
           destruct (enq_is_app st) eqn:EAx; [cbn in T1; discriminate|]. cbn [negb andb] in T1.
           destruct (Z.eqb_spec K_BATCH_CLASS c'') as [<-|]; [| discriminate]. destruct (Z.eqb_spec k24 k'') as [<-|]; [| discriminate].
           destruct (NEWF eq_refl) as (_ & NBk & _). rewrite NBk. rewrite size_of_class_24. rewrite slot_shadow_bbatch by (clear; change (shlen 8192) with 1024; lia).
           reflexivity.
        -- pose proof (slot_aligned L c'' k'' SAL ltac:(unfold K_NUM_CLASSES; clear -Hc''; lia)) as AL''.
           apply Kshad.
           ++ rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -P7 RES RHI. Z.div_mod_to_equations. lia.
           ++ rewrite shad_div, shlen_div. unfold ASHOFF in *. clear -P8 T16. Z.div_mod_to_equations. lia.
           ++ apply shlen_nonneg. clear -T16; lia.
           ++ rewrite SHE. destruct SC_r as [D|D].
              ** right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
                 pose proof (shad_mono (al_res L) (aslot_addr L c'' k'') ltac:(clear -P5 RSP; lia)) as MM. clear -HH MM SHL. lia.
              ** left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D P6 RI3; unfold K_SPACE_SIZE in *; lia| clear -AL''; Z.div_mod_to_equations; lia] | clear; lia].
      + intros POS''.
        set (AU := aregion L c'' + c_allocated_user (get_cls st c'')) in *.
        assert (U0 : aregion L c'' <= AU /\ AU + (c_mapped_user (get_cls st c'') - c_allocated_user (get_cls st c'')) <= aregion L c'' + K_FREEARR_OFF) by (subst AU; clear -Q1 Q2; lia).
        destruct U0 as [U0 U0'].
        assert (AM : AU mod 8 = 0) by (subst AU; pose proof (mod16_of_class _ _ Q3 QS16 ltac:(clear -QS; lia)) as AM; clear -AM RM''; Z.div_mod_to_equations; lia).
        apply Kshad.
        * rewrite shad_div. unfold ASHOFF, AIMG_HI. clear -U0 RI4 RES RHI. Z.div_mod_to_equations. lia.
        * rewrite shad_div, shlen_div. unfold ASHOFF, K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *. clear -U0' RI2 RI3 RES RHI. Z.div_mod_to_equations. lia.
        * clear -POS''; lia.
        * rewrite SHE. destruct SC_r as [D|D].
          -- right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
             pose proof (shad_mono (al_res L) AU ltac:(clear -U0 RI4; lia)) as MM. clear -HH MM SHL. lia.
          -- left. apply (Z.le_trans _ (shad mb)); [apply shad_sep; [clear -D U0' RI2 RI3; unfold K_FREEARR_OFF, K_REGION, K_SPACE_SIZE in *; lia| exact AM] | clear; lia].

  Qed.

Theorem store_freeS_gen : forall (qmb : Z) (B : astate -> Prop)
         (L : alayout) (RNG : footprint) (sp : word)
         (m : amem) (st : astate) (LB : list ablock) (X : aconc) (Q : qconc) (p : aptr) (mb ms n b1 ctx A lo k24 : Z)
         (stj : word) (chunks : list word),
  let ch := CSec mb ms n in
  let hm := mb + 6128 in
  let st1 := set_live (delete p (a_live st)) st in
  let st2 := st_enq st1 ch in
  let ek := ek_of L st X Q n k24 stj chunks in
  let g := g_of L st Q (ek_delta ek n) in
  alayout_ok L -> arng L RNG st -> AREP (AHQ DI ASEC_of AFK) L st X m -> AQUAR_at L st X Q m -> ablocks L st X LB -> AFK L LB m ->
  (a_live st) !! p = Some ch -> In (HB p A n) LB -> n <= Q_MAX ->
  rw_cells asegs m hm [C1 (Z_to_bv 8 2); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 ctx)] ->
  0 <= b1 < 256 -> Z.land b1 3 = 1 -> 0 <= ctx < 2^31 ->
  (enq_is_app st = false ->
        nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24
     /\ busy_of X K_BATCH_CLASS k24 = None /\ 0 <= k24 < ndist st K_BATCH_CLASS
     /\ ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))
     /\ junk_at m (abatch_addr L k24) 8192 /\ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa
     /\ a_cinit st = true /\ 0 < c_count (get_cls st K_BATCH_CLASS)) ->
  B (st_after st2) ->
  ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n hm m ->
  ATOP <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
  forall m',
    free_mem_post qmb DI L ek g sp (al_t L) hm n
                  (Z.of_nat (length (a_qloc st))) (qfirst L (q_loc Q)) (qlast L (q_loc Q)) (a_qloc_bytes st) b1 ctx m m' ->
    aheap_pres CI (lb_remove p LB) (bv_unsigned sp) m m'
    /\ AHEAP_mb qmb B (AHQ DI ASEC_of AFK) L RNG (st_after st2) (lb_remove p LB) m'.
Proof.
  intros qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks.
  cbv zeta. intros ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB EK CEIL LO m' PM. unfold AFREE_STACK in LO.
  set (ch := CSec mb ms n) in *.
  set (st1 := set_live (delete p (a_live st)) st) in *.
  set (st2 := st_enq st1 ch) in *.
  set (ek := ek_of L st X Q n k24 stj chunks) in *.
  set (g := g_of L st Q (ek_delta ek n)) in *.
   
  pose proof AR as AR0. destruct AR0 as (WF & RT & INST & THR & CLS & HQ & HS & HD & HRO & HRT2 & AVL & RT3).
  cbn [ah_quar ah_sec ah_depot AHQ] in HQ, HS, HD.
  destruct THR as (T0 & T40 & CACHES & CSTATS & STATS0 & UNW & TFS & TSH).
  destruct (freed_block_sec L st X LB p mb ms n A n WF BL HIN LIVE) as (EAu & _ & WFch).
  destruct (sec_wf1_facts' L mb ms n WFch) as (MAL & MLO & MCE & MSE & NB & RZ & MSB & MSAL & NMS & NS0 & SCL & NPR & N6).
  pose proof (ablk_lin _ _ MLO) as (ML1 & ML2 & ML3 & ML4). unfold AIMG_HI in ML1. pose proof (ablk_int _ _ MLO) as (kM & KAM & KBM & KEM & KCM & KDM).    
  pose proof SCL as (SC_t & SC_c & SC_r & SC_p & SC_n & SC_st & SC_f & SC_d).
  pose proof HS as HS0. destruct HS0 as (WFS & _ & SINST & PZ & SHZ).
  pose proof WFS as (_ & WP & WR & WL & WB & WF1 & WD).
  destruct (read_chunk_sec _ L st X m p mb ms n HS (Permutation_refl _) LIVE)
    as (order & i & b1r & cxr & uw & PO & NTH & IL & LENO & WF1o & WDo & U64 & JK & PER & CH & H1 & H5 & _ & _ & _ & HUW & UJ & S1 & S2 & S3).
  cbv zeta in H5, HUW, UJ, S2, S3.
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (alayout_ctx L ALO) as (CL1 & CL2 & CL3 & CL4 & CL5).
  pose proof (alayout_depot L ALO) as (DL1 & DL2 & DL3 & DL4 & DL5 & DL6 & DL7 & DL8 & DL9 & DL10).
  pose proof (alayout_stack L ALO) as (STK1 & STK2 & STK3).
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  pose proof (ao_res L ALO) as RES. pose proof (ao_t L ALO) as OT. pose proof (ao_ctx L ALO) as OC. pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS.
  pose proof (aobj4_int _ OT) as (_ & _ & [kT TBND] & [jT TIMG]).    
  pose proof (aobj_int _ _ OC ltac:(clear; lia)) as (Ci & _ & [kC CBND]). pose proof (aobj_int _ _ ON ltac:(clear; lia)) as (Ni & _ & [kN NBND]).
  pose proof (aobj_int _ _ OS ltac:(clear; lia)) as (Si & _ & [kS SBND]). pose proof (ao_res_hi L ALO) as RHI.
  unfold aobj in RES, OT, OC, ON, OS. pose proof (ao_space L ALO) as RSP.
  pose proof (ad_t_res L ALO) as D_t_res. pose proof (ad_nodes_res L ALO) as D_n_res. pose proof (ad_store_res L ALO) as D_s_res.
  pose proof (ad_ctx_res L ALO) as D_c_res. pose proof (ad_ctx_nodes L ALO) as D_c_n. pose proof (ad_ctx_store L ALO) as D_c_s.
  unfold adisj in D_t_res, D_n_res, D_s_res, D_c_res, D_c_n, D_c_s.
  assert (D_c_t : al_ctx L + 65536 <= al_t L \/ al_t L + 4096 <= al_ctx L) by (pose proof (ad_t_ctx L ALO) as X1; unfold adisj in X1; clear -X1; lia).
  box DL7. box DL8. box DL9. box DL10. box D_t_res. box D_n_res. box D_s_res. box D_c_res. box D_c_n. box D_c_s. box D_c_t. box CL5.
  word_range sp SPR.
  set (UB := mb + 6144) in *.
  assert (EUB : UB = mb + 6144) by reflexivity.
  assert (EHM : mb + 6128 = UB - 16) by (subst UB; clear; lia).
  assert (UB16' : UB mod 8 = 0) by (subst UB; clear -MAL; Z.div_mod_to_equations; lia).
  assert (MAL8 : mb mod 8 = 0) by (clear -MAL; Z.div_mod_to_equations; lia).
  rewrite EHM in PM, EK, HDR.
  pose proof (rup8_facts n ltac:(clear -NB; lia)) as (RUP & RUP8 & RUPS).
  assert (SHGEO : shad UB = shad mb + 768 /\ shlen (rup n 8) <= ms / 8 - 768 /\ 0 < shlen (rup n 8) /\ UB + rup n 8 <= mb + ms
                  /\ (addr! (shad AddrAS.img_hi)) <= shad mb /\ shad mb + ms / 8 <= 17594332446720).    
  { subst UB. rewrite !shad_div, RUPS. unfold ASHOFF. pose proof (sec_facts n ltac:(clear -NB; lia) NPR) as (_ & _ & _ & RS1 & _ & NSE & _).
    unfold K_HIGH_MEM in *. pose proof atop_range as AR8. clear -MAL RUP RUP8 RS1 NSE NMS N6 NB ML1 ML3 MCE MSAL AR8. Z.div_mod_to_equations. lia. }
  destruct SHGEO as (SHE & SHL & SHP & UBS & SHLO & SHHI).
   
  pose proof AQ as AQ0. destruct AQ0 as ([QK MX] & [QC ABL] & [GCQ ABG] & (FL & IAS & IAM) & CP & NUM).
  pose proof NUM as NUM0. destruct NUM0 as (NB1 & NB2 & NF & NC & NM).
  pose proof CP as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BSI & _).
   
  pose proof (st_enq_bytes st p (CSec mb ms n) L X Q k24 stj chunks) as SB. cbn [chunk_size] in SB. fold ch in SB.
  assert (CNT : enq_app st1 ch = None -> 0 < c_count (get_cls st K_BATCH_CLASS)).
  { intros E. destruct (enq_is_app st) eqn:EAx.
    - exfalso. assert (EA1 : enq_is_app st1 = true) by exact EAx. destruct (proj1 (enq_is_app_spec st1 ch) EA1) as [s Hs]. congruence.
    - exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (NEWF eq_refl)))))))). }
  specialize (SB CNT). fold st1 st2 ek in SB. destruct SB as (SB1 & SB2 & SB3).
  assert (ED0 : 0 <= ek_delta ek n /\ ek_delta ek n <= n + 8192) by (subst ek; unfold ek_of; destruct (enq_is_app st); cbn [ek_delta]; clear -NB; lia).
  assert (EBK : ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q) \/ (enq_is_app st = false /\ ek_b ek (qlast L (q_loc Q)) = abatch_addr L k24)).
  { subst ek. unfold ek_of. destruct (enq_is_app st) eqn:EAx; cbn [ek_b]; [left; reflexivity| right; split; reflexivity]. }
  assert (EBB : ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q)
      \/ exists kk, ek_b ek (qlast L (q_loc Q)) = abatch_addr L kk /\ 0 <= kk < ndist st K_BATCH_CLASS /\ ~ In kk (map qb_slot (q_loc Q ++ q_glob Q))).
  { destruct EBK as [E|[EAx E]]; [left; exact E| right; exists k24]. destruct (NEWF EAx) as (NK & NBk & KK & NIB & _). split; [exact E|]. split; [exact KK| exact NIB]. }
  assert (HMSEP : forall kk, 0 <= kk < ndist st K_BATCH_CLASS -> UB - 16 + 24 <= abatch_addr L kk \/ abatch_addr L kk + 8192 <= UB - 16).
  { intros kk KK. pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
    destruct (PERC K_BATCH_CLASS (K24)) as (Q1 & Q2 & _).
    pose proof (slot_in_region L st K_BATCH_CLASS kk ltac:(rewrite size_of_class_24; lia) (proj1 Q1) KK) as (P5 & P4 & _).
    rewrite size_of_class_24 in P4. subst UB. unfold abatch_addr, aregion, K_REGION, K_FREEARR_OFF, K_BATCH_CLASS in *.
    clear -P5 P4 Q1 Q2 RSP SC_r MSB. lia. }
   
  assert (GL : g_lst g = qlast L (q_glob Q)) by reflexivity.
  assert (GLST : dk_glst g (qlast L (q_loc Q)) = (if Q_CACHE <? a_qloc_bytes st + ek_delta ek n then qlast L (q_glob Q) else qlast L (q_loc Q)))
    by reflexivity.
  set (lst := qlast L (q_loc Q)) in *. set (eb := ek_b ek lst) in *. set (gl := dk_glst g lst) in *. set (gq := shlen (rup n 8)) in *.
   
  assert (BGEO : forall q, In q (q_loc Q ++ q_glob Q) ->
      aregion L K_BATCH_CLASS <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
      /\ al_res L + 4096 <= abatch_addr L (qb_slot q) /\ abatch_addr L (qb_slot q) + 8192 <= al_res L + 137439023104).
  { intros q Hq. pose proof (slot_geo L st X K_BATCH_CLASS (qb_slot q) ALO WF (K24) (bslot_range L st X Q WF CP q Hq)) as (_ & _ & _ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _).
    rewrite size_of_class_24 in Q2, Q6. unfold abatch_addr. unfold K_SPACE_SIZE in Q6. change (2^37) with 137438953472 in Q6.
    generalize Q1 Q2 Q5 Q6 RSP; clear; intros. lia. }
  assert (A24 : c_allocated_user (get_cls st K_BATCH_CLASS) <= K_FREEARR_OFF).
  { destruct WF as (_ & _ & _ & _ & _ & PERC & _). destruct (PERC K_BATCH_CLASS (K24)) as (Q1 & Q2 & _). lia. }
  assert (LSTF : lst = 0 \/ ((exists q, In q (q_loc Q) /\ lst = abatch_addr L (qb_slot q))
                            /\ aregion L K_BATCH_CLASS <= lst /\ lst + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= lst /\ lst + 8192 <= al_res L + 137439023104)).
  { subst lst. destruct (qlast_cases L (q_loc Q)) as [E0|(q & Hq & Eq)]; [left; exact E0| right].
    assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; exact Hq).
    rewrite Eq. split; [exists q; split; [exact Hq| reflexivity]|]. exact (BGEO q INq). }
  assert (GDR : g_drain g = (Q_CACHE <? a_qloc_bytes st + ek_delta ek n)) by reflexivity.
  assert (GLF : (g_drain g = false /\ gl = lst)
             \/ (g_drain g = true /\ gl = qlast L (q_glob Q)
                 /\ (gl = 0 \/ ((exists q, In q (q_glob Q) /\ gl = abatch_addr L (qb_slot q))
                            /\ aregion L K_BATCH_CLASS <= gl /\ gl + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= gl /\ gl + 8192 <= al_res L + 137439023104)))).
  { subst gl. rewrite GLST, GDR. destruct (Q_CACHE <? a_qloc_bytes st + ek_delta ek n); [right| left; split; reflexivity].
    split; [reflexivity|]. split; [reflexivity|].
    destruct (qlast_cases L (q_glob Q)) as [E0|(q & Hq & Eq)]; [left; exact E0| right].
    assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; exact Hq).
    rewrite Eq. split; [exists q; split; [exact Hq| reflexivity]|]. exact (BGEO q INq). }
  assert (EBF : eb = 0 \/ (aregion L K_BATCH_CLASS <= eb /\ eb + 8192 <= aregion L K_BATCH_CLASS + c_allocated_user (get_cls st K_BATCH_CLASS)
                            /\ al_res L + 4096 <= eb /\ eb + 8192 <= al_res L + 137439023104)).
  { subst eb. destruct EBK as [E|[EAx E]].
    - rewrite E. destruct LSTF as [Z0|(_ & FF)]; [left; exact Z0| right; exact FF].
    - right. rewrite E. destruct (NEWF EAx) as (_ & _ & KK & _). pose proof (slot_geo L st X K_BATCH_CLASS k24 ALO WF (K24) KK) as (_ & _ & _ & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & _).
      rewrite size_of_class_24 in Q2, Q6. unfold abatch_addr. unfold K_SPACE_SIZE in Q6. change (2^37) with 137438953472 in Q6.
      generalize Q1 Q2 Q5 Q6 RSP; clear; intros. lia. }
   
  destruct PM as (id & sj' & MU & WM & MI' & IDR & HDR' & FC' & SH' & QC' & EKP & DKP & STATS' & LSJ' & UW' & FL' & IAS' & IAM' & DEP').
  fold lst in MU, QC', EKP, DKP, EBK. fold eb in MU, EBK. fold gl in MU. fold gq in MU, SH'.
  replace (UB - 16 + 16) with UB in MU, FC', SH' by (clear; lia).
  assert (ELST : lst = qlast L (q_loc Q)) by reflexivity. assert (EEB : eb = ek_b ek lst) by reflexivity.
  assert (EGL : gl = dk_glst g lst) by reflexivity. assert (EGQ : gq = shlen (rup n 8)) by reflexivity.
  clearbody lst eb gl gq.
   
  assert (EBNZ : 0x10007fff8000 <= eb) by (rewrite EEB; exact (ek_pre_b_hi _ _ _ _ _ _ _ _ EK)).    
  replace (eb + 8192) with (eb + qsz eb) in MU by (rewrite (qsz_pos eb) by (clear -EBNZ; lia); reflexivity).    
  assert (MUn : munch (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) m m').
  { eapply munch_weaken; [| exact MU]. solve_sub_fp sp. }
  clear MU.
  assert (KF : kfactsS (bv_unsigned sp) (al_t L) mb ms UB gq (al_nodes L) (al_store L) (al_res L) (al_ctx L) lo lst eb gl).
  { unfold kfactsS. unfold K_HIGH_MEM in *.
    assert (GQ1 : 1 <= gq) by (clear -SHP EGQ; lia).
    generalize CEIL LO OT OC ON OS RES RHI RSP MLO ML1 ML3 MCE EUB UBS NB RUP SC_t SC_r SC_n SC_st SHE SHL SHLO SHHI GQ1 EGQ LSTF EBF GLF EBNZ. clear. intros.
    rewrite ?EGQ in SHL. unfold iclr, AIMG_LO, AIMG_HI in *.    
    (destruct LSTF as [Z0|(_ & FF)]; [rewrite (qsz_eq0 lst Z0) | rewrite (qsz_pos lst) by (atop_facts; lia)]);
    (destruct EBF as [Z1|FF1]; [exfalso; atop_facts; lia|]); rewrite (qsz_pos eb) by (atop_facts; lia); destruct GLF as [[_ Z2]|(_ & _ & [Z2|(_ & FF2)])].
    - repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption | lia].
    - repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption | lia].
    - repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption | lia].
    - repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption | lia].
    - repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption | lia].
    - repeat match goal with H : _ /\ _ |- _ => destruct H end; repeat split; first [assumption | lia].
  }
  pose proof (KS_img _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kimg.
  pose proof (KS_low _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Klow.
  pose proof (KS_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Khi.
  pose proof (KS_shad _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kshad.
  pose proof (KS_ctx _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_c_t) (unbxF D_c_res) (unbxF D_c_n) (unbxF D_c_s) SC_c) as Kctx.
  pose proof (KS_t _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF DL7) (unbxF DL8)) as Kt.
  pose proof (KS_res _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF (unbxF D_t_res) (unbxF D_n_res) (unbxF D_s_res)) as Kres.
  pose proof (KS_obj _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kobj.
  pose proof (KS_chunk _ _ _ _ _ _ _ _ _ _ _ _ _ _ KF) as Kchunk.
   
  assert (SC : same_core st1 (st_after st2) /\ a_cinit (st_after st2) = a_cinit st /\ a_live (st_after st2) = delete p (a_live st) /\ a_next (st_after st2) = a_next st
               /\ a_space_beg (st_after st2) = a_space_beg st /\ a_ptr_array (st_after st2) = a_ptr_array st
               /\ (enq_is_app st = true -> a_cls (st_after st2) = a_cls st)
               /\ (enq_is_app st = false -> a_cls (st_after st2) = <[ K_BATCH_CLASS := cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS) ]> (a_cls st))).
  { pose proof (st_after_core st2) as [SC2 CL2'].
    assert (SC1 : same_core st1 st2 /\ (enq_is_app st = true -> a_cls st2 = a_cls st) /\ (enq_is_app st = false -> a_cls st2 = <[ K_BATCH_CLASS := cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS) ]> (a_cls st))).
    { subst st2. unfold st_enq. destruct (enq_app st1 ch) as [sx|] eqn:EAPP.
      - destruct (enq_app_Some st1 _ sx EAPP) as (l & bl & QL & NFz & ->). split; [repeat split; intros; reflexivity|].
        split; [intros _; reflexivity|]. intros EAx. exfalso.
        assert (EA1 : enq_is_app st1 = true) by (apply (proj2 (enq_is_app_spec st1 ch)); eexists; exact EAPP).
        change (enq_is_app st1) with (enq_is_app st) in EA1. congruence.
      - pose proof (enq_new_core ch st1) as (C1 & _ & _ & _ & _ & _ & C7). split; [exact C1|].
        split; [| intros _; exact C7]. intros EAx. exfalso.
        assert (EA1 : enq_is_app st1 = true) by exact EAx. destruct (proj1 (enq_is_app_spec st1 ch) EA1) as [s Hs]. congruence. }
    destruct SC1 as (SC1 & CLa & CLb). pose proof (same_core_trans _ _ _ SC1 SC2) as SC3.
    pose proof SC3 as SC0. destruct SC0 as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & _).
    split; [exact SC3|]. split; [exact F3|]. split; [exact F1|]. split; [exact F2|]. split; [exact F4|]. split; [exact F5|].
    split; [intros EAx; rewrite CL2'; exact (CLa EAx)| intros EAx; rewrite CL2'; exact (CLb EAx)]. }
  destruct SC as (SC & ECIN & ELIVE & ENEXT & ESB & EPA & CLa & CLb).
  pose proof SC as SC0. destruct SC0 as (_ & _ & _ & _ & _ & ENRES & ENSEC & GCo & M24a & M24b & M24c & M24d).
  set (st' := st_after st2) in *.
  set (X' := xfreeS X (enq_is_app st) k24).
  assert (GC24 : get_cls st' K_BATCH_CLASS = (if enq_is_app st then get_cls st K_BATCH_CLASS else cls_set_count (c_count (get_cls st K_BATCH_CLASS) - 1) (get_cls st K_BATCH_CLASS))).
  { unfold get_cls at 1. destruct (enq_is_app st) eqn:EAx; [rewrite (CLa eq_refl); reflexivity| rewrite (CLb eq_refl), lookup_insert_eq; reflexivity]. }
  assert (GCo' : forall c', c' <> K_BATCH_CLASS -> get_cls st' c' = get_cls st c') by (intros c' NE; rewrite (GCo c' NE); reflexivity).
  assert (NDS : forall c', ndist st' c' = ndist st c').
  { intros c'. unfold ndist. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE]; [rewrite M24b; reflexivity| rewrite (GCo' c' NE); reflexivity]. }
  assert (MC' : forall c', max_count st' c' = max_count st c') by (intros c'; unfold max_count; rewrite ECIN; reflexivity).
   
  assert (WFst1 : awf L st1 X) by (apply (awf_delete_sec L st X p mb ms n st1 WF LIVE); reflexivity).
  assert (WF' : awf L st' X').
  { subst X'. unfold xfreeS. destruct (enq_is_app st) eqn:EAx.
    - apply (awf_delete_sec L st X p mb ms n st' WF LIVE); [exact ESB| exact EPA| exact ECIN| exact (CLa eq_refl)| exact ELIVE| exact ENEXT].
    - destruct (NEWF eq_refl) as (NK & NBk & KK & NIB & JKb & FSH & CIN & POS).
      apply (awf_xbatch L st1 X k24 (c_count (get_cls st K_BATCH_CLASS)) WFst1 eq_refl POS NK).
      + exact ESB. + exact EPA. + exact ECIN. + rewrite ELIVE; reflexivity. + exact ENEXT.
      + intros c' NE. rewrite (GCo' c' NE). reflexivity.
      + rewrite GC24. reflexivity. }
   
  assert (RT' : arep_rt L m').
  { eapply arep_rt_frame; [exact MUn | exact WM | exact RT |]. unfold rt_hulls, ATP88, ATSD.
    repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply Kctx; clear; lia] |]). apply Forall_nil. }
  assert (INST' : ainstance L st' m').
  { eapply ainstance_frame; [exact MUn | exact WM | exact INST | exact ENRES | exact ENSEC | | |]; apply Kimg; clear; unfold AINSTANCE, AIMG_HI; lia. }
  assert (HRO' : arelro m') by (eapply arelro_frame; [exact MUn | exact HRO | apply Kimg; clear; unfold ARELRO_LO, ARELRO_HI, AIMG_HI; lia]).
  assert (HRT2' : arep_rt2 m') by (eapply arep_rt2_frame; [exact MUn | exact WM | exact HRT2 | | |]; apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia).
  assert (RT3' : arep_rt3 m') by (eapply arep_rt3_frame; [exact MUn | exact WM | exact RT3 |]; unfold rt3_hulls; repeat (apply Forall_cons; [cbn [fst snd]; first [apply Kimg; clear; unfold AIMG_HI, GOT_PGSZ, GOT_CFLAGS, ATP; lia | apply Klow; clear; first [lia | apply Z.leb_le; vm_compute; reflexivity]]|]); apply Forall_nil).
   
  assert (THR' : athread L st' X' m').
  {
    exact (asf_store_thr qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3').
  }
   
  assert (BDIS : forall q1 q2, In q1 (q_loc Q ++ q_glob Q) -> In q2 (q_loc Q ++ q_glob Q) ->
      abatch_addr L (qb_slot q1) = abatch_addr L (qb_slot q2) \/ abatch_addr L (qb_slot q1) + 8192 <= abatch_addr L (qb_slot q2) \/ abatch_addr L (qb_slot q2) + 8192 <= abatch_addr L (qb_slot q1)).
  { intros q1 q2 Hq1 Hq2. destruct (Z.eq_dec (qb_slot q1) (qb_slot q2)) as [E|NE]; [left; rewrite E; reflexivity| right].
    pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot q1) (qb_slot q2) ltac:(pose proof (bslot_range L st X Q WF CP q1 Hq1); lia)
                  ltac:(pose proof (bslot_range L st X Q WF CP q2 Hq2); lia) NE ltac:(rewrite size_of_class_24; lia)) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
  assert (KDIS : forall q, In q (q_loc Q ++ q_glob Q) -> enq_is_app st = false ->
      abatch_addr L k24 + 8192 <= abatch_addr L (qb_slot q) \/ abatch_addr L (qb_slot q) + 8192 <= abatch_addr L k24).
  { intros q Hq EAx. destruct (NEWF EAx) as (NK & NBk & KK & NIB & _).
    assert (NE : k24 <> qb_slot q) by (intros ->; apply NIB; apply in_map; exact Hq).
    pose proof (slots_disjoint L K_BATCH_CLASS k24 (qb_slot q) ltac:(lia) ltac:(pose proof (bslot_range L st X Q WF CP q Hq); lia) NE ltac:(rewrite size_of_class_24; lia)) as D.
    rewrite size_of_class_24 in D. unfold abatch_addr. exact D. }
   
  assert (RC : forall c1 c2, c1 < c2 -> aregion L c1 + K_REGION <= aregion L c2) by (intros; apply regions_sep; assumption).
  assert (CLS' : forall c'', 1 <= c'' < K_NUM_CLASSES ->
      aregion_cells L st' m' c'' /\ afreearray L st' X' m' c'' /\ aslots L st' X' m' c'' /\ aslot_shadow L st' X' m' c'').
  {
    exact (asf_store_cls qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC).
  }
   
  assert (AVL' : forall c'', 1 <= c'' < K_NUM_CLASSES -> ashadow_avail L st' m' c'').
  {
    exact (asf_store_avl qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS').
  }
   
  assert (PD : Permutation (sec_chunks_of st') (sec_chunks_of st)).
  { apply (sec_chunks_of_free_sec st p mb ms n st' LIVE ELIVE). exact (st_after_enq_qfilt_sec st1 ch eq_refl). }
  assert (NOTL : ~ sec_live st' ch) by (apply (sec_not_live_after L st _ p mb ms n st' WFS (Permutation_refl _) LIVE ELIVE)).
  assert (LVE : forall j c, nth_error order j = Some c -> j <> i -> (sec_live st' c <-> sec_live st c)).
  { intros j c Hj NEj. apply (sec_live_other st p mb ms n st' c LIVE ELIVE).
    intros E. apply NEj. destruct WDo as [ND _].
    apply (proj1 (NoDup_nth_error order) ND j i); [apply (proj1 (nth_error_Some order j)); rewrite Hj; discriminate|]. rewrite Hj, NTH. unfold ch. rewrite E. reflexivity. }
  pose proof (ad_t_ptr L ALO) as D_t_p. pose proof (ad_ptr_res L ALO) as D_p_r. pose proof (ad_nodes_ptr L ALO) as D_n_p. pose proof (ad_store_ptr L ALO) as D_s_p.
  pose proof (ao_ptr L ALO) as OP. pose proof (aobj_int _ _ OP ltac:(clear; lia)) as (OPi & OPa & [kP OPs]). unfold adisj, aobj in D_t_p, D_p_r, D_n_p, D_s_p, OP.    
  assert (HS' : ASEC_of L st' X' m').
  {
    exact (asf_store_hs qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs).
  }
  assert (BL' : ablocks L st' X' (lb_remove p LB)).
  { eapply (ablocks_free_sec L st X LB p mb ms n st' X' LIVE WF ELIVE); [| exact BL]. intros y Hy. subst X'. apply In_xfreeS. exact Hy. }
  assert (FKD : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) LB -> al_fake L <= FA /\ 0 <= sz /\ FA + sz <= al_fake L + 11571200)
    by (intros cls FA sz Hin; exact (proj1 (proj2 BL) cls FA sz Hin)).
  pose proof (ao_fake L ALO) as FKO. pose proof (aobj_int _ _ FKO ltac:(clear; lia)) as (FKi & FKa & [kF FBND]). unfold aobj in FKO.    
  pose proof (ad_t_fake L ALO) as D_t_f. pose proof (ad_fake_res L ALO) as D_f_res. pose proof (ad_nodes_fake L ALO) as D_n_f. pose proof (ad_store_fake L ALO) as D_s_f.
  unfold adisj in D_t_f, D_f_res, D_n_f, D_s_f. box D_t_f. box D_f_res. box D_n_f. box D_s_f.
  assert (SHB : (addr! (shad AddrAS.img_hi)) <= shad UB /\ shad UB + gq <= 17594333495296) by (clear -SHLO SHHI SHE SHL; lia).    
  assert (HFK' : AFK L (lb_remove p LB) m').
  {
    exact (asf_store_hfk qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP DKP STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f SHB).
  }
  assert (QH : qhdr L ch 0 = UB - 16) by (unfold ch; cbn [qhdr]; unfold PG; rewrite RZ, EUB; clear; lia).
   
  assert (GNB : g_nb g = Z.of_nat (length (a_qglob st))) by reflexivity.
  assert (GFST : g_fst g = qfirst L (q_glob Q)) by reflexivity.
  assert (GQB : g_qb g = a_qglob_bytes st) by reflexivity.
  assert (GFU : g_full g = match a_qglob st with [] => false | _ :: _ => true end) by reflexivity.
  destruct DKP as [MX' DKP'].
  pose proof NUMB as NUM'.
  pose proof (st_after_q st2) as [DRN NDR]. fold st' in DRN, NDR.
  assert (QK' : aquar_glob_const_mb qmb m').
  { split; [| exact MX']. eapply cells_frame; [exact QK | exact MUn | exact WM |]. cbn [cells_size csize Nat.add]. apply Kimg; clear; unfold AQ_MAX, AIMG_HI; lia. }
  assert (IA' : aintal true m').
  { split; [exact FL'|]. split; [exact IAS'|]. intros _ j Hj. apply IAM'. revert Hj. clear. unfold AIA_MAP1_LEN. intros Hj. Z.div_mod_to_equations. lia. }
   
  assert (BLST : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst ->
      abatch_addr L (qb_slot q) + 8192 <= lst \/ lst + 8192 <= abatch_addr L (qb_slot q) \/ lst = 0).
  { intros q Hq NE. destruct LSTF as [Z0|((ql & Hql & Eql) & _)]; [right; right; exact Z0|].
    destruct (BDIS q ql Hq ltac:(apply in_or_app; left; exact Hql)) as [E|E]; [exfalso; apply NE; rewrite Eql; exact E| rewrite Eql].
    destruct E as [E|E]; [left; exact E| right; left; exact E]. }
  assert (BFR : forall q, In q (q_loc Q ++ q_glob Q) -> abatch_addr L (qb_slot q) <> lst -> abatch_addr L (qb_slot q) <> gl ->
      disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (abatch_addr L (qb_slot q)) 8192).
  { intros q Hq NL NG. destruct (BGEO q Hq) as (_ & _ & F3 & F4). pose proof (BLST q Hq NL) as DL.
    assert (DE : eb = lst \/ abatch_addr L (qb_slot q) + 8192 <= eb \/ eb + 8192 <= abatch_addr L (qb_slot q)).
    { destruct EBK as [E|[EA E]]; [left; exact E| right]. rewrite E.
      destruct (KDIS q Hq EA) as [D|D]; [right; exact D| left; exact D]. }
    assert (DG : gl = lst \/ gl = 0 \/ abatch_addr L (qb_slot q) + 8192 <= gl \/ gl + 8192 <= abatch_addr L (qb_slot q)).
    { destruct GLF as [[_ E]|(_ & _ & [Z0|((qg & Hqg & Eqg) & _)])]; [left; exact E| right; left; exact Z0| right; right].
      destruct (BDIS q qg Hq ltac:(apply in_or_app; right; exact Hqg)) as [E|E]; [exfalso; apply NG; rewrite Eqg; exact E| rewrite Eqg; exact E]. }
    apply Kres; clear -F3 F4 RES RHI DL DE DG; lia. }
  assert (HQ' : exists Q', AQUAR_mb qmb B L st' X' Q' m').
  {
    exact (asf_store_hq qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP MX' DKP' STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f SHB HFK' QH GNB GFST GQB GFU NUM' DRN NDR QK' IA' BLST BFR).
  }
   
  assert (HBK : forall blk, In blk (lb_remove p LB) -> disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (ab_addr blk) (ab_size blk)).
  {
    exact (asf_store_hbk qmb B L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUMB lst EK CEIL LO m' id sj' eb gl gq WM MI' IDR HDR' FC' SH' QC' EKP MX' DKP' STATS' LSJ' UW' FL' IAM' DEP' WF RT INST T0 T40 CACHES CSTATS STATS0 UNW TFS TSH CLS HQ HS HD HRO HRT2 AVL RT3 EAu WFch MAL MLO MCE MSE NB RZ MSAL NMS NS0 SCL NPR N6 ML1 ML2 ML3 ML4 kM KAM KBM KEM KCM KDM SC_t SC_c SC_r SC_p SC_n SC_st SC_f SC_d WFS SINST PZ SHZ WP WR WL WB WF1 WD order i b1r cxr uw PO NTH IL LENO WF1o WDo U64 JK PER CH H1 H5 HUW UJ S1 S2 S3 TL1 TL2 TL3 TL4 CL1 CL2 CL3 CL4 CL5 DL1 DL2 DL3 DL4 DL5 DL6 DL7 DL8 DL9 DL10 STK1 STK2 STK3 SP1 SP2 SP3 SP4 RES OT OC ON OS kT TBND jT TIMG Ci kC CBND Ni kN NBND Si kS SBND RHI RSP D_t_res D_n_res D_s_res D_c_res D_c_n D_c_s D_c_t SPR EUB EHM UB16' MAL8 RUP RUP8 RUPS SHE SHL SHP UBS SHLO SHHI QK MX QC ABL GCQ ABG FL IAS IAM CP NUM NB1 NB2 NF NC NM LN1 LN2 ND2 BSI SB1 SB2 SB3 CNT ED0 EBK EBB HMSEP GL GLST BGEO A24 LSTF GDR GLF EBF ELST EEB EGL EGQ EBNZ MUn KF SC ECIN ELIVE ENEXT ESB EPA CLa CLb ENRES ENSEC GCo M24a M24b M24c M24d GC24 GCo' NDS MC' WFst1 WF' RT' INST' HRO' HRT2' RT3' THR' BDIS KDIS RC CLS' AVL' PD NOTL LVE D_t_p D_p_r D_n_p D_s_p OP OPi OPa kP OPs HS' BL' FKD FKO FKi FKa kF FBND D_t_f D_f_res D_n_f D_s_f SHB HFK' QH GNB GFST GQB GFU NUM' DRN NDR QK' IA' BLST BFR HQ').
  }
  assert (HFS : forall cls FA sz, In (mkABlock (ABFake cls) FA sz) (lb_remove p LB) -> forall a', FA <= a' < FA + sz ->
      disjoint_from (WfS (bv_unsigned sp) (al_t L) UB gq (al_nodes L) (al_store L) lst eb gl) (shad a') 1).
  { intros cls FA sz Hin a' Ha'. apply (proj1 (In_lb_remove p LB _)) in Hin. destruct Hin as [Hin _].
    destruct (FKD cls FA sz Hin) as (K1 & K2 & K3). unfold K_HIGH_MEM in *.
    assert (FAL8 : al_fake L mod 8 = 0) by (destruct FKO as [F8 _]; clear -F8; Z.div_mod_to_equations; lia).
    apply Kshad; [rewrite shad_div; unfold ASHOFF, AIMG_HI; clear -K1 FKO FKi FBND Ha'; Z.div_mod_to_equations; lia
                 | rewrite shad_div; unfold ASHOFF; clear -K3 FKO FKi FBND Ha'; Z.div_mod_to_equations; lia | clear; lia |].
    rewrite SHE. destruct SC_f as [D|D].
    - right. pose proof (shad_sep _ _ _ D MAL8) as HH. rewrite shlen_div in HH.
      pose proof (shad_mono (al_fake L) a' ltac:(clear -K1 Ha'; lia)) as MM. clear -HH MM SHL. lia.
    - left. pose proof (shad_sep _ _ _ D FAL8) as HH. rewrite (shad_div a'), (shad_div (al_fake L)), shlen_div in *.
      clear -HH Ha' K3 FAL8. Z.div_mod_to_equations. lia. }
   
  split.
  { eapply (aheap_pres_freeS CI); [exact KF | exact CI_OK | exact MUn | exact WM | exact HBK | exact HFS]. }
  split; [exact ALO|].
  split. { pose proof ARNG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & RCl & RPA & RSC & RPSH).
           unfold arng. repeat (split; [assumption|]). split; [| split; [rewrite ENRES; exact RPA| split; [eapply RSEC_perm; [apply Permutation_sym; exact PD| exact RSC]| exact RPSH]]].
           intros c' Hc'. cbv zeta. destruct (Z.eq_dec c' K_BATCH_CLASS) as [->|NE]; [rewrite M24a, M24d; exact (RCl K_BATCH_CLASS Hc')| rewrite (GCo' c' NE); exact (RCl c' Hc')]. }
  split; [| exact HFK'].
  destruct HQ' as [Q' HQ'].
  exists X', Q'. split; [| split; [exact HQ'| exact BL']].
  split; [exact WF'|]. split; [exact RT'|]. split; [exact INST'|]. split; [exact THR'|]. split; [exact CLS'|].
  split; [exact I|]. split; [exact HS'|]. split; [exact DEP'|]. split; [exact HRO'|]. split; [exact HRT2'|]. split; [exact AVL'| exact RT3'].
Qed.



Theorem store_freeS : store_freeS_stmt DI AFK CI.
Proof.
  unfold store_freeS_stmt. intros L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks.
  cbv zeta. intros ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NOREC EK DK CEIL LO ms' PM.
  destruct (free_fast_mem DI L _ _ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc _ _ _ _ _ _ _ _ _ lo m ms' PM)
    as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & ST' & PMm).
  pose proof PMm as PMm0. destruct PMm0 as (_ & _ & _ & _ & MI' & _).
  pose proof AQ as AQ0. destruct AQ0 as (_ & _ & _ & _ & _ & NUM).
  pose proof AR as AR0. destruct AR0 as (WF & _).
  destruct (freed_block_sec L st X LB p mb ms n A n WF BL HIN LIVE) as (_ & _ & WFch).
  destruct (sec_wf1_facts' L mb ms n WFch) as (_ & _ & _ & _ & NB & _).
  pose proof (qnum_free st p (CSec mb ms n) NUM ltac:(cbn [chunk_size]; clear -NB; lia) NOREC) as (NUM' & _).
  destruct (store_freeS_gen 0 qnum L RNG sp m st LB X Q p mb ms n b1 ctx A lo k24 stj chunks
              ALO ARNG AR AQ BL HFK LIVE HIN NQM HDR B1 B13 CTX NEWF NUM' EK CEIL LO m' PMm) as (APR & AH).
  split; [apply AFpZone.fpk_refl|].    
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact APR|].
  apply (AHEAP_mb_P (AHQ DI ASEC_of AFK)); [intros L0 st0 X0 m0 HQ0; exact HQ0| exact AH].
Qed.

 
Definition afree_sec_fastP := afree_sec_fast DI AFK CI store_freeS.
End S.
End CANSEC1.
