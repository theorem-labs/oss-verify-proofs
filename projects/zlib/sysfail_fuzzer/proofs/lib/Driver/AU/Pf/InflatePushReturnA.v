(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS InflatePushResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA ZtSyncA LibRepFullA GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt A_hookStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzRhinvCAU.
Import ListNotations.
Local Open Scope Z_scope.

Definition caller_table t la ha id hd' a :=
  ZtRepA.tfpA t la ha a /\
  (id <> 0 -> forall r, In r (ZtRepA.head_rangesA ha (id,hd')) ->
    ~ (fst r <= a < fst r + snd r)).

Definition separated {rc : runConstT} AI (sp : word) LB LBL FK blocks pv ist outp cap (owned : Z -> Prop) :=
  forall a, 0 <= a < 2^64 -> owned a ->
    AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) (map to_ablock (LB ++ LBL) ++ FK)
      (bv_unsigned sp) a /\
    ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA blocks LBL) (LibRepA.inf_blksA ist) a /\
    ~ (outp <= a < outp + cap) /\ ~ A_hookStmt.hook_XA a.

Theorem from_post {rc : runConstT} AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L RNG d s LB LBL FK ha la lo pv inp outp cap hp inb ist hd m ist' zr hd' d' s' RNG' ms' :
  A_infwStmt.infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L RNG d s LB LBL FK ha lo pv inp outp cap hp inb ist hd m (((ist',zr),hd'),d') s' RNG' ms' ->
  A_infwStmt.head_atA ha ist hp ->
  let owned := caller_table (d_t d) la ha (is_head ist) hd' in
  separated AI sp LB LBL FK (d_blocks d) pv ist outp cap owned ->
  let mx := ms_mem ms' in
  (hp <> 0 -> A_infwStmt.hrepA mx ha (is_head ist) hd') /\
  ZtSyncA.bufs_keptA hd hd' /\ InflateCarDef.CAR ist' /\ is_head ist' = is_head ist /\
  LibRepA.keepsA m mx owned /\
  exists nb NL,
    d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\
    d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1 /\
    LibRepA.lbl_relA nb NL /\
    ZiRepA.srep_infA mx (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) ha pv (zr_strm zr) ist'.
Proof.
  intros post pointer owned apart mx.
  destruct post as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
    & fr & fc & returned & nb & NL & state & _ & blocks & counter & _ & _ & related & _ & _ & _
    & _ & _ & _ & _ & frame & _ & _ & stream & _ & _ & _ & _ & _ & header & car & same & kept).
  assert (memory : mx = returned) by (unfold mx; now rewrite state).
  rewrite memory. split; [exact header|]. split; [exact kept|].
  split; [exact car|]. split; [exact same|]. split.
  - intros a range inside. destruct (apart a range inside) as (client & strm & blks & out & hook).
    apply frame; [exact range|exact client|].
    intros [hit|[hit|[hit|[[nonnull (r & member & hit)]|hit]]]]; try contradiction.
    destruct inside as [_ outside]. enough (live : is_head ist <> 0) by exact (outside live r member hit).
    intro zero. unfold A_infwStmt.head_atA in pointer. rewrite zero, Z.eqb_refl in pointer.
    exact (nonnull pointer).
  - exists nb, NL. exact (conj blocks (conj counter (conj related stream))).
Qed.

#[local] Abbreviation slot_rep :=
  (LibRepA.slot_repA ZdRepA.srep_defA ZiRepA.srep_infA
    GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).



Theorem selected_from_post {rc : runConstT} AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L RNG d s LB LBL FK ha la ps slot z lo pv inp outp cap hp inb ist hd m ist' zr hd' d' s' RNG' ms' :
  A_infwStmt.infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    L RNG d s LB LBL FK ha lo pv inp outp cap hp inb ist hd m (((ist',zr),hd'),d') s' RNG' ms' ->
  LibRepFullA.librepFullAH ha m d ps la LBL -> (slot < 16)%N ->
  let old := nthN slot (d_h d) h_empty in
  h_p old = Some (DslZlibS.ZO_inf z ist) -> nth (N.to_nat slot) ps 0 = pv ->
  let final := InflatePushResult.file d' slot (h_n old) (zr_strm zr) ist' (is_head ist) hd' in
  let filed := nthN slot (d_h final) h_empty in
  exists nb NL,
    d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') /\
    d_blocks final = nb ++ d_blocks d /\ LibRepA.lbl_relA nb NL /\
    (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\
    List.NoDup (map fst nb) /\
    (ArmSpecSA.dinv d -> forall b x, In b (map fst nb) -> In x (d_blocks d) -> fst x <> b) /\
    Permutation (map fst nb ++ LibRepA.obj_blksA (h_p old)) (LibRepA.obj_blksA (h_p filed)) /\
    AMalloc_iface.AHEAP AI L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) (ms_mem ms') /\
    slot_rep (ms_mem ms') (LibRepA.bmapA (d_blocks final) (NL ++ LBL)) ha la pv filed.
Proof.
  intros post (_ & [_ slots] & _ & _ & _ & _ & size & _) small old selected word final filed.
  pose proof (slots (N.to_nat slot) ltac:(lia)) as before.
  rewrite word, <- nthN_nth in before. unfold LibRepA.slot_repA in before.
  fold old in before. rewrite selected in before. destruct before as (_ & positive & arena & _).
  destruct post as (_ & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6
    & fr & fc & mx & nb & NL & state & _ & allocation & _ & bounds & nodup & related & heap & _ & _
    & _ & _ & _ & _ & _ & _ & layout & stream & _).
  assert (handles : d_h d' = d_h d) by exact (f_equal (@d_h _ _ _) allocation).
  assert (blocks : d_blocks d' = nb ++ d_blocks d) by exact (f_equal (@d_blocks _ _ _) allocation).
  assert (room : (N.to_nat slot < length (d_h d'))%nat) by (rewrite handles, size; lia).
  destruct (InflatePushResult.filed_handles d' slot (h_n old) (zr_strm zr) ist' (is_head ist) hd' room)
    as (selected' & _ & _ & blocks'). fold final in selected', blocks'. fold filed in selected'.
  exists nb, NL. split; [exact allocation|]. rewrite blocks in blocks'. split; [exact blocks'|].
  split; [exact related|]. split; [exact bounds|]. split; [exact nodup|]. split.
  - intros invariant b x new prior same. destruct (ArmSpecSA.di_ids _ invariant) as [old_ids _].
    rewrite Forall_forall in old_ids. specialize (old_ids x prior). specialize (bounds b new).
    rewrite same in old_ids. lia.
  - rewrite selected', selected. split; [exact layout|]. rewrite state. split; [exact heap|]. rewrite blocks'.
    exact (conj eq_refl (conj positive (conj arena stream))).
Qed.
