(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzBoundS GzWokC GzVprintfRunW6 GzReadLfrS GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzWriteRunPf GzPrintfRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzVacateS GzDpostSeqP SysCellsP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzKeepSeqP GzWriteDS GzRpresFreshP GzCstoreP ZliftSeqDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzVacateSU GzVprintfSU GzOpenSU GzWriteDSU RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzWriteSUc GzWriteAtSU GzWriteAtSUc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzVprintfPhasesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfWalkUa GzVprintfWalkUa2S GzVprintfWalkUa2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzVprintfWalkUbS GzVprintfWalkUb GzVprintfPfTailU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorNullU GzErrCallSegU GzSspLawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWordLawS.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Module HVW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzVprintfRunW6.
Module HRF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module HCR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunPf.
Module HPR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzPrintfRunPf.
Module HTL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.GzVprintfPfTailU.

 
 

 
Definition hd_bodyk (out : list Z) (r : Z) (p : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(v, g) := p in
  if negb (gz_err g =? Z_OK) && (gz_again g =? 0) then ZIface.sret (gz_err g, g)
  else if negb (gz_err g =? Z_OK) && (v =? 1) then gzv_stall hk g
  else gzv_bodyU hk g out r.

 
Definition hd_zk (out : list Z) (r : Z) (p : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(rz, g) := p in
  if rz =? -1 then ZIface.sret (gz_err g, g)
  else ZIface.sbind (vacate_x hk g) (fun q => hd_bodyk out r q hk).

 
Definition hd_ik (out : list Z) (r : Z) (p : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(ri, g) := p in
  if ri =? -1 then ZIface.sret (gz_err g, g)
  else ZIface.sbind (if negb (gz_skip g =? 0)
                     then GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g
                     else ZIface.sret (0, g))
         (fun q => hd_zk out r q hk).

 
Definition hd_ek (out : list Z) (r : Z) (g : gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  ZIface.sbind (if gz_size g =? 0 then GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g else ZIface.sret (0, g))
    (fun q => hd_ik out r q hk).

Lemma hd_split : forall (hk : GH) g out r,
  (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) = false ->
  gzvprintf_x hk g out r = ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None) (fun g1 => hd_ek out r g1 hk).
Proof. intros hk g out r E. unfold gzvprintf_x. rewrite E. reflexivity. Qed.

 
Lemma hd_vac_room : forall (hk : GH) g,
  (match gz_next_in g with GpAt _ => True | GpBuf q => q + gz_avail_in g <= gz_size g end) ->
  vacate_x hk g = ZIface.sret (0, g).
Proof.
  intros hk g H. unfold vacate_x. destruct (gz_next_in g) as [q | a]; [| reflexivity].
  rewrite (proj2 (Z.leb_le _ _) H). reflexivity.
Qed.

 
Definition hd_vk (pr : Z * gzst * list Z) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(_, g1, _) := pr in
  if gz_avail_in g1 =? 0 then ZIface.sret (0, gz_set_next_in (GpBuf 0) g1) else
  let bs := gzv_inb g1 in
  let moved := firstn (Z.to_nat (gz_avail_in g1))
                 (skipn (Z.to_nat (match gz_next_in g1 with GpBuf k => k | GpAt _ => 0 end)) bs) in
  ZIface.sret (if gz_size g1 <? gz_avail_in g1 then 1 else 0,
               gz_set_next_in (GpBuf 0) (gzv_set_inb (moved ++ skipn (length moved) bs) g1)).

 
Lemma hd_vac_split : forall (hk : GH) g q, gz_next_in g = GpBuf q -> (q + gz_avail_in g <=? gz_size g) = false ->
  vacate_x hk g = ZIface.sbind (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 0) hd_vk.
Proof. intros hk g q NX R. unfold vacate_x. rewrite NX, R. reflexivity. Qed.

 
Lemma hd_wok_next : forall g, GzWriteRun.gz_wokw g -> gz_size g <> 0 ->
  gz_size g = gz_want g /\ 2 * gz_want g <= 8388640
  /\ (exists b bs, gz_in g = Some (b, bs) /\ GzWrite_m.zlen bs = 2 * gz_want g /\ GzWrite_m.byte_list bs)
  /\ ((gz_avail_in g = 0 /\ (gz_next_in g = GpAt 0 \/ exists q, gz_next_in g = GpBuf q /\ 0 <= q <= 2 * gz_want g))
      \/ (exists q, gz_next_in g = GpBuf q /\ 0 <= q /\ 0 < gz_avail_in g /\ q + gz_avail_in g <= gz_size g)).
Proof.
  intros g [(MD & W8 & W2 & DR & SK & AG & RS & FN & Z0 & ZN) _] NZ.
  destruct (ZN NZ) as (E1 & E2 & E3 & E4 & E5).
  exact (conj E1 (conj W2 (conj E2 E3))).
Qed.

 
Lemma hd_bodyk_go : forall out r g (hk : GH), (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) = false ->
  hd_bodyk out r (0, g) hk = gzv_bodyU hk g out r.
Proof.
  intros out r g hk E. unfold hd_bodyk. rewrite E. change (0 =? 1) with false. rewrite andb_false_r. reflexivity.
Qed.
Lemma hd_bodyk_ret : forall out r g (hk : GH), (negb (gz_err g =? Z_OK) && (gz_again g =? 0)) = true ->
  hd_bodyk out r (0, g) hk = ZIface.sret (gz_err g, g).
Proof. intros out r g hk E. unfold hd_bodyk. rewrite E. reflexivity. Qed.

 
 

Lemma hd_bodyk_runL : forall out r g4, GzWriteRun.gz_wokw g4 -> gz_size g4 <> 0 -> gz_s32 (gz_err g4) ->
  GzWrite_m.byte_list out ->
  HRF.gz_runL 2 2 ZHooksD.G0 (hd_bodyk out r (0, g4)) (gz_blks g4) (fun _ _ => True).
Proof.
  intros out r g4 W4 NZ4 ES4 BO. unfold hd_bodyk.
  destruct (negb (gz_err g4 =? Z_OK) && (gz_again g4 =? 0)).
  { apply HRF.gz_runL_ret; [lia | lia | exact I]. }
  change (0 =? 1) with false. rewrite andb_false_r. unfold gzv_bodyU.
  destruct (HPR.pr_wok_bounds g4 W4 NZ4) as (NUL4 & BQ4 & AV4).
  pose proof (GzWriteRun.gz_wokw_wokwc g4 W4) as W4c.
  destruct (Z.eqb_spec (gz_avail_in g4) 0) as [A4 | A4].
  - apply (HRF.gz_runL_weaken 2 2 2 2 ZHooksD.G0 _ _ (HPR.pr_wpost (gz_set_next_in (GpBuf 0) g4)));
      [lia | lia | intros; exact I |].
    exact (HPR.pr_last (gz_set_next_in (GpBuf 0) g4) (gz_set_next_in (GpBuf 0) g4) out r (gz_blks g4) 0
             (HVW.vw_wokwc_avail0 g4 W4c A4) NZ4 eq_refl ltac:(lia) ltac:(cbn; lia) ltac:(cbn; lia)
             (Permutation_refl _) eq_refl ES4 eq_refl BO).
  - assert (XQ : exists q4, gz_next_in g4 = GpBuf q4).
    { destruct (gz_next_in g4) as [q4 | a4] eqn:NX4; [exists q4; reflexivity |].
      exfalso. destruct (NUL4 a4 eq_refl) as (_ & A0). exact (A4 A0). }
    destruct XQ as (q4 & NX4). destruct (BQ4 q4 NX4 ltac:(lia)) as (Q4 & QA4).
    apply (HRF.gz_runL_weaken 2 2 2 2 ZHooksD.G0 _ _ (HPR.pr_wpost g4)); [lia | lia | intros; exact I |].
    exact (HPR.pr_last g4 g4 out r (gz_blks g4) q4 W4c NZ4 NX4 Q4 ltac:(lia) QA4 (Permutation_refl _) eq_refl ES4
             eq_refl BO).
Qed.

Lemma hd_zk_runL : forall out r rz g3, GzWriteRun.gz_wokw g3 -> gz_size g3 <> 0 -> gz_s32 (gz_err g3) ->
  GzWrite_m.byte_list out ->
  HRF.gz_runL (1 + 2) (1 + 2) ZHooksD.G0 (hd_zk out r (rz, g3)) (gz_blks g3) (fun _ _ => True).
Proof.
  intros out r rz g3 W3 NZ3 ES3 BO. unfold hd_zk.
  destruct (rz =? -1). { apply HRF.gz_runL_ret; [lia | lia | exact I]. }
  destruct (HPR.pr_wok_bounds g3 W3 NZ3) as (NUL3 & _ & AV3).
  apply (HRF.gz_runL_bind 1 1 2 2) with (R1 := HVW.vw_post g3); [lia | |].
  { exact (HVW.vw_vacate_runL GzCompRunCPf.gz_comp_run_bufs_c g3 (GzWriteRun.gz_wokw_wokwc g3 W3) NZ3 NUL3). }
  intros [v g4] kept4 (P4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & ES4 & _ & _ & HV4). cbn [fst snd] in *.
  assert (Ev : v = 0).
  { destruct V01 as [Ev | Ev]; [exact Ev | exfalso]. destruct (V1 Ev) as (_ & L). lia. }
  subst v. destruct (V0 eq_refl) as (NUL4 & BQ4).
  assert (W4 : GzWriteRun.gz_wokw g4)
    by (apply HVW.vw_wokwc_strict; [exact W4c | intros _; split; [exact NUL4 | exact BQ4]]).
  assert (NZ4 : gz_size g4 <> 0) by (rewrite SZ4; exact NZ3).
  eapply HRF.gz_runL_perm; [exact P4 | intros; exact I |].
  exact (hd_bodyk_runL out r g4 W4 NZ4 (ES4 ES3) BO).
Qed.

 
Lemma hd_zero_runL : forall g2, GzWriteRun.gz_wokw g2 -> gz_size g2 <> 0 ->
  HRF.gz_runL 1 1 ZHooksD.G0 (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g2)
    (gz_blks g2) (HCR.zrel_pb g2 (gz_blks g2)).
Proof.
  intros g2 W2 NZ2. unfold GzWrite_m.gz_zero_m. rewrite (proj2 (Z.eqb_neq _ _) NZ2).
  apply (HRF.gz_runL_weaken (0 + 1) (0 + 1) 1 1 ZHooksD.G0 _ _ (HCR.zrel_pb g2 (gz_blks g2)));
    [lia | lia | intros a k H; exact H |].
  apply (HRF.gz_runL_bind 0 0 1 1) with (R1 := fun p k => p = (0, g2) /\ k = gz_blks g2); [lia | |].
  { apply HRF.gz_runL_ret; [lia | lia | split; reflexivity]. }
  intros p k (-> & ->). cbv beta iota. change (0 =? -1) with false. cbv iota.
  apply (HRF.gz_runL_of_runLd HCR.ntz 1); [intros a; unfold HCR.ntz; destruct (fst a =? -1); lia |].
  exact (HCR.zero_rest_pb g2 (gz_blks g2) W2 NZ2 (Permutation_refl _)).
Qed.

Lemma hd_ik_runL : forall out r ri g2, GzWriteRun.gz_wokw g2 -> (ri = -1 \/ gz_size g2 <> 0) -> gz_s32 (gz_err g2) ->
  GzWrite_m.byte_list out ->
  HRF.gz_runL (1 + (1 + 2)) (1 + (1 + 2)) ZHooksD.G0 (hd_ik out r (ri, g2)) (gz_blks g2) (fun _ _ => True).
Proof.
  intros out r ri g2 W2 RS2 ES2 BO. unfold hd_ik.
  destruct (Z.eqb_spec ri (-1)) as [RI | RI]. { apply HRF.gz_runL_ret; [lia | lia | exact I]. }
  destruct RS2 as [RI' | NZ2]; [exfalso; exact (RI RI') |].
  apply (HRF.gz_runL_bind 1 1 (1 + 2) (1 + 2)) with (R1 := HCR.zrel_pb g2 (gz_blks g2)); [lia | |].
  { destruct (gz_skip g2 =? 0) eqn:SKZ; cbn [negb].
    - apply HRF.gz_runL_ret; [lia | lia |]. unfold HCR.zrel_pb, HCR.zrel. cbn [fst snd].
      split; [| split; [intros PB U; split; [exact PB | split; [exact U | reflexivity]] | reflexivity]].
      split; [exact W2 |]. split; [apply Permutation_refl |]. split; [reflexivity |]. split; [reflexivity |].
      split; [intros H; exact H |].
      split; [intros B U; split; [exact B | split; [exact U | reflexivity]] | left; split; reflexivity].
    - unfold GzWrite_m.gz_zero_m. rewrite (proj2 (Z.eqb_neq _ _) NZ2).
      apply (HRF.gz_runL_weaken (0 + 1) (0 + 1) 1 1 ZHooksD.G0 _ _ (HCR.zrel_pb g2 (gz_blks g2)));
        [lia | lia | intros a k H; exact H |].
      apply (HRF.gz_runL_bind 0 0 1 1) with (R1 := fun p k => p = (0, g2) /\ k = gz_blks g2); [lia | |].
      { apply HRF.gz_runL_ret; [lia | lia | split; reflexivity]. }
      intros p k (-> & ->). cbv beta iota. change (0 =? -1) with false. cbv iota.
      apply (HRF.gz_runL_of_runLd HCR.ntz 1); [intros a; unfold HCR.ntz; destruct (fst a =? -1); lia |].
      exact (HCR.zero_rest_pb g2 (gz_blks g2) W2 NZ2 (Permutation_refl _)). }
  intros [rz g3] kept3 ((W3 & P3 & SF3 & SZ3 & ES3 & _ & _) & _ & HV3). cbn [fst snd] in *.
  eapply HRF.gz_runL_perm; [exact P3 | intros; exact I |].
  apply hd_zk_runL; [exact W3 | rewrite SZ3; exact NZ2 | exact (ES3 ES2) | exact BO].
Qed.

Lemma hd_ek_runL : forall out r g1, GzWriteRun.gz_wokw g1 -> gz_s32 (gz_err g1) -> GzWrite_m.byte_list out ->
  HRF.gz_runL (7 + (1 + (1 + 2))) (7 + (1 + (1 + 2))) ZHooksD.G0 (hd_ek out r g1) (gz_blks g1) (fun _ _ => True).
Proof.
  intros out r g1 W1 ES1 BO. unfold hd_ek.
  apply (HRF.gz_runL_bind 7 7 (1 + (1 + 2)) (1 + (1 + 2))) with (R1 := HCR.irel g1); [lia | |].
  { destruct (Z.eqb_spec (gz_size g1) 0) as [SZ | SZ].
    - apply HCR.init_runL6; [exact W1 | exact SZ].
    - apply HRF.gz_runL_ret; [lia | lia |]. unfold HCR.irel. cbn [fst snd].
      split; [split; [exact W1 | split; [apply Permutation_refl | split; [reflexivity | intros H; exact H]]] |].
      split; [right; split; [reflexivity | exact SZ] |]. split; [reflexivity | split; reflexivity]. }
  intros [ri g2] kept2 (WR2 & RS2 & SK2 & PO2 & HV2). cbn [fst snd] in *.
  destruct WR2 as (W2 & P2 & SF2 & ES2). cbn [snd] in *.
  eapply HRF.gz_runL_perm; [exact P2 | intros; exact I |].
  apply hd_ik_runL; [exact W2 | | exact (ES2 ES1) | exact BO].
  destruct RS2 as [(RI & _) | (_ & NZ)]; [left; exact RI | right; exact NZ].
Qed.

 
 

Lemma hd_vacate_lfr : forall g, HRF.gz_lfr ZHooksD.G0 (fun hk => vacate_x hk g).
Proof.
  intros g. unfold vacate_x. destruct (gz_next_in g) as [q | a].
  - apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret |].
    apply HRF.gz_lfr_bind; [apply GzWriteRunPf.lfr_comp_x |].
    intros [[x g1] e]. cbv beta iota. apply HRF.gz_lfr_if; apply HRF.gz_lfr_ret.
  - apply HRF.gz_lfr_ret.
Qed.

Lemma hd_tail_lfr : forall g r, HRF.gz_lfr ZHooksD.G0 (fun hk => gzv_tail hk g r).
Proof.
  intros g r.
  change (fun hk : GH => gzv_tail hk g r)
    with (fun hk : GH => ZIface.sbind (vacate_x hk (HTL.tl_adv g r)) (fun p => HTL.tl_k r p hk)).
  apply HRF.gz_lfr_bind; [apply hd_vacate_lfr | intros p; apply HTL.tl_k_lfr].
Qed.

Lemma hd_body_lfr : forall g out r, HRF.gz_lfr ZHooksD.G0 (fun hk => gzv_bodyU hk g out r).
Proof. intros g out r. unfold gzv_bodyU. cbv zeta. apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret | apply hd_tail_lfr]. Qed.

Lemma hd_bodyk_lfr : forall out r p, HRF.gz_lfr ZHooksD.G0 (hd_bodyk out r p).
Proof.
  intros out r [v g]. unfold hd_bodyk.
  apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret |].
  apply HRF.gz_lfr_if; [| apply hd_body_lfr].
  unfold gzv_stall. apply HRF.gz_lfr_bind; [apply GzReadLfrS.gz_error_h_lfr | intros; apply HRF.gz_lfr_ret].
Qed.

Lemma hd_zk_lfr : forall out r p, HRF.gz_lfr ZHooksD.G0 (hd_zk out r p).
Proof.
  intros out r [rz g]. unfold hd_zk.
  apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret |].
  apply HRF.gz_lfr_bind; [apply hd_vacate_lfr | intros q; apply hd_bodyk_lfr].
Qed.

Lemma hd_ik_lfr : forall out r p, HRF.gz_lfr ZHooksD.G0 (hd_ik out r p).
Proof.
  intros out r [ri g]. unfold hd_ik.
  apply HRF.gz_lfr_if; [apply HRF.gz_lfr_ret |].
  apply HRF.gz_lfr_bind; [| intros q; apply hd_zk_lfr].
  apply HRF.gz_lfr_if; [apply GzWriteRunPf.lfr_zero | apply HRF.gz_lfr_ret].
Qed.

Lemma hd_ek_lfr : forall out r g, HRF.gz_lfr ZHooksD.G0 (hd_ek out r g).
Proof.
  intros out r g. unfold hd_ek.
  apply HRF.gz_lfr_bind; [| intros q; apply hd_ik_lfr].
  apply HRF.gz_lfr_if; [apply GzWriteRunPf.lfr_init | apply HRF.gz_lfr_ret].
Qed.

 


Lemma hd_callee_seq_k : forall {A B} (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
    (n : A -> Z) (NB : Z) (jj : Z) (own : list N) (R : A -> list N -> Prop) (d : DS) (st : PState)
    (Q1 : A * DS -> PState -> machine_state -> Prop) (Q : B * DS -> PState -> machine_state -> Prop) (ms : machine_state),
  HRF.gz_runLd n jj ZHooksD.G0 m1 own R ->
  (forall a, n a <= NB) ->
  (forall a, HRF.gz_lfr ZHooksD.G0 (m2 a)) ->
  (forall a kept gh, R a kept -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
     exists b gh2, m2 a (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                   /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh) ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  List.NoDup own -> incl own (map fst (DState.d_blocks d)) -> List.NoDup (map fst (DState.d_blocks d)) ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
  0 <= DState.d_alloc_n d -> DState.d_alloc_n d + NB <= 2^32 ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m1 d) st Q1 ms ->
  (forall a es d1 st1 ms1,
     R a (GzRunS.gz_kept own es) -> GzRunS.gz_events_ok (DState.d_alloc_n d) own [] es ->
     Z.of_nat (GzRunS.gz_ntick es) <= n a ->
     DState.d_alloc_n d1 = HRF.gz_tick_end (DState.d_alloc_n d) es ->
     DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
     SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
     GzKeepSeqP.gz_oldkeep d d1 ->
     Q1 (a, d1) st1 ms1 ->
     implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (m2 a) d1) st1 Q ms1) ->
  implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d)
    st Q ms.
Proof.
  intros A B m1 m2 n NB jj own R d st Q1 Q ms RUN HNB LFR TOT SW NDO INC ND LT T0 TR Hi HC.
  assert (SW0 : SysState.sys_wf (ZHooksS.gs_sys (ZHooksS.gs0 d))) by exact SW.
  destruct (RUN (ZHooksS.gs0 d) SW0) as (a1 & gh1 & es & Erun & Elog & Esch & Ecfg & EOK & Etk & Ent & _ & _ & SW1 & HR).
  pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0 m1 NB d own st Q1 ms a1 gh1 es Erun
                ltac:(rewrite Elog; cbn [ZHooksS.gs0 ZHooksS.gs_log]; apply app_nil_r)
                EOK ltac:(pose proof (HNB a1); lia) NDO INC ND LT T0 TR Hi) as Hi'.
  destruct gh1 as [t1 sch1 cfg1 s1 e1 l1].
  cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_tick ZHooksS.gs_sys ZHooksS.gs0] in Esch, Ecfg, Etk, SW1, EOK.
  subst sch1 cfg1.
  destruct (TOT a1 _ (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 []) HR SW1) as (a2 & gh2 & E2 & S2 & C2).
  destruct gh2 as [t2 sch2 cfg2 s2 e2 l2]. cbn [ZHooksS.gs_sched32 ZHooksS.gs_cfg] in S2, C2. subst sch2 cfg2.
  assert (E2l : forall l, m2 a1 (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
                          = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))).
  { intros l. exact (LFR a1 _ _ _ E2 l). }
  apply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0 m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st _ Q ms
           Erun E2l Hi').
  intros d1 st1 ms1 [HQ1 OKP] Ean Esc1 Ecf1 Edt _.
  apply (HC a1 es d1 st1 ms1 HR EOK Ent).
  - rewrite Ean. exact Etk.
  - exact Esc1.
  - exact Ecf1.
  - rewrite Edt. exact SW1.
  - exact OKP.
  - exact HQ1.
Qed.

 
Lemma hd_sbind_assoc_ret : forall {St A B C : Type} (m : ZIface.SM St A) (f : A -> ZIface.SM St B)
    (g : B -> ZIface.SM St C) (s : St) (a : A) (s1 : St),
  m s = Prog.MRet (a, s1) ->
  ZIface.sbind (ZIface.sbind m f) g s = ZIface.sbind m (fun x => ZIface.sbind (f x) g) s.
Proof. intros St A B C m f g s a s1 E. unfold ZIface.sbind. cbv beta. rewrite E. reflexivity. Qed.

 
Lemma hd_tot_of_runL : forall {B} n j (m : GH -> ZIface.SM ZHooksS.zgS B) own R gh,
  HRF.gz_runL n j ZHooksD.G0 m own R -> SysState.sys_wf (ZHooksS.gs_sys gh) ->
  exists b gh2, m (ZHooksS.hooksS ZHooksD.G0) gh = Prog.MRet (b, gh2)
                /\ ZHooksS.gs_sched32 gh2 = ZHooksS.gs_sched32 gh /\ ZHooksS.gs_cfg gh2 = ZHooksS.gs_cfg gh.
Proof.
  intros B n j m own R gh H SW. destruct (H gh SW) as (b & gh2 & es & E & _ & S & C & _).
  exists b, gh2. exact (conj E (conj S C)).
Qed.

 
 
Section GzVprintfHeadU.
  Context {rc : runConstT}.

   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS
                                   prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
                                    rauxv_okS).

   
  Hypothesis RHB : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis SCF : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis SCB : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis RHH : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis RXH : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis PRH : GzCallP.GZ_PRELRO_HSTORE psegsUS RHEAP prelro0S.
  Hypothesis APX : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis RPC : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis RCA : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis TLC : GzCallP.GZ_TLS_CLIENT AddrUS.d_fabsent sched_fp RATPS rclientS.
  Hypothesis RHT : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis BMI : GzCallP.BMAP_IN bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis RLS : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis BMK : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis RND : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis PRR : GzCallP.GZ_PRELRO_RPRES AddrUS.d_fabsent RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis RPB : GzCallP.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis NRO : GzMsgRoKitP.RHEAP_NOT_RO psegsUS RHEAP.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis FPK : forall (st' : PState) (d d' : DS) (LB LBL LBL' : list block) (m' : mem) (p : Z) (gc g2 : gzst)
                     (X : Z -> Prop),
    RHEAP st' (LB ++ LBL') m' ->
    lbl_relS (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
    (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    gz_bkeep d d' LBL X ->
    gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    forall a, gzfp (Lof d' LBL') p g2 a -> gzfp (Lof d LBL) p gc a \/ X a \/ ~ gz_in_blks (LB ++ LBL) a.

   
  Hypothesis HPB : forall (fmt : list Z) (args : list Printf_model.parg) (ps : list (list Z)) (r : Z),
    Printf_model2.printf_pieces2 fmt args = Some (ps, r) ->
    Forall (fun c => 0 <= c < 256) fmt ->
    Forall (fun a => match a with Printf_model.PA_s s => Forall (fun c => 0 <= c < 256) s | _ => True end) args ->
    Forall (fun c => 0 <= c < 256) (concat ps).

   
  Hypothesis HGERR : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GzWriteDSU.GZERROR_DEPTH_U.
  Hypothesis HINIT : @GzWriteSUc.gz_init_stmtU rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       gz_defrep gz_infrep.
  Hypothesis HZERO : @GzWriteAtSU.zzero_at5U rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       gz_defrep gz_infrep GzWriteDSU.GZZERO_DEPTH_U 15.
  Hypothesis HCOMP : @GzWriteAtSUc.zcomp_at5U_c rc RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS gz_defrep gz_infrep GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D.

  

  Hypothesis RHF : GzStateP.GZ_RHINV_FRAME psegsUS gz_rhinv.
  Hypothesis SSPU : GzSspLawU.GZ_RHEAP_SSPU RHEAP.
  Hypothesis RPOS : GzCallP.GZ_RHEAP_POS RHEAP.
   
  Hypothesis RWD : GzWordLawS.GZ_RHEAP_WORD psegsUS RHEAP.
  Hypothesis SWD : @GzWordLawS.GZ_STATIC_WORD rc psegsUS RHEAP rclientS.

  #[local] Notation STK := GzVprintfSU.GZVPRINTF_DEPTH_U.
  #[local] Notation POST := (GzVprintfSU.gzv_postU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
                               gz_infrep gz_rhinv).
  #[local] Notation ARGS := (GzVprintfSU.args_vpU sched_fp rclientS).
  #[local] Notation whandle := (gz_whandle psegsUS bmapS gz_defrep gz_infrep).

   
  Lemma hd_geom : forall (D T : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LB LBL1 : list block) (ra sp tp : word)
      (fc1 : bv 32) (lo B p : Z) (g1 : gzst),
    48 <= D -> cpre D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B ->
    gzrep psegsUS gz_defrep gz_infrep m1 (Lof d1 LBL1) p g1 ->
    p + 248 <= ATOP /\ ATOP <= 2^47 /\ bv_unsigned sp <= 2^47 /\ 0 <= lo /\ lo + 48 <= bv_unsigned sp
    /\ ATOP <= lo /\ lo + D <= bv_unsigned sp /\ bv_unsigned sp mod 16 = 0.
  Proof using RHB BMI.
    intros D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 D48 CPR REP.
    destruct CPR as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTP) & HERRP & HSCH & HATOP & HBRK)
                     & (HTPE & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS)).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & Hself & _).
    destruct Hself as (ks & Hks & HA & HN).
    destruct (RHB st1 (LB ++ LBL1) m1 ks HR (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks)))) as (A0 & A1 & A2).
    pose proof (@ATOP_hi rc) as HAT. pose proof (@ATOP_lo rc) as HAL.
    repeat split; lia.
  Qed.

   
  Lemma hd_bkeep_mono : forall (d1 d2 : DS) LBL1 (X X' : Z -> Prop), gz_bkeep d1 d2 LBL1 X -> (forall a, X a -> X' a) ->
    gz_bkeep d1 d2 LBL1 X'.
  Proof using.
    intros d1 d2 LBL1 X X' BK HX x e Lx. destruct (BK x e Lx) as [L2 | K]; [left; exact L2 | right].
    intros k Hk Hid a Ha. exact (HX a (K k Hk Hid a Ha)).
  Qed.

   
  Lemma hd_ro_keep : forall (m1 m2 : mem) a0' (bs : list byte),
    bytes_at psegsUS m1 a0' bs -> mem_inv psegsUS m1 -> mem_inv psegsUS m2 ->
    (forall i, (i < length bs)%nat -> ro_addr psegsUS (Mem.wa (a0' + Z.of_nat i)) = true) ->
    bytes_at psegsUS m2 a0' bs.
  Proof using.
    intros m1 m2 a0' bs (B0 & B1 & BB) MI1 MI2 RO. split; [exact B0|]. split; [exact B1|].
    intros i Hi. rewrite <- (BB i Hi). unfold mrd.
    destruct (m2 (Mem.wa (a0' + Z.of_nat i))) as [b2|] eqn:E2.
    { pose proof (MI2 _ _ E2) as F. rewrite (RO i Hi) in F. discriminate F. }
    destruct (m1 (Mem.wa (a0' + Z.of_nat i))) as [b1|] eqn:E1; [| reflexivity].
    pose proof (MI1 _ _ E1) as F. rewrite (RO i Hi) in F. discriminate F.
  Qed.

   
  Lemma hd_bytes_keep : forall (m1 m2 : mem) a0' (bs : list byte), bytes_at psegsUS m1 a0' bs ->
    (forall i, (i < length bs)%nat -> m2 (Mem.wa (a0' + Z.of_nat i)) = m1 (Mem.wa (a0' + Z.of_nat i))) ->
    bytes_at psegsUS m2 a0' bs.
  Proof using.
    intros m1 m2 a0' bs (B0 & B1 & BB) E. split; [exact B0|]. split; [exact B1|].
    intros i Hi. pose proof (BB i Hi) as H. unfold mrd in H |- *. rewrite (E i Hi). exact H.
  Qed.

   
  Definition hd_rd (m : mem) (a : Z) (n : nat) : list byte :=
    map (fun i => match mrd psegsUS m (Mem.wa (a + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end) (seq 0 n).

  Lemma hd_rd_len : forall m a n, length (hd_rd m a n) = n.
  Proof using. intros m a n. unfold hd_rd. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma hd_rd_nth : forall m a n j, (j < n)%nat -> (exists b, mrd psegsUS m (Mem.wa (a + Z.of_nat j)) = Some b) ->
    mrd psegsUS m (Mem.wa (a + Z.of_nat j)) = nth_error (hd_rd m a n) j.
  Proof using.
    intros m a n j Hj (b & E). unfold hd_rd.
    rewrite nth_error_map.
    rewrite (nth_error_nth' (seq 0 n) 0%nat) by (rewrite length_seq; exact Hj).
    rewrite seq_nth by exact Hj. cbn [option_map Nat.add]. rewrite E. reflexivity.
  Qed.

   
  Lemma hd_pad_word : forall y x, 0 <= y -> y < x < y + 1 + (- (y + 1)) mod 8 -> x < y - y mod 8 + 8.
  Proof using. intros y x Hy Hx. Z.div_mod_to_equations. lia. Qed.

   
  Lemma hd_zlen : forall (s : list Z) (slack : list byte),
    Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack))
    = Prelim.zlength s + 1 + Prelim.zlength slack.
  Proof using.
    intros s slack. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb, Prelim.zlength.
    rewrite length_app, length_map. cbn [length]. lia.
  Qed.

   
  Lemma hd_nodup_id : forall (L : list block) (k k' : block), List.NoDup (map blk_id L) -> In k L -> In k' L ->
    blk_id k = blk_id k' -> k = k'.
  Proof using.
    induction L as [| b L IH]; intros k k' ND Hk Hk' E; [destruct Hk |].
    cbn [map] in ND. apply NoDup_cons_iff in ND as (NI & ND).
    destruct Hk as [<- | Hk], Hk' as [<- | Hk'].
    - reflexivity.
    - exfalso. apply NI. rewrite E. apply in_map. exact Hk'.
    - exfalso. apply NI. rewrite <- E. apply in_map. exact Hk.
    - exact (IH k k' ND Hk Hk' E).
  Qed.

  

  Lemma hd_arg_munch5 : forall (m1 m2 : mem) (L1 L2 : N -> option block) (p : Z) (g1 g2 : gzst) (LBs : list block)
      (sp' tp' w : word) (a : Printf_model.parg),
    (forall z, gzfp L2 p g2 z -> gzfp L1 p g1 z) ->
    (forall z, 0 <= z < 2^64 -> (z < ATOP \/ bv_unsigned sp' <= z) -> ~ gzfp L1 p g1 z -> m2 (Mem.wa z) = m1 (Mem.wa z)) ->
    GzVprintfSU.arg_vpU sched_fp rclientS m1 L1 p g1 LBs sp' tp' w a ->
    GzVprintfSU.arg_vpU sched_fp rclientS m2 L2 p g2 LBs sp' tp' w a.
  Proof using.
    intros m1 m2 L1 L2 p g1 g2 LBs sp' tp' w a FPE KEY HA.
    destruct a as [s | i | u | dd | li | lu]; cbn [GzVprintfSU.arg_vpU] in HA |- *; try exact HA.
    destruct HA as (slack & BY & FS & PAD & POS & BND & SK & LOC & NF).
    pose proof (bytes_at_bound _ _ _ _ BY) as BB.
    pose proof (hd_zlen s slack) as LEN.
    exists slack. refine (conj _ (conj FS (conj PAD (conj POS (conj BND (conj SK (conj LOC _))))))).
    - apply (hd_bytes_keep m1 m2 _ _ BY). intros j Hj.
      assert (RJ : bv_unsigned w <= bv_unsigned w + Z.of_nat j
                   < bv_unsigned w + Prelim.zlength s + 1 + Prelim.zlength slack) by lia.
      apply KEY; [lia | destruct LOC as [L0 | L0]; [left | right]; lia | exact (NF _ RJ)].
    - intros x Hx HF. exact (NF x Hx (FPE x HF)).
  Qed.

  Lemma hd_args_munch5 : forall (m1 m2 : mem) (L1 L2 : N -> option block) (p : Z) (g1 g2 : gzst) (LBs : list block)
      (sp' tp' : word) (slots' : list word) (args' : list Printf_model.parg),
    (forall z, gzfp L2 p g2 z -> gzfp L1 p g1 z) ->
    (forall z, 0 <= z < 2^64 -> (z < ATOP \/ bv_unsigned sp' <= z) -> ~ gzfp L1 p g1 z -> m2 (Mem.wa z) = m1 (Mem.wa z)) ->
    ARGS m1 L1 p g1 LBs sp' tp' slots' args' -> ARGS m2 L2 p g2 LBs sp' tp' slots' args'.
  Proof using.
    intros m1 m2 L1 L2 p g1 g2 LBs sp' tp' slots' args' FPE KEY.
    revert slots'. induction args' as [| a args IH]; intros slots H; [destruct slots; exact I |].
    destruct slots as [| w slots]; [destruct H |].
    cbn [GzVprintfSU.args_vpU] in H |- *. destruct H as (HA & HR). split; [| exact (IH slots HR)].
    exact (hd_arg_munch5 m1 m2 L1 L2 p g1 g2 LBs sp' tp' w a FPE KEY HA).
  Qed.

  

  Lemma hd_arg_call5 : forall (m1 m2 : mem) (L1 L2 : N -> option block) (p : Z) (g1 g2 : gzst) (LBs : list block)
      (sp' tp' w : word) (a : Printf_model.parg),
    (forall z, 0 <= z < 2^64 -> rclientS LBs (bv_unsigned sp') z -> ~ gz_xsys AddrUS.d_fabsent sched_fp tp' z ->
       ~ gzfp L1 p g1 z -> m2 (Mem.wa z) = m1 (Mem.wa z) /\ ~ gzfp L2 p g2 z) ->
    (forall y x, 0 <= y -> rclientS LBs (bv_unsigned sp') y -> ~ gz_xsys AddrUS.d_fabsent sched_fp tp' y ->
       ~ gzfp L1 p g1 y -> ~ gzfp L1 p g1 x -> (y < ATOP \/ bv_unsigned sp' <= y) -> y < x < y - y mod 8 + 8 ->
       x < 2^47 -> (exists b, mrd psegsUS m1 (Mem.wa x) = Some b) ->
       (exists b, mrd psegsUS m2 (Mem.wa x) = Some b) /\ ~ gzfp L2 p g2 x) ->
    GzVprintfSU.arg_vpU sched_fp rclientS m1 L1 p g1 LBs sp' tp' w a ->
    GzVprintfSU.arg_vpU sched_fp rclientS m2 L2 p g2 LBs sp' tp' w a.
  Proof using.
    intros m1 m2 L1 L2 p g1 g2 LBs sp' tp' w a KEY SLK HA.
    destruct a as [s | i | u | dd | li | lu]; cbn [GzVprintfSU.arg_vpU] in HA |- *; try exact HA.
    destruct HA as (slack & BY & FS & PAD & POS & BND & SK & LOC & NF).
    pose proof (bytes_at_bound _ _ _ _ BY) as BB.
    pose proof (hd_zlen s slack) as LEN.
    assert (S0 : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; lia).
    assert (K0 : 0 <= Prelim.zlength slack) by (unfold Prelim.zlength; lia).
    remember (bv_unsigned w + Prelim.zlength s) as y eqn:Ey.
    remember ((- (bv_unsigned w + Prelim.zlength s + 1)) mod 8) as rr eqn:Er.
    assert (R0 : 0 <= rr < 8) by (subst rr; apply Z.mod_pos_bound; lia).
    set (sl := hd_rd m2 (y + 1) (Z.to_nat rr)).
    assert (LR : Prelim.zlength sl = rr) by (unfold Prelim.zlength, sl; rewrite hd_rd_len; lia).
    pose proof (hd_zlen s sl) as LEN'.
     
    destruct BY as (B0 & B1 & BBY).
    assert (RD1 : forall x, y < x < y + 1 + rr -> exists b, mrd psegsUS m1 (Mem.wa x) = Some b).
    { intros x Hx. assert (Ix : (Z.to_nat (x - bv_unsigned w) < length
                                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack))%nat)
        by lia.
      pose proof (BBY _ Ix) as H. rewrite Z2Nat.id in H by lia.
      replace (bv_unsigned w + (x - bv_unsigned w)) with x in H by lia.
      destruct (nth_error (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack)
                  (Z.to_nat (x - bv_unsigned w))) as [bx |] eqn:Enth.
      + exists bx. rewrite H. reflexivity.
      + apply nth_error_None in Enth. lia. }
     
    assert (SL : forall x, y < x < y + 1 + rr ->
                   (exists b, mrd psegsUS m2 (Mem.wa x) = Some b) /\ ~ gzfp L2 p g2 x).
    { intros x Hx.
      assert (RY : bv_unsigned w <= y < bv_unsigned w + (Prelim.zlength s + 1)) by lia.
      destruct (SK y RY) as (CLy & NXy).
      apply (SLK y x); [lia | exact CLy | exact NXy | apply NF; lia | apply NF; lia
                       | destruct LOC as [L0 | L0]; [left | right]; lia
                       | split; [lia | apply hd_pad_word; [lia |]] | lia | exact (RD1 x Hx)].
      replace (- (y + 1)) with (- (bv_unsigned w + Prelim.zlength s + 1)) by lia. rewrite <- Er. lia. }
    exists sl. refine (conj _ (conj FS (conj _ (conj POS (conj _ (conj SK (conj _ _))))))).
    - split; [exact B0 |]. split; [rewrite LEN'; rewrite LEN in B1; lia |].
      intros j Hj.
      assert (EQ : forall L : list byte, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: L
                     = (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ L)
        by (intros L; rewrite <- app_assoc; reflexivity).
      assert (LZ1 : Z.of_nat (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]))
                   = Prelim.zlength s + 1).
      { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb, Prelim.zlength.
        rewrite length_app, length_map. cbn [length]. lia. }
      destruct (Nat.lt_ge_cases j (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0])))
        as [JS | JS].
      +  
        assert (Hj1 : (j < length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack))%nat)
          by lia.
        pose proof (BBY j Hj1) as H.
        rewrite EQ, nth_error_app1 in H by exact JS. rewrite EQ, nth_error_app1 by exact JS.
        assert (RJ : bv_unsigned w <= bv_unsigned w + Z.of_nat j < bv_unsigned w + (Prelim.zlength s + 1)) by lia.
        destruct (SK _ RJ) as (CL & NX).
        assert (E2 : m2 (Mem.wa (bv_unsigned w + Z.of_nat j)) = m1 (Mem.wa (bv_unsigned w + Z.of_nat j)))
          by exact (proj1 (KEY (bv_unsigned w + Z.of_nat j) ltac:(lia) CL NX
                                (NF (bv_unsigned w + Z.of_nat j) ltac:(lia)))).
        unfold mrd in H |- *. rewrite E2. exact H.
      +  
        rewrite EQ, nth_error_app2 by exact JS.
        assert (Jr : (j - length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0])
                      < Z.to_nat rr)%nat) by lia.
        assert (AW : Mem.wa (bv_unsigned w + Z.of_nat j)
                     = Mem.wa (y + 1 + Z.of_nat (j - length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb s
                                                              ++ [Z_to_bv 8 0])))).
        { f_equal. rewrite Nat2Z.inj_sub by exact JS. lia. }
        rewrite AW. apply hd_rd_nth; [exact Jr |]. rewrite <- AW.
        exact (proj1 (SL (bv_unsigned w + Z.of_nat j) ltac:(lia))).
    -   rewrite LR. subst rr. lia.
    -   rewrite LR. lia.
    -   rewrite LR. destruct LOC as [L0 | L0]; [left; lia | right; exact L0].
    -   rewrite LR. intros x Hx.
      destruct (Z_lt_le_dec x (bv_unsigned w + Prelim.zlength s + 1)) as [Hs | Hs].
      + assert (RX : bv_unsigned w <= x < bv_unsigned w + (Prelim.zlength s + 1)) by lia.
        destruct (SK x RX) as (CL & NX). exact (proj2 (KEY x ltac:(lia) CL NX (NF x ltac:(lia)))).
      + exact (proj2 (SL x ltac:(lia))).
  Qed.

  Lemma hd_args_call5 : forall (m1 m2 : mem) (L1 L2 : N -> option block) (p : Z) (g1 g2 : gzst) (LBs : list block)
      (sp' tp' : word) (slots' : list word) (args' : list Printf_model.parg),
    (forall z, 0 <= z < 2^64 -> rclientS LBs (bv_unsigned sp') z -> ~ gz_xsys AddrUS.d_fabsent sched_fp tp' z ->
       ~ gzfp L1 p g1 z -> m2 (Mem.wa z) = m1 (Mem.wa z) /\ ~ gzfp L2 p g2 z) ->
    (forall y x, 0 <= y -> rclientS LBs (bv_unsigned sp') y -> ~ gz_xsys AddrUS.d_fabsent sched_fp tp' y ->
       ~ gzfp L1 p g1 y -> ~ gzfp L1 p g1 x -> (y < ATOP \/ bv_unsigned sp' <= y) -> y < x < y - y mod 8 + 8 ->
       x < 2^47 -> (exists b, mrd psegsUS m1 (Mem.wa x) = Some b) ->
       (exists b, mrd psegsUS m2 (Mem.wa x) = Some b) /\ ~ gzfp L2 p g2 x) ->
    ARGS m1 L1 p g1 LBs sp' tp' slots' args' -> ARGS m2 L2 p g2 LBs sp' tp' slots' args'.
  Proof using.
    intros m1 m2 L1 L2 p g1 g2 LBs sp' tp' slots' args' KEY SLK.
    revert slots'. induction args' as [| a args IH]; intros slots H; [destruct slots; exact I |].
    destruct slots as [| w slots]; [destruct H |].
    cbn [GzVprintfSU.args_vpU] in H |- *. destruct H as (HA & HR). split; [| exact (IH slots HR)].
    exact (hd_arg_call5 m1 m2 L1 L2 p g1 g2 LBs sp' tp' w a KEY SLK HA).
  Qed.

   
  Lemma hd_seg_cpost : forall (T : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LB LBL1 : list block) (ra sp tp : word)
      (fc1 : bv 32) (lo B p : Z) (g1 : gzst) (X : Z -> Prop) (m2 : mem) (st2 : PState) (d2 : DS) (LBL2 : list block)
      (fc2 : bv 32),
    cpre STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL1 X lo m1 st2 d2 m2 LBL2 fc2 B ->
    (forall a, X a -> gzfp (Lof d1 LBL1) p g1 a) ->
    stk psegsUS m2 (bv_unsigned sp - 48) (bv_unsigned sp) ->
    cpost sp tp LB LBL1 (gzfp (Lof d1 LBL1) p g1) lo m1 st2 d2 m2 LBL2 fc2 B.
  Proof using RHH RHB RPX RXH SCF SCB APX RTR RWK.
    intros T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 X m2 st2 d2 LBL2 fc2 CPR CP XI ST2.
    pose proof CPR as ((_ & _ & _ & _ & HSPB & (_ & _ & HLOD & _) & _ & _ & HATOP & _) & (_ & _ & _ & _ & HB47 & _)).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (@ATOP_lo rc) as HAL.
    pose proof CP as ((MI2 & _) & _).
    assert (U48 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48)
      by (apply unsigned_lit; lia).
    apply (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
             prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK STK T m1 st1 d1 LB LBL1 ra sp
             (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 fc2 lo B m1 m2 m2 X _ st2 d2 LBL2 CPR).
    - rewrite U48. lia.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact CP.
    - intros x _ _. reflexivity.
    - apply wmono_refl.
    - exact MI2.
    - rewrite U48. exact ST2.
    - exact XI.
  Qed.

   
  Lemma hd_cpre_lower : forall (D T T' : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LB LBL1 : list block) (ra sp tp : word)
      (fc1 : bv 32) (lo B : Z),
    cpre D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B -> T' <= T -> cpre D T' m1 st1 d1 LB LBL1 ra sp tp fc1 lo B.
  Proof using.
    intros D T T' m1 st1 d1 LB LBL1 ra sp tp fc1 lo B (DP & (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12))
      LE.
    split; [exact DP |].
    refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj _
              (conj H11 H12))))))))))).
    lia.
  Qed.

   
  Lemma hd_frame_cpost : forall (D T : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LB LBL1 : list block) (ra sp tp : word)
      (fc1 : bv 32) (lo B q : Z) (m2 : mem) (X : Z -> Prop),
    cpre D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B -> bv_unsigned sp - D <= q <= bv_unsigned sp ->
    munch [(q, bv_unsigned sp)] m1 m2 -> wmono psegsUS m1 m2 -> mem_inv psegsUS m2 ->
    stk psegsUS m2 lo (bv_unsigned sp) ->
    cpost sp tp LB LBL1 X lo m1 st1 d1 m2 LBL1 fc1 B.
  Proof using RHH RHB RPX RXH SCF SCB.
    intros D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B q m2 X (PRE & XPRE) SQ MU WM MI2 STK2.
    pose proof XPRE as (_ & _ & _ & FR & _ & _ & _ & _ & _ & _ & _ & IDS).
    destruct PRE as (RH & LR & ND & RX & SPB & SYP & ERP & SR & ATL & CB).
    destruct SYP as (SC & STK0 & LOD & _ & SYA & _).
    destruct ERP as (EC & ERA & _).
    assert (ATQ : ATOP <= q) by lia.
    assert (MW : forall x : word, ~ (q <= bv_unsigned x < bv_unsigned sp) -> m2 x = m1 x).
    { intros x Hx. apply MU. split; [exact Hx | exact I]. }
    pose proof (DrvAgree.magree_of_munch psegsUS _ _ _ MU WM) as MAG.
    assert (BLW : forall k, In k (LB ++ LBL1) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (RHB _ _ _ _ RH Hk)))).
    split; [| split; [split; [exact FR | exact CB] | split; [exact ND | exact IDS]]].
    split; [exact MI2 |]. split; [exact STK2 |].
    split.
    { apply (RXH st1 (LB ++ LBL1) m1 m2 B RX RH WM). intros x [(Hx & _) | Hx]; apply MW; lia. }
    split.
    { apply (RHH st1 (LB ++ LBL1) m1 m2 RH WM). intros x Hx _. apply MW. lia. }
    split; [exact LR |].
    split.
    { apply (RPX (LB ++ LBL1) q (bv_unsigned sp) _ m1 m2 ATQ BLW WM). intros x Hx _. exact (MW x Hx). }
    split.
    { apply (SysCellsP.sys_cells_magree psegsUS AddrUS.d_fabsent _ m1 m2 _ MAG); [| exact SC].
      intros a Ha. split; [lia | exact I]. }
    split.
    { apply (DrvAgree.rw_cells_magree psegsUS _ m1 m2 _ _ MAG EC).
      intros a Ha. cbn [cells_size csize] in Ha. split; [lia | exact I]. }
    split.
    { apply (SCF m1 m2 d1 SR WM). intros x Hx. apply MW. pose proof (SCB _ Hx). lia. }
    intros k Hk. left. exact Hk.
  Qed.

  Lemma hd_bkeep_refl : forall (d1 : DS) LBL1 (X : Z -> Prop), gz_bkeep d1 d1 LBL1 X.
  Proof using. intros d1 LBL1 X x e H. left. exact H. Qed.

  Lemma hd_lkeep_refl : forall (d1 : DS) LBL1, gz_lkeep bmapS d1 d1 LBL1 LBL1.
  Proof using BMI. intros d1 LBL1 x e k _ _ Hk. exact (BMI _ _ _ _ Hk). Qed.

   
  Lemma hd_fp_push : forall (D T : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LB LBL1 : list block) (ra sp tp : word)
      (fc1 : bv 32) (lo B p : Z) (g1 : gzst) (m2 : mem),
    48 <= D -> 0 < p -> cpre D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B ->
    gzrep psegsUS gz_defrep gz_infrep m1 (Lof d1 LBL1) p g1 ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp)] m1 m2 -> wmono psegsUS m1 m2 ->
    forall a, gzfp (Lof d1 LBL1) p g1 a -> m2 (Mem.wa a) = m1 (Mem.wa a).
  Proof using RHB BMI.
    intros D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 m2 D48 P0 CPR REP MU WM a Ha.
    destruct (hd_geom D T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 D48 CPR REP)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof CPR as ((HR & _) & _).
    assert (FPB : 0 <= a < ATOP).
    { destruct Ha as [Ha | (b' & k' & _ & _ & Hk' & Ha)]; [lia |].
      destruct (RHB st1 (LB ++ LBL1) m1 k' HR (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hk')))) as (K0 & K1 & K2). lia. }
    pose proof (DrvAgree.magree_of_munch psegsUS _ _ _ MU WM) as MAG.
    assert (O : outside [(bv_unsigned sp - 48, bv_unsigned sp)] a) by (split; [lia | exact I]).
    exact (proj1 (MAG a ltac:(lia) O)).
  Qed.

   
  Lemma hd_args_bytes : forall (m1 : mem) (L : N -> option block) (p1 : Z) (g1 : gzst) (LBs : list block)
      (sp' tp' : word) (slots' : list word) (args' : list Printf_model.parg),
    ARGS m1 L p1 g1 LBs sp' tp' slots' args' ->
    Forall (fun a => match a with Printf_model.PA_s s => Forall (fun c => 0 <= c < 256) s | _ => True end) args'.
  Proof using.
    intros m1 L p1 g1 LBs sp' tp' slots' args'. revert slots'.
    induction args' as [| a args IH]; intros slots H; [constructor |].
    destruct slots as [| w slots]; [destruct H |].
    cbn [GzVprintfSU.args_vpU] in H. destruct H as (HA & HR). constructor; [| exact (IH slots HR)].
    destruct a as [s | i | u | dd | li | lu]; cbn [GzVprintfSU.arg_vpU] in HA; try exact I.
    destruct HA as (slack & _ & FS & _).
    change (Forall (fun c => 0 <= c < 256) s).
    eapply Forall_impl; [| exact FS]. intros c Hc. cbv beta in Hc |- *. lia.
  Qed.

  Section HeadEntry.
   
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (st : PState) (d : DS)
            (LB LBL : list block) (p : Z) (g : gzst) (lo B A VA : Z) (fmt : list Z) (slots : list word)
            (args : list Printf_model.parg) (r : Z) (canary : word).
   
  Variables (a0 a1 a2 : word) (ps : list (list Z)).
  #[local] Notation PST := (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d).
  #[local] Notation ZL c := (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 c).

   
  Definition hd_inv (T : Z) (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst) (fc1 : bv 32) : Prop :=
    let X1 := fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g1 a in
    (exists j : list byte, rw_cells psegsUS m1 (bv_unsigned sp - 48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    /\ stk psegsUS m1 lo (bv_unsigned sp - 48)
    /\ whandle m1 d1 LBL1 p g1
    /\ cpost sp tp LB LBL X1 lo m st1 d1 m1 LBL1 fc1 B
    /\ gz_bkeep d d1 LBL X1 /\ gz_lkeep bmapS d d1 LBL LBL1
    /\ DState.d_sched32 d1 = DState.d_sched32 d /\ DState.d_cfg d1 = DState.d_cfg d
    /\ cpre STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B
    /\ bytes_at psegsUS m1 A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb fmt)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area m1 VA slots
    /\ ARGS m1 (Lof d1 LBL1) p g1 (LB ++ LBL) sp tp slots args
    /\ (exists canary' : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StdioFiles.ssp_cells m1 canary')
    /\ gz_pos g1 + gz_skip g1 + gz_have g1 + r <= GZ_OFF_MAX
    /\ (0 < r -> GzBoundS.gz_lowU g1)
    /\ (forall a, gzfp (Lof d1 LBL1) p g1 a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a)
    /\ DState.d_alloc_n d <= DState.d_alloc_n d1.

   
  Variable (fc : bv 32).
  Hypothesis CPRE0 : cpre STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B.
  Hypothesis FMT0 : bytes_at psegsUS m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb fmt).
  Hypothesis A65 : 65536 <= A.
  Hypothesis AST : A + Prelim.zlength fmt <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT.
  Hypothesis VA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area m VA slots.
  Hypothesis SPVA : bv_unsigned sp <= VA.
  Hypothesis VA64 : VA + 8 * Prelim.zlength slots <= 2^64.
  Hypothesis VAX : forall x, VA <= x < VA + 8 * Prelim.zlength slots -> ~ gz_xsys AddrUS.d_fabsent sched_fp tp x.
  Hypothesis ARGS0 : ARGS m (Lof d LBL) p g (LB ++ LBL) sp tp slots args.
  Hypothesis PTR0 : GzHandleSU.gz_ptrU p.

  

  Lemma hd_ed2_step : forall T m1 st1 d1 LBL1 g1 fc1 (X : Z -> Prop) m2 st2 d2 LBL2 g2 fc2,
    cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d1 LBL1) p g1 a) lo m st1 d1 m1 LBL1 fc1 B ->
    (forall a, gzfp (Lof d1 LBL1) p g1 a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    cpre STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL1 X lo m1 st2 d2 m2 LBL2 fc2 B ->
    gz_bkeep d1 d2 LBL1 X -> (forall a, X a -> gzfp (Lof d1 LBL1) p g1 a) ->
    gz_self g2 = gz_self g1 -> (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gzrep psegsUS gz_defrep gz_infrep m2 (Lof d2 LBL2) p g2 ->
    forall a, gzfp (Lof d2 LBL2) p g2 a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a.
  Proof using FPK RCF RHB BMI.
    intros T m1 st1 d1 LBL1 g1 fc1 X m2 st2 d2 LBL2 g2 fc2 CP1 ED1 CPR1 CP BK XI SF FB REP2 a Ha.
    pose proof CP1 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & KP1) & _).
    pose proof CPR1 as ((_ & LR1 & _ & _ & _ & (_ & _ & HLOD & _) & _ & _ & HATOP & _)
                        & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & IDS1)).
    pose proof CP as ((_ & _ & _ & HR2 & LR2 & _ & _ & _ & _ & KP2) & _ & ND2 & _).
    destruct (FPK st2 d1 d2 LB LBL1 LBL2 m2 p g1 g2 X HR2 LR1 (proj2 IDS1) LR2 ND2 KP2 BK IDS1 SF FB a Ha)
      as [H | [H | H]].
    - exact (ED1 a H).
    - exact (ED1 a (XI a H)).
    - destruct (HTL.tl_in_blks_dec (LB ++ LBL) a) as [IB | NIB].
      + destruct IB as (k & Hk & Hak). apply in_app_or in Hk. destruct Hk as [HkB | HkL].
        * exfalso. apply H. exists k. split; [apply in_or_app; left; exact HkB | exact Hak].
        * destruct (KP1 k HkL) as [Hk1 | Hall].
          -- exfalso. apply H. exists k. split; [apply in_or_app; right; exact Hk1 | exact Hak].
          -- destruct (Hall a Hak) as [HE | HC]; [left; exact HE | exact (ED1 a HC)].
      + right. intros HCL.
         
        assert (IN2 : exists k, In k (LB ++ LBL2) /\ blk_addr k <= a < blk_addr k + blk_size k).
        { destruct Ha as [Hst | (b' & k' & _ & _ & Hk' & Hak)].
          - destruct REP2 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                              & zr2 & Hself & _).
            destruct Hself as (ks & Hks & HA & HN). exists ks.
            split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks) | lia].
          - exists k'. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hk') | exact Hak]. }
        destruct IN2 as (k2 & Ik2 & Hak2).
        pose proof (RHB st2 _ m2 k2 HR2 Ik2) as (K0 & K1 & K2).
        assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
        apply (RCF st2 (LB ++ LBL) (LB ++ LBL2) m2 (bv_unsigned sp) a HR2); [| exact NIB | lia | exact HCL].
        exists k2. split; [exact Ik2 | exact Hak2].
  Qed.

  

  Lemma hd_slk : forall (m2 : mem) (st2 : PState) (d2 : DS) (LBL2 : list block) (g2 : gzst),
    RHEAP st2 (LB ++ LBL2) m2 -> gzrep psegsUS gz_defrep gz_infrep m2 (Lof d2 LBL2) p g2 ->
    (forall k, In k LBL -> In k LBL2 \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> gzfp (Lof d LBL) p g a)) ->
    (forall a, gzfp (Lof d2 LBL2) p g2 a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => gzfp (Lof d LBL) p g a \/ gz_xsys AddrUS.d_fabsent sched_fp tp a) m m2 ->
    rw_cells psegsUS m2 (errno_addr tp) [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d2)))] ->
    forall y x, 0 <= y -> rclientS (LB ++ LBL) (bv_unsigned sp) y -> ~ gz_xsys AddrUS.d_fabsent sched_fp tp y ->
      ~ gzfp (Lof d LBL) p g y -> ~ gzfp (Lof d LBL) p g x -> (y < ATOP \/ bv_unsigned sp <= y) ->
      y < x < y - y mod 8 + 8 -> x < 2^47 -> (exists b, mrd psegsUS m (Mem.wa x) = Some b) ->
      (exists b, mrd psegsUS m2 (Mem.wa x) = Some b) /\ ~ gzfp (Lof d2 LBL2) p g2 x.
  Proof using CPRE0 PTR0 RWD SWD RHB BMI RND RCA RPC SCB.
    intros m2 st2 d2 LBL2 g2 HR2 REP2 KP ED2 RP2 EC2 y x Y0 CLy NXy NFy NFx LOC Hx X47 RDx.
    pose proof PTR0 as (P0 & P8).
    pose proof (@ATOP_lo rc) as HAL.
    pose proof CPRE0 as ((_ & _ & _ & _ & _ & (_ & _ & HLOD0 & _) & _ & _ & HATOP0 & _) & _).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    pose proof (RND st2 _ m2 HR2) as ND2.
     
    assert (FPL : forall a, gzfp (Lof d2 LBL2) p g2 a ->
                    exists k, In k (LB ++ LBL2) /\ blk_addr k <= a < blk_addr k + blk_size k).
    { intros a [Ha | (b' & k' & _ & _ & Hk' & Ha)].
      - pose proof REP2 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & (ks & Hks & HAs & HNs) & _).
        exists ks. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks) | lia].
      - exists k'. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hk') | exact Ha]. }
    assert (FPA : forall a, gzfp (Lof d2 LBL2) p g2 a -> a < ATOP).
    { intros a Ha. destruct (FPL a Ha) as (k & Hk & Hak).
      destruct (RHB st2 _ m2 k HR2 Hk) as (K0 & K1 & K2). lia. }
    assert (WX : y - y mod 8 <= x < y - y mod 8 + 8) by (Z.div_mod_to_equations; lia).
    destruct LOC as [YA | YS].
    - destruct (HTL.tl_in_blks_dec (LB ++ LBL) y) as [(k & Hk & Hyk) | NIB].
      +  
        assert (K2 : In k (LB ++ LBL2)).
        { apply in_app_or in Hk. destruct Hk as [HkB | HkL]; [apply in_or_app; left; exact HkB |].
          destruct (KP k HkL) as [Hk2 | Hall]; [apply in_or_app; right; exact Hk2 |].
          exfalso. exact (NFy (Hall y Hyk)). }
        destruct (RWD st2 (LB ++ LBL2) m2 k y x HR2 K2 Hyk WX) as (RD & OTH).
        split; [exact RD |]. intros HF.
        assert (FY : gzfp (Lof d2 LBL2) p g2 y).
        { destruct HF as [Hst | (b' & k' & Hb' & Hns & Hk' & Hxk')].
          - left. Z.div_mod_to_equations. lia.
          - right. exists b', k'. split; [exact Hb' |]. split; [exact Hns |]. split; [exact Hk' |].
            assert (Ik' : In k' (LB ++ LBL2)) by (apply in_or_app; right; exact (BMI _ _ _ _ Hk')).
            destruct (decide (blk_id k' = blk_id k)) as [E | NE].
            + rewrite (hd_nodup_id (LB ++ LBL2) k' k ND2 Ik' K2 E). exact Hyk.
            + exfalso. exact (OTH k' Ik' NE Hxk'). }
        destruct (ED2 y FY) as [HE | HN]; [exact (NFy HE) | exact (HN CLy)].
      +  
        destruct (SWD st2 (LB ++ LBL2) (LB ++ LBL) m2 (bv_unsigned sp) y x HR2 ltac:(lia) CLy YA NIB WX) as (RD & NB).
        split; [exact RD |]. intros HF. exact (NB (FPL x HF)).
    -  
      split; [| intros HF; pose proof (FPA x HF); lia].
      assert (KEPT : ~ (errno_addr tp <= x < errno_addr tp + 4) -> exists b, mrd psegsUS m2 (Mem.wa x) = Some b).
      { intros NE.
        assert (NX : ~ gz_xsys AddrUS.d_fabsent sched_fp tp x).
        { unfold gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
          intros [H | [H | H]]; [lia | exact (NE H) | pose proof (SCB _ H); lia]. }
        assert (CLx : rclientS (LB ++ LBL) (bv_unsigned sp) x) by (apply RCA; lia).
        pose proof (proj1 (RPC (LB ++ LBL) (bv_unsigned sp) _ m m2 x RP2 ltac:(lia) CLx
                             ltac:(intros [HF | HX]; [exact (NFx HF) | exact (NX HX)]))) as E.
        destruct RDx as (b & Hb). exists b. unfold mrd in Hb |- *. rewrite E. exact Hb. }
      destruct (Z_lt_le_dec x (errno_addr tp)) as [XE | XE]; [apply KEPT; lia |].
      destruct (Z_lt_le_dec x (errno_addr tp + 4)) as [XE' | XE']; [| apply KEPT; lia].
      destruct EC2 as ((WF & BYE) & _). destruct BYE as (_ & _ & BBE).
      assert (I4 : (Z.to_nat (x - errno_addr tp)
                    < length (cells_bytes [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d2)))]))%nat).
      { rewrite (cells_bytes_length _ WF). cbn [cells_size csize]. lia. }
      pose proof (BBE _ I4) as H. rewrite Z2Nat.id in H by lia.
      replace (errno_addr tp + (x - errno_addr tp)) with x in H by lia.
      destruct (nth_error (cells_bytes [C4 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d2)))])
                  (Z.to_nat (x - errno_addr tp))) as [bx |] eqn:Enth.
      + exists bx. rewrite H. reflexivity.
      + apply nth_error_None in Enth. lia.
  Qed.

  

  Lemma hd_step : forall T T' m1 st1 d1 LBL1 g1 fc1 (X : Z -> Prop) m2 st2 d2 LBL2 g2 fc2,
    0 < p -> hd_inv T m1 st1 d1 LBL1 g1 fc1 ->
    cpost (Z_to_bv 64 (bv_unsigned sp - 48)) tp LB LBL1 X lo m1 st2 d2 m2 LBL2 fc2 B ->
    gz_bkeep d1 d2 LBL1 X -> gz_lkeep bmapS d1 d2 LBL1 LBL2 ->
    (forall a, X a -> gzfp (Lof d1 LBL1) p g1 a) ->
    GzKeepSeqP.gz_oldkeep d1 d2 ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 -> DState.d_alloc_n d2 + T' <= DState.d_alloc_n d1 + T ->
    DState.d_sched32 d2 = DState.d_sched32 d1 -> DState.d_cfg d2 = DState.d_cfg d1 ->
    whandle m2 d2 LBL2 p g2 ->
    gz_self g2 = gz_self g1 ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks g1) \/ DState.d_alloc_n d1 <= Z.of_N b) ->
    gz_pos g2 + gz_skip g2 + gz_have g2 + r <= GZ_OFF_MAX ->
    (0 < r -> GzBoundS.gz_lowU g2) ->
    hd_inv T' m2 st2 d2 LBL2 g2 fc2.
  Proof using CPRE0 FMT0 A65 AST VA0 SPVA VA64 VAX ARGS0 PTR0 RHB SCF SCB RHH RXH APX RPX RPC RCA TLC RHT BMI RTR RWK RLS
              RRS RCB BMK RND PRR RCF FPK SSPU RWD SWD.
    intros T T' m1 st1 d1 LBL1 g1 fc1 X m2 st2 d2 LBL2 g2 fc2 P0 HI CP BK LK XI OK AL1 AT SC2 CF2 WH2 SF FB PB2 LW2.
    destruct HI as ((j & FR1) & ST1 & WH1 & CP1 & BK1 & LK1 & SC1 & CF1 & CPR1 & FM1 & VAA1 & AR1 & SS1 & PB1 & LW1 & ED1
                    & AL0).
    pose proof WH1 as (_ & REP1 & _).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 D48 CPR1 REP1)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (U48 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 48)) = bv_unsigned sp - 48) by (apply unsigned_lit; lia).
    pose proof CP as ((MI2 & ST2 & _ & HR2 & LR2 & RP2 & _ & _ & _ & KP2) & _ & ND2 & IDS2).
    rewrite U48 in ST2.
    pose proof CPR1 as ((HR1 & _ & _ & _ & _ & (_ & _ & _ & MI1 & _) & _) & (HTPE1 & _ & HRA1 & _ & _ & _ & _ & _ & _
                        & HANT1 & _)).
     
    assert (XL : forall a, gzfp (Lof d1 LBL1) p g1 a -> GzCallP.gz_in_blks (LB ++ LBL1) a).
    { intros a [Ha | (b' & k' & _ & _ & Hk' & Ha)].
      - pose proof REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                            & (ks & Hks & HAs & HNs) & _).
        exists ks. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks) | lia].
      - exists k'. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hk') | exact Ha]. }
    assert (FPB : forall a, gzfp (Lof d1 LBL1) p g1 a -> 0 <= a < ATOP).
    { intros a Ha. destruct (XL a Ha) as (k & Hk & Hak).
      destruct (RHB st1 (LB ++ LBL1) m1 k HR1 Hk) as (K0 & K1 & K2). lia. }
     
    assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (GzErrorNullU.keep_frame RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS RPC RCA LB LBL1
               (Z_to_bv 64 (bv_unsigned sp - 48)) tp X lo m1 st2 d2 m2 LBL2 fc2 B (bv_unsigned sp - 48) _ CP).
      - exact U48.
      - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
        + intros HX. pose proof (FPB a (XI a HX)). lia.
        + exact (GzErrCallSegU.frame_not_xsys RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S SCB STK T 48 m1 st1
                   d1 LB LBL1 ra sp tp fc1 lo B D48 CPR1 a ltac:(lia)).
      - exact FR1. }
    assert (STF : stk psegsUS m2 (bv_unsigned sp - 48) (bv_unsigned sp)).
    { pose proof (stk_of_rw_cells psegsUS m2 _ _ FR2) as S. cbn [cells_size csize Nat.add] in S.
      replace (bv_unsigned sp - 48 + Z.of_nat 48) with (bv_unsigned sp) in S by lia. exact S. }
     
    pose proof (hd_seg_cpost T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 X m2 st2 d2 LBL2 fc2 CPR1 CP XI STF) as SEG.
    pose proof CPRE0 as ((HR0 & LR0 & _ & _ & _ & (_ & _ & _ & MI0 & _) & _)
                         & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS0 & _))).
    destruct (HTL.tl_close RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS rclientS RTR RWK RLS RRS RCB BMK RND
                sp tp LB LBL LBL1 LBL2 lo B p m m1 m2 st1 st2 d d1 d2 fc1 fc2 g g1 g2
                (fun a => gzfp (Lof d1 LBL1) p g1 a) CP1 BK1 LK1 ED1 AL0 IDS0 LR0 SEG
                (hd_bkeep_mono d1 d2 LBL1 X _ BK XI) LK OK (fun a H => or_introl H)) as (CPf & BKf & LKf).
     
    destruct (HTL.tl_widen RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RWK sp tp LB LBL LBL2 lo B m m2 st2 d d2 fc2
                _ (fun a => gzfp (Lof d2 LBL2) p g2 a) CPf BKf) as (CPw & BKw).
     
    assert (TLX : forall i, 0 <= i < 8 -> ~ gzfp (Lof d1 LBL1) p g1 (bv_unsigned tp - 48 + i)).
    { intros i Hi HX. apply (RHT st1 (LB ++ LBL1) m1 _ HR1 (XL _ HX)). rewrite <- HTPE1. clear - Hi. lia. }
    assert (CPR2 : cpre STK T' m2 st2 d2 LB LBL2 ra sp tp fc2 lo B).
    { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S rclientS PRR RPC TLC STK T STK T' m1 st1 d1 LB LBL1 ra ra sp tp fc1 lo B _ st2 d2 m2 LBL2 fc2
               CPR1 SEG XL TLX).
      - lia.
      - exact HRA1.
      - exact SC2.
      - exact CF2.
      - exact AL1.
      - lia. }
     
    pose proof WH2 as (_ & REP2 & _).
    pose proof (hd_ed2_step T m1 st1 d1 LBL1 g1 fc1 X m2 st2 d2 LBL2 g2 fc2 CP1 ED1 CPR1 CP BK XI SF FB REP2) as ED2.
     
    pose proof CPf as ((_ & _ & _ & _ & _ & RPf & _ & ECf & _ & KPf) & _).
    assert (KEEP : forall a, 0 <= a < 2^64 -> rclientS (LB ++ LBL) (bv_unsigned sp) a ->
                     ~ gz_xsys AddrUS.d_fabsent sched_fp tp a -> ~ gzfp (Lof d LBL) p g a ->
                     m2 (Mem.wa a) = m (Mem.wa a) /\ ~ gzfp (Lof d2 LBL2) p g2 a).
    { intros a Ha HC HX HE.
      assert (HN : ~ gzfp (Lof d2 LBL2) p g2 a).
      { intros HF. destruct (ED2 a HF) as [H | H]; [exact (HE H) | exact (H HC)]. }
      split; [| exact HN].
      refine (proj1 (RPC (LB ++ LBL) (bv_unsigned sp) _ m m2 a RPf Ha HC _)).
      intros [H | H]; [exact (HE H) | exact (HX H)]. }
     
    assert (FM2 : bytes_at psegsUS m2 A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb fmt)).
    { apply (hd_ro_keep m m2 A _ FMT0 MI0 MI2). intros i Hi.
      assert (IMG : AddrUS.img_lo <= 65536 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT
                                              <= AddrUS.seg2_lo)
        by (split; apply Z.leb_le; vm_compute; reflexivity).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb in Hi. rewrite length_map in Hi.
      unfold Prelim.zlength in AST.
      rewrite DUSImg.p_ro_addr. unfold Mem.wa. rewrite unsigned_lit by lia.
      apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
     
    assert (VAA2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area m2 VA slots).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area in VA0 |- *.
      apply (hd_bytes_keep m m2 VA _ VA0). intros i Hi.
      rewrite u64s_length in Hi.
      unfold Prelim.zlength in VA64, VAX.
      assert (HC : rclientS (LB ++ LBL) (bv_unsigned sp) (VA + Z.of_nat i)) by (apply RCA; lia).
      refine (proj1 (RPC (LB ++ LBL) (bv_unsigned sp) _ m m2 (VA + Z.of_nat i) RPf ltac:(lia) HC _)).
      intros [H | H].
      - destruct H as [Hst | (b' & k' & _ & _ & Hk' & Hak)]; [lia |].
        destruct (RHB st (LB ++ LBL) m k' HR0 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hk')))) as (K0 & K1 & K2). lia.
      - exact (VAX (VA + Z.of_nat i) ltac:(lia) H). }
    refine (conj (ex_intro _ j FR2) (conj ST2 (conj WH2 (conj CPw (conj BKw (conj LKf (conj _ (conj _ (conj CPR2
             (conj FM2 (conj VAA2 (conj _ (conj _ (conj PB2 (conj LW2 (conj ED2 _)))))))))))))))).
    - rewrite SC2. exact SC1.
    - rewrite CF2. exact CF1.
    - exact (hd_args_call5 m m2 (Lof d LBL) (Lof d2 LBL2) p g g2 (LB ++ LBL) sp tp slots args KEEP
               (hd_slk m2 st2 d2 LBL2 g2 HR2 REP2 KPf ED2 RPf ECf) ARGS0).
    - exact (SSPU st2 (LB ++ LBL2) m2 HR2).
    - lia.
  Qed.

   
  Hypothesis K : forall (rax u0 u1 u2 c0 c1 c3 c5 c6 c7 w3 u3 u4 u5 u6 : word) (F1 : bvmap 5 word) (fc1 : bv 32)
      (m1 : mem) (st1 : PState) (d1 : DS) (LBL1 : list block) (g1 : gzst),
    gzv_midU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep
      ra sp tp s0 s1 s2 s3 m d LB LBL p g lo B A VA fmt slots args r canary GZV_T1_U m1 st1 d1 LBL1 g1 fc1 ->
    (gz_err g1 = 0 \/ gz_again g1 <> 0) ->
    (forall b s k, gz_in g1 = Some (b, s) -> Lof d1 LBL1 b = Some k -> gz_avail_in g1 <> 0 ->
       bv_unsigned c0 = gz_ptr_val (blk_addr k) (gz_next_in g1)) ->
    implM psegsUS (ZL (fun hk => gzv_bodyU hk g1 (concat ps) r) d1) st1 PST
      (gzv_msU 332 rax sp gp tp u0 u1 u2 a0 a1 c0 c1 a1 c3 a2 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).


  Lemma hd_inv_mid : forall T m1 st1 d1 LBL1 g1 fc1, hd_inv T m1 st1 d1 LBL1 g1 fc1 -> gz_size g1 <> 0 ->
    gzv_midU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS gz_defrep gz_infrep
      ra sp tp s0 s1 s2 s3 m d LB LBL p g lo B A VA fmt slots args r canary T m1 st1 d1 LBL1 g1 fc1.
  Proof using.
    intros T m1 st1 d1 LBL1 g1 fc1 (FR & STK1 & WH & CP & BK & LK & SC & CF & CPR & FM & VAA & AR & SS & PB & LW & ED & AL)
      SZ.
    unfold gzv_midU. cbv zeta.
    exact (conj FR (conj STK1 (conj WH (conj SZ (conj CP (conj BK (conj LK (conj SC (conj CF (conj CPR (conj FM
             (conj VAA (conj AR (conj SS (conj PB (conj LW (conj ED AL))))))))))))))))).
  Qed.

   
  Lemma hd_post : forall T (res : Z) g1 m1 st1 d1 LBL1 fc1 F1 (u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 : word),
    hd_inv T m1 st1 d1 LBL1 g1 fc1 ->
    POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((res, g1), d1) st1
      (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (Z_to_bv 64 res) c1 c2 c3 c4 c5 c6 c7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
          F1 (ret_pc ra) fc1 None m1 (seg_rom psegsUS)).
  Proof.
    intros T res g1 m1 st1 d1 LBL1 fc1 F1 u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6
      ((j & FR1) & ST1 & WH & CP & BK & LK & _ & _ & CPR1 & _ & _ & _ & _ & _ & _ & ED1 & AL0).
    pose proof WH as (_ & REP1 & _).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 D48 CPR1 REP1)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof CPRE0 as ((_ & LR0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS0 & _))).
    pose proof CPR1 as ((_ & _ & _ & _ & _ & (_ & _ & _ & MI1 & _) & _) & _).
     
    assert (STF : stk psegsUS m1 lo (bv_unsigned sp)).
    { apply (stk_merge psegsUS m1 lo (bv_unsigned sp - 48) (bv_unsigned sp) ST1); [| lia].
      pose proof (stk_of_rw_cells psegsUS m1 _ _ FR1) as S. cbn [cells_size csize Nat.add] in S.
      replace (bv_unsigned sp - 48 + Z.of_nat 48) with (bv_unsigned sp) in S by lia. exact S. }
     
    pose proof (hd_frame_cpost STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B (bv_unsigned sp) m1 (fun _ => False) CPR1
                  ltac:(lia) ltac:(apply munch_refl) ltac:(apply wmono_refl) MI1 STF) as CPt.
    destruct (HTL.tl_close RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS rclientS RTR RWK RLS RRS RCB BMK RND
                sp tp LB LBL LBL1 LBL1 lo B p m m1 m1 st1 st1 d d1 d1 fc1 fc1 g g1 g1 (fun _ => False) CP BK LK ED1 AL0
                IDS0 LR0 CPt (hd_bkeep_refl d1 LBL1 _) (hd_lkeep_refl d1 LBL1) (fun x e _ H => H)
                (fun a H => False_ind _ H)) as (CPn & BKn & LKn).
    unfold GzVprintfSU.gzv_postU.
    exists u0, u1, u2, c1, c2, c3, c4, c5, c6, c7, u3, u4, u5, u6, F1, fc1, m1, LBL1.
    split; [reflexivity|]. split; [exact CPn|]. split; [exact BKn|]. split; [exact LKn|].
    exact (HTL.tl_ahandle bmapS gz_defrep gz_infrep gz_rhinv m1 d1 LBL1 p g1 WH).
  Qed.

   
  Lemma hd_exit672 : forall T (rax u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1
      LBL1 g1,
    bv_unsigned w0 = p -> 0 < p ->
    hd_inv T m1 st1 d1 LBL1 g1 fc1 ->
    evt psegsUS (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((gz_err g1, g1), d1) st1)
      (gzv_msU 672 rax sp gp tp u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof.
    intros T rax u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 Hs0 P0 HI.
    pose proof HI as ((j & FR) & ST1 & WH & _ & _ & _ & _ & _ & CPR & _).
    pose proof WH as (_ & REP & _).
    assert (GEO := hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 ltac:(apply Z.leb_le; vm_compute; reflexivity)
                     CPR REP).
    destruct GEO as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
    assert (ER : gz_s32 (gz_err g1))
      by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _); exact HE).
    pose proof CPR as ((_ & _ & _ & _ & _ & (_ & _ & _ & MI1 & _) & _) & _).
    unfold gzv_msU.
    apply (GzVprintfWalkUa2.gzv_ret_err_machineU rax sp gp tp u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 s4 s5 s6 s7 s8
             s9 s10 s11 u3 u4 u5 u6 ra s0 s1 s2 s3 j F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2
             zr1 zr2 lo);
      [exact Hs0 | exact P0 | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact ER | exact FR
      | exact ST1 | exact LO0 | exact LO48 | exact SPB | left; lia | exact MI1 |].
    intros STKf. exact (hd_post T (gz_err g1) g1 m1 st1 d1 LBL1 fc1 F1 u0 u1 u2 c1 c2 _ c4 c5 c6 c7 u3 u4 u5 u6 HI).
  Qed.

  Lemma hd_exit676 : forall T (res : Z) (rax u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 u3 u4 u5 u6 : word) F1 fc1
      m1 st1 d1 LBL1 g1,
    c3 = Z_to_bv 64 res ->
    hd_inv T m1 st1 d1 LBL1 g1 fc1 ->
    evt psegsUS (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((res, g1), d1) st1)
      (gzv_msU 676 rax sp gp tp u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof.
    intros T res rax u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 Ec3 HI.
    pose proof HI as ((j & FR) & ST1 & WH & _ & _ & _ & _ & _ & CPR & _).
    pose proof WH as (_ & REP & _).
    assert (GEO := hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 ltac:(apply Z.leb_le; vm_compute; reflexivity)
                     CPR REP).
    destruct GEO as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof CPR as ((_ & _ & _ & _ & _ & (_ & _ & _ & MI1 & _) & _) & _).
    unfold gzv_msU.
    apply (GzVprintfWalkUa2.gzv_epilogue_machineU rax sp gp tp u0 u1 u2 w0 w1 c0 c1 c2 c3 c4 c5 c6 c7 w2 w3 s4 s5 s6 s7 s8
             s9 s10 s11 u3 u4 u5 u6 ra s0 s1 s2 s3 j F1 fc1 m1 lo);
      [exact FR | exact ST1 | exact LO0 | exact LO48 | exact SPB | exact MI1 |].
    intros STKf. subst c3. exact (hd_post T res g1 m1 st1 d1 LBL1 fc1 F1 u0 u1 u2 c1 c2 _ c4 c5 c6 c7 u3 u4 u5 u6 HI).
  Qed.

  Lemma hd_inv_lower : forall T T' m1 st1 d1 LBL1 g1 fc1, hd_inv T m1 st1 d1 LBL1 g1 fc1 -> T' <= T ->
    hd_inv T' m1 st1 d1 LBL1 g1 fc1.
  Proof using.
    intros T T' m1 st1 d1 LBL1 g1 fc1 (FR & STK1 & WH & CP & BK & LK & SC & CF & CPR & REST) LE.
    exact (conj FR (conj STK1 (conj WH (conj CP (conj BK (conj LK (conj SC (conj CF
             (conj (hd_cpre_lower _ _ _ _ _ _ _ _ _ _ _ _ _ _ CPR LE) REST))))))))).
  Qed.

   
  Lemma hd_cut : forall T (rax u0 u1 u2 c0 c1 c3 c5 c6 c7 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1 LBL1 g1,
    GZV_T1_U <= T -> hd_inv T m1 st1 d1 LBL1 g1 fc1 -> gz_size g1 <> 0 -> (gz_err g1 = 0 \/ gz_again g1 <> 0) ->
    (forall b s k, gz_in g1 = Some (b, s) -> Lof d1 LBL1 b = Some k -> gz_avail_in g1 <> 0 ->
       bv_unsigned c0 = gz_ptr_val (blk_addr k) (gz_next_in g1)) ->
    implM psegsUS (ZL (hd_bodyk (concat ps) r (0, g1)) d1) st1 PST
      (gzv_msU 332 rax sp gp tp u0 u1 u2 a0 a1 c0 c1 a1 c3 a2 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof using K.
    intros T rax u0 u1 u2 c0 c1 c3 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT HI SZ EA C0.
    apply (GzErrorNullU.zliftS_run_eq _ (fun hk => gzv_bodyU hk g1 (concat ps) r)).
    - rewrite (hd_bodyk_go (concat ps) r g1 (ZHooksS.hooksS ZHooksD.G0)); [reflexivity |].
      destruct EA as [E | E].
      + rewrite E. reflexivity.
      + apply andb_false_iff. right. apply Z.eqb_neq. exact E.
    - apply (K rax u0 u1 u2 c0 c1 c3 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1); [| exact EA | exact C0].
      apply hd_inv_mid; [| exact SZ]. exact (hd_inv_lower T _ m1 st1 d1 LBL1 g1 fc1 HI LT).
  Qed.

   
  Lemma hd_stall_test : forall T (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1 LBL1 g1,
    GZV_T1_U <= T -> bv_unsigned a0 = p -> 0 < p -> hd_inv T m1 st1 d1 LBL1 g1 fc1 -> gz_size g1 <> 0 ->
    bv_unsigned w3 = 1 -> gz_err g1 <> 0 -> c3 = Z_to_bv 64 (gz_err g1) ->
    bv_unsigned c2 = bv_unsigned a1 -> bv_unsigned c4 = bv_unsigned a2 ->
    (forall b s k, gz_in g1 = Some (b, s) -> Lof d1 LBL1 b = Some k -> gz_avail_in g1 <> 0 ->
       bv_unsigned c0 = gz_ptr_val (blk_addr k) (gz_next_in g1)) ->
    implM psegsUS (ZL (hd_bodyk (concat ps) r (0, g1)) d1) st1 PST
      (gzv_msU 284 rax sp gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof.
    intros T rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT Ha0 P0 HI SZ W3 E0 EC3
      EC2 EC4 C0.
    pose proof HI as (_ & _ & WH & _ & _ & _ & _ & _ & CPR & _).
    pose proof WH as (_ & REP & _).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 ltac:(apply Z.leb_le; vm_compute; reflexivity)
                CPR REP) as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
    assert (AG : gz_s32 (gz_again g1))
      by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _); exact HA).
    assert (E2 : c2 = a1) by (apply bv_eq; exact EC2).
    assert (E4 : c4 = a2) by (apply bv_eq; exact EC4).
    subst c2 c4.
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    unfold gzv_msU.
    apply (GzVprintfWalkUb.gzv_stall_test_machineU rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 c0 c1 a1 c3
             a2 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no
             ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact P0 | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact AG | right; exact W3
      | | |].
    - intros W0. exfalso. rewrite W3 in W0. discriminate W0.
    - intros AG0 a1'.
      apply (GzErrorNullU.zliftS_run_eq _ (fun _ => ZIface.sret (gz_err g1, g1))).
      + rewrite (hd_bodyk_ret (concat ps) r g1 (ZHooksS.hooksS ZHooksD.G0)); [reflexivity |].
        rewrite AG0. apply andb_true_iff. split; [apply negb_true_iff, Z.eqb_neq; exact E0 | reflexivity].
      + apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d1 st1 _ _)).
        apply implM_ret.
        exact (hd_exit676 T (gz_err g1) rax u0 u1 u2 a0 a1 c0 a1' a1 c3 a2 c5 c6 c7 a2 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1
                 LBL1 g1 EC3 HI).
    - intros _ AG1 a1'.
      exact (hd_cut T rax u0 u1 u2 c0 a1' c3 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT HI SZ (or_intror AG1) C0).
  Qed.

   
  Lemma hd_err_test : forall T (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1 LBL1 g1,
    GZV_T1_U <= T -> bv_unsigned a0 = p -> 0 < p -> hd_inv T m1 st1 d1 LBL1 g1 fc1 -> gz_size g1 <> 0 ->
    bv_unsigned w3 = 1 ->
    (forall b s k, gz_in g1 = Some (b, s) -> Lof d1 LBL1 b = Some k -> gz_avail_in g1 <> 0 ->
       bv_unsigned c0 = gz_ptr_val (blk_addr k) (gz_next_in g1)) ->
    implM psegsUS (ZL (hd_bodyk (concat ps) r (0, g1)) d1) st1 PST
      (gzv_msU 268 rax sp gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof.
    intros T rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT Ha0 P0 HI SZ W3 C0.
    pose proof HI as (_ & _ & WH & _ & _ & _ & _ & _ & CPR & _).
    pose proof WH as (_ & REP & _).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 ltac:(apply Z.leb_le; vm_compute; reflexivity)
                CPR REP) as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
    assert (ER : gz_s32 (gz_err g1))
      by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _); exact HE).
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    unfold gzv_msU.
    apply (GzVprintfWalkUb.gzv_err_test_machineU rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3
             c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no
             ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact P0 | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact ER | |].
    - intros E0 a2' a3' a4' Ea2 Ea4.
      assert (E2 : a2' = a1) by (apply bv_eq; exact Ea2).
      assert (E4 : a4' = a2) by (apply bv_eq; exact Ea4).
      subst a2' a4'.
      exact (hd_cut T rax u0 u1 u2 c0 c1 a3' c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT HI SZ (or_introl E0) C0).
    - intros E0 a2' a3' a4' Ea2 Ea4 Ea3.
      assert (E3 : a3' = Z_to_bv 64 (gz_err g1)).
      { apply bv_eq. rewrite Ea3, unsigned_lit_wrap. reflexivity. }
      exact (hd_stall_test T rax u0 u1 u2 c0 c1 a2' a3' a4' c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT Ha0 P0
               HI SZ W3 E0 E3 Ea2 Ea4 C0).
  Qed.

   
  Lemma hd_ticks : forall (d1 d2 : DS) es (k T : Z), DState.d_alloc_n d2 = HRF.gz_tick_end (DState.d_alloc_n d1) es ->
    Z.of_nat (GzRunS.gz_ntick es) <= k -> 0 <= DState.d_alloc_n d1 -> DState.d_alloc_n d1 + T < 2^31 -> k <= T ->
    DState.d_alloc_n d1 <= DState.d_alloc_n d2 <= DState.d_alloc_n d1 + k.
  Proof using.
    intros d1 d2 es k T E N A0 AT KT. rewrite E. unfold HRF.gz_tick_end.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia.
  Qed.

   
  Lemma hd_inv_store : forall T m2 st2 d2 LBL2 g2 fc2 m3,
    0 < p -> hd_inv T m2 st2 d2 LBL2 g2 fc2 ->
    munch [(p + 136, p + 144)] m2 m3 -> wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
    whandle m3 d2 LBL2 p (gz_set_next_in (GpBuf 0) g2) ->
    hd_inv T m3 st2 d2 LBL2 (gz_set_next_in (GpBuf 0) g2) fc2.
  Proof using CPRE0 A65 AST SPVA VA64 RHB SCF SCB RHH RXH APX RPX RPC TLC RHT BMI RTR RWK PRR SSPU.
    intros T m2 st2 d2 LBL2 g2 fc2 m3 P0 HI MU WM MI3 WH3.
    destruct HI as ((j & FR2) & ST2 & WH2 & CP2 & BK2 & LK2 & SC2 & CF2 & CPR2 & FM2 & VAA2 & AR2 & SS2 & PB2 & LW2 & ED2
                    & AL2).
    pose proof WH2 as (_ & REP2 & _).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK T m2 st2 d2 LB LBL2 ra sp tp fc2 lo B p g2 D48 CPR2 REP2)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof CPR2 as ((HR2 & HL2 & _ & _ & _ & (_ & HSTK2 & _ & MI2 & _) & _)
                        & (HTPE2 & _ & HRA2 & _ & _ & _ & _ & _ & _ & HANT2 & _)).
    pose proof REP2 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hself & _).
    destruct Hself as (ks & Hks & HAs & HNs).
    assert (KS : In ks (LB ++ LBL2)) by exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
    pose proof (RHB st2 _ m2 ks HR2 KS) as (KS0 & KS1 & KS2).
    pose proof (DrvAgree.magree_of_munch psegsUS _ _ _ MU WM) as MAG.
    assert (OUT : forall a, 0 <= a < 2^64 -> ~ (p + 136 <= a < p + 144) -> m3 (Mem.wa a) = m2 (Mem.wa a)).
    { intros a Ha Hn. assert (O : outside [(p + 136, p + 144)] a) by (split; [exact Hn | exact I]).
      exact (proj1 (MAG a Ha O)). }
     
    assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp - 48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (DrvAgree.rw_cells_magree psegsUS _ m2 m3 _ _ MAG FR2). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
      split; [lia | exact I]. }
    assert (ST3 : stk psegsUS m3 lo (bv_unsigned sp - 48)).
    { apply (HTL.tl_stk_agree m2 m3 lo _ ST2 WM). intros a Ha. apply OUT; lia. }
    assert (STE : stk psegsUS m3 (bv_unsigned sp) (bv_unsigned sp)) by (apply stk_empty; lia).
     
    assert (CP3 : cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) lo m st2 d2 m3
                    LBL2 fc2 B).
    { apply (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp
               sp tp fc fc2 lo B m m2 m3 (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) _ st2 d2 LBL2
               CPRE0).
      - lia.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - exact CP2.
      - intros x _ HX. apply MU. split; [| exact I]. intros Hx. apply HX. split.
        + right. left. lia.
        + exists ks. split; [exact KS | lia].
      - exact WM.
      - exact MI3.
      - exact STE.
      - intros a H. exact H. }
     
    assert (CPS : cpost sp tp LB LBL2 (fun a => p + 136 <= a < p + 144) lo m2 st2 d2 m3 LBL2 fc2 B).
    { apply (GzDpostSeqP.gz_call_post_seq_w psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK STK T m2 st2 d2 LB LBL2 ra sp sp tp fc2 fc2
               lo B m2 m2 m3 (fun _ => False) _ st2 d2 LBL2 CPR2).
      - lia.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - apply (hd_frame_cpost STK T m2 st2 d2 LB LBL2 ra sp tp fc2 lo B (bv_unsigned sp) m2 (fun _ => False) CPR2);
          [lia | apply munch_refl | apply wmono_refl | exact MI2 | exact HSTK2].
      - intros x _ HX. apply MU. split; [| exact I]. intros Hx. apply HX. split; [exact Hx |].
        exists ks. split; [exact KS | lia].
      - exact WM.
      - exact MI3.
      - exact STE.
      - intros a []. }
    assert (CPR3 : cpre STK T m3 st2 d2 LB LBL2 ra sp tp fc2 lo B).
    { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S rclientS PRR RPC TLC STK T STK T m2 st2 d2 LB LBL2 ra ra sp tp fc2 lo B _ st2 d2 m3 LBL2 fc2
               CPR2 CPS).
      - intros a Ha. cbv beta in Ha. exists ks. split; [exact KS | lia].
      - intros i Hi HX. cbv beta in HX.
        assert (IB : GzCallP.gz_in_blks (LB ++ LBL2) (bv_unsigned tp - 48 + i)) by (exists ks; split; [exact KS | lia]).
        apply (RHT st2 (LB ++ LBL2) m2 _ HR2 IB). rewrite <- HTPE2. clear - Hi. lia.
      - lia.
      - exact HRA2.
      - reflexivity.
      - reflexivity.
      - lia.
      - exact HANT2. }
     
    assert (FM3 : bytes_at psegsUS m3 A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb fmt)).
    { apply (hd_ro_keep m2 m3 A _ FM2 MI2 MI3). intros i Hi.
      assert (IMG : AddrUS.img_lo <= 65536 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT
                                              <= AddrUS.seg2_lo)
        by (split; apply Z.leb_le; vm_compute; reflexivity).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb in Hi. rewrite length_map in Hi.
      unfold Prelim.zlength in AST.
      rewrite DUSImg.p_ro_addr. unfold Mem.wa. rewrite unsigned_lit by lia.
      apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
     
    assert (VAA3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area m3 VA slots).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area in VAA2 |- *.
      apply (hd_bytes_keep m2 m3 VA _ VAA2). intros i Hi.
      rewrite u64s_length in Hi. unfold Prelim.zlength in VA64.
      apply OUT; lia. }
    assert (AR3 : ARGS m3 (Lof d2 LBL2) p (gz_set_next_in (GpBuf 0) g2) (LB ++ LBL) sp tp slots args).
    { apply (hd_args_munch5 m2 m3 (Lof d2 LBL2) (Lof d2 LBL2) p g2 _ (LB ++ LBL) sp tp slots args);
        [intros z Hz; exact Hz | | exact AR2].
      intros a Ha _ HE. apply OUT; [exact Ha |]. intros Hr. apply HE. left. lia. }
    pose proof CP3 as ((_ & _ & _ & HR3 & _) & _).
    refine (conj (ex_intro _ j FR3) (conj ST3 (conj WH3 (conj CP3 (conj BK2 (conj LK2 (conj SC2 (conj CF2 (conj CPR3
             (conj FM3 (conj VAA3 (conj AR3 (conj (SSPU st2 (LB ++ LBL2) m3 HR3) (conj PB2 (conj LW2
             (conj ED2 AL2)))))))))))))))).
  Qed.

   
  Lemma hd_vac_comp : forall T (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1 LBL1 g1 q,
    GZV_T1_U + 1 <= T -> GzWriteDS.GZCOMP_TICKS_D <= T -> bv_unsigned a0 = p -> 0 < p ->
    hd_inv T m1 st1 d1 LBL1 g1 fc1 -> gz_size g1 <> 0 -> GzWrite_m.byte_list (concat ps) ->
    gz_next_in g1 = GpBuf q -> gz_avail_in g1 = 0 -> gz_size g1 < q ->
    implM psegsUS (ZL (fun hk => ZIface.sbind (vacate_x hk g1) (fun x => hd_bodyk (concat ps) r x hk)) d1) st1 PST
      (gzv_msU 148 rax sp gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof.
    intros T rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 q LT LTc Ha0 P0 HI SZ BO NX A0
      QS.
    assert (T1v : GZV_T1_U = 9) by reflexivity.
    assert (TCv : GzWriteDS.GZCOMP_TICKS_D = 8) by reflexivity.
    pose proof HI as (_ & ST1 & WH & _ & _ & _ & _ & _ & CPR & _ & _ & _ & _ & PB1 & _).
    pose proof WH as (MD & REP & HV & WI & IH).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 D48 CPR REP)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    destruct (HTL.tl_cells_ni m1 _ p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 gz_defrep gz_infrep
                Hc WI SZ Hrest) as (ni' & Hc' & NI').
    pose proof WI as (W & H136).
    destruct (hd_wok_next g1 W SZ) as (WS & W2 & (bi & si & Hin & Hl & Hb) & NXC).
    pose proof Hrest as (_ & _ & _ & Hbuf & _).
    assert (Hbs : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact SZ).
    destruct (Hbuf Hbs) as [Hi _]. rewrite Hin in Hi. destruct Hi as ((ki & Hki & HA & HSZ) & _).
    pose proof CPR as ((HR & HL1 & _ & _ & _ & (HSYS1 & _ & _ & MI1 & _) & _)
                       & (_ & _ & _ & _ & _ & _ & _ & _ & HAN01 & HANT1 & _ & (HLT1 & HNDI1))).
    assert (KIN : In ki (LB ++ LBL1)) by (apply in_or_app; right; exact (BMI _ _ _ _ Hki)).
    pose proof (RHB st1 _ m1 ki HR KIN) as (K0 & K1 & K2).
    pose proof (RPOS st1 _ m1 ki HR KIN) as KP.
    unfold GzWrite_m.zlen in Hl.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    assert (Q2 : 0 <= q <= 2 * gz_want g1).
    { destruct NXC as [(_ & [NX' | (q' & NX' & Q')]) | (q' & NX' & _ & AP & _)]; rewrite NX in NX'; try discriminate NX'.
      - injection NX' as <-. exact Q'.
      - lia. }
    assert (NV : ni' = ia + q) by (rewrite (NI' A0), NX; reflexivity).
     
    pose proof (GzCompRunCPf.gz_comp_run_bufs_c g1 [] 0 (GzWriteRun.gz_wokw_wokwc g1 W) ltac:(lia) SZ
                  (fun a E => ltac:(rewrite NX in E; discriminate E)) (fun _ => eq_refl)) as RUNC.
    assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)))
      by exact (SysCellsP.sys_cells_wf psegsUS AddrUS.d_fabsent m1 _ HSYS1).
    destruct (RUNC (ZHooksS.gs0 d1) SW1) as (ac & ghc & esc & Ec & _).
    apply (GzErrorNullU.zliftS_run_eq _ (fun hk => ZIface.sbind (GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk)
             StrError.strerror_m g1 [] 0) (fun pr => ZIface.sbind (hd_vk pr) (fun x => hd_bodyk (concat ps) r x hk)))).
    { cbv beta. rewrite (hd_vac_split _ g1 q NX ltac:(apply Z.leb_gt; lia)).
      exact (hd_sbind_assoc_ret _ _ _ _ _ _ Ec). }
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    unfold gzv_msU.
    apply (GzVprintfWalkUb.gzv_vac_to_comp_machineU rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 c0 c1 c2
             c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef
             rs fn ni' no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact P0 | lia | exact Hc' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | lia | lia | |].
    { cbv zeta. rewrite (proj2 (Z.eqb_eq _ _) A0). cbv iota. rewrite NV, A0. lia. }
    intros a0' a1' a3' a5' a6' s3' Ea0 Ea1 Es3.
    assert (E1 : a1' = Z_to_bv 64 0) by (apply bv_eq; rewrite Ea1; reflexivity).
    subst a1'.
    destruct Hself as (ks & Hks & HAs & HNs).
     
    assert (CPC : cpre GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D m1 st1 d1 LB LBL1
                    (Z_to_bv 64 (AddrUS.f_gzvprintf + 224)) (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 lo B).
    { apply (HTL.vac_callee_preU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
               RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT STK T _ _ m1 m1 st1 d1 LB LBL1 ra
               (Z_to_bv 64 (AddrUS.f_gzvprintf + 224)) sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 lo B p 0 ks).
      - apply Z.leb_le. vm_compute. reflexivity.
      - apply Z.leb_le. vm_compute. reflexivity.
      - exact LTc.
      - exact CPR.
      - rewrite unsigned_lit; [reflexivity | lia].
      - apply Z.eqb_eq. vm_compute. reflexivity.
      - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
      - lia.
      - lia.
      - intros x _ _. reflexivity.
      - apply wmono_refl.
      - exact MI1.
      - exact ST1. }
    eapply (hd_callee_seq_k (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1 [] 0)
              (fun pr hk => ZIface.sbind (hd_vk pr) (fun x => hd_bodyk (concat ps) r x hk)) (fun _ => 1) 1 1 (gz_blks g1)
              _ d1 st1
              (GzWriteS.gz_c_post_c psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                 gz_defrep gz_infrep (Z_to_bv 64 (AddrUS.f_gzvprintf + 224)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp
                 a0 a1 a2 s3' s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 d1) PST).
    - exact (HRF.gz_runLd_of_runL 1 1 ZHooksD.G0 _ _ _ RUNC).
    - intros _. lia.
    - intros [[v g2] e]. apply HRF.gz_lfr_bind; [| intros x; apply hd_bodyk_lfr].
      unfold hd_vk. cbv beta iota zeta. apply HRF.gz_lfr_if; apply HRF.gz_lfr_ret.
    - intros [[v g2] e] kept gh (WRC & WR & AV & GP & SZ2 & _) SWg. cbn [fst snd] in *.
      destruct (WR W) as (W2' & _ & _ & ES2).
      assert (NZ2 : gz_size g2 <> 0) by (rewrite SZ2; exact SZ).
      assert (A2 : gz_avail_in g2 = 0).
      { destruct (hd_wok_next g2 W2' NZ2) as (_ & _ & _ & [(A2 & _) | (q2 & _ & _ & AP2 & _)]); [exact A2 | lia]. }
      assert (W3 : GzWriteRun.gz_wokw (gz_set_next_in (GpBuf 0) g2)).
      { apply HVW.vw_wokwc_strict; [exact (HVW.vw_wokwc_avail0 g2 (GzWriteRun.gz_wokw_wokwc g2 W2') A2) |].
        intros _. split.
        - intros a E. change (gz_next_in (gz_set_next_in (GpBuf 0) g2)) with (GpBuf 0) in E. discriminate E.
        - intros q' _ Hp. change (gz_avail_in (gz_set_next_in (GpBuf 0) g2)) with (gz_avail_in g2) in Hp. lia. }
      assert (EV : ZIface.sbind (hd_vk (v, g2, e)) (fun x => hd_bodyk (concat ps) r x (ZHooksS.hooksS ZHooksD.G0)) gh
                   = hd_bodyk (concat ps) r (0, gz_set_next_in (GpBuf 0) g2) (ZHooksS.hooksS ZHooksD.G0) gh).
      { unfold hd_vk. cbv beta iota zeta. rewrite (proj2 (Z.eqb_eq _ _) A2). reflexivity. }
      cbv beta. rewrite EV.
      exact (hd_tot_of_runL _ _ _ _ _ gh (hd_bodyk_runL (concat ps) r (gz_set_next_in (GpBuf 0) g2) W3 NZ2
               (ES2 ltac:(destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _);
                          exact HE)) BO) SWg).
    - exact SW1.
    - destruct IH as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
    - intros b Hbb. destruct IH as (_ & INg & _). destruct (INg b Hbb) as (kb & Lk & _).
      exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HL1 Lk)).
    - exact HNDI1.
    - exact HLT1.
    - exact HAN01.
    - lia.
    -  
      exact (HCOMP (Z_to_bv 64 (AddrUS.f_gzvprintf + 224)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 a0'
               (Z_to_bv 64 0) c2 a3' c4 a5' a6' c7 a2 s3' s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LB LBL1 p
               g1 0 [] lo B Ea0 ltac:(vm_compute; reflexivity) ltac:(lia)
               (GzWriteS.gz_whandle_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 d1 LBL1 p g1 WH)
               (fun a E _ => ltac:(rewrite NX in E; discriminate E))
               (fun _ a E _ => ltac:(rewrite NX in E; discriminate E)) (fun _ => eq_refl) CPC).
    -  
      intros [[v g2] e] es d2 st2 ms2 Ra EV NT ALC SC CF SW2 OK2 Q1H.
      destruct Ra as (WRC & WR & AV & GP & SZ2 & (PO2 & SK2 & HV2)). cbn [fst snd] in *.
      destruct (WR W) as (W2' & PK2 & SF2 & ES2).
      unfold GzWriteS.gz_c_post_c, GzWriteS.gz_w_post in Q1H. cbv beta iota in Q1H.
      destruct Q1H as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F2 & fc2 & m2 & LBL2
                       & EMS & CP2 & BK2 & LK2 & WHc2 & BKP & STR & AV' & GP' & INB).
      subst ms2.
      pose proof (STR WH) as WH2.
      assert (NZ2 : gz_size g2 <> 0) by (rewrite SZ2; exact SZ).
      assert (A2 : gz_avail_in g2 = 0).
      { destruct (hd_wok_next g2 W2' NZ2) as (_ & _ & _ & [(A2 & _) | (q2 & _ & _ & AP2 & _)]); [exact A2 | lia]. }
      destruct (hd_ticks d1 d2 es 1 T ALC NT HAN01 HANT1 ltac:(lia)) as (AL1 & AL2).
      pose proof WH2 as (MD2 & REP2 & HV2' & WI2 & IH2).
      pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pd12 & pd22
                          & zr12 & zr22 & Hself2 & Hc2 & LP12 & LP22 & LZ12 & LZ22 & Hrg2 & Hrest2 & Hbf2 & Hmd2 & Hap2).
      pose proof Hrg2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER2 & _ & _ & _ & RPB2).
      assert (HI2 : hd_inv (T - 1) m2 st2 d2 LBL2 g2 fc2).
      { apply (hd_step T (T - 1) m1 st1 d1 LBL1 g1 fc1 _ m2 st2 d2 LBL2 g2 fc2 P0 HI CP2 BK2 LK2 (fun a H => H) OK2 AL1
                 ltac:(lia) SC CF WH2 SF2).
        - intros b Hbb.
          apply (GzErrCallSegU.gzerr_kept_fresh es (DState.d_alloc_n d1) (gz_blks g1) b HAN01);
            [lia | exact EV | exact (Permutation_in _ PK2 Hbb)].
        - rewrite PO2, SK2, HV2. exact PB1.
        - intros _. unfold GzBoundS.gz_lowU. exact (proj1 RPB2). }
       
      pose proof CP2 as ((MI2 & _ & _ & HRp & _) & _).
      destruct (hd_wok_next g2 W2' NZ2) as (_ & _ & (bi2 & si2 & Hin2 & _ & _) & _).
      pose proof Hrest2 as (Hpb2 & Hpc2 & Hmsg2 & Hbuf2 & Hstrm2).
      assert (Hbs2 : gz_bufs g2 = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact NZ2).
      destruct (Hbuf2 Hbs2) as [Hi2 Ho2]. pose proof Hi2 as Hi20. rewrite Hin2 in Hi2.
      destruct Hi2 as ((ki2 & Hki2 & HAi2 & HNi2) & _).
      assert (KIN2 : In ki2 (LB ++ LBL2)) by (apply in_or_app; right; exact (BMI _ _ _ _ Hki2)).
      pose proof (RHB st2 _ m2 ki2 HRp KIN2) as (K20 & K21 & K22).
      pose proof (@ATOP_hi rc) as HAT2.
       
      assert (HI3 : forall m3, munch [(p + 136, p + 144)] m2 m3 -> wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
                      rw_cells psegsUS m3 p (gz_cells g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ia2 no2 ao2 pd12 pd22
                                               zr12 zr22) ->
                      hd_inv (T - 1) m3 st2 d2 LBL2 (gz_set_next_in (GpBuf 0) g2) fc2).
      { intros m3 MU3 WM3 MI3 HC3.
        apply (hd_inv_store (T - 1) m2 st2 d2 LBL2 g2 fc2 m3 P0 HI2 MU3 WM3 MI3).
        pose proof (DrvAgree.magree_of_munch psegsUS _ _ _ MU3 WM3) as MAG3.
        destruct IH2 as (NDb2 & IN2 & ID2).
        assert (OWN2 : forall b k, In b (gz_owned g2) -> Lof d2 LBL2 b = Some k ->
                         0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP).
        { intros b k Hbb Hk. destruct (IN2 b ltac:(change (gz_blks g2) with (gz_self g2 :: gz_owned g2); right; exact Hbb))
            as (k' & Hk' & HinL'). rewrite Hk in Hk'. injection Hk' as <-.
          destruct (RHB st2 (LB ++ LBL2) m2 k HRp ltac:(apply in_or_app; right; exact HinL')) as (B0 & B1 & B2). lia. }
        assert (HR3 : gzrest psegsUS gz_defrep gz_infrep m3 (Lof d2 LBL2) p g2 pa2 ma2 ia2 oa2).
        { apply (GzStateRebuildP.gzrest_munch_fp psegsUS gz_defrep gz_infrep m2 m3 (Lof d2 LBL2) p g2 pa2 ma2 ia2 oa2
                   FDH FIH Hrest2 Hap2 WM3).
          intros a Hr Hn.
          assert (RA : 0 <= a < 2^64).
          { destruct Hr as [Hr | (b & k & Hbb & Hk & Hr)]; [lia |]. pose proof (OWN2 b k Hbb Hk). lia. }
          assert (O : outside [(p + 136, p + 144)] a).
          { split; [| exact I]. intros Hw. apply Hn. unfold gz_state_w. lia. }
          exact (proj1 (MAG3 a RA O)). }
        assert (EL2 : gz_in_live g2 = (0, 0)) by (unfold gz_in_live; rewrite A2; destruct (gz_next_in g2); reflexivity).
        pose proof (HTL.gzc_get136U m3 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ia2 no2 ao2 pd12 pd22 zr12 zr22 HC3)
          as C3.
        split; [exact MD2 |].
        split.
        { exists pa2, ma2, ia2, oa2, nx2, st02, jk2, hw2, ef2, rs2, fn2, ia2, no2, ao2, pd12, pd22, zr12, zr22.
          split; [exact Hself2 |].
          split.
          { replace (gz_cells (gz_set_next_in (GpBuf 0) g2) pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ia2 no2 ao2 pd12 pd22
                       zr12 zr22)
              with (gz_cells g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ia2 no2 ao2 pd12 pd22 zr12 zr22)
              by (unfold gz_cells; change (gz_avail_in (gz_set_next_in (GpBuf 0) g2)) with (gz_avail_in g2);
                  rewrite A2; reflexivity).
            exact HC3. }
          split; [exact LP12 |]. split; [exact LP22 |]. split; [exact LZ12 |]. split; [exact LZ22 |].
          split; [exact Hrg2 |].
          split.
          { destruct HR3 as (R1 & R2 & R3 & R4 & R5).
            split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [| exact R5].
            intros HB2. destruct (R4 HB2) as [Ri Ro]. split; [| exact Ro].
            change (gz_in_live (gz_set_next_in (GpBuf 0) g2))
              with (if gz_avail_in g2 =? 0 then (0, 0) else (0, 0 + gz_avail_in g2)).
            rewrite A2. cbn [Z.eqb fst snd]. rewrite EL2 in Ri. cbn [fst snd] in Ri. exact Ri. }
          split; [exact Hbf2 |]. split; [exact Hmd2 | exact Hap2]. }
        split; [exact HV2' |].
        split; [| exact (conj NDb2 (conj IN2 ID2))].
        split.
        { apply HVW.vw_wokwc_strict; [exact (HVW.vw_wokwc_avail0 g2 (GzWriteRun.gz_wokw_wokwc g2 W2') A2) |].
          intros _. split.
          - intros a E. change (gz_next_in (gz_set_next_in (GpBuf 0) g2)) with (GpBuf 0) in E. discriminate E.
          - intros q' _ Hp. change (gz_avail_in (gz_set_next_in (GpBuf 0) g2)) with (gz_avail_in g2) in Hp. lia. }
        intros _. exists bi2, si2, ki2. split; [exact Hin2 |]. split; [exact Hki2 |].
        rewrite A2 in C3. cbn [Z.eqb] in C3.
        change (gz_next_in (gz_set_next_in (GpBuf 0) g2)) with (GpBuf 0). cbn [gz_ptr_val].
        rewrite Z.add_0_r, HAi2. exact C3. }
      apply (GzErrorNullU.zliftS_run_eq _ (hd_bodyk (concat ps) r (0, gz_set_next_in (GpBuf 0) g2))).
      { cbv beta. unfold hd_vk. cbv beta iota zeta. rewrite (proj2 (Z.eqb_eq _ _) A2). reflexivity. }
      assert (SZ3 : gz_size (gz_set_next_in (GpBuf 0) g2) <> 0) by exact NZ2.
      assert (C0' : forall (w : word) b s k, gz_in (gz_set_next_in (GpBuf 0) g2) = Some (b, s) ->
                      Lof d2 LBL2 b = Some k -> gz_avail_in (gz_set_next_in (GpBuf 0) g2) <> 0 ->
                      bv_unsigned w = gz_ptr_val (blk_addr k) (gz_next_in (gz_set_next_in (GpBuf 0) g2))).
      { intros w b s k _ _ HA'. exfalso. exact (HA' A2). }
      lazymatch goal with
      | |- implM _ ?c ?s ?Q ?ms =>
          apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
      end.
      apply (GzVprintfWalkUb.gzv_vac_avail0_machineU (Z_to_bv 64 (AddrUS.f_gzvprintf + 224))
               (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0' t1' t2' a0 a1 (Z_to_bv 64 v) b1 b2 b3 b4 b5 b6 b7 a2 s3' s4 s5 s6
               s7 s8 s9 s10 s11 t3' t4' t5' t6' F2 fc2 m2 p g2 pa2 ma2 ia2 oa2 nx2 st02 jk2 hw2 ef2 rs2 fn2 ni2 no2 ao2 pd12
               pd22 zr12 zr22);
        [exact Ha0 | exact P0 | lia | exact Hc2 | exact LP12 | exact LP22 | exact LZ12 | exact LZ22 | exact A2 | lia
        | exact ER2 | exact MI2 | |].
      +  
        intros E0 a0'' a2'' a3'' a4'' m3 Ea0'' Ea2'' Ea3'' Ea4'' MU3 WM3 MI3 HC3.
        assert (EC3 : a3'' = Z_to_bv 64 (gz_err (gz_set_next_in (GpBuf 0) g2))).
        { apply bv_eq. rewrite Ea3'', unsigned_lit_wrap. reflexivity. }
        exact (hd_stall_test (T - 1) (Z_to_bv 64 (AddrUS.f_gzvprintf + 224)) t0' t1' t2' a0'' b1 a2'' a3'' a4'' b5 b6 b7
                 s3' t3' t4' t5' t6' F2 fc2 m3 st2 d2 LBL2 (gz_set_next_in (GpBuf 0) g2) ltac:(lia) Ha0 P0
                 (HI3 m3 MU3 WM3 MI3 HC3) SZ3 Es3 E0 EC3 Ea2'' Ea4'' (C0' a0'')).
      +  
        intros E0 a0'' a2'' a3'' a4'' m3 Ea0'' Ea2'' Ea4'' MU3 WM3 MI3 HC3.
        assert (E2 : a2'' = a1) by (apply bv_eq; exact Ea2'').
        assert (E4 : a4'' = a2) by (apply bv_eq; exact Ea4'').
        subst a2'' a4''.
        exact (hd_cut (T - 1) (Z_to_bv 64 (AddrUS.f_gzvprintf + 224)) t0' t1' t2' a0'' b1 a3'' b5 b6 b7 s3' t3' t4' t5' t6'
                 F2 fc2 m3 st2 d2 LBL2 (gz_set_next_in (GpBuf 0) g2) ltac:(lia) (HI3 m3 MU3 WM3 MI3 HC3) SZ3
                 (or_introl E0) (C0' a0'')).
  Qed.

   
  Lemma hd_vac : forall T (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1 LBL1 g1,
    GZV_T1_U + 1 <= T -> GzWriteDS.GZCOMP_TICKS_D <= T -> bv_unsigned a0 = p -> 0 < p ->
    hd_inv T m1 st1 d1 LBL1 g1 fc1 -> gz_size g1 <> 0 -> GzWrite_m.byte_list (concat ps) ->
    implM psegsUS (ZL (fun hk => ZIface.sbind (vacate_x hk g1) (fun x => hd_bodyk (concat ps) r x hk)) d1) st1 PST
      (gzv_msU 148 rax sp gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof.
    intros T rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT LTc Ha0 P0 HI SZ BO.
    pose proof HI as (_ & _ & WH & _ & _ & _ & _ & _ & CPR & _).
    pose proof WH as (MD & REP & HV & WI & IH).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 ltac:(apply Z.leb_le; vm_compute; reflexivity)
                CPR REP) as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    destruct (HTL.tl_cells_ni m1 _ p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 gz_defrep gz_infrep
                Hc WI SZ Hrest) as (ni' & Hc' & NI').
    pose proof WI as (W & H136).
    destruct (hd_wok_next g1 W SZ) as (WS & W2 & (bi & si & Hin & Hl & Hb) & NXC).
     
    pose proof Hrest as (_ & _ & _ & Hbuf & _).
    assert (Hbs : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact SZ).
    destruct (Hbuf Hbs) as [Hi _]. rewrite Hin in Hi. destruct Hi as ((ki & Hki & HA & HSZ) & _).
    pose proof CPR as ((HR & _) & _).
    assert (KIN : In ki (LB ++ LBL1)) by (apply in_or_app; right; exact (BMI _ _ _ _ Hki)).
    pose proof (RHB st1 _ m1 ki HR KIN) as (K0 & K1 & K2).
    pose proof (RPOS st1 _ m1 ki HR KIN) as KP.
    unfold GzWrite_m.zlen in Hl.
    assert (AV31 : 0 <= gz_avail_in g1 < 2^31 /\ 0 <= gz_size g1 < 2^31).
    { destruct Hrg as (_ & _ & _ & _ & HSu & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAu & _).
      unfold gz_u32 in HSu, HAu.
      destruct NXC as [(A0 & _) | (q & _ & Q0 & _ & QA)]; split; lia. }
     
    assert (ROOMP : (match gz_next_in g1 with GpAt _ => True | GpBuf q => q + gz_avail_in g1 <= gz_size g1 end)
                    \/ (exists q, gz_next_in g1 = GpBuf q /\ gz_avail_in g1 = 0 /\ gz_size g1 < q)).
    { destruct NXC as [(A0 & [NX | (q & NX & Q0 & Q2)]) | (q & NX & Q0 & AP & QA)].
      - left. rewrite NX. exact I.
      - destruct (Z_le_gt_dec (q + gz_avail_in g1) (gz_size g1)) as [ROOM | NOROOM].
        + left. rewrite NX. exact ROOM.
        + right. exists q. split; [exact NX | split; [exact A0 | lia]].
      - left. rewrite NX. exact QA. }
    destruct ROOMP as [ROOM | (q & NX & A0 & QS)].
    2: exact (hd_vac_comp T rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 q LT LTc Ha0 P0
                HI SZ BO NX A0 QS).
     
    assert (DISJ : let nv := (if gz_avail_in g1 =? 0 then ni' else gz_ptr_val ia (gz_next_in g1)) in
                   nv = 0 \/ (0 < nv /\ nv + gz_avail_in g1 < 2^47 /\ 0 <= ia /\ ia + gz_size g1 < 2^47
                              /\ (0 < ia \/ gz_size g1 = 0) /\ nv + gz_avail_in g1 <= ia + gz_size g1)).
    { cbv zeta.
      destruct NXC as [(A0 & [NX | (q & NX & Q0 & Q2)]) | (q & NX & Q0 & AP & QA)].
      - left. rewrite (proj2 (Z.eqb_eq _ _) A0), (NI' A0), NX. reflexivity.
      - right. rewrite NX in ROOM. rewrite (proj2 (Z.eqb_eq _ _) A0), (NI' A0), NX. cbn [gz_ptr_val]. lia.
      - right. rewrite (proj2 (Z.eqb_neq (gz_avail_in g1) 0) ltac:(lia)), NX. cbn [gz_ptr_val]. lia. }
    apply (GzErrorNullU.zliftS_run_eq _ (hd_bodyk (concat ps) r (0, g1))).
    { cbv beta. rewrite (hd_vac_room _ g1 ROOM). reflexivity. }
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    unfold gzv_msU.
    apply (GzVprintfWalkUb.gzv_vac_skip_machineU rax (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 c0 c1 c2
             c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef
             rs fn ni' no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact P0 | lia | exact Hc' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | lia | lia | exact DISJ |].
     
    intros a0' a1' a3' a5' a6' s3' Ea0 Es3.
    apply (hd_err_test T rax u0 u1 u2 a0' a1' c2 a3' c4 a5' a6' c7 s3' u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1);
      [lia | exact Ha0 | exact P0 | exact HI | exact SZ | exact Es3 |].
    intros b s k Hb' Hk' HA'.
    rewrite Hin in Hb'. injection Hb' as <- <-. rewrite Hki in Hk'. injection Hk' as <-.
    rewrite Ea0, (proj2 (Z.eqb_neq _ _) HA'). rewrite HA. reflexivity.
  Qed.

   
   
  Lemma hd_zero : forall T ri (rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1 LBL1 g1,
    15 <= T -> ri <> -1 -> bv_unsigned a0 = p -> 0 < p -> hd_inv T m1 st1 d1 LBL1 g1 fc1 -> gz_size g1 <> 0 ->
    GzWrite_m.byte_list (concat ps) ->
    implM psegsUS (ZL (hd_ik (concat ps) r (ri, g1)) d1) st1 PST
      (gzv_msU 124 rax sp gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
               F1 fc1 m1).
  Proof.
    intros T ri rax u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT RI Ha0 P0 HI SZ BO.
    assert (T1v : GZV_T1_U = 9) by reflexivity.
    assert (TCv : GzWriteDS.GZCOMP_TICKS_D = 8) by reflexivity.
    pose proof HI as (_ & ST1 & WH1 & _ & _ & _ & _ & _ & CPR1 & _ & _ & _ & _ & PB1 & _).
    pose proof WH1 as (MD1 & REP1 & HV1 & WI1 & IH1).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 D48 CPR1 REP1)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
    pose proof Hrg as (RH1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RSK & RER & _ & _ & _ & PBG1).
    pose proof WI1 as (W1 & _).
    assert (SK0 : 0 <= gz_skip g1) by (destruct W1 as ((_ & _ & _ & _ & SKp & _) & _); exact SKp).
    pose proof CPR1 as ((HR1 & HL1 & _ & _ & _ & (HSYS1 & _ & _ & MI1 & _) & _)
                        & (_ & _ & _ & _ & _ & _ & _ & _ & HAN01 & HANT1 & _ & (HLT1 & HNDI1))).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
     
    apply (GzErrorNullU.zliftS_run_eq _ (fun hk => ZIface.sbind (if negb (gz_skip g1 =? 0)
                                          then GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1
                                          else ZIface.sret (0, g1)) (fun q => hd_zk (concat ps) r q hk))).
    { cbv beta. unfold hd_ik. rewrite (proj2 (Z.eqb_neq ri (-1)) RI). reflexivity. }
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    unfold gzv_msU.
    unfold GzRunFacts.gz_tick_end in *.
    apply (GzVprintfWalkUa2.gzv_skip_test_machineU rax sp gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7
             s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact P0 | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2
      | unfold gz_s64 in RSK; lia | |].
    -  
      intros SKN.
      replace (negb (gz_skip g1 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact SKN).
      assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)))
        by exact (SysCellsP.sys_cells_wf psegsUS AddrUS.d_fabsent m1 _ HSYS1).
      destruct Hself as (ks & Hks & HAs & HNs).
      apply (hd_callee_seq_k (fun hk => GzWrite_m.gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g1)
               (hd_zk (concat ps) r) (fun _ => 1) 1 1 (gz_blks g1) (HCR.zrel_pb g1 (gz_blks g1)) d1 st1
               (GzWriteS.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                  whandle (Z_to_bv 64 (AddrUS.f_gzvprintf + 140)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp a0 a1 a2 w3
                  s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 d1) PST).
      + exact (HRF.gz_runLd_of_runL 1 1 ZHooksD.G0 _ _ _ (hd_zero_runL g1 W1 SZ)).
      + intros _. lia.
      + intros a. apply hd_zk_lfr.
      + intros [rz g2] kept gh Ra SWg. destruct Ra as ((W2 & _ & _ & SZ2 & ES2 & _) & _).
        cbn [fst snd] in W2, SZ2, ES2.
        exact (hd_tot_of_runL _ _ _ _ _ gh (hd_zk_runL (concat ps) r rz g2 W2 ltac:(rewrite SZ2; exact SZ)
                 (ES2 RER) BO) SWg).
      + exact SW1.
      + destruct IH1 as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b Hb. destruct IH1 as (_ & INg & _). destruct (INg b Hb) as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HL1 Lk)).
      + exact HNDI1.
      + exact HLT1.
      + exact HAN01.
      + lia.
      +  
        assert (CPZ : cpre GzWriteDSU.GZZERO_DEPTH_U 15 m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrUS.f_gzvprintf + 140))
                        (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 lo B).
        { apply (HTL.vac_callee_preU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                   RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT STK T _ _ m1 m1 st1 d1 LB LBL1 ra
                   (Z_to_bv 64 (AddrUS.f_gzvprintf + 140)) sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 lo B p 0 ks).
          - apply Z.leb_le. vm_compute. reflexivity.
          - apply Z.leb_le. vm_compute. reflexivity.
          - lia.
          - exact CPR1.
          - rewrite unsigned_lit; [reflexivity | lia].
          - apply Z.eqb_eq. vm_compute. reflexivity.
          - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
          - lia.
          - lia.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI1.
          - exact ST1. }
        exact (HZERO (Z_to_bv 64 (AddrUS.f_gzvprintf + 140)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 a0
                 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LB LBL1 p g1 lo B Ha0
                 WH1 ltac:(lia) CPZ).
      +  
        intros [rz g2] es d2 st2 ms2 Ra EV NT ALC SC CF SW2 OK2 Q1H.
        destruct Ra as ((W2 & P2 & SF2 & SZ2 & ES2 & _ & RES) & PBK & HV2). cbn [fst snd] in *.
        destruct Q1H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2 & fc2 & m2
                         & LBL2 & EMS & CP2 & BK2 & LK2 & WH2).
        subst ms2.
        destruct (hd_ticks d1 d2 es 1 T ALC NT HAN01 HANT1 ltac:(lia)) as (AL1 & AL2).
        pose proof WH2 as (_ & REP2 & _).
        pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pd12 & pd22
                            & zr12 & zr22 & Hself2 & Hc2 & LP12 & LP22 & LZ12 & LZ22 & Hrg2 & _).
        pose proof Hrg2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RPB2).
        destruct (PBK PBG1 RH1) as (_ & _ & SUM2).
        unfold GzBoundS.gz_sum in SUM2.
        assert (HI2 : hd_inv (T - 1) m2 st2 d2 LBL2 g2 fc2).
        { apply (hd_step T (T - 1) m1 st1 d1 LBL1 g1 fc1 _ m2 st2 d2 LBL2 g2 fc2 P0 HI CP2 BK2 LK2 (fun a H => H) OK2 AL1
                   ltac:(lia) SC CF WH2 SF2).
          - intros b Hb.
            apply (GzErrCallSegU.gzerr_kept_fresh es (DState.d_alloc_n d1) (gz_blks g1) b HAN01);
              [lia | exact EV | exact (Permutation_in _ P2 Hb)].
          - lia.
          - intros _. unfold GzBoundS.gz_lowU. exact (proj1 RPB2). }
        lazymatch goal with
        | |- implM _ ?c ?s ?Q ?ms =>
            apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
        end.
        apply (GzVprintfWalkUa2.gzv_after_m1_machineU 140 148 sp gp tp t0' t1' t2' a0 a1 (Z_to_bv 64 rz) a1' a2' a3' a4'
                 a5' a6' a7' a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F2 fc2 m2 rz);
          [right; split; reflexivity | rewrite unsigned_lit_wrap; reflexivity | destruct RES as [(-> & _) | (-> & _)]; lia
          | |].
        * intros -> a1''.
          apply (GzErrorNullU.zliftS_run_eq _ (fun _ => ZIface.sret (gz_err g2, g2))); [reflexivity |].
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d2 st2 _ _)).
          apply implM_ret.
          exact (hd_exit672 (T - 1) (Z_to_bv 64 (AddrUS.f_gzvprintf + 140)) t0' t1' t2' a0 a1 (Z_to_bv 64 (-1)) a1'' a2' a3'
                   a4' a5' a6' a7' a2 w3 t3' t4' t5' t6' F2 fc2 m2 st2 d2 LBL2 g2 Ha0 P0 HI2).
        * intros RZ a1''.
          apply (GzErrorNullU.zliftS_run_eq _ (fun hk => ZIface.sbind (vacate_x hk g2)
                                                (fun x => hd_bodyk (concat ps) r x hk))).
          { cbv beta. unfold hd_zk. rewrite (proj2 (Z.eqb_neq rz (-1)) RZ). reflexivity. }
          exact (hd_vac (T - 1) (Z_to_bv 64 (AddrUS.f_gzvprintf + 140)) t0' t1' t2' (Z_to_bv 64 rz) a1'' a2' a3' a4' a5' a6'
                   a7' w3 t3' t4' t5' t6' F2 fc2 m2 st2 d2 LBL2 g2 ltac:(lia)
                   ltac:(lia) Ha0 P0 HI2 ltac:(rewrite SZ2; exact SZ) BO).
    -  
      intros a0' SK1.
      replace (negb (gz_skip g1 =? 0)) with false by (rewrite SK1; reflexivity).
      apply (GzErrorNullU.zliftS_run_eq _ (fun hk => ZIface.sbind (vacate_x hk g1)
                                            (fun x => hd_bodyk (concat ps) r x hk))); [reflexivity |].
      exact (hd_vac T rax u0 u1 u2 a0' c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1
               ltac:(lia) ltac:(lia) Ha0 P0 HI SZ BO).
  Qed.

   
  Lemma hd_init : forall T (u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 : word) F1 fc1 m1 st1 d1 LBL1 g1,
    22 <= T -> bv_unsigned a0 = p -> 0 < p -> hd_inv T m1 st1 d1 LBL1 g1 fc1 -> GzWrite_m.byte_list (concat ps) ->
    implM psegsUS (ZL (hd_ek (concat ps) r g1) d1) st1 PST
      (MS (mkR (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1
               c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
          F1 (ret_pc (Z_to_bv 64 (AddrUS.f_gzvprintf + 100))) fc1 None m1 (seg_rom psegsUS)).
  Proof.
    intros T u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LBL1 g1 LT Ha0 P0 HI BO.
    pose proof HI as (_ & ST1 & WH1 & _ & _ & _ & _ & _ & CPR1 & _ & _ & _ & _ & PB1 & _).
    pose proof WH1 as (MD1 & REP1 & HV1 & WI1 & IH1).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK T m1 st1 d1 LB LBL1 ra sp tp fc1 lo B p g1 D48 CPR1 REP1)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                        & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
    pose proof Hrg as (RH1 & _ & _ & _ & RSZ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RER & _ & _ & _ & PBG1).
    pose proof WI1 as (W1 & _).
    assert (SZW : gz_size g1 < 2^31).
    { destruct (Z.eq_dec (gz_size g1) 0) as [E | NE]; [lia |].
      destruct (hd_wok_next g1 W1 NE) as (WS & W2 & _). lia. }
    pose proof CPR1 as ((HR1 & HL1 & _ & _ & _ & (HSYS1 & _ & _ & MI1 & _) & _)
                        & (_ & _ & _ & _ & _ & _ & _ & _ & HAN01 & HANT1 & _ & (HLT1 & HNDI1))).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    apply (GzVprintfWalkUa2.gzv_after_error_machineU sp gp tp u0 u1 u2 a0 a1 c0 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7
             s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 p g1 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [exact Ha0 | exact P0 | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact RSZ | exact SZW | |].
    -  
      intros SZ0.
      unfold hd_ek. rewrite (proj2 (Z.eqb_eq _ _) SZ0).
      assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)))
        by exact (SysCellsP.sys_cells_wf psegsUS AddrUS.d_fabsent m1 _ HSYS1).
      destruct Hself as (ks & Hks & HAs & HNs).
      apply (hd_callee_seq_k (fun hk => GzWrite_m.gz_init_m hk (GzErrorS.gz_error_h hk) g1)
               (hd_ik (concat ps) r) (fun _ => 7) 7 7 (gz_blks g1) (HCR.irel g1) d1 st1
               (GzWriteS.gz_w_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                  whandle (Z_to_bv 64 (AddrUS.f_gzvprintf + 116)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp a0 a1 a2 w3
                  s4 s5 s6 s7 s8 s9 s10 s11 LB LBL1 lo B p m1 g1 d1) PST).
      + exact (HRF.gz_runLd_of_runL 7 7 ZHooksD.G0 _ _ _ (HCR.init_runL6 g1 W1 SZ0)).
      + intros _. lia.
      + intros a. apply hd_ik_lfr.
      + intros [ri g2] kept gh Ra SWg. destruct Ra as ((W2 & _ & _ & ES2) & RS2 & _).
        cbn [fst snd] in W2, ES2, RS2.
        exact (hd_tot_of_runL _ _ _ _ _ gh (hd_ik_runL (concat ps) r ri g2 W2
                 ltac:(destruct RS2 as [(RI & _) | (_ & NZ)]; [left; exact RI | right; exact NZ]) (ES2 RER) BO) SWg).
      + exact SW1.
      + destruct IH1 as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b Hb. destruct IH1 as (_ & INg & _). destruct (INg b Hb) as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HL1 Lk)).
      + exact HNDI1.
      + exact HLT1.
      + exact HAN01.
      + lia.
      +  
        assert (CPI : cpre GzWriteDSU.GZINIT_DEPTH_U GzWriteDS.GZINIT_TICKS_D m1 st1 d1 LB LBL1
                        (Z_to_bv 64 (AddrUS.f_gzvprintf + 116)) (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 lo B).
        { apply (HTL.vac_callee_preU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                   RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT STK T _ _ m1 m1 st1 d1 LB LBL1 ra
                   (Z_to_bv 64 (AddrUS.f_gzvprintf + 116)) sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc1 lo B p 0 ks).
          - apply Z.leb_le. vm_compute. reflexivity.
          - apply Z.leb_le. vm_compute. reflexivity.
          - change GzWriteDS.GZINIT_TICKS_D with 8. lia.
          - exact CPR1.
          - rewrite unsigned_lit; [reflexivity | lia].
          - apply Z.eqb_eq. vm_compute. reflexivity.
          - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
          - lia.
          - lia.
          - intros x _ _. reflexivity.
          - apply wmono_refl.
          - exact MI1.
          - exact ST1. }
        exact (HINIT (Z_to_bv 64 (AddrUS.f_gzvprintf + 116)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp u0 u1 u2 a0 a1 a0
                 c1 c2 c3 c4 c5 c6 c7 a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F1 fc1 m1 st1 d1 LB LBL1 p g1 lo B Ha0
                 PTR0 WH1 SZ0 CPI).
      +  
        intros [ri g2] es d2 st2 ms2 Ra EV NT ALC SC CF SW2 OK2 Q1H.
        destruct Ra as ((W2 & P2 & SF2 & ES2) & RS2 & SK2 & PO2 & HV2). cbn [fst snd] in *.
        destruct Q1H as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F2 & fc2 & m2
                         & LBL2 & EMS & CP2 & BK2 & LK2 & WH2).
        subst ms2.
        destruct (hd_ticks d1 d2 es 7 T ALC NT HAN01 HANT1 ltac:(lia)) as (AL1 & AL2).
        pose proof WH2 as (_ & REP2 & _).
        pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pd12 & pd22
                            & zr12 & zr22 & Hself2 & Hc2 & LP12 & LP22 & LZ12 & LZ22 & Hrg2 & _).
        pose proof Hrg2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RPB2).
        assert (HI2 : hd_inv (T - 7) m2 st2 d2 LBL2 g2 fc2).
        { apply (hd_step T (T - 7) m1 st1 d1 LBL1 g1 fc1 _ m2 st2 d2 LBL2 g2 fc2 P0 HI CP2 BK2 LK2 (fun a H => H) OK2 AL1
                   ltac:(lia) SC CF WH2 SF2).
          - intros b Hb.
            apply (GzErrCallSegU.gzerr_kept_fresh es (DState.d_alloc_n d1) (gz_blks g1) b HAN01);
              [lia | exact EV | exact (Permutation_in _ P2 Hb)].
          - rewrite SK2, PO2, HV2. exact PB1.
          - intros _. unfold GzBoundS.gz_lowU. exact (proj1 RPB2). }
        lazymatch goal with
        | |- implM _ ?c ?s ?Q ?ms =>
            apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
        end.
        apply (GzVprintfWalkUa2.gzv_after_m1_machineU 116 124 sp gp tp t0' t1' t2' a0 a1 (Z_to_bv 64 ri) a1' a2' a3' a4'
                 a5' a6' a7' a2 w3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F2 fc2 m2 ri);
          [left; split; reflexivity | rewrite unsigned_lit_wrap; reflexivity
          | destruct RS2 as [(-> & _) | (-> & _)]; lia | |].
        * intros -> a1''.
          apply (GzErrorNullU.zliftS_run_eq _ (fun _ => ZIface.sret (gz_err g2, g2))); [reflexivity |].
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d2 st2 _ _)).
          apply implM_ret.
          exact (hd_exit672 (T - 7) (Z_to_bv 64 (AddrUS.f_gzvprintf + 116)) t0' t1' t2' a0 a1 (Z_to_bv 64 (-1)) a1'' a2' a3'
                   a4' a5' a6' a7' a2 w3 t3' t4' t5' t6' F2 fc2 m2 st2 d2 LBL2 g2 Ha0 P0 HI2).
        * intros RI a1''.
          assert (SZ2 : gz_size g2 <> 0) by (destruct RS2 as [(E & _) | (_ & NZ)]; [exfalso; exact (RI E) | exact NZ]).
          exact (hd_zero (T - 7) ri (Z_to_bv 64 (AddrUS.f_gzvprintf + 116)) t0' t1' t2' (Z_to_bv 64 ri) a1'' a2' a3' a4' a5'
                   a6' a7' w3 t3' t4' t5' t6' F2 fc2 m2 st2 d2 LBL2 g2 ltac:(lia) RI Ha0 P0 HI2 SZ2 BO).
    -  
      intros a0' NZ1.
      apply (GzErrorNullU.zliftS_run_eq _ (hd_ik (concat ps) r (0, g1))).
      { cbv beta. unfold hd_ek. rewrite (proj2 (Z.eqb_neq _ _) NZ1). reflexivity. }
      exact (hd_zero T 0 (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) u0 u1 u2 a0' c1 c2 c3 c4 c5 c6 c7 w3 u3 u4 u5 u6 F1 fc1 m1
               st1 d1 LBL1 g1 ltac:(lia) ltac:(lia) Ha0 P0 HI NZ1 BO).
  Qed.

   
  Lemma hd_inv0 : forall (j : list byte) (m1 : mem),
    0 < p -> gz_mode g = GZ_WRITE -> gz_ahandle psegsUS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g ->
    gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX -> (0 < r -> GzBoundS.gz_lowU g) ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
    stk psegsUS m1 lo (bv_unsigned sp - 48) ->
    rw_cells psegsUS m1 (bv_unsigned sp - 48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    hd_inv GzVprintfSU.GZVPRINTF_TICKS_U m1 st d LBL g fc.
  Proof using CPRE0 FMT0 A65 AST VA0 SPVA VA64 VAX ARGS0 RHB SCF SCB RHH RXH PRH APX RPX RPC RCA TLC RHT BMI FDH FIH
              PRR SSPU.
    intros j m1 P0 MD AH PB LW MU WM MI1 ST1 FR1.
    pose proof AH as ((REP & _ & HWR) & IHL).
    destruct (HWR MD) as (HV0 & WI0).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B p g D48 CPRE0 REP)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof CPRE0 as ((HR0 & HL0 & _ & _ & _ & (_ & _ & _ & MI0 & _) & _)
                         & (HTPE0 & _ & HRA0 & _ & _ & _ & _ & _ & _ & HANT0 & _)).
    pose proof (hd_fp_push STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B p g m1 D48 P0 CPRE0 REP MU WM)
      as HA.
    assert (FPB : forall a, gzfp (Lof d LBL) p g a -> 0 <= a < ATOP).
    { intros a [Ha | (b' & k' & _ & _ & Hk' & Ha)]; [lia |].
      destruct (RHB st (LB ++ LBL) m k' HR0 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hk')))) as (K0 & K1 & K2). lia. }
    assert (WH0 : whandle m d LBL p g) by exact (conj MD (conj REP (conj HV0 (conj WI0 IHL)))).
    pose proof (HTL.tl_whandle_agree bmapS gz_defrep gz_infrep FDH FIH m m1 d LBL p g WH0 WM HA) as WH1.
     
    assert (STF : stk psegsUS m1 lo (bv_unsigned sp)).
    { apply (stk_merge psegsUS m1 lo (bv_unsigned sp - 48) (bv_unsigned sp) ST1); [| lia].
      pose proof (stk_of_rw_cells psegsUS m1 _ _ FR1) as S. cbn [cells_size csize Nat.add] in S.
      replace (bv_unsigned sp - 48 + Z.of_nat 48) with (bv_unsigned sp) in S by lia. exact S. }
    assert (QB : bv_unsigned sp - STK <= bv_unsigned sp - 48 <= bv_unsigned sp) by lia.
    pose proof (hd_frame_cpost STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 48) m1
                  (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d LBL) p g a) CPRE0 QB MU WM MI1 STF) as CP1.
    pose proof (hd_frame_cpost STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B (bv_unsigned sp - 48) m1
                  (fun _ => False) CPRE0 QB MU WM MI1 STF) as CPF.
    assert (CPR1 : cpre STK GzVprintfSU.GZVPRINTF_TICKS_U m1 st d LB LBL ra sp tp fc lo B).
    { apply (GzDpostSeqP.gz_call_pre_next psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S rclientS PRR RPC TLC STK GzVprintfSU.GZVPRINTF_TICKS_U STK GzVprintfSU.GZVPRINTF_TICKS_U
               m st d LB LBL ra ra sp tp fc lo B _ st d m1 LBL fc CPRE0 CPF (fun a H => False_ind _ H) (fun i _ H => H)).
      - lia.
      - exact HRA0.
      - reflexivity.
      - reflexivity.
      - lia.
      - exact HANT0. }
    pose proof CP1 as ((_ & _ & _ & HR1 & _ & RP1 & _) & _).
     
    assert (KEEP : forall a, 0 <= a < 2^64 -> rclientS (LB ++ LBL) (bv_unsigned sp) a ->
                     ~ gz_xsys AddrUS.d_fabsent sched_fp tp a -> ~ gzfp (Lof d LBL) p g a ->
                     m1 (Mem.wa a) = m (Mem.wa a) /\ ~ gzfp (Lof d LBL) p g a).
    { intros a Ha HC HX HE. split; [| exact HE].
      refine (proj1 (RPC (LB ++ LBL) (bv_unsigned sp) _ m m1 a RP1 Ha HC _)).
      intros [[H | H] | H]; [exact (HE H) | exact (HE H) | exact (HX H)]. }
     
    assert (FM1 : bytes_at psegsUS m1 A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb fmt)).
    { apply (hd_ro_keep m m1 A _ FMT0 MI0 MI1). intros i Hi.
      assert (IMG : AddrUS.img_lo <= 65536 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_printf_iface.STATIC_SPLIT
                                              <= AddrUS.seg2_lo)
        by (split; apply Z.leb_le; vm_compute; reflexivity).
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb in Hi. rewrite length_map in Hi.
      unfold Prelim.zlength in AST.
      rewrite DUSImg.p_ro_addr. unfold Mem.wa. rewrite unsigned_lit by lia.
      apply andb_true_intro. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
     
    assert (VAA1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area m1 VA slots).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.F_pop_arg.va_area in VA0 |- *.
      apply (hd_bytes_keep m m1 VA _ VA0). intros i Hi.
      rewrite u64s_length in Hi.
      unfold Prelim.zlength in VA64, VAX.
      assert (HC : rclientS (LB ++ LBL) (bv_unsigned sp) (VA + Z.of_nat i)) by (apply RCA; lia).
      refine (proj1 (RPC (LB ++ LBL) (bv_unsigned sp) _ m m1 (VA + Z.of_nat i) RP1 ltac:(lia) HC _)).
      intros [[H | H] | H].
      - pose proof (FPB _ H). lia.
      - pose proof (FPB _ H). lia.
      - exact (VAX (VA + Z.of_nat i) ltac:(lia) H). }
    refine (conj (ex_intro _ j FR1) (conj ST1 (conj WH1 (conj CP1 (conj (hd_bkeep_refl d LBL _)
             (conj (hd_lkeep_refl d LBL) (conj eq_refl (conj eq_refl (conj CPR1 (conj FM1 (conj VAA1 (conj _ (conj _
             (conj PB (conj LW (conj _ (Z.le_refl _))))))))))))))))).
    - apply (hd_args_munch5 m m1 (Lof d LBL) (Lof d LBL) p g g (LB ++ LBL) sp tp slots args);
        [intros z Hz; exact Hz | | exact ARGS0].
      pose proof (DrvAgree.magree_of_munch psegsUS _ _ _ MU WM) as MAG.
      intros z Hz Hloc _.
      assert (O : outside [(bv_unsigned sp - 48, bv_unsigned sp)] z) by (split; [lia | exact I]).
      exact (proj1 (MAG z Hz O)).
    - exact (SSPU st (LB ++ LBL) m1 HR1).
    - intros a Ha. left. exact Ha.
  Qed.

   
  Lemma hd_entry : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    bv_unsigned a0 = p -> 0 < p -> gz_mode g = GZ_WRITE -> (gz_err g = 0 \/ gz_again g <> 0) ->
    gz_ahandle psegsUS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g ->
    gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX -> (0 < r -> GzBoundS.gz_lowU g) ->
    GzWrite_m.byte_list (concat ps) ->
    implM psegsUS (ZL (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None)
                                  (fun g1 => hd_ek (concat ps) r g1 hk)) d) st PST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gzvprintf) fc None m (seg_rom psegsUS)).
  Proof.
    intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Ha0 P0 MD EA AH PB LW BO.
    pose proof AH as ((REP & _ & HWR) & IHL).
    destruct (HWR MD) as (HV0 & WI0).
    pose proof WI0 as (WW0 & _).
    assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
    destruct (hd_geom STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B p g D48 CPRE0 REP)
      as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _ & _ & _ & Hap).
    pose proof Hrg as (_ & _ & RMD & _ & _ & _ & _ & _ & _ & RAG & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
    pose proof CPRE0 as ((HR0 & HL0 & _ & _ & _ & (HSYS0 & HSTK0 & _ & MI0 & _) & _)
                         & (HTPE0 & _ & _ & _ & _ & _ & _ & _ & HAN00 & HANT0 & _)).
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
    pose proof PTR0 as PTR. pose proof PTR0 as (_ & P8).
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsUS c s Q (fun ms1 => implM psegsUS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    apply (GzVprintfWalkUa2.gzv_to_error_machineU ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo);
      [exact Ha0 | exact P0 | exact P8 | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact RMD
      | exact RER | exact RAG | exact HSTK0 | lia | lia | lia | exact SP16 | left; lia | exact MI0 | exact MD | exact EA |].
    intros a3' a4' j m1 MU WM MI1 ST1 FR1 HC1.
    pose proof (hd_inv0 j m1 P0 MD AH PB LW MU WM MI1 ST1 FR1) as HI0.
    pose proof HI0 as (_ & _ & WH1 & _ & _ & _ & _ & _ & CPR1 & _).
    pose proof CPR1 as ((HR1 & HL1 & _ & _ & _ & (HSYS1 & _ & _ & _ & _) & _) & _).
    destruct Hself as (ks & Hks & HAs & HNs).
     
    assert (CPE : cpre GzWriteDSU.GZERROR_DEPTH_U GzOpenS.GZERROR_TICKS m1 st d LB LBL
                    (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B).
    { apply (HTL.vac_callee_preU RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
               RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT STK GzVprintfSU.GZVPRINTF_TICKS_U _ _ m m1 st d LB LBL ra
               (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc lo B p 0 ks).
      - apply Z.leb_le. vm_compute. reflexivity.
      - apply Z.leb_le. vm_compute. reflexivity.
      - apply Z.leb_le. vm_compute. reflexivity.
      - exact CPRE0.
      - rewrite unsigned_lit; [reflexivity | lia].
      - apply Z.eqb_eq. vm_compute. reflexivity.
      - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
      - lia.
      - lia.
      - intros x Hx _. apply MU. split; [exact Hx | exact I].
      - exact WM.
      - exact MI1.
      - exact ST1. }
    assert (SW1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)))
      by exact (SysCellsP.sys_cells_wf psegsUS AddrUS.d_fabsent m1 _ HSYS1).
    eapply (@GzErrCallSegU.gz_error_call_segU_next rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
              prelro0S bmapS rclientS str_out gz_defrep gz_infrep GzWriteDSU.GZERROR_DEPTH_U RPC RCA BMI LOOKUP
              HGERR _ (fun g1 hk => hd_ek (concat ps) r g1 hk) Z_OK None (7 + (1 + (1 + 2))) (7 + (1 + (1 + 2)))
              (fun g1 => gz_blks g1) (fun _ _ _ => True) 48 m1 st d LB LBL
              (Z_to_bv 64 (AddrUS.f_gzvprintf + 100)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0 t1 t2 a0 a1 a0
              (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5 a6 a7 a2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B
              (bv_unsigned sp) p g [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] _ CPE).
    - rewrite unsigned_lit; [reflexivity | lia].
    - exact FR1.
    - reflexivity.
    - intros a Ha. split.
      + unfold GzOpenS.gz_error_x. intros [H | [H | (b' & _ & (b'' & k' & _ & Lk' & Hk'))]]; [lia | lia |].
        destruct (RHB st (LB ++ LBL) m1 k' HR1 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Lk')))) as (K0 & K1 & K2).
        lia.
      + exact (GzErrCallSegU.frame_not_xsys RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S SCB
                 STK GzVprintfSU.GZVPRINTF_TICKS_U 48 m1 st d LB LBL ra sp tp fc lo B D48 CPR1 a ltac:(lia)).
    - exact Ha0.
    - exact PTR.
    - vm_compute. reflexivity.
    - unfold gz_s32, Z_OK. lia.
    - rewrite unsigned_lit; [reflexivity | lia].
    - destruct WW0 as (_ & _ & _ & HPO). exact HPO.
    - pose proof WH1 as (_ & REP1 & _). exact REP1.
    - destruct IHL as (NDh & INh & IDh). split; [exact NDh |]. split; [| exact IDh].
      intros b Hb. destruct (INh b Hb) as (k & Lk & Ik). exists k. split; [exact Lk | apply in_or_app; right; exact Ik].
    - destruct WW0 as (_ & HX & _). exact HX.
    - exact SW1.
    - intros g1 kept (_ & alloc & EG).
      assert (E0 : gz_err g1 = 0) by (rewrite EG; reflexivity).
      rewrite EG. apply hd_ek_runL; [exact (HVW.vw_error_m_wokw g _ _ alloc WW0) | | exact BO].
      rewrite <- EG. unfold gz_s32. rewrite E0. lia.
    - intros g1. apply hd_ek_lfr.
    -  
      intros g1 d1 st1 m2 LBL1 F1 fc1 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 (alloc & EG) _ CP BK LK LKE REP2 IH2
        FR2 SC CF ALC SYS ERR OK FB.
      pose proof CP as ((_ & _ & _ & HR2 & LR2 & _) & _).
      assert (GM1 : gz_mode g1 = gz_mode g) by (rewrite EG; reflexivity).
      assert (GH1 : gz_have g1 = gz_have g) by (rewrite EG; reflexivity).
      assert (GI1 : gz_in g1 = gz_in g) by (rewrite EG; reflexivity).
      assert (GS1 : gz_size g1 = gz_size g) by (rewrite EG; reflexivity).
      assert (GN1 : gz_next_in g1 = gz_next_in g) by (rewrite EG; reflexivity).
      assert (SF1 : gz_self g1 = gz_self g) by (rewrite EG; reflexivity).
      assert (PB1 : gz_pos g1 + gz_skip g1 + gz_have g1 + r <= GZ_OFF_MAX) by (rewrite EG; exact PB).
      assert (WW1 : GzWriteRun.gz_wokw g1) by (rewrite EG; exact (HVW.vw_error_m_wokw g _ _ alloc WW0)).
       
      assert (WH2 : whandle m2 d1 LBL1 p g1).
      { split; [rewrite GM1; exact MD |]. split; [exact REP2 |]. split; [rewrite GH1; exact HV0 |].
        split; [| exact IH2]. split; [exact WW1 |]. intros SZ1. rewrite GS1 in SZ1.
        destruct WH1 as (_ & _ & _ & (_ & H136) & _).
        destruct (H136 SZ1) as (b & s & k & Hin & Hk & C1).
        exists b, s, k. split; [rewrite GI1; exact Hin |]. split.
        - assert (Lk0 : ZHooksD.blk_lookup b (DState.d_blocks d) = Some (blk_id k, blk_size k))
            by exact (LOOKUP _ _ _ _ HL1 Hk).
          assert (NF : gz_msg_freed g <> Some b).
          { intros Hf. pose proof IHL as (NDg & _). apply NoDup_ListNoDup in NDg.
            unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|b0 sm0] eqn:Em; [discriminate Hf |].
            destruct (gz_err g =? Z_MEM_ERROR); [discriminate Hf |]. injection Hf as Eb. subst b0.
            unfold gz_blks in NDg. rewrite Hin, Em in NDg. cbn [app] in NDg.
            apply NoDup_cons_iff in NDg as [_ NDg]. apply NoDup_cons_iff in NDg as [_ NDg].
            apply NoDup_cons_iff in NDg as [NI _]. apply NI. apply in_or_app. right. left. reflexivity. }
          pose proof (LKE b _ Lk0 NF) as Lk1.
          pose proof (LK b _ k Lk0 Lk1 Hk) as Ik1.
          assert (NDI1 : List.NoDup (map blk_id LBL1)).
          { pose proof (RND st1 _ m2 HR2) as NDI. rewrite map_app in NDI. exact (List.NoDup_app_remove_l _ _ NDI). }
          apply (BMK (DState.d_blocks d) LBL (DState.d_blocks d1) LBL1 b k HL1 LR2 NDI1 Hk); [| exact Ik1].
          rewrite Lk1, Lk0. reflexivity.
        - rewrite GN1.
          apply (GzErrorNullU.keep_blk RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS APX RPB st LB LBL
                   (Z_to_bv 64 (bv_unsigned sp - 48)) tp _ lo m1 st1 d1 m2 LBL1 fc1 B (p + 136) _ CP HR1 HTPE0);
            [| exact C1].
          intros a Ha. cbn [cells_size csize c8] in Ha. split.
          + exists ks. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks) | lia].
          + unfold GzOpenS.gz_error_x. intros [H | [H | (b' & Hf & (b'' & k' & Hb'' & Lk' & Hk'))]]; [lia | lia |].
            destruct Hb'' as [Eb | []]. subst b''.
            assert (Hown : In b' (gz_owned g)).
            { unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|b0 sm0] eqn:Em; [discriminate Hf |].
              destruct (gz_err g =? Z_MEM_ERROR); [discriminate Hf |]. injection Hf as <-.
              exact (in_owned_msg g b0 sm0 Em). }
            pose proof (Hap b' k' Hown Lk') as AP. lia. }
       
      assert (XI : forall a, GzOpenS.gz_error_x (Lof d LBL) p g a -> gzfp (Lof d LBL) p g a).
      { intros a HX. unfold GzOpenS.gz_error_x in HX.
        destruct HX as [H | [H | (b & Hf & (b' & k' & Hb' & Lk' & Hk'))]]; [left; lia | left; lia |].
        destruct Hb' as [Eb | []]. subst b'.
        assert (Hown : In b (gz_owned g)).
        { unfold gz_msg_freed in Hf. destruct (gz_msg g) as [|b0 sm0] eqn:Em; [discriminate Hf |].
          destruct (gz_err g =? Z_MEM_ERROR); [discriminate Hf |]. injection Hf as <-.
          exact (in_owned_msg g b0 sm0 Em). }
        right. exists b, k'. split; [exact (GzMsgRoKitP.gz_msg_freed_in_blks g b Hf) |].
        split; [| split; [exact Lk' | exact Hk']].
        intros Es. pose proof IHL as (NDh & _). apply NoDup_ListNoDup in NDh.
        change (gz_blks g) with (gz_self g :: gz_owned g) in NDh.
        apply NoDup_cons_iff in NDh as [NI _]. apply NI. rewrite <- Es. exact Hown. }
      pose proof REP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st02 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & pd12 & pd22
                          & zr12 & zr22 & Hself2 & Hc2 & LP12 & LP22 & LZ12 & LZ22 & Hrg2 & _).
      pose proof Hrg2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RPB2).
      assert (TE : 22 <= GzVprintfSU.GZVPRINTF_TICKS_U - GzOpenS.GZERROR_TICKS)
        by (apply Z.leb_le; vm_compute; reflexivity).
      assert (HI1 : hd_inv (GzVprintfSU.GZVPRINTF_TICKS_U - GzOpenS.GZERROR_TICKS) m2 st1 d1 LBL1 g1 fc1).
      { apply (hd_step GzVprintfSU.GZVPRINTF_TICKS_U (GzVprintfSU.GZVPRINTF_TICKS_U - GzOpenS.GZERROR_TICKS) m1 st d LBL
                 g fc _ m2 st1 d1 LBL1 g1 fc1 P0 HI0 CP BK LK XI OK (proj1 ALC) ltac:(lia) SC CF WH2 SF1 FB PB1).
        intros _. unfold GzBoundS.gz_lowU. exact (proj1 RPB2). }
      exact (hd_init (GzVprintfSU.GZVPRINTF_TICKS_U - GzOpenS.GZERROR_TICKS) u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 s3 u3 u4 u5 u6
               F1 fc1 m2 st1 d1 LBL1 g1 TE Ha0 P0 HI1 BO).
  Qed.

   
  Lemma hd_main : forall (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    bv_unsigned a0 = p -> 0 < p -> gz_ahandle psegsUS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g ->
    gz_pos g + gz_skip g + gz_have g + r <= GZ_OFF_MAX -> (gz_mode g = GZ_WRITE -> 0 < r -> GzBoundS.gz_lowU g) ->
    GzWrite_m.byte_list (concat ps) ->
    implM psegsUS (ZL (fun hk => gzvprintf_x hk g (concat ps) r) d) st PST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_gzvprintf) fc None m (seg_rom psegsUS)).
  Proof.
    intros t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Ha0 P0 AH PB LOW BO.
    destruct (negb (gz_mode g =? GZ_WRITE) || (negb (gz_err g =? Z_OK) && (gz_again g =? 0))) eqn:REF.
    -  
      apply (GzErrorNullU.zliftS_run_eq _ (fun _ => ZIface.sret (Z_STREAM_ERROR, g))).
      { cbv beta. unfold gzvprintf_x. rewrite REF. reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d st _ _)).
      apply implM_ret.
      pose proof AH as ((REP & Hrd & Hwr) & IHL).
      assert (D48 : 48 <= STK) by (apply Z.leb_le; vm_compute; reflexivity).
      destruct (hd_geom STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B p g D48 CPRE0 REP)
        as (PA & HAT & SPB & LO0 & LO48 & ALO & LOD & SP16).
      pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & _).
      pose proof Hrg as (_ & _ & RMD & _ & _ & _ & _ & _ & _ & RAG & _ & _ & _ & _ & _ & _ & _ & _ & RER & _).
      pose proof CPRE0 as ((HR0 & HL0 & _ & _ & _ & (_ & HSTK0 & _ & MI0 & _) & _) & _).
      pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2^64) in SPR.
      pose proof PTR0 as (_ & P8).
      apply (GzVprintfWalkUa.gzv_refuse_machineU ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
               s9 s10 s11 t3 t4 t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 lo);
        [exact Ha0 | exact P0 | exact P8 | lia | exact Hc | exact LP1 | exact LP2 | exact LZ1 | exact LZ2
        | exact RMD | exact RER | exact RAG | exact HSTK0 | lia | lia | lia | exact SP16 | left; lia | exact MI0 | |].
      + apply orb_true_iff in REF. destruct REF as [RM | RE].
        * left. intros E. rewrite E, Z.eqb_refl in RM. cbn in RM. discriminate RM.
        * right. apply andb_true_iff in RE as (RE1 & RE2). apply negb_true_iff, Z.eqb_neq in RE1.
          apply Z.eqb_eq in RE2. split; [exact RE1 | exact RE2].
      + intros a3' a4' m' MU WM MI' STK'.
        pose proof (hd_fp_push STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B p g m' D48 P0 CPRE0 REP MU
                      WM) as HA.
        unfold GzVprintfSU.gzv_postU.
        exists t0, t1, t2, a1, a2, a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
        split; [reflexivity |].
        split; [exact (hd_frame_cpost STK GzVprintfSU.GZVPRINTF_TICKS_U m st d LB LBL ra sp tp fc lo B
                         (bv_unsigned sp - 48) m' _ CPRE0 ltac:(lia) MU WM MI' STK') |].
        split; [apply hd_bkeep_refl |]. split; [apply hd_lkeep_refl |].
        split; [| exact IHL].
        split; [exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' _ _ p g FDH FIH REP WM (fun _ _ => eq_refl) HA) |].
        split.
        * intros E. exact (RHF m m' _ _ p g (Hrd E) WM (fun _ _ => eq_refl) HA).
        * intros E. destruct (Hwr E) as (H0 & Hw). split; [exact H0 |].
          apply (HTL.tl_whinv_agree m m' _ p g Hw WM). intros a Ha. apply HA. left. exact Ha.
    -  
      apply orb_false_iff in REF. destruct REF as (RM & RE).
      apply negb_false_iff, Z.eqb_eq in RM.
      assert (EA : gz_err g = 0 \/ gz_again g <> 0).
      { apply andb_false_iff in RE. destruct RE as [RE | RE].
        - left. apply negb_false_iff, Z.eqb_eq in RE. exact RE.
        - right. apply Z.eqb_neq in RE. exact RE. }
      apply (GzErrorNullU.zliftS_run_eq _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_OK None)
                                              (fun g1 => hd_ek (concat ps) r g1 hk))).
      { cbv beta. rewrite hd_split; [reflexivity |]. rewrite (proj2 (Z.eqb_eq _ _) RM). cbn [negb orb].
        destruct EA as [E | E]; [rewrite E; reflexivity |].
        rewrite (proj2 (Z.eqb_neq _ _) E). apply andb_false_r. }
      exact (hd_entry t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Ha0 P0 RM EA AH PB (LOW RM) BO).
  Qed.
  End HeadEntry.

  Theorem gzv_head_okU : gzv_head_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S
                           rclientS gz_defrep gz_infrep gz_rhinv.
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB
      LBL p g lo B A VA fmt slots args ps r canary PRE KK.
    destruct PRE as (Ha0 & P0 & PTR & Ea1 & Ea2 & AH & CPR & FMT & FB & P1 & A65 & AST & FROM & FNF & VAA & SPVA & VA64
                     & VAX & ARG & PP & PB & STAR & NOG & SSP & STR & LOW).
    pose proof (HPB fmt args ps r PP FB (hd_args_bytes _ _ _ _ _ _ _ _ _ ARG)) as BO.
    exact (hd_main ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m st d LB LBL p g lo B A VA fmt slots args r canary
             a0 a1 a2 ps fc CPR FMT A65 AST VAA SPVA VA64 VAX ARG PTR KK t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F Ha0 P0 AH PB
             LOW BO).
  Qed.
End GzVprintfHeadU.
