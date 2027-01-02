(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzReadM GzReadRun GzRdOpsM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzReadP GzDpostSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzOpenSU GzHandleSU RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP GzWalkKitFrameP GzUngetcInvP GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzMsgRoKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzRunFacts GzPathS GzWriteRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzReadSkipW SysCellsP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRclientLaws GzDpostNarrowP GzLoopAccP GzBmapLawsP GzLkeepSeqP
  GzFpKeepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module GKF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitFrameP.
Module GLS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzLiftSeqP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).



Lemma ue_error_none_ghost : forall (d : DS) (g : gzst) (err : Z) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err None (ZHooksS.gs0 d) = Prog.MRet (a, gh') ->
  ZHooksS.gs_sys gh' = ZHooksS.gs_sys (ZHooksS.gs0 d) /\ ZHooksS.gs_tick gh' = ZHooksS.gs_tick (ZHooksS.gs0 d)
  /\ a = gz_error_m g err None None.
Proof.
  intros d g err a gh' E. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; cbn in E; injection E as Ea Eg; subst a gh';
    (split; [reflexivity| split; reflexivity]).
Qed.

 
Lemma ue_error_none_errno : forall (d : DS) (g : gzst) (err : Z) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err None (ZHooksS.gs0 d) = Prog.MRet (a, gh') ->
  ZHooksS.gs_errno gh' = ZHooksS.gs_errno (ZHooksS.gs0 d).
Proof.
  intros d g err a gh' E. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; cbn in E; injection E as Ea Eg; subst a gh'; reflexivity.
Qed.

 
Lemma ue_inv_error_none : forall g, GzUngetcInvP.INV g -> GzUngetcInvP.INV (gz_error_m g ZIface.Z_OK None None).
Proof.
  intros g (RH & RW & MO & CPY & EA & SZ0 & RNG).
  pose proof (GzReadReadW.rdl_INVW_error g ZIface.Z_OK None None (conj (conj RH MO) RW) ltac:(left; reflexivity))
    as ((RH' & MO') & RW').
  destruct RNG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18
                   & R19 & R20 & R21 & (B1 & B2 & B3 & B4) & PB).
  assert (ER : gz_s32 ZIface.Z_OK) by (unfold gz_s32, ZIface.Z_OK; lia).
  exact (conj RH' (conj RW' (conj MO' (conj CPY (conj EA (conj SZ0
           (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11
           (conj R12 (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj ER (conj R20 (conj R21
           (conj (conj B1 (conj I (conj B3 B4))) PB)))))))))))))))))))))))))))).
Qed.

Lemma ue_in_heap_app : forall (L : N -> option block) (g : gzst) (LB LBL : list block),
  gz_in_heap L g LBL -> gz_in_heap L g (LB ++ LBL).
Proof.
  intros L g LB LBL (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
  intros b Hb. destruct (HIN b Hb) as (k & Hk & Ik). exists k. split; [exact Hk| apply in_or_app; right; exact Ik].
Qed.

 
Lemma ue_errx_fp : forall (gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
  (gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
  (L : N -> option block) (m : mem) (p : Z) (g : gzst) (a : Z),
  gzrep DUSImg.psegsUS gz_defrep gz_infrep m L p g -> GzOpenS.gz_error_x L p g a -> gzfp L p g a.
Proof.
  intros gz_defrep gz_infrep L m p g a Hrep [Ha|[Ha|(b & HF & (b' & k & Hb' & Hk & Hr))]]; [left; lia| left; lia|].
  destruct Hb' as [<-|[]].
  destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & HS & _ & _ & _ & _ & _ & _ & _ & _ & _ & HAP).
  unfold gz_msg_freed in HF. destruct (gz_msg g) as [|b0 s0] eqn:EM; [discriminate HF|].
  destruct (gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as <-.
  pose proof (in_owned_msg g b0 s0 EM) as HO.
  right. exists b0, k. split; [change (gz_blks g) with (gz_self g :: gz_owned g); right; exact HO|].
  split; [exact (owned_not_self L g p b0 HAP HS HO)|]. split; [exact Hk| exact Hr].
Qed.

 
Lemma ue_fp_in_blks : forall (gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
  (gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
  (m : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block) (a : Z),
  gzrep DUSImg.psegsUS gz_defrep gz_infrep m L p g -> gz_in_heap L g LBs -> gzfp L p g a ->
  exists k, In k LBs /\ blk_addr k <= a < blk_addr k + blk_size k.
Proof.
  intros gz_defrep gz_infrep m L p g LBs a Hrep (_ & HIN & _) [Ha|(b & k & Hb & _ & Hk & Hr)].
  - destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & HA & HN) & _).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & Hk1 & HI).
    rewrite Hk in Hk1. injection Hk1 as <-. exists k. split; [exact HI| lia].
  - destruct (HIN b Hb) as (k1 & Hk1 & HI). rewrite Hk in Hk1. injection Hk1 as <-. exists k. split; [exact HI| exact Hr].
Qed.

 
Lemma ue_msg_len : Z.of_nat (length GzRdOpsM.msg_ungetc_room) = 30.
Proof. vm_compute. reflexivity. Qed.
Lemma ue_msg_lit : RoLitU.GzMsg.ungetc_room = GzRdOpsM.msg_ungetc_room.
Proof. vm_compute. reflexivity. Qed.
Lemma ue_msg_pos : 0 < AddrUS.a_gzungetc_1 < 2 ^ 47.
Proof. split; [apply Z.ltb_lt| apply Z.ltb_lt]; vm_compute; reflexivity. Qed.

 
Lemma ue_lookup_lt : forall (bl : list (N * (bptr * Z))) (n : Z) (x : N) (e : bptr * Z),
  Forall (fun y => Z.of_N (fst y) < n) bl -> ZHooksD.blk_lookup x bl = Some e -> Z.of_N x < n.
Proof.
  intros bl n x e FA. induction FA as [|[y f] bl F0 FA IH]; intros L; [discriminate L|].
  cbn [ZHooksD.blk_lookup] in L. destruct (N.eqb_spec y x) as [<-|NE]; [cbn [fst] in F0; exact F0| exact (IH L)].
Qed.

Section UeHelp.
  Context {rc : runConstT}.

   
  Lemma ue_fp_below : forall (RHEAP : PState -> list block -> mem -> Prop) (RB : @GC.GZ_RHEAP_BELOW rc RHEAP)
    (gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop)
    (gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop)
    (st : PState) (LB : list block) (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (a : Z),
    RHEAP st LB m -> gzrep DUSImg.psegsUS gz_defrep gz_infrep m' L p g -> gz_in_heap L g LB ->
    gzfp L p g a -> 0 <= a < ATOP /\ 0 <= p /\ p + 248 <= ATOP.
  Proof.
    intros RHEAP RB gz_defrep gz_infrep st LB m m' L p g a HR Hrep (_ & HIN & _) HF.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & HA & HN) & _).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & Hk1 & HI1).
    rewrite Hk in Hk1. injection Hk1 as <-. destruct (RB st LB m k HR HI1) as (B0 & B1 & B2).
    destruct HF as [Ha|(b & k2 & Hb & _ & Hk2 & Hr)]; [lia|].
    destruct (HIN b Hb) as (k3 & Hk3 & HI3). rewrite Hk2 in Hk3. injection Hk3 as <-.
    destruct (RB st LB m k2 HR HI3) as (C0 & C1 & C2). lia.
  Qed.
End UeHelp.

#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.

 
Section UeMachU.

  

  Lemma ue_room_call_machineU : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                        t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s0 = p -> gz_mode g = GZ_READ ->
    rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_err g = 0 \/ gz_err g = -5 ->
    (forall a1' a2' : word, a1' = Z_to_bv 64 (-3) -> a2' = Z_to_bv 64 AddrUS.a_gzungetc_1 ->
       evt DUSImg.psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) sp gp tp t0 t1 t2 s0 s1 s0 a1' a2' a3 a4 a5 a6
                                     a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom DUSImg.psegsUS))) ->
    evt DUSImg.psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                                  t5 t6)
                         F (Z_to_bv 64 (AddrUS.f_gzungetc + 200)) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until P. intros Hs0 Hmode Hc L1 L2 L3 L4 HE HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es0 : s0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es0.
    destruct HE as [HE|HE]; rewrite HE in Hc.
    - zstep. zstep. brc.
      do 5 zstep.
      rewrite <- Es0. eapply HP; reflexivity.
    - zstep. zstep. brc. zstep. zstep. brc.
      do 5 zstep.
      rewrite <- Es0. eapply HP; reflexivity.
  Qed.

   
  Lemma ue_room_ret_machineU : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                       t3 t4 t5 t6 : word)
      (ra0 sv0 sv1 sv2 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (P : machine_state -> Prop),
    stk DUSImg.psegsUS m lo (q - 32) -> rw_cells DUSImg.psegsUS m (q - 32) [C8 sv2; C8 sv1; C8 sv0; C8 ra0] ->
    lo <= q - 32 -> 0 <= q < 2^64 -> mem_inv DUSImg.psegsUS m ->
    (forall (m' : mem) (a0' : word),
       munch [(q - 32, q)] m m' -> Frame.wmono DUSImg.psegsUS m m' -> mem_inv DUSImg.psegsUS m' ->
       stk DUSImg.psegsUS m' lo q -> a0' = Z_to_bv 64 (-1) ->
       P (MS (mkR ra0 (Z_to_bv 64 q) gp tp t0 t1 t2 sv0 sv1 a0' a1 a2 a3 a4 a5 a6 a7 sv2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
                  t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom DUSImg.psegsUS))) ->
    evt DUSImg.psegsUS P (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1))
                                  s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                         F (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until P. intros ST FR LOq Q64 MI HP.
    pose proof (munch_refl [(q - 32, q)] m) as MU.
    pose proof (wmono_refl DUSImg.psegsUS m) as WM.
    do 7 zstep. release_frame FR ST q. zstep.
    apply evt_done. replace (q - 32 + 32) with q by lia.
    eapply HP; [exact MU| exact WM| exact MI| exact ST| reflexivity].
  Qed.

  

  Lemma ue_again_call_machineU : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
    bv_unsigned s0 = p -> gz_mode g = GZ_READ ->
    rw_cells DUSImg.psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    -2^31 <= gz_again g < 2^31 -> gz_again g <> 0 ->
    (forall a1' a2' : word, a1' = Z_to_bv 64 0 -> a2' = Z_to_bv 64 0 ->
       evt DUSImg.psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) sp gp tp t0 t1 t2 s0 s1 s0 a1' a2' a3 a4 a5 a6
                                     a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                            F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom DUSImg.psegsUS))) ->
    evt DUSImg.psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                                  t5 t6)
                         F (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc None m (seg_rom DUSImg.psegsUS)).
  Proof.
    intros until P. intros Hs0 Hmode Hc L1 L2 L3 L4 HA HA0 HP.
    assert (Hrd : gz_rd g = true) by (unfold gz_rd; rewrite Hmode; reflexivity).
    unfold gz_cells, c4, c8, pick, gz_next_live in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
    assert (Es0 : s0 = Z_to_bv 64 p) by (subst p; symmetry; apply Z_to_bv_bv_unsigned). rewrite Es0.
    zstep. rewrite (sx32_small (gz_again g)) by lia. zstep. br_f K1.
    zstep. zstep. zstep. zstep.
    rewrite <- Es0. eapply HP; reflexivity.
  Qed.
End UeMachU.

Section GzUngetcErrU.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (GZERROR_STACK_S GZUNGETC_DEPTH_S GZUNGETC_TICKS_W : Z).
  Hypothesis GZERROR_STACK_NN : 0 <= GZERROR_STACK_S.

   
  Hypothesis ERRD : @GzOpenSU.gz_error_spec_sU_stmtD rc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                      rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep
                      GZERROR_STACK_S.
   
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc DUSImg.psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc DUSImg.psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME DUSImg.psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc DUSImg.psegsUS prelro0S.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT DUSImg.psegsUS rpresS rclientS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
   
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS DUSImg.psegsUS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS DUSImg.psegsUS SYS_B RHEAP RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc DUSImg.psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME DUSImg.psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME DUSImg.psegsUS gz_infrep.
   
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (k : block) (a : Z),
    RHEAP st LB m -> In k LB -> blk_addr k <= a < blk_addr k + blk_size k ->
    Mem.ro_addr DUSImg.psegsUS (Z_to_bv 64 a) = false.
   
  Hypothesis GZ_RPRES_NONCLIENT : GzRclientLaws.GZ_RPRES_NONCLIENT rpresS rclientS.
  Hypothesis GZ_RCLIENT_HEAP : GzRclientLaws.GZ_RCLIENT_HEAP RHEAP rclientS.
  Hypothesis BKEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.

   
  Definition ue_file_ok (g : gzst) (d : DS) : Prop :=
    (SysState.desc_of (DslZlibS.zt_sys (DState.d_t d)) (gz_fd g) <> None ->
     SysState.s_size (DslZlibS.zt_sys (DState.d_t d)) <= GzReadM.GZ_RD_FILE_MAX)
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).

  

  Definition ug_post (p : Z) (g : gzst) (d : DS) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo B : Z)
      : (Z * gzst) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in
      exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32)
             (m' : mem) (LBL' : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (GzReadP.wz (fst res)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7
                      s8 s9 s10 s11 t3' t4' t5' t6')
                 F' (ret_pc ra) fc' None m' (seg_rom DUSImg.psegsUS)
        /\ GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL
             (fun a => gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) lo m st' d' m' LBL' fc' B
        /\ GC.gz_lkeep bmapS d d' LBL LBL'
        /\ ((GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m' (bmapS (DState.d_blocks d') LBL') p (snd res)
             /\ GzReadM.gz_rhinv (snd res) /\ GzReadRun.gz_rdW (snd res)
             /\ (gz_how (snd res) = COPY -> gz_avail_in (snd res) = 0))
            /\ (gz_size (snd res) = 0 -> gz_how (snd res) = LOOK /\ gz_again (snd res) = 0)).

   
  Lemma ungetc_room_errU : forall (ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) (st : PState) (d : DS)
                                  (LB LBL : list block) (p c q lo B : Z) (g : gzst),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m0 st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m0 m -> Frame.wmono DUSImg.psegsUS m0 m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d) LBL) p g ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzUngetcInvP.INV g -> GzBoundS.gz_bndU g -> ue_file_ok g d ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d + 1 < 2 ^ 31 ->
    gz_have g = 2 * gz_size g -> 0 < gz_size g -> (gz_err g = 0 \/ gz_err g = -5) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
                                 (fun g4 => ZIface.sret (-1, g4))) d) st
      (ug_post p g d LB LBL m0 ra (Z_to_bv 64 q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gzungetc + 200)) fc None m (seg_rom DUSImg.psegsUS)).
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW
    GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS
    GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO.
    intros ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 m st d
      LB LBL p c q lo B g PRE MU WM MI FR ST HPTR REP0 REP HEAP HINV BND FOK DST TKB HHV HSZ HERR.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m0 m) by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m0 st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m0 st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    assert (PIN : gzfp (bmapS (DState.d_blocks d) LBL) p g p) by (left; lia).
    pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st (LB ++ LBL) m0 m (bmapS (DState.d_blocks d) LBL)
                  p g p HR REP HEAP PIN) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RH as (MODE & _).
    pose proof FOK as (_ & SWd).
    assert (HEAPL : gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL).
    { destruct HEAP as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
    assert (HPRE : GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
                     GzOpenS.GZERROR_TICKS m st d LB LBL (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) (Z_to_bv 64 (q - 32))
                     tp fc lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - exact GZERROR_STACK_NN.
      - lia.
      - exact PRE.
      - exact CP0.
      - intros a [].
      - reflexivity.
      - reflexivity.
      - lia.
      - unfold GzOpenS.GZERROR_TICKS. lia.
      - exact ST'.
      - vm_compute. reflexivity. }
    assert (FNX : forall a, q - 32 <= a < q -> ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
        (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W); [lia| exact PRE| rewrite UQ; lia]. }
     
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) (gz_blks g) MO
                  (Permutation_refl _)) as RLE.
     
    specialize (RLE ltac:(intros s Es b; injection Es as <-; pose proof (GzReadM.gz_rhinv_path g RH) as PC1;
      unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1;
      apply GzWriteRunPf.req_okT_of_bool; unfold gz_msg_size; rewrite ue_msg_len;
      apply andb_true_intro; split; apply Z.leb_le; clear - PC1; lia)).
    destruct (RLE (ZHooksS.gs0 d) SWd) as (gr & gh3 & es3 & E3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & alloc & EA3)).
    assert (UAM : bv_unsigned (Z_to_bv 64 AddrUS.a_gzungetc_1) = AddrUS.a_gzungetc_1)
      by (pose proof ue_msg_pos; rewrite unsigned_lit by lia; reflexivity).
    refine (GLS.gzl_seq raw_malloc raw_free DUSImg.psegsUS gzst (Z * gzst) ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
              (fun g4 _ => ZIface.sret (-1, g4)) d 1 1 0 0 (gz_blks g)
              (fun g2 kept => Permutation (gz_blks g2) kept
                              /\ exists alloc, g2 = gz_error_m g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc)
              (fun g2 => gz_blks g2) (fun _ _ _ => True) st _ _ _ SWd RLE _ _ _ _).
    - intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
    - intros g2. apply GzRunFacts.gz_lfr_ret.
    -  
      pose (Pc := fun ms' : machine_state =>
        ms' = MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                      (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 AddrUS.a_gzungetc_1) a3 a4 a5 a6 a7
                      (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom DUSImg.psegsUS)).
      apply (implM_evt DUSImg.psegsUS _ st _ Pc).
      + destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & L3 & L4 & _).
        apply (ue_room_call_machineU ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
                 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g
                 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc UP MODE Hc L1 L2 L3 L4 HERR).
        intros a1' a2' -> ->. apply evt_done. reflexivity.
      + intros ms' ->.
        eapply GLS.gzl_implM_leaves.
        { eapply (ERRD (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 AddrUS.a_gzungetc_1) a3 a4 a5 a6 a7
                    (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL p g ZIface.Z_DATA_ERROR
                    (Some GzRdOpsM.msg_ungetc_room) lo B).
          - exact UP.
          - exact HPTR.
          - vm_compute. reflexivity.
          - unfold gz_s32, ZIface.Z_DATA_ERROR. lia.
          -  
            hnf. rewrite <- ue_msg_lit, UAM.
            destruct (GzMsgRoKitU.gz_ungetc_room_lit_U m MI) as (slack & A0 & AE & BY & BR & LEN & RO & SL & SLB).
            eapply GzMsgRoKitP.gz_msg_some_ok;
              [exact A0| exact AE| exact BY| exact BR| exact LEN| exact RO| exact SL| exact SLB| |].
            + apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply RO. lia.
            + intros x HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m p g x REP HX) as HF.
              destruct (ue_fp_in_blks gz_defrep gz_infrep m _ p g (LB ++ LBL) x REP HEAP HF) as (k & Hk & Hr).
              exact (GZ_RHEAP_NOT_RO st (LB ++ LBL) m0 k x HR Hk Hr).
          - exact (GzReadM.gz_rhinv_path g RH).
          - exact REP.
          - exact HEAPL.
          - exact HPRE. }
        exact (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                 (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room)) d gr gh3 E3).
    -  
      intros g2 d2 st2 ms2 [HPOST (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)].
      cbn [fst snd] in Eg, SCH2, CFG2, ALC2, SYS2, ERR2. subst g2.
      destruct HPOST as (F2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DUSImg.psegsUS _ ZHooksD.G0 (-1, gr) d2 st2 _ _)).
      apply implM_ret.
      assert (RP : ret_pc (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) = Z_to_bv 64 (AddrUS.f_gzungetc + 236)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof CPe as ((MI2 & ST2 & _ & RH2 & _) & _). rewrite unsigned_lit in ST2 by lia.
      assert (FR2 : rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
          [exact CPe| rewrite unsigned_lit by lia; reflexivity| | exact FR].
        intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
        split.
        - intros HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m p g a REP HX) as HF.
          pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st (LB ++ LBL) m0 m _ p g a HR REP HEAP HF)
            as (HB & _).
          lia.
        - apply FNX. lia. }
      pose proof (stk_of_rw_cells DUSImg.psegsUS m2 (q - 32) _ FR2) as SK2.
      replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK2 by reflexivity.
      replace (q - 32 + 32) with q in SK2 by lia.
      assert (CPq : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                      tp LB LBL (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m0 st2 d2 m2 LBL2 fc2 B).
      { eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN).
        - eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
            (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
            (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
            (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
            (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
            [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
          + rewrite UQ. exact CPe.
          + rewrite UQ. exact SK2.
        - intros a [[]|HX]. exact (ue_errx_fp gz_defrep gz_infrep _ m p g a REP HX). }
      pose proof CPq as ((_ & _ & _ & _ & _ & _ & SC2 & EC2 & _) & _).
      apply (ue_room_ret_machineU (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) gp tp v0 v1 v2
               (Z_to_bv 64 p) (Z_to_bv 64 c) va0 va1 va2 va3 va4 va5 va6 va7 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
               ra s0 s1 s2 F2 fc2 m2 q lo _ ST2 FR2 ltac:(lia) ltac:(lia) MI2).
      intros m3 a0' MU3 WM3 MI3 ST3 ->.
      pose proof (DrvAgree.magree_of_munch DUSImg.psegsUS [(q - 32, q)] m2 m3 MU3 WM3) as AG3.
      unfold ug_post.
      exists v0, v1, v2, va1, va2, va3, va4, va5, va6, va7, v3, v4, v5, v6, F2, fc2, m3, LBL2.
      split; [reflexivity|].
      split.
      { eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN)
          (X := gzfp (bmapS (DState.d_blocks d) LBL) p g); [| intros a Ha; left; exact Ha].
        eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := GZ_HEAP_APART_XSYS) (GZ_RAUXV_TSYS := GZ_RAUXV_TSYS)
          (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_TSYS := GZ_RHEAP_TSYS) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
          (GZ_RPRES_X := GZ_RPRES_X) (GZ_SCHED_APART_TSYS := GZ_SCHED_APART_TSYS) (GZ_SCHED_BELOW := GZ_SCHED_BELOW)
          (GZ_SCHED_DSTATE := GZ_SCHED_DSTATE) (GZ_SCHED_FRAME := GZ_SCHED_FRAME) (GZ_TSYS_BELOW := GZ_TSYS_BELOW)
          (d2 := d2).
        - exact CPq.
        - exact HTP.
        - exact HATL.
        - rewrite UQ. lia.
        - exact HSPB.
        - intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m0 k HR Hk) as (_ & _ & KB). exact KB.
        - exact WM3.
        - exact MI3.
        - rewrite UQ. exact ST3.
        - intros x Hs HX Ht. apply MU3. cbn [outside]. split; [| exact I]. intros Hw. apply Hs. rewrite UQ. lia.
        - eapply SysCellsP.sys_cells_magree; [exact AG3| | exact SC2].
          intros a Ha. cbn [outside]. split; [| exact I]. intros Hw. exact (FNX a Hw (or_introl Ha)).
        - apply (DrvAgree.rw_cells_magree DUSImg.psegsUS _ m2 m3 _ _ AG3 EC2). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
          cbn [outside]. split; [| exact I]. intros Hw. exact (FNX a Hw (or_intror (or_introl Ha))).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      split; [exact LKe|].
      pose proof (GzErrorRun.gz_error_m_errmsg g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc) as (e5 & m5 & E5).
      assert (HF3 : forall a, gzfp (bmapS (DState.d_blocks d2) LBL2) p gr a -> m3 (Mem.wa a) = m2 (Mem.wa a)).
      { intros a Ha.
        destruct (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st2 (LB ++ LBL2) m2 m2 _ p gr a RH2 REPe
                    (ue_in_heap_app _ _ LB LBL2 HEAPe) Ha) as (HA & _).
        assert (WA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; lia).
        apply MU3. cbn [outside]. rewrite WA. split; [lia| exact I]. }
      pose proof (GzReadReadW.rdl_INVW_error g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc
                    (conj (conj RH MO) RW) ltac:(right; right; right; right; left; reflexivity)) as ((RH5 & _) & RW5).
      rewrite <- EA3 in RH5, RW5.
      split.
      + split; [exact (gzrep_agree DUSImg.psegsUS gz_defrep gz_infrep m2 m3 _ _ p gr FDH FIH REPe WM3
                         (fun b _ => eq_refl) HF3)|].
        split; [exact RH5|]. split; [exact RW5|].
        cbn [snd]. rewrite EA3. destruct alloc as [b5|]; exact CPY.
      + cbn [snd]. rewrite EA3. intros HS0. exfalso.
        assert (SZ5 : gz_size (gz_error_m g ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc) = gz_size g)
          by (destruct alloc as [b5|]; reflexivity).
        lia.
  Qed.

   
  Lemma ungetc_again_errU : forall (ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                                   t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 m : mem) (st : PState) (d : DS)
                                  (LB LBL : list block) (p c q lo B : Z) (g : gzst)
                                  (Kx : gzst * DS -> PState -> machine_state -> Prop),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m0 st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m0 m -> Frame.wmono DUSImg.psegsUS m0 m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m0 (bmapS (DState.d_blocks d) LBL) p g ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzUngetcInvP.INV g -> GzBoundS.gz_bndU g -> ue_file_ok g d ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d + 1 < 2 ^ 31 ->
    gz_again g <> 0 ->
    (forall (g2 : gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block)
            (a0' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
       GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp LB LBL
         (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m0 st2 d2 m2 LBL2 fc' B ->
       GC.gz_lkeep bmapS d d2 LBL LBL2 ->
       GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d2) LBL2) p g2 ->
       gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
       GzUngetcInvP.INV g2 -> GzBoundS.gz_bndU g2 -> ue_file_ok g2 d2 ->
       (exists alloc, g2 = gz_error_m g ZIface.Z_OK None alloc) ->
       DState.d_alloc_n d2 = DState.d_alloc_n d ->
       rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m2 lo (q - 32) ->
       mem_inv DUSImg.psegsUS m2 ->
       evt DUSImg.psegsUS (Kx (g2, d2) st2)
         (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p)
                  (Z_to_bv 64 c) a0' a1' a2' a3' a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc' None m2 (seg_rom DUSImg.psegsUS))) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) d) st Kx
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc None m (seg_rom DUSImg.psegsUS)).
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW
    GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0 GZ_RCLIENT_ABOVE BMAP_IN.
    intros ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 m st d
      LB LBL p c q lo B g Kx PRE MU WM MI FR ST HPTR REP0 REP HEAP HINV BND FOK DST TKB HAG K.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m0 m) by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
     
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m0 st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m0 st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    assert (PIN : gzfp (bmapS (DState.d_blocks d) LBL) p g p) by (left; lia).
    pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st (LB ++ LBL) m0 m (bmapS (DState.d_blocks d) LBL)
                  p g p HR REP HEAP PIN) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RH as (MODE & _).
    pose proof RNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RAG & _).
    pose proof FOK as (_ & SWd).
     
    destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g ZIface.Z_OK (gz_blks g) MO (Permutation_refl _)
                (ZHooksS.gs0 d) SWd) as (gr & gh3 & es3 & E3 & _).
    pose proof (ue_error_none_ghost d g ZIface.Z_OK gr gh3 E3) as (GS3 & GT3 & EA3).
    assert (HEAPL : gz_in_heap (bmapS (DState.d_blocks d) LBL) g LBL).
    { destruct HEAP as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
     
    assert (HPRE : GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
                     GzOpenS.GZERROR_TICKS m st d LB LBL (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32))
                     tp fc lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - exact GZERROR_STACK_NN.
      - lia.
      - exact PRE.
      - exact CP0.
      - intros a [].
      - reflexivity.
      - reflexivity.
      - lia.
      - unfold GzOpenS.GZERROR_TICKS. lia.
      - exact ST'.
      - vm_compute. reflexivity. }
    pose (Pc := fun ms' : machine_state =>
      ms' = MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9
                    s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom DUSImg.psegsUS)).
    apply (implM_evt DUSImg.psegsUS _ st Kx Pc).
    -  
      destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
      apply (ue_again_call_machineU ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
               a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m p g
               pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc UP MODE Hc L1 L2 L3 L4 RAG HAG).
      intros a1' a2' -> ->. apply evt_done. reflexivity.
    -  
      intros ms' ->.
      eapply GLS.gzl_post_evt.
      { exact (GLS.gzl_implM_leaves DUSImg.psegsUS gzst (GzOpenS.gz_error_z g ZIface.Z_OK None) d st _ _ _
                 (ERRD (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10
                    s11 t3 t4 t5 t6 F fc m st d LB LBL p g ZIface.Z_OK None lo B UP HPTR ltac:(vm_compute; reflexivity)
                    ltac:(unfold gz_s32, ZIface.Z_OK; lia) ltac:(vm_compute; reflexivity)
                    (GzReadM.gz_rhinv_path g RH) REP HEAPL HPRE)
                 (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) d gr gh3 E3)). }
      intros [g2 d2] st2 ms2 [HPOST (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)].
      cbn [fst snd] in Eg, SCH2, CFG2, ALC2, SYS2, ERR2. subst g2.
      destruct HPOST as (F2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      assert (RP : ret_pc (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) = Z_to_bv 64 (AddrUS.f_gzungetc + 140)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof CPe as ((MI2 & ST2 & _) & _). rewrite unsigned_lit in ST2 by lia.
      assert (FR2 : rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
          [exact CPe| rewrite unsigned_lit by lia; reflexivity| | exact FR].
        intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
        split.
        - intros HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m p g a REP HX) as HF.
          pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st (LB ++ LBL) m0 m _ p g a HR REP HEAP HF)
            as (HB & _).
          lia.
        - eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
            (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W); [lia| exact PRE| rewrite UQ; lia]. }
      pose proof (stk_of_rw_cells DUSImg.psegsUS m2 (q - 32) _ FR2) as SK2.
      replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK2 by reflexivity.
      replace (q - 32 + 32) with q in SK2 by lia.
      assert (CPq : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                      tp LB LBL (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m0 st2 d2 m2 LBL2 fc2 B).
      { eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN).
        - eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
            (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
            (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
            (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
            (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
            [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
          + rewrite UQ. exact CPe.
          + rewrite UQ. exact SK2.
        - intros a [[]|HX]. exact (ue_errx_fp gz_defrep gz_infrep _ m p g a REP HX). }
      apply (K gr d2 st2 m2 LBL2 va0 va1 va2 va3 va4 va5 va6 va7 v0 v1 v2 v3 v4 v5 v6 F2 fc2 CPq LKe REPe
               (ue_in_heap_app _ _ LB LBL2 HEAPe)).
      + rewrite EA3. exact (ue_inv_error_none g HINV).
      + rewrite EA3. exact BND.
      + rewrite EA3. split.
        * intros HD. rewrite SYS2, GS3 in HD |- *. exact (proj1 FOK HD).
        * rewrite SYS2, GS3. exact SWd.
      + exists None. exact EA3.
      + rewrite ALC2, GT3. reflexivity.
      + exact FR2.
      + exact ST2.
      + exact MI2.
  Qed.
  


  

  Lemma ungetc_again_err_accU : forall (ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                                       t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc fc1 : bv 32) (m_pre m m1 : mem)
                                      (st st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (p c q lo B : Z)
                                      (g g1 : gzst) (Kx : gzst * DS -> PState -> machine_state -> Prop),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> ue_file_ok g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    gz_again g1 <> 0 ->
    (forall (g2 : gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block)
            (a0' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
       GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32))
         tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc' g2 ->
       GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d2) LBL2) p g2 ->
       gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
       GzUngetcInvP.INV g2 -> GzBoundS.gz_lowU g2 -> ue_file_ok g2 d2 ->
       (exists alloc, g2 = gz_error_m g1 ZIface.Z_OK None alloc) ->
       DState.d_alloc_n d2 = DState.d_alloc_n d1 ->
       rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m2 lo (q - 32) ->
       mem_inv DUSImg.psegsUS m2 ->
       evt DUSImg.psegsUS (Kx (g2, d2) st2)
         (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p)
                  (Z_to_bv 64 c) a0' a1' a2' a3' a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc' None m2 (seg_rom DUSImg.psegsUS))) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1) st1 Kx
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F1 (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW
    GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP LOOKUP.
    intros ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc fc1
      m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 Kx PRE MU WM MI FR ST HPTR HEAP0 REP0 ACC REP1 HEAP1 HINV LOW FOK
      FR1 ST1 MI1 DST TKB HAG K.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
     
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m_pre st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    pose proof ACC as (CPA & LKA & MKA & FPA & R0 & SA & CA & AA).
    pose proof CPA as ((_ & _ & _ & RH1 & LR1 & _) & _ & ND1 & IDS1).
    assert (FP0 : forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (ue_fp_in_blks gz_defrep gz_infrep m_pre _ p g (LB ++ LBL) a REP0 HEAP0 Ha) as (k & Hk & Hr).
      exists k. split; [exact Hk| exact Hr]. }
    pose proof (stk_of_rw_cells DUSImg.psegsUS m1 (q - 32) _ FR1) as SK1.
    replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK1 by reflexivity.
    replace (q - 32 + 32) with q in SK1 by lia.
    assert (CPq1 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                     tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st1 d1
                     m1 LBL1 fc1 B).
    { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
        (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
        (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
        [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
      + rewrite UQ. exact CPA.
      + rewrite UQ. exact SK1. }
     
    assert (HPRE : GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
                     GzOpenS.GZERROR_TICKS m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrUS.f_gzungetc + 140))
                     (Z_to_bv 64 (q - 32)) tp fc1 lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - exact GZERROR_STACK_NN.
      - lia.
      - exact PRE.
      - exact CPq1.
      - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
      - first [exact SA | symmetry; exact SA].
      - first [exact CA | symmetry; exact CA].
      - lia.
      - unfold GzOpenS.GZERROR_TICKS. lia.
      - rewrite UQ. exact ST1.
      - vm_compute. reflexivity. }
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RH as (MODE & _).
    pose proof RNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RAG & _).
    pose proof FOK as (_ & SWd).
    pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 p RH1 REP1 HEAP1
                  ltac:(left; lia)) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
     
    destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g1 ZIface.Z_OK (gz_blks g1) MO (Permutation_refl _)
                (ZHooksS.gs0 d1) SWd) as (gr & gh3 & es3 & E3 & LG3 & _ & _ & EV3 & _ & NT3 & _).
    pose proof (ue_error_none_ghost d1 g1 ZIface.Z_OK gr gh3 E3) as (GS3 & GT3 & EA3).
    assert (HEAPL : gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1).
    { destruct HEAP1 as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
    assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g1) [] (rev (ZHooksS.gs_log gh3))).
    { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
    assert (TB3 : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
    { rewrite LG3, app_nil_r, rev_involutive. clear - TKB NT3. lia. }
    pose (Pc := fun ms' : machine_state =>
      ms' = MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9
                    s10 s11 t3 t4 t5 t6)
               F1 (Z_to_bv 64 AddrUS.f_gz_error) fc1 None m1 (seg_rom DUSImg.psegsUS)).
    apply (implM_evt DUSImg.psegsUS _ st1 Kx Pc).
    -  
      destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
      apply (ue_again_call_machineU ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
               a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 p g1
               pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc UP MODE Hc L1 L2 L3 L4 RAG HAG).
      intros a1' a2' -> ->. apply evt_done. reflexivity.
    -  
      intros ms' ->.
      eapply GLS.gzl_post_evt.
      { exact (GLS.gzl_implM_leaves DUSImg.psegsUS gzst (GzOpenS.gz_error_z g1 ZIface.Z_OK None) d1 st1 _ _ _
                 (GLS.gzl_implM_leaves DUSImg.psegsUS gzst (GzOpenS.gz_error_z g1 ZIface.Z_OK None) d1 st1 _ _ _
                    (ERRD (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                       (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 st1 d1 LB LBL1 p g1 ZIface.Z_OK None lo B UP HPTR
                       ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_OK; lia) ltac:(vm_compute; reflexivity)
                       (GzReadM.gz_rhinv_path g1 RH) REP1 HEAPL HPRE)
                    (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                       (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1 gr gh3 E3))
                 (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1 gr gh3 (gz_blks g1) E3 EV3'
                    ltac:(lia) TB3 ND1)). }
      intros [g2 d2] st2 ms2 [[HPOST (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)] HFR].
      cbn [fst snd] in Eg, SCH2, CFG2, ALC2, SYS2, ERR2, HFR. subst g2.
      destruct HPOST as (F2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      assert (RP : ret_pc (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) = Z_to_bv 64 (AddrUS.f_gzungetc + 140)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof CPe as ((MI2 & ST2 & _ & RH2 & LR2 & _) & _). rewrite unsigned_lit in ST2 by lia.
      assert (EAL2 : DState.d_alloc_n d2 = DState.d_alloc_n d1) by (rewrite ALC2, GT3; reflexivity).
      assert (FR2 : rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
          [exact CPe| rewrite unsigned_lit by lia; reflexivity| | exact FR1].
        intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
        split.
        - intros HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX) as HF.
          pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                        HEAP1 HF) as (HB & _).
          lia.
        - eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
            (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W); [lia| exact PRE| rewrite UQ; lia]. }
       
      assert (MIDL : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e).
      { intros x e L0 L2. destruct (HFR x e L2) as [L1|GE]; [exact L1|]. exfalso.
        pose proof (ue_lookup_lt _ _ x e (proj1 HIDS) L0) as LT. lia. }
      assert (HEAPr : gz_in_heap (bmapS (DState.d_blocks d2) LBL2) (gz_error_m g1 ZIface.Z_OK None None) LBL2)
        by (rewrite <- EA3; exact HEAPe).
      pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 HEAPL)) as NDg1.
      assert (ACC2 : GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                       (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc2 gr).
      { apply (GzLoopAccP.acc_step DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                 GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
                 (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1
                 (GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL1) p g1) st2 d2 m2 LBL2 fc2 gr ACC CPe).
        - intros a HX. left. exact (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX).
        - exact LKe.
        - exact MIDL.
        - intros b0 _ I2. rewrite EA3 in I2.
          exact (GzFpKeepP.gzmap_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d1 d2 LB LBL1 LBL2 st2 m2 g1 None b0
                   LR1 LR2 RH2 HEAPL HEAPr LKe LKPe I2).
        - intros b0 _ I2. rewrite EA3 in I2. exact (proj1 (GzFpKeepP.err0_blks g1 None b0 NDg1 I2)).
        - intros a Fa. left. rewrite EA3 in Fa.
          exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d1 d2 LB LBL1 LBL2 st2 m2 p g1 None a
                   LR1 LR2 RH2 HEAPL HEAPr LKe LKPe Fa).
        - intros a F1'. split.
          + destruct (ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) a REP1 HEAP1 F1') as (k & Hk & Hr).
            exists k. split; [exact Hk| exact Hr].
          + pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                          HEAP1 F1') as (HB & _).
            rewrite unsigned_lit by lia. lia.
        - intros a [].
        - exact SCH2.
        - exact CFG2.
        - lia. }
      apply (K gr d2 st2 m2 LBL2 va0 va1 va2 va3 va4 va5 va6 va7 v0 v1 v2 v3 v4 v5 v6 F2 fc2 ACC2 REPe
               (ue_in_heap_app _ _ LB LBL2 HEAPe)).
      + rewrite EA3. exact (ue_inv_error_none g1 HINV).
      + rewrite EA3. exact LOW.
      + rewrite EA3. split.
        * intros HD. rewrite SYS2, GS3 in HD |- *. exact (proj1 FOK HD).
        * rewrite SYS2, GS3. exact SWd.
      + exists None. exact EA3.
      + exact EAL2.
      + exact FR2.
      + exact ST2.
      + exact MI2.
  Qed.

  

  Lemma ungetc_room_err_accU : forall (ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                      t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc fc1 : bv 32) (m_pre m m1 : mem)
                                     (st st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (p c q lo B : Z)
                                     (g g1 : gzst),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> ue_file_ok g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    gz_have g1 = 2 * gz_size g1 -> 0 < gz_size g1 -> (gz_err g1 = 0 \/ gz_err g1 = -5) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
                                 (fun g4 => ZIface.sret (-1, g4))) d1) st1
      (ug_post p g d LB LBL m_pre ra (Z_to_bv 64 q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F1 (Z_to_bv 64 (AddrUS.f_gzungetc + 200)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW
    GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS
    GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO
    GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP.
    intros ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc fc1
      m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 PRE MU WM MI FR ST HPTR HEAP0 REP0 ACC REP1 HEAP1 HINV LOW FOK
      FR1 ST1 MI1 DST TKB HHV HSZ HERR.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m_pre st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    pose proof ACC as (CPA & LKA & MKA & FPA & R0 & SA & CA & AA).
    pose proof CPA as ((_ & _ & _ & RH1 & LR1 & _) & _ & ND1 & IDS1).
    assert (FP0 : forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (ue_fp_in_blks gz_defrep gz_infrep m_pre _ p g (LB ++ LBL) a REP0 HEAP0 Ha) as (k & Hk & Hr).
      exists k. split; [exact Hk| exact Hr]. }
    pose proof (stk_of_rw_cells DUSImg.psegsUS m1 (q - 32) _ FR1) as SK1.
    replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK1 by reflexivity.
    replace (q - 32 + 32) with q in SK1 by lia.
    assert (CPq1 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                     tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st1 d1
                     m1 LBL1 fc1 B).
    { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
        (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
        (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
        [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
      + rewrite UQ. exact CPA.
      + rewrite UQ. exact SK1. }
    assert (HPRE : GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
                     GzOpenS.GZERROR_TICKS m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrUS.f_gzungetc + 236))
                     (Z_to_bv 64 (q - 32)) tp fc1 lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - exact GZERROR_STACK_NN.
      - lia.
      - exact PRE.
      - exact CPq1.
      - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
      - first [exact SA | symmetry; exact SA].
      - first [exact CA | symmetry; exact CA].
      - lia.
      - unfold GzOpenS.GZERROR_TICKS. lia.
      - rewrite UQ. exact ST1.
      - vm_compute. reflexivity. }
    assert (FNX : forall a, q - 32 <= a < q -> ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
        (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W); [lia| exact PRE| rewrite UQ; lia]. }
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RH as (MODE & _).
    pose proof FOK as (_ & SWd).
    pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 p RH1 REP1 HEAP1
                  ltac:(left; lia)) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    assert (HEAPL : gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1).
    { destruct HEAP1 as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
     
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) (gz_blks g1)
                  MO (Permutation_refl _)) as RLE.
    specialize (RLE ltac:(intros s Es b; injection Es as <-; pose proof (GzReadM.gz_rhinv_path g1 RH) as PC1;
      unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1;
      apply GzWriteRunPf.req_okT_of_bool; unfold gz_msg_size; rewrite ue_msg_len;
      apply andb_true_intro; split; apply Z.leb_le; clear - PC1; lia)).
    destruct (RLE (ZHooksS.gs0 d1) SWd) as (gr & gh3 & es3 & E3 & LG3 & _ & _ & EV3 & _ & NT3 & _ & _ & _
                                           & (_ & alloc & EA3)).
    assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g1) [] (rev (ZHooksS.gs_log gh3))).
    { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
    assert (TB3 : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
    { rewrite LG3, app_nil_r, rev_involutive. clear - TKB NT3. lia. }
    assert (UAM : bv_unsigned (Z_to_bv 64 AddrUS.a_gzungetc_1) = AddrUS.a_gzungetc_1)
      by (pose proof ue_msg_pos; rewrite unsigned_lit by lia; reflexivity).
    refine (GLS.gzl_seq raw_malloc raw_free DUSImg.psegsUS gzst (Z * gzst) ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
              (fun g4 _ => ZIface.sret (-1, g4)) d1 1 1 0 0 (gz_blks g1)
              (fun g2 kept => Permutation (gz_blks g2) kept
                              /\ exists alloc, g2 = gz_error_m g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc)
              (fun g2 => gz_blks g2) (fun _ _ _ => True) st1 _ _ _ SWd RLE _ _ _ _).
    - intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
    - intros g2. apply GzRunFacts.gz_lfr_ret.
    -  
      pose (Pc := fun ms' : machine_state =>
        ms' = MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                      (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 AddrUS.a_gzungetc_1) a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3
                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F1 (Z_to_bv 64 AddrUS.f_gz_error) fc1 None m1 (seg_rom DUSImg.psegsUS)).
      apply (implM_evt DUSImg.psegsUS _ st1 _ Pc).
      + destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & L3 & L4 & _).
        apply (ue_room_call_machineU ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                 (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 p g1
                 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc UP MODE Hc L1 L2 L3 L4 HERR).
        intros a1' a2' -> ->. apply evt_done. reflexivity.
      + intros ms' ->.
        eapply GLS.gzl_implM_leaves; [eapply GLS.gzl_implM_leaves|].
        { eapply (ERRD (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 AddrUS.a_gzungetc_1) a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3
                    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 st1 d1 LB LBL1 p g1 ZIface.Z_DATA_ERROR
                    (Some GzRdOpsM.msg_ungetc_room) lo B).
          - exact UP.
          - exact HPTR.
          - vm_compute. reflexivity.
          - unfold gz_s32, ZIface.Z_DATA_ERROR. lia.
          -  
            hnf. rewrite <- ue_msg_lit, UAM.
            destruct (GzMsgRoKitU.gz_ungetc_room_lit_U m1 MI1) as (slack & A0 & AE & BY & BR & LEN & RO & SL & SLB).
            eapply GzMsgRoKitP.gz_msg_some_ok;
              [exact A0| exact AE| exact BY| exact BR| exact LEN| exact RO| exact SL| exact SLB| |].
            + apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply RO. lia.
            + intros x HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 x REP1 HX) as HF.
              destruct (ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) x REP1 HEAP1 HF) as (k & Hk & Hr).
              exact (GZ_RHEAP_NOT_RO st1 (LB ++ LBL1) m1 k x RH1 Hk Hr).
          - exact (GzReadM.gz_rhinv_path g1 RH).
          - exact REP1.
          - exact HEAPL.
          - exact HPRE. }
        { exact (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                   (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room)) d1 gr gh3 E3). }
        { exact (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                   (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room)) d1 gr gh3
                   (gz_blks g1) E3 EV3' ltac:(lia) TB3 ND1). }
    -  
      intros g2 d2 st2 ms2 [[HPOST (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)] HFR].
      cbn [fst snd] in Eg, SCH2, CFG2, ALC2, SYS2, ERR2, HFR. subst g2.
      destruct HPOST as (F2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DUSImg.psegsUS _ ZHooksD.G0 (-1, gr) d2 st2 _ _)).
      apply implM_ret.
      assert (RP : ret_pc (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) = Z_to_bv 64 (AddrUS.f_gzungetc + 236)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof CPe as ((MI2 & ST2 & _ & RH2 & LR2 & _) & _). rewrite unsigned_lit in ST2 by lia.
      assert (FR2 : rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
          [exact CPe| rewrite unsigned_lit by lia; reflexivity| | exact FR1].
        intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
        split.
        - intros HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX) as HF.
          pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                        HEAP1 HF) as (HB & _).
          lia.
        - apply FNX. lia. }
      pose proof (stk_of_rw_cells DUSImg.psegsUS m2 (q - 32) _ FR2) as SK2.
      replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK2 by reflexivity.
      replace (q - 32 + 32) with q in SK2 by lia.
       
      assert (CPq2 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                       tp LB LBL (fun a => (False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False))
                                           \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL1) p g1 a)
                       lo m_pre st2 d2 m2 LBL2 fc2 B).
      { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
          (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
          (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
          (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
          (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W).
        - lia.
        - exact PRE.
        - exact CPq1.
        - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
        - intros i Hi [[]|[Ha|[]]].
          apply (GZ_RHEAP_TLS0 st (LB ++ LBL) m_pre (bv_unsigned tp - 48 + i) HR (FP0 _ Ha)).
          rewrite HTP. lia.
        - first [exact SA | symmetry; exact SA].
        - first [exact CA | symmetry; exact CA].
        - lia.
        - lia.
        - rewrite UQ. exact CPe.
        - rewrite UQ. exact SK2. }
      assert (CPq3 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                       tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st2 d2
                       m2 LBL2 fc2 B).
      { apply (GzDpostNarrowP.cpost_narrow DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                 GZ_RPRES_NONCLIENT (Z_to_bv 64 q) tp LB LBL _ _ lo m_pre st2 d2 m2 LBL2 fc2 B CPq2).
        intros a HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX) as HF1.
        destruct (FPA a HF1) as [F0|NI]; [left; right; left; exact F0| right].
        destruct (ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) a REP1 HEAP1 HF1) as (k & Hk & Hr).
        pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1 HEAP1 HF1)
          as (HB & _).
        apply (GzDpostNarrowP.narrow_fresh RHEAP rclientS GZ_RCLIENT_HEAP st1 (LB ++ LBL) (LB ++ LBL1) m1
                 (bv_unsigned (Z_to_bv 64 q)) a RH1).
        - exists k. split; [exact Hk| exact Hr].
        - rewrite UQ. lia.
        - exact NI. }
      assert (CPq : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                      tp LB LBL (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m_pre st2 d2 m2 LBL2 fc2 B).
      { eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN); [exact CPq3|].
        intros a [[]|[Ha|[]]]. exact Ha. }
      pose proof CPq as ((_ & _ & _ & _ & _ & _ & SC2 & EC2 & _) & _).
      apply (ue_room_ret_machineU (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) gp tp v0 v1 v2
               (Z_to_bv 64 p) (Z_to_bv 64 c) va0 va1 va2 va3 va4 va5 va6 va7 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
               ra s0 s1 s2 F2 fc2 m2 q lo _ ST2 FR2 ltac:(lia) ltac:(lia) MI2).
      intros m3 a0' MU3 WM3 MI3 ST3 ->.
      pose proof (DrvAgree.magree_of_munch DUSImg.psegsUS [(q - 32, q)] m2 m3 MU3 WM3) as AG3.
      unfold ug_post.
      exists v0, v1, v2, va1, va2, va3, va4, va5, va6, va7, v3, v4, v5, v6, F2, fc2, m3, LBL2.
      split; [reflexivity|].
      split.
      { eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN)
          (X := gzfp (bmapS (DState.d_blocks d) LBL) p g); [| intros a Ha; left; exact Ha].
        eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := GZ_HEAP_APART_XSYS) (GZ_RAUXV_TSYS := GZ_RAUXV_TSYS)
          (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_TSYS := GZ_RHEAP_TSYS) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
          (GZ_RPRES_X := GZ_RPRES_X) (GZ_SCHED_APART_TSYS := GZ_SCHED_APART_TSYS) (GZ_SCHED_BELOW := GZ_SCHED_BELOW)
          (GZ_SCHED_DSTATE := GZ_SCHED_DSTATE) (GZ_SCHED_FRAME := GZ_SCHED_FRAME) (GZ_TSYS_BELOW := GZ_TSYS_BELOW)
          (d2 := d2).
        - exact CPq.
        - exact HTP.
        - exact HATL.
        - rewrite UQ. lia.
        - exact HSPB.
        - intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m_pre k HR Hk) as (_ & _ & KB). exact KB.
        - exact WM3.
        - exact MI3.
        - rewrite UQ. exact ST3.
        - intros x Hs HX Ht. apply MU3. cbn [outside]. split; [| exact I]. intros Hw. apply Hs. rewrite UQ. lia.
        - eapply SysCellsP.sys_cells_magree; [exact AG3| | exact SC2].
          intros a Ha. cbn [outside]. split; [| exact I]. intros Hw. exact (FNX a Hw (or_introl Ha)).
        - apply (DrvAgree.rw_cells_magree DUSImg.psegsUS _ m2 m3 _ _ AG3 EC2). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
          cbn [outside]. split; [| exact I]. intros Hw. exact (FNX a Hw (or_intror (or_introl Ha))).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      split.
      { assert (MIDL : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                         ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                         ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e).
        { intros x e L0 L2. destruct (HFR x e L2) as [L1|GE]; [exact L1|]. exfalso.
          pose proof (ue_lookup_lt _ _ x e (proj1 HIDS) L0) as LT. lia. }
        exact (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS BKEEP NODUP d d1 d2 LB LBL LBL1 LBL2 st1 m1 R0 LR1 RH1 LKA
                 LKe MIDL). }
      assert (HF3 : forall a, gzfp (bmapS (DState.d_blocks d2) LBL2) p gr a -> m3 (Mem.wa a) = m2 (Mem.wa a)).
      { intros a Ha.
        destruct (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st2 (LB ++ LBL2) m2 m2 _ p gr a RH2 REPe
                    (ue_in_heap_app _ _ LB LBL2 HEAPe) Ha) as (HA & _).
        assert (WA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; lia).
        apply MU3. cbn [outside]. rewrite WA. split; [lia| exact I]. }
      pose proof (GzReadReadW.rdl_INVW_error g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc
                    (conj (conj RH MO) RW) ltac:(right; right; right; right; left; reflexivity)) as ((RH5 & _) & RW5).
      rewrite <- EA3 in RH5, RW5.
      split.
      + split; [exact (gzrep_agree DUSImg.psegsUS gz_defrep gz_infrep m2 m3 _ _ p gr FDH FIH REPe WM3
                         (fun b _ => eq_refl) HF3)|].
        split; [exact RH5|]. split; [exact RW5|].
        cbn [snd]. rewrite EA3. destruct alloc as [b5|]; exact CPY.
      + cbn [snd]. rewrite EA3. intros HS0. exfalso.
        assert (SZ5 : gz_size (gz_error_m g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc) = gz_size g1)
          by (destruct alloc as [b5|]; reflexivity).
        lia.
  Qed.
  

  Lemma ungetc_again_err_accU2 : forall (ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                                       t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc fc1 : bv 32) (m_pre m m1 : mem)
                                      (st st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (p c q lo B : Z)
                                      (g g1 : gzst) (Kx : gzst * DS -> PState -> machine_state -> Prop),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> ue_file_ok g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    gz_again g1 <> 0 ->
    (forall (g2 : gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block)
            (a0' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
       GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32))
         tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc' g2 ->
       GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d2) LBL2) p g2 ->
       gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
       GzUngetcInvP.INV g2 -> GzBoundS.gz_lowU g2 -> ue_file_ok g2 d2 ->
       (exists alloc, g2 = gz_error_m g1 ZIface.Z_OK None alloc) ->
       DState.d_alloc_n d2 = DState.d_alloc_n d1 ->
       DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.zt_errno (DState.d_t d1) ->
       rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m2 lo (q - 32) ->
       mem_inv DUSImg.psegsUS m2 ->
       evt DUSImg.psegsUS (Kx (g2, d2) st2)
         (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p)
                  (Z_to_bv 64 c) a0' a1' a2' a3' a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc' None m2 (seg_rom DUSImg.psegsUS))) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1) st1 Kx
      (MS (mkR ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F1 (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW
    GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP LOOKUP.
    intros ra gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc fc1
      m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 Kx PRE MU WM MI FR ST HPTR HEAP0 REP0 ACC REP1 HEAP1 HINV LOW FOK
      FR1 ST1 MI1 DST TKB HAG K.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
     
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m_pre st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    pose proof ACC as (CPA & LKA & MKA & FPA & R0 & SA & CA & AA).
    pose proof CPA as ((_ & _ & _ & RH1 & LR1 & _) & _ & ND1 & IDS1).
    assert (FP0 : forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (ue_fp_in_blks gz_defrep gz_infrep m_pre _ p g (LB ++ LBL) a REP0 HEAP0 Ha) as (k & Hk & Hr).
      exists k. split; [exact Hk| exact Hr]. }
    pose proof (stk_of_rw_cells DUSImg.psegsUS m1 (q - 32) _ FR1) as SK1.
    replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK1 by reflexivity.
    replace (q - 32 + 32) with q in SK1 by lia.
    assert (CPq1 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                     tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st1 d1
                     m1 LBL1 fc1 B).
    { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
        (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
        (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
        [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
      + rewrite UQ. exact CPA.
      + rewrite UQ. exact SK1. }
     
    assert (HPRE : GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
                     GzOpenS.GZERROR_TICKS m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrUS.f_gzungetc + 140))
                     (Z_to_bv 64 (q - 32)) tp fc1 lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - exact GZERROR_STACK_NN.
      - lia.
      - exact PRE.
      - exact CPq1.
      - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
      - first [exact SA | symmetry; exact SA].
      - first [exact CA | symmetry; exact CA].
      - lia.
      - unfold GzOpenS.GZERROR_TICKS. lia.
      - rewrite UQ. exact ST1.
      - vm_compute. reflexivity. }
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RH as (MODE & _).
    pose proof RNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RAG & _).
    pose proof FOK as (_ & SWd).
    pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 p RH1 REP1 HEAP1
                  ltac:(left; lia)) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
     
    destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g1 ZIface.Z_OK (gz_blks g1) MO (Permutation_refl _)
                (ZHooksS.gs0 d1) SWd) as (gr & gh3 & es3 & E3 & LG3 & _ & _ & EV3 & _ & NT3 & _).
    pose proof (ue_error_none_ghost d1 g1 ZIface.Z_OK gr gh3 E3) as (GS3 & GT3 & EA3).
    assert (HEAPL : gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1).
    { destruct HEAP1 as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
    assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g1) [] (rev (ZHooksS.gs_log gh3))).
    { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
    assert (TB3 : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
    { rewrite LG3, app_nil_r, rev_involutive. clear - TKB NT3. lia. }
    pose (Pc := fun ms' : machine_state =>
      ms' = MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9
                    s10 s11 t3 t4 t5 t6)
               F1 (Z_to_bv 64 AddrUS.f_gz_error) fc1 None m1 (seg_rom DUSImg.psegsUS)).
    apply (implM_evt DUSImg.psegsUS _ st1 Kx Pc).
    -  
      destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
      apply (ue_again_call_machineU ra (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
               a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 p g1
               pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc UP MODE Hc L1 L2 L3 L4 RAG HAG).
      intros a1' a2' -> ->. apply evt_done. reflexivity.
    -  
      intros ms' ->.
      eapply GLS.gzl_post_evt.
      { exact (GLS.gzl_implM_leaves DUSImg.psegsUS gzst (GzOpenS.gz_error_z g1 ZIface.Z_OK None) d1 st1 _ _ _
                 (GLS.gzl_implM_leaves DUSImg.psegsUS gzst (GzOpenS.gz_error_z g1 ZIface.Z_OK None) d1 st1 _ _ _
                    (ERRD (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                       (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 st1 d1 LB LBL1 p g1 ZIface.Z_OK None lo B UP HPTR
                       ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_OK; lia) ltac:(vm_compute; reflexivity)
                       (GzReadM.gz_rhinv_path g1 RH) REP1 HEAPL HPRE)
                    (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                       (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1 gr gh3 E3))
                 (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1 gr gh3 (gz_blks g1) E3 EV3'
                    ltac:(lia) TB3 ND1)). }
      intros [g2 d2] st2 ms2 [[HPOST (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)] HFR].
      cbn [fst snd] in Eg, SCH2, CFG2, ALC2, SYS2, ERR2, HFR. subst g2.
      destruct HPOST as (F2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      assert (RP : ret_pc (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) = Z_to_bv 64 (AddrUS.f_gzungetc + 140)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof CPe as ((MI2 & ST2 & _ & RH2 & LR2 & _) & _). rewrite unsigned_lit in ST2 by lia.
      assert (EAL2 : DState.d_alloc_n d2 = DState.d_alloc_n d1) by (rewrite ALC2, GT3; reflexivity).
      assert (FR2 : rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
          [exact CPe| rewrite unsigned_lit by lia; reflexivity| | exact FR1].
        intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
        split.
        - intros HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX) as HF.
          pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                        HEAP1 HF) as (HB & _).
          lia.
        - eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
            (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W); [lia| exact PRE| rewrite UQ; lia]. }
       
      assert (MIDL : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e).
      { intros x e L0 L2. destruct (HFR x e L2) as [L1|GE]; [exact L1|]. exfalso.
        pose proof (ue_lookup_lt _ _ x e (proj1 HIDS) L0) as LT. lia. }
      assert (HEAPr : gz_in_heap (bmapS (DState.d_blocks d2) LBL2) (gz_error_m g1 ZIface.Z_OK None None) LBL2)
        by (rewrite <- EA3; exact HEAPe).
      pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 HEAPL)) as NDg1.
      assert (ACC2 : GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                       (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc2 gr).
      { apply (GzLoopAccP.acc_step DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                 GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
                 (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1
                 (GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL1) p g1) st2 d2 m2 LBL2 fc2 gr ACC CPe).
        - intros a HX. left. exact (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX).
        - exact LKe.
        - exact MIDL.
        - intros b0 _ I2. rewrite EA3 in I2.
          exact (GzFpKeepP.gzmap_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d1 d2 LB LBL1 LBL2 st2 m2 g1 None b0
                   LR1 LR2 RH2 HEAPL HEAPr LKe LKPe I2).
        - intros b0 _ I2. rewrite EA3 in I2. exact (proj1 (GzFpKeepP.err0_blks g1 None b0 NDg1 I2)).
        - intros a Fa. left. rewrite EA3 in Fa.
          exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d1 d2 LB LBL1 LBL2 st2 m2 p g1 None a
                   LR1 LR2 RH2 HEAPL HEAPr LKe LKPe Fa).
        - intros a F1'. split.
          + destruct (ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) a REP1 HEAP1 F1') as (k & Hk & Hr).
            exists k. split; [exact Hk| exact Hr].
          + pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                          HEAP1 F1') as (HB & _).
            rewrite unsigned_lit by lia. lia.
        - intros a [].
        - exact SCH2.
        - exact CFG2.
        - lia. }
      apply (K gr d2 st2 m2 LBL2 va0 va1 va2 va3 va4 va5 va6 va7 v0 v1 v2 v3 v4 v5 v6 F2 fc2 ACC2 REPe
               (ue_in_heap_app _ _ LB LBL2 HEAPe)).
      + rewrite EA3. exact (ue_inv_error_none g1 HINV).
      + rewrite EA3. exact LOW.
      + rewrite EA3. split.
        * intros HD. rewrite SYS2, GS3 in HD |- *. exact (proj1 FOK HD).
        * rewrite SYS2, GS3. exact SWd.
      + exists None. exact EA3.
      + exact EAL2.
      + rewrite ERR2, (ue_error_none_errno d1 g1 ZIface.Z_OK gr gh3 E3). reflexivity.
      + exact FR2.
      + exact ST2.
      + exact MI2.
  Qed.

  

  Lemma ungetc_room_err_accU' : forall (ra ra1 gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                      t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc fc1 : bv 32) (m_pre m m1 : mem)
                                     (st st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (p c q lo B : Z)
                                     (g g1 : gzst),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> ue_file_ok g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    gz_have g1 = 2 * gz_size g1 -> 0 < gz_size g1 -> (gz_err g1 = 0 \/ gz_err g1 = -5) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
                                 (fun g4 => ZIface.sret (-1, g4))) d1) st1
      (ug_post p g d LB LBL m_pre ra (Z_to_bv 64 q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B)
      (MS (mkR ra1 (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F1 (Z_to_bv 64 (AddrUS.f_gzungetc + 200)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW
    GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_HEAP_APART_XSYS GZ_RAUXV_TSYS GZ_RHEAP_TSYS
    GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW FDH FIH GZ_STR_OUT_RO GZ_RHEAP_NOT_RO
    GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP.
    intros ra ra1 gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc fc1
      m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 PRE MU WM MI FR ST HPTR HEAP0 REP0 ACC REP1 HEAP1 HINV LOW FOK
      FR1 ST1 MI1 DST TKB HHV HSZ HERR.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m_pre st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    pose proof ACC as (CPA & LKA & MKA & FPA & R0 & SA & CA & AA).
    pose proof CPA as ((_ & _ & _ & RH1 & LR1 & _) & _ & ND1 & IDS1).
    assert (FP0 : forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (ue_fp_in_blks gz_defrep gz_infrep m_pre _ p g (LB ++ LBL) a REP0 HEAP0 Ha) as (k & Hk & Hr).
      exists k. split; [exact Hk| exact Hr]. }
    pose proof (stk_of_rw_cells DUSImg.psegsUS m1 (q - 32) _ FR1) as SK1.
    replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK1 by reflexivity.
    replace (q - 32 + 32) with q in SK1 by lia.
    assert (CPq1 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                     tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st1 d1
                     m1 LBL1 fc1 B).
    { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
        (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
        (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
        [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
      + rewrite UQ. exact CPA.
      + rewrite UQ. exact SK1. }
    assert (HPRE : GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
                     GzOpenS.GZERROR_TICKS m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrUS.f_gzungetc + 236))
                     (Z_to_bv 64 (q - 32)) tp fc1 lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - exact GZERROR_STACK_NN.
      - lia.
      - exact PRE.
      - exact CPq1.
      - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
      - first [exact SA | symmetry; exact SA].
      - first [exact CA | symmetry; exact CA].
      - lia.
      - unfold GzOpenS.GZERROR_TICKS. lia.
      - rewrite UQ. exact ST1.
      - vm_compute. reflexivity. }
    assert (FNX : forall a, q - 32 <= a < q -> ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
        (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W); [lia| exact PRE| rewrite UQ; lia]. }
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RH as (MODE & _).
    pose proof FOK as (_ & SWd).
    pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 p RH1 REP1 HEAP1
                  ltac:(left; lia)) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
    assert (HEAPL : gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1).
    { destruct HEAP1 as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
     
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) (gz_blks g1)
                  MO (Permutation_refl _)) as RLE.
    specialize (RLE ltac:(intros s Es b; injection Es as <-; pose proof (GzReadM.gz_rhinv_path g1 RH) as PC1;
      unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in PC1;
      apply GzWriteRunPf.req_okT_of_bool; unfold gz_msg_size; rewrite ue_msg_len;
      apply andb_true_intro; split; apply Z.leb_le; clear - PC1; lia)).
    destruct (RLE (ZHooksS.gs0 d1) SWd) as (gr & gh3 & es3 & E3 & LG3 & _ & _ & EV3 & _ & NT3 & _ & _ & _
                                           & (_ & alloc & EA3)).
    assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g1) [] (rev (ZHooksS.gs_log gh3))).
    { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
    assert (TB3 : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
    { rewrite LG3, app_nil_r, rev_involutive. clear - TKB NT3. lia. }
    assert (UAM : bv_unsigned (Z_to_bv 64 AddrUS.a_gzungetc_1) = AddrUS.a_gzungetc_1)
      by (pose proof ue_msg_pos; rewrite unsigned_lit by lia; reflexivity).
    refine (GLS.gzl_seq raw_malloc raw_free DUSImg.psegsUS gzst (Z * gzst) ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room))
              (fun g4 _ => ZIface.sret (-1, g4)) d1 1 1 0 0 (gz_blks g1)
              (fun g2 kept => Permutation (gz_blks g2) kept
                              /\ exists alloc, g2 = gz_error_m g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc)
              (fun g2 => gz_blks g2) (fun _ _ _ => True) st1 _ _ _ SWd RLE _ _ _ _).
    - intros g2 kept _. apply GzRunFacts.gz_runL_ret; [lia| lia| exact I].
    - intros g2. apply GzRunFacts.gz_lfr_ret.
    -  
      pose (Pc := fun ms' : machine_state =>
        ms' = MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                      (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 AddrUS.a_gzungetc_1) a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3
                      s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                 F1 (Z_to_bv 64 AddrUS.f_gz_error) fc1 None m1 (seg_rom DUSImg.psegsUS)).
      apply (implM_evt DUSImg.psegsUS _ st1 _ Pc).
      + destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & _ & Hc & L1 & L2 & L3 & L4 & _).
        apply (ue_room_call_machineU ra1 (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                 (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 p g1
                 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc UP MODE Hc L1 L2 L3 L4 HERR).
        intros a1' a2' -> ->. apply evt_done. reflexivity.
      + intros ms' ->.
        eapply GLS.gzl_implM_leaves; [eapply GLS.gzl_implM_leaves|].
        { eapply (ERRD (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 (-3)) (Z_to_bv 64 AddrUS.a_gzungetc_1) a3 a4 a5 a6 a7 (Z_to_bv 64 (-1)) s3
                    s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 st1 d1 LB LBL1 p g1 ZIface.Z_DATA_ERROR
                    (Some GzRdOpsM.msg_ungetc_room) lo B).
          - exact UP.
          - exact HPTR.
          - vm_compute. reflexivity.
          - unfold gz_s32, ZIface.Z_DATA_ERROR. lia.
          -  
            hnf. rewrite <- ue_msg_lit, UAM.
            destruct (GzMsgRoKitU.gz_ungetc_room_lit_U m1 MI1) as (slack & A0 & AE & BY & BR & LEN & RO & SL & SLB).
            eapply GzMsgRoKitP.gz_msg_some_ok;
              [exact A0| exact AE| exact BY| exact BR| exact LEN| exact RO| exact SL| exact SLB| |].
            + apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply RO. lia.
            + intros x HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 x REP1 HX) as HF.
              destruct (ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) x REP1 HEAP1 HF) as (k & Hk & Hr).
              exact (GZ_RHEAP_NOT_RO st1 (LB ++ LBL1) m1 k x RH1 Hk Hr).
          - exact (GzReadM.gz_rhinv_path g1 RH).
          - exact REP1.
          - exact HEAPL.
          - exact HPRE. }
        { exact (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                   (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room)) d1 gr gh3 E3). }
        { exact (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                   (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room)) d1 gr gh3
                   (gz_blks g1) E3 EV3' ltac:(lia) TB3 ND1). }
    -  
      intros g2 d2 st2 ms2 [[HPOST (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)] HFR].
      cbn [fst snd] in Eg, SCH2, CFG2, ALC2, SYS2, ERR2, HFR. subst g2.
      destruct HPOST as (F2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free DUSImg.psegsUS _ ZHooksD.G0 (-1, gr) d2 st2 _ _)).
      apply implM_ret.
      assert (RP : ret_pc (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) = Z_to_bv 64 (AddrUS.f_gzungetc + 236)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof CPe as ((MI2 & ST2 & _ & RH2 & LR2 & _) & _). rewrite unsigned_lit in ST2 by lia.
      assert (FR2 : rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
          [exact CPe| rewrite unsigned_lit by lia; reflexivity| | exact FR1].
        intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
        split.
        - intros HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX) as HF.
          pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                        HEAP1 HF) as (HB & _).
          lia.
        - apply FNX. lia. }
      pose proof (stk_of_rw_cells DUSImg.psegsUS m2 (q - 32) _ FR2) as SK2.
      replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK2 by reflexivity.
      replace (q - 32 + 32) with q in SK2 by lia.
       
      assert (CPq2 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                       tp LB LBL (fun a => (False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False))
                                           \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL1) p g1 a)
                       lo m_pre st2 d2 m2 LBL2 fc2 B).
      { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
          (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
          (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
          (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
          (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W).
        - lia.
        - exact PRE.
        - exact CPq1.
        - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
        - intros i Hi [[]|[Ha|[]]].
          apply (GZ_RHEAP_TLS0 st (LB ++ LBL) m_pre (bv_unsigned tp - 48 + i) HR (FP0 _ Ha)).
          rewrite HTP. lia.
        - first [exact SA | symmetry; exact SA].
        - first [exact CA | symmetry; exact CA].
        - lia.
        - lia.
        - rewrite UQ. exact CPe.
        - rewrite UQ. exact SK2. }
      assert (CPq3 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                       tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st2 d2
                       m2 LBL2 fc2 B).
      { apply (GzDpostNarrowP.cpost_narrow DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                 GZ_RPRES_NONCLIENT (Z_to_bv 64 q) tp LB LBL _ _ lo m_pre st2 d2 m2 LBL2 fc2 B CPq2).
        intros a HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX) as HF1.
        destruct (FPA a HF1) as [F0|NI]; [left; right; left; exact F0| right].
        destruct (ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) a REP1 HEAP1 HF1) as (k & Hk & Hr).
        pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1 HEAP1 HF1)
          as (HB & _).
        apply (GzDpostNarrowP.narrow_fresh RHEAP rclientS GZ_RCLIENT_HEAP st1 (LB ++ LBL) (LB ++ LBL1) m1
                 (bv_unsigned (Z_to_bv 64 q)) a RH1).
        - exists k. split; [exact Hk| exact Hr].
        - rewrite UQ. lia.
        - exact NI. }
      assert (CPq : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                      tp LB LBL (gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m_pre st2 d2 m2 LBL2 fc2 B).
      { eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN); [exact CPq3|].
        intros a [[]|[Ha|[]]]. exact Ha. }
      pose proof CPq as ((_ & _ & _ & _ & _ & _ & SC2 & EC2 & _) & _).
      apply (ue_room_ret_machineU (Z_to_bv 64 (AddrUS.f_gzungetc + 236)) gp tp v0 v1 v2
               (Z_to_bv 64 p) (Z_to_bv 64 c) va0 va1 va2 va3 va4 va5 va6 va7 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6
               ra s0 s1 s2 F2 fc2 m2 q lo _ ST2 FR2 ltac:(lia) ltac:(lia) MI2).
      intros m3 a0' MU3 WM3 MI3 ST3 ->.
      pose proof (DrvAgree.magree_of_munch DUSImg.psegsUS [(q - 32, q)] m2 m3 MU3 WM3) as AG3.
      unfold ug_post.
      exists v0, v1, v2, va1, va2, va3, va4, va5, va6, va7, v3, v4, v5, v6, F2, fc2, m3, LBL2.
      split; [reflexivity|].
      split.
      { eapply GK.gzk_cpost_weaken with (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN)
          (X := gzfp (bmapS (DState.d_blocks d) LBL) p g); [| intros a Ha; left; exact Ha].
        eapply GK.gzk_store_cpost with (GZ_HEAP_APART_XSYS := GZ_HEAP_APART_XSYS) (GZ_RAUXV_TSYS := GZ_RAUXV_TSYS)
          (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_TSYS := GZ_RHEAP_TSYS) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
          (GZ_RPRES_X := GZ_RPRES_X) (GZ_SCHED_APART_TSYS := GZ_SCHED_APART_TSYS) (GZ_SCHED_BELOW := GZ_SCHED_BELOW)
          (GZ_SCHED_DSTATE := GZ_SCHED_DSTATE) (GZ_SCHED_FRAME := GZ_SCHED_FRAME) (GZ_TSYS_BELOW := GZ_TSYS_BELOW)
          (d2 := d2).
        - exact CPq.
        - exact HTP.
        - exact HATL.
        - rewrite UQ. lia.
        - exact HSPB.
        - intros k Hk. destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m_pre k HR Hk) as (_ & _ & KB). exact KB.
        - exact WM3.
        - exact MI3.
        - rewrite UQ. exact ST3.
        - intros x Hs HX Ht. apply MU3. cbn [outside]. split; [| exact I]. intros Hw. apply Hs. rewrite UQ. lia.
        - eapply SysCellsP.sys_cells_magree; [exact AG3| | exact SC2].
          intros a Ha. cbn [outside]. split; [| exact I]. intros Hw. exact (FNX a Hw (or_introl Ha)).
        - apply (DrvAgree.rw_cells_magree DUSImg.psegsUS _ m2 m3 _ _ AG3 EC2). intros a Ha.
          cbn [cells_size csize Nat.add] in Ha. change (Z.of_nat 4) with 4 in Ha.
          cbn [outside]. split; [| exact I]. intros Hw. exact (FNX a Hw (or_intror (or_introl Ha))).
        - reflexivity.
        - reflexivity.
        - reflexivity.
        - reflexivity. }
      split.
      { assert (MIDL : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                         ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                         ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e).
        { intros x e L0 L2. destruct (HFR x e L2) as [L1|GE]; [exact L1|]. exfalso.
          pose proof (ue_lookup_lt _ _ x e (proj1 HIDS) L0) as LT. lia. }
        exact (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS BKEEP NODUP d d1 d2 LB LBL LBL1 LBL2 st1 m1 R0 LR1 RH1 LKA
                 LKe MIDL). }
      assert (HF3 : forall a, gzfp (bmapS (DState.d_blocks d2) LBL2) p gr a -> m3 (Mem.wa a) = m2 (Mem.wa a)).
      { intros a Ha.
        destruct (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st2 (LB ++ LBL2) m2 m2 _ p gr a RH2 REPe
                    (ue_in_heap_app _ _ LB LBL2 HEAPe) Ha) as (HA & _).
        assert (WA : bv_unsigned (Mem.wa a) = a) by (apply Mem.wa_unsigned; lia).
        apply MU3. cbn [outside]. rewrite WA. split; [lia| exact I]. }
      pose proof (GzReadReadW.rdl_INVW_error g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc
                    (conj (conj RH MO) RW) ltac:(right; right; right; right; left; reflexivity)) as ((RH5 & _) & RW5).
      rewrite <- EA3 in RH5, RW5.
      split.
      + split; [exact (gzrep_agree DUSImg.psegsUS gz_defrep gz_infrep m2 m3 _ _ p gr FDH FIH REPe WM3
                         (fun b _ => eq_refl) HF3)|].
        split; [exact RH5|]. split; [exact RW5|].
        cbn [snd]. rewrite EA3. destruct alloc as [b5|]; exact CPY.
      + cbn [snd]. rewrite EA3. intros HS0. exfalso.
        assert (SZ5 : gz_size (gz_error_m g1 ZIface.Z_DATA_ERROR (Some GzRdOpsM.msg_ungetc_room) alloc) = gz_size g1)
          by (destruct alloc as [b5|]; reflexivity).
        lia.
  Qed.

  

  Lemma ungetc_again_err_accU2' : forall (ra ra1 gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11
                                       t3 t4 t5 t6 : word) (F1 : bvmap 5 word) (fc fc1 : bv 32) (m_pre m m1 : mem)
                                      (st st1 : PState) (d d1 : DS) (LB LBL LBL1 : list block) (p c q lo B : Z)
                                      (g g1 : gzst) (Kx : gzst * DS -> PState -> machine_state -> Prop),
    GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZUNGETC_DEPTH_S
      GZUNGETC_TICKS_W m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B ->
    Frame.munch [(q - 32, q)] m_pre m -> Frame.wmono DUSImg.psegsUS m_pre m -> mem_inv DUSImg.psegsUS m ->
    rw_cells DUSImg.psegsUS m (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m lo (q - 32) ->
    GzHandleSU.gz_ptrU p ->
    gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m_pre (bmapS (DState.d_blocks d) LBL) p g ->
    GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32)) tp
      LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1 ->
    GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 (LB ++ LBL1) ->
    GzUngetcInvP.INV g1 -> GzBoundS.gz_lowU g1 -> ue_file_ok g1 d1 ->
    rw_cells DUSImg.psegsUS m1 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m1 lo (q - 32) ->
    mem_inv DUSImg.psegsUS m1 ->
    GZERROR_STACK_S + 32 <= GZUNGETC_DEPTH_S -> DState.d_alloc_n d1 + 1 < 2 ^ 31 ->
    gz_again g1 <> 0 ->
    (forall (g2 : gzst) (d2 : DS) (st2 : PState) (m2 : mem) (LBL2 : list block)
            (a0' a1' a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32),
       GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS (Z_to_bv 64 (q - 32))
         tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc' g2 ->
       GzReadP.rep DUSImg.psegsUS gz_defrep gz_infrep m2 (bmapS (DState.d_blocks d2) LBL2) p g2 ->
       gz_in_heap (bmapS (DState.d_blocks d2) LBL2) g2 (LB ++ LBL2) ->
       GzUngetcInvP.INV g2 -> GzBoundS.gz_lowU g2 -> ue_file_ok g2 d2 ->
       (exists alloc, g2 = gz_error_m g1 ZIface.Z_OK None alloc) ->
       DState.d_alloc_n d2 = DState.d_alloc_n d1 ->
       DslZlibS.zt_errno (DState.d_t d2) = DslZlibS.zt_errno (DState.d_t d1) ->
       rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra] -> stk DUSImg.psegsUS m2 lo (q - 32) ->
       mem_inv DUSImg.psegsUS m2 ->
       evt DUSImg.psegsUS (Kx (g2, d2) st2)
         (MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0' t1' t2' (Z_to_bv 64 p)
                  (Z_to_bv 64 c) a0' a1' a2' a3' a4' a5' a6' a7' s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F' (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) fc' None m2 (seg_rom DUSImg.psegsUS))) ->
    implM DUSImg.psegsUS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1) st1 Kx
      (MS (mkR ra1 (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c) a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4
               s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F1 (Z_to_bv 64 (AddrUS.f_gzungetc + 116)) fc1 None m1 (seg_rom DUSImg.psegsUS)).
  Proof using ERRD GZERROR_STACK_NN GZ_PRELRO_FRAME GZ_PRELRO_RPRES GZ_RAUXV_FRAME GZ_RHEAP_FRAME GZ_RHEAP_BELOW
    GZ_RHEAP_TLS0 GZ_RPRES_CLIENT GZ_RPRES_STK GZ_RPRES_LIST GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_SCHED_BELOW
    GZ_SCHED_FRAME GZ_TLS_CLIENT TLSB0 GZ_RCLIENT_ABOVE BMAP_IN GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP LOOKUP.
    intros ra ra1 gp tp t0 t1 t2 s0 s1 s2 a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc fc1
      m_pre m m1 st st1 d d1 LB LBL LBL1 p c q lo B g g1 Kx PRE MU WM MI FR ST HPTR HEAP0 REP0 ACC REP1 HEAP1 HINV LOW FOK
      FR1 ST1 MI1 DST TKB HAG K.
    pose proof PRE as PRE0.
    destruct PRE0 as ((HR & HL & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSAP & HTPS) & HERRP & HSCH & HATL & HBRK) &
                      (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof FR as (_ & FA0 & FA1 & _). cbn [cells_size csize Nat.add] in FA1.
    assert (QR : 32 <= q < 2 ^ 64).
    { split; [lia|]. destruct (Z.eq_dec q (2 ^ 64)) as [Eq|Nq]; [|lia]. exfalso. subst q.
      assert (U0 : bv_unsigned (Z_to_bv 64 (2 ^ 64)) = 0) by (vm_compute; reflexivity).
      rewrite U0 in HLOD. lia. }
    assert (UQ : bv_unsigned (Z_to_bv 64 q) = q) by (rewrite unsigned_lit by lia; reflexivity).
    assert (MU' : Frame.munch [(bv_unsigned (Z_to_bv 64 q) - 32, bv_unsigned (Z_to_bv 64 q))] m_pre m)
      by (rewrite UQ; exact MU).
    assert (ST' : stk DUSImg.psegsUS m lo (bv_unsigned (Z_to_bv 64 q) - 32)) by (rewrite UQ; exact ST).
    assert (FR' : rw_cells DUSImg.psegsUS m (bv_unsigned (Z_to_bv 64 q) - 32) [C8 s2; C8 s1; C8 s0; C8 ra])
      by (rewrite UQ; exact FR).
     
    assert (CP0 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q) tp
                    LB LBL (fun _ => False) lo m_pre st d m LBL fc B).
    { exact (GKF.gzk_post_push DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               GZUNGETC_DEPTH_S GZUNGETC_TICKS_W 32 m_pre st d LB LBL ra (Z_to_bv 64 q) tp fc lo B m
               [C8 s2; C8 s1; C8 s0; C8 ra] ltac:(lia) PRE MU' WM MI ST' FR' eq_refl). }
    pose proof ACC as (CPA & LKA & MKA & FPA & R0 & SA & CA & AA).
    pose proof CPA as ((_ & _ & _ & RH1 & LR1 & _) & _ & ND1 & IDS1).
    assert (FP0 : forall a, gzfp (bmapS (DState.d_blocks d) LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. destruct (ue_fp_in_blks gz_defrep gz_infrep m_pre _ p g (LB ++ LBL) a REP0 HEAP0 Ha) as (k & Hk & Hr).
      exists k. split; [exact Hk| exact Hr]. }
    pose proof (stk_of_rw_cells DUSImg.psegsUS m1 (q - 32) _ FR1) as SK1.
    replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in SK1 by reflexivity.
    replace (q - 32 + 32) with q in SK1 by lia.
    assert (CPq1 : GC.gz_call_post DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS (Z_to_bv 64 q)
                     tp LB LBL (fun a => False \/ (gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ False)) lo m_pre st1 d1
                     m1 LBL1 fc1 B).
    { eapply GKF.gzk_inv_extend_t with (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES) (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME)
        (GZ_RHEAP_BELOW := GZ_RHEAP_BELOW) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT)
        (GZ_RPRES_LIST := GZ_RPRES_LIST) (GZ_RPRES_STK := GZ_RPRES_STK) (GZ_RPRES_TRANS := GZ_RPRES_TRANS)
        (GZ_RPRES_WEAKEN := GZ_RPRES_WEAKEN) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (k := 32) (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W);
        [lia| exact PRE| exact CP0| intros a []| intros i _ []| reflexivity| reflexivity| lia| lia| | ].
      + rewrite UQ. exact CPA.
      + rewrite UQ. exact SK1. }
     
    assert (HPRE : GC.gz_call_pre DUSImg.psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
                     GzOpenS.GZERROR_TICKS m1 st1 d1 LB LBL1 (Z_to_bv 64 (AddrUS.f_gzungetc + 140))
                     (Z_to_bv 64 (q - 32)) tp fc1 lo B).
    { replace (q - 32) with (bv_unsigned (Z_to_bv 64 q) - 32) by lia.
      eapply GKF.gzk_pre_kt with (GZ_PRELRO_FRAME := GZ_PRELRO_FRAME) (GZ_PRELRO_RPRES := GZ_PRELRO_RPRES)
        (GZ_RAUXV_FRAME := GZ_RAUXV_FRAME) (GZ_RHEAP_FRAME := GZ_RHEAP_FRAME) (GZ_RHEAP_TLS0 := GZ_RHEAP_TLS0)
        (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT) (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (GZ_SCHED_FRAME := GZ_SCHED_FRAME)
        (GZ_TLS_CLIENT := GZ_TLS_CLIENT) (TLSB0 := TLSB0) (STACK := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W) (k := 32).
      - lia.
      - reflexivity.
      - exact GZERROR_STACK_NN.
      - lia.
      - exact PRE.
      - exact CPq1.
      - intros a [[]|[Ha|[]]]. exact (FP0 a Ha).
      - first [exact SA | symmetry; exact SA].
      - first [exact CA | symmetry; exact CA].
      - lia.
      - unfold GzOpenS.GZERROR_TICKS. lia.
      - rewrite UQ. exact ST1.
      - vm_compute. reflexivity. }
    pose proof HINV as (RH & RW & MO & CPY & EA & SZ0 & RNG).
    pose proof RH as (MODE & _).
    pose proof RNG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & RAG & _).
    pose proof FOK as (_ & SWd).
    pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 p RH1 REP1 HEAP1
                  ltac:(left; lia)) as (_ & P0 & PB).
    assert (UP : bv_unsigned (Z_to_bv 64 p) = p) by (rewrite unsigned_lit by lia; reflexivity).
     
    destruct (GzErrorRun.gz_error_none_runL ZHooksD.G0 g1 ZIface.Z_OK (gz_blks g1) MO (Permutation_refl _)
                (ZHooksS.gs0 d1) SWd) as (gr & gh3 & es3 & E3 & LG3 & _ & _ & EV3 & _ & NT3 & _).
    pose proof (ue_error_none_ghost d1 g1 ZIface.Z_OK gr gh3 E3) as (GS3 & GT3 & EA3).
    assert (HEAPL : gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1).
    { destruct HEAP1 as (ND & HIN & HID). split; [exact ND|]. split; [| exact HID].
      intros b Hb. destruct (HIN b Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAP_IN _ _ _ _ Hk)]. }
    assert (EV3' : GzRunS.gz_events_ok (DState.d_alloc_n d1) (gz_blks g1) [] (rev (ZHooksS.gs_log gh3))).
    { rewrite LG3, app_nil_r, rev_involutive. exact EV3. }
    assert (TB3 : DState.d_alloc_n d1 + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh3))) < 2 ^ 31).
    { rewrite LG3, app_nil_r, rev_involutive. clear - TKB NT3. lia. }
    pose (Pc := fun ms' : machine_state =>
      ms' = MS (mkR (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                    (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9
                    s10 s11 t3 t4 t5 t6)
               F1 (Z_to_bv 64 AddrUS.f_gz_error) fc1 None m1 (seg_rom DUSImg.psegsUS)).
    apply (implM_evt DUSImg.psegsUS _ st1 Kx Pc).
    -  
      destruct REP1 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & L1 & L2 & L3 & L4 & _).
      apply (ue_again_call_machineU ra1 (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 c)
               a0 a1 a2 a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 p g1
               pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Pc UP MODE Hc L1 L2 L3 L4 RAG HAG).
      intros a1' a2' -> ->. apply evt_done. reflexivity.
    -  
      intros ms' ->.
      eapply GLS.gzl_post_evt.
      { exact (GLS.gzl_implM_leaves DUSImg.psegsUS gzst (GzOpenS.gz_error_z g1 ZIface.Z_OK None) d1 st1 _ _ _
                 (GLS.gzl_implM_leaves DUSImg.psegsUS gzst (GzOpenS.gz_error_z g1 ZIface.Z_OK None) d1 st1 _ _ _
                    (ERRD (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) (Z_to_bv 64 (q - 32)) gp tp t0 t1 t2 (Z_to_bv 64 p)
                       (Z_to_bv 64 c) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7 s2' s3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3 t4 t5 t6 F1 fc1 m1 st1 d1 LB LBL1 p g1 ZIface.Z_OK None lo B UP HPTR
                       ltac:(vm_compute; reflexivity) ltac:(unfold gz_s32, ZIface.Z_OK; lia) ltac:(vm_compute; reflexivity)
                       (GzReadM.gz_rhinv_path g1 RH) REP1 HEAPL HPRE)
                    (GLS.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0
                       (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1 gr gh3 E3))
                 (GLS.gzl_fresh raw_malloc raw_free gzst ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g1 ZIface.Z_OK None) d1 gr gh3 (gz_blks g1) E3 EV3'
                    ltac:(lia) TB3 ND1)). }
      intros [g2 d2] st2 ms2 [[HPOST (Eg & SCH2 & CFG2 & ALC2 & SYS2 & ERR2)] HFR].
      cbn [fst snd] in Eg, SCH2, CFG2, ALC2, SYS2, ERR2, HFR. subst g2.
      destruct HPOST as (F2 & fc2 & FEQ & ((v0 & v1 & v2 & va0 & va1 & va2 & va3 & va4 & va5 & va6 & va7 & v3 & v4 & v5
                         & v6 & m2 & LBL2 & EMS & CPe & BKe & LKe & REPe & HEAPe) & LKPe)).
      subst ms2.
      assert (RP : ret_pc (Z_to_bv 64 (AddrUS.f_gzungetc + 140)) = Z_to_bv 64 (AddrUS.f_gzungetc + 140)).
      { apply ret_pc_even; [split|]; vm_compute; first [discriminate | reflexivity]. }
      rewrite RP.
      pose proof CPe as ((MI2 & ST2 & _ & RH2 & LR2 & _) & _). rewrite unsigned_lit in ST2 by lia.
      assert (EAL2 : DState.d_alloc_n d2 = DState.d_alloc_n d1) by (rewrite ALC2, GT3; reflexivity).
      assert (FR2 : rw_cells DUSImg.psegsUS m2 (q - 32) [C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply GK.gzk_keep_frame with (GZ_RCLIENT_ABOVE := GZ_RCLIENT_ABOVE) (GZ_RPRES_CLIENT := GZ_RPRES_CLIENT);
          [exact CPe| rewrite unsigned_lit by lia; reflexivity| | exact FR1].
        intros a Ha. replace (Z.of_nat (cells_size [C8 s2; C8 s1; C8 s0; C8 ra])) with 32 in Ha by reflexivity.
        split.
        - intros HX. pose proof (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX) as HF.
          pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                        HEAP1 HF) as (HB & _).
          lia.
        - eapply GK.gzk_frame_not_xsys with (GZ_SCHED_BELOW := GZ_SCHED_BELOW) (k := 32)
            (D := GZUNGETC_DEPTH_S) (TICKS := GZUNGETC_TICKS_W); [lia| exact PRE| rewrite UQ; lia]. }
       
      assert (MIDL : forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
                       ZHooksD.blk_lookup x (DState.d_blocks d2) = Some e ->
                       ZHooksD.blk_lookup x (DState.d_blocks d1) = Some e).
      { intros x e L0 L2. destruct (HFR x e L2) as [L1|GE]; [exact L1|]. exfalso.
        pose proof (ue_lookup_lt _ _ x e (proj1 HIDS) L0) as LT. lia. }
      assert (HEAPr : gz_in_heap (bmapS (DState.d_blocks d2) LBL2) (gz_error_m g1 ZIface.Z_OK None None) LBL2)
        by (rewrite <- EA3; exact HEAPe).
      pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 HEAPL)) as NDg1.
      assert (ACC2 : GzLoopAccP.acc DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS bmapS
                       (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st2 d2 m2 LBL2 fc2 gr).
      { apply (GzLoopAccP.acc_step DUSImg.psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS bmapS
                 GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_NONCLIENT GZ_RCLIENT_HEAP BKEEP NODUP
                 (Z_to_bv 64 (q - 32)) tp LB LBL lo B p (fun _ => False) m d g st1 d1 m1 LBL1 fc1 g1
                 (GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL1) p g1) st2 d2 m2 LBL2 fc2 gr ACC CPe).
        - intros a HX. left. exact (ue_errx_fp gz_defrep gz_infrep _ m1 p g1 a REP1 HX).
        - exact LKe.
        - exact MIDL.
        - intros b0 _ I2. rewrite EA3 in I2.
          exact (GzFpKeepP.gzmap_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d1 d2 LB LBL1 LBL2 st2 m2 g1 None b0
                   LR1 LR2 RH2 HEAPL HEAPr LKe LKPe I2).
        - intros b0 _ I2. rewrite EA3 in I2. exact (proj1 (GzFpKeepP.err0_blks g1 None b0 NDg1 I2)).
        - intros a Fa. left. rewrite EA3 in Fa.
          exact (GzFpKeepP.gzfp_keep_err0 RHEAP lbl_relS bmapS LOOKUP NODUP d1 d2 LB LBL1 LBL2 st2 m2 p g1 None a
                   LR1 LR2 RH2 HEAPL HEAPr LKe LKPe Fa).
        - intros a F1'. split.
          + destruct (ue_fp_in_blks gz_defrep gz_infrep m1 _ p g1 (LB ++ LBL1) a REP1 HEAP1 F1') as (k & Hk & Hr).
            exists k. split; [exact Hk| exact Hr].
          + pose proof (ue_fp_below RHEAP GZ_RHEAP_BELOW gz_defrep gz_infrep st1 (LB ++ LBL1) m1 m1 _ p g1 a RH1 REP1
                          HEAP1 F1') as (HB & _).
            rewrite unsigned_lit by lia. lia.
        - intros a [].
        - exact SCH2.
        - exact CFG2.
        - lia. }
      apply (K gr d2 st2 m2 LBL2 va0 va1 va2 va3 va4 va5 va6 va7 v0 v1 v2 v3 v4 v5 v6 F2 fc2 ACC2 REPe
               (ue_in_heap_app _ _ LB LBL2 HEAPe)).
      + rewrite EA3. exact (ue_inv_error_none g1 HINV).
      + rewrite EA3. exact LOW.
      + rewrite EA3. split.
        * intros HD. rewrite SYS2, GS3 in HD |- *. exact (proj1 FOK HD).
        * rewrite SYS2, GS3. exact SWd.
      + exists None. exact EA3.
      + exact EAL2.
      + rewrite ERR2, (ue_error_none_errno d1 g1 ZIface.Z_OK gr gh3 E3). reflexivity.
      + exact FR2.
      + exact ST2.
      + exact MI2.
  Qed.

End GzUngetcErrU.
