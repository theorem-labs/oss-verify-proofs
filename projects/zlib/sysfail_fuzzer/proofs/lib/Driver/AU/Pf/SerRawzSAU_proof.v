(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr FP RunConst Frame MState Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a FrameA FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameSAU NoteKitA ASpKitFSAU PenvKeepSAU ShadowKitA ShzArithA A_vnvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_serfrSAU A_serbytesF A_serrawSAU A_serMinvSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS SerBadSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpInv.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Lemma outside_app_introL6 : forall W1 W2 x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[a b] W1 IH]; cbn [app outside]; intros W2 x H1 H2; [exact H2|].
  destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH _ _ H1b H2)].
Qed.

Lemma disjoint_from_appL6 : forall W1 W2 A n, disjoint_from W1 A n -> disjoint_from W2 A n -> disjoint_from (W1 ++ W2) A n.
Proof.
  induction W1 as [|[a b] W1 IH]; cbn [app disjoint_from]; intros W2 A n H1 H2; [exact H2|].
  destruct H1 as [H1a H1b]. split; [exact H1a| exact (IH _ _ _ H1b H2)].
Qed.

Lemma shadow_below_loL6 : forall {rc : runConstT} a' lo, 0 <= a' < 2^47 -> ATOP + 4096 <= lo -> shadow_of a' < lo.
Proof.
  intros rc a' lo HA LO. pose proof (@ATOP_lo rc) as AL. rewrite ShzArithA.shadow_of_div. unfold SHB.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shadow_sub_rngL6 : forall RNG lo top S, 0 <= lo <= S -> S mod 8 = 0 -> top mod 4096 = 0 -> S + 20 <= top ->
  ExecF.rng RNG (shadow_of lo) (shadow_of top - shadow_of lo) -> ExecF.rng RNG (shadow_of S) 3.
Proof.
  intros RNG lo top S L0 S8 T8 ST R. eapply ExecF.rng_sub; [exact R| |]; rewrite !ShzArithA.shadow_of_div;
    Z.div_mod_to_equations; lia.
Qed.

Lemma to_bytes_unsignedL6 : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Stdio_pure.unsigned_lit8. exact Hx.
Qed.

Lemma ps_cellsN_ofF_L6 : forall {rc : runConstT} (m : mem) (F : actxA) (stream : list Z),
  A_serbytesF.ser_cellsF m (ac_sp F + SAU_S_OFF) [] 0 stream (zlength stream) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.PS_cellsNSAU m F stream.
Proof.
  intros rc m F stream C. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.PS_cellsNSAU. cbv zeta.
  unfold A_serbytesF.ser_cellsF in C.
  assert (Z0 : zlength (@nil Z) = 0) by reflexivity.
  match goal with |- context [Z.to_nat ?c] => set (CAP := c) in * end.
  rewrite Z0 in C.
  destruct C as [(C1 & C2)|(j & J1 & J2 & C2)].
  - assert (FA : firstn (Z.to_nat CAP) stream = stream) by (apply firstn_all2; unfold zlength in C1; lia).
    rewrite FA.
    destruct (Z.leb_spec (zlength stream) CAP) as [LE|GT]; [| lia].
    replace (0 + zlength stream) with (zlength stream) in C2 by lia.
    exact C2.
  - destruct (Z.leb_spec (zlength stream) CAP) as [LE|GT]; [lia|].
    assert (JC : j = CAP) by lia. subst j.
    assert (ZF : zlength (firstn (Z.to_nat CAP) stream) = CAP) by (unfold zlength in *; rewrite firstn_length; lia).
    replace (0 + CAP) with (zlength (firstn (Z.to_nat CAP) stream)) in C2 by lia.

    rewrite app_nil_l in C2. clearbody CAP.
    exact C2.
Qed.

Section SerRawzSiteSAU.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b) \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis LR_BYTES : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_p (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = Some o -> (o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_raw bs \/ o = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.ZO_zbuf bs) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslState.h_empty) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes bs)
      /\ exists p A t, In (p, A, t) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.nthN i ps 0 = A + 16 /\ 16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bs <= t.
  Hypothesis FREL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis RTMS : forall L RNG st LB m, AHEAPa L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.
  Hypothesis HSM : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 3.
  Hypothesis FFLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.FrameFlagA.fake_flag_a AI.

  Theorem ser_rawz_siteSAU_gen : forall kind, kind = K_RAW \/ kind = K_ZBUF ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_stmtSAU librep hp AI kind
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_bytes_streamfSAU.
  Proof.
    intros kind KK. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_stmtSAU.
    intros F K SPE RNG d st c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc m SOK FP MI DI PS0 SZSR Hi NTH SF ESP EGP ETP ERA EA0 EA1 EA2 EA3 FRM0.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI) in MI.
    destruct MI as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN & ERRV & SYS & SB & GZ).
    pose proof SOK as (AOK & _ & _ & _ & _ & SAB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & SMF4 & UZ2 & UZ1 & RV
                       & VIM & VAB & SMF0 & SMF3 & ATR).
    pose proof FP as (RSTK & RSTKSH & RIMG & RIMGSH & RFK & RVF & RVSF).
    pose proof RT as (SHB0 & UAR0 & UGOT & RTM & RTL).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.spctx_s1SAU F K SPE SOK) as (SC & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitFSAU.al_top_speSAU F K SPE SOK) as ATS.
    assert (STOP : ac_sp F <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)) by lia.
    assert (AS1 : 8384 <= ARM_STACK_A) by (unfold ARM_STACK_A; lia).
    assert (AS32 : ARM_STACK_A mod 32 = 0) by (unfold ARM_STACK_A; reflexivity).
    assert (LOI : AddrAUS.img_hi <= ac_lo F) by lia.

    set (LB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa F LA LBL).
    assert (HPL : AHEAPa (ac_L F) RNG (psa_m st) LB m) by exact HP.
    assert (LKB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk LB)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.NoteKitA.lb_ablk_LBa AI _ _ _ F LA LBL m HPL FKA).
    assert (SMF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free (ac_L F) LB 3).
    { destruct SMF3 as (p1 & p2 & P1 & P2 & NE & N1 & N2). exists p1. split; [exact P1|].
      subst LB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. intro IN. apply in_app_or in IN.
      destruct IN as [IN|IN]; [| exact (N1 IN)].
      apply in_map_iff in IN. destruct IN as ([[q A0] n0] & E & _). discriminate E. }
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in SHB0, UAR0, UGOT.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HPL) as (_ & AT4096 & _).

    assert (S8S : (ac_sp F + SAU_S_OFF) mod 8 = 0) by (clear - A32; unfold SAU_S_OFF; Z.div_mod_to_equations; lia).
    assert (SBD : ac_sp F + SAU_S_OFF + 24 <= SPE /\ SPE <= ac_ab F) by (unfold SAU_S_OFF; split; lia).

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_bytes_streamfSAU in SF.
    assert (OB : o = ZO_raw stream \/ o = ZO_zbuf stream) by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; tauto).
    assert (HPo : h_p (nthN i (d_h d) h_empty) = Some o) by (rewrite NTH; reflexivity).
    destruct (LR_BYTES m d (pws c) LA LBL i o stream LR Hi HPo OB) as (HN & BY & (p & A0 & t & INA & EP & SZ)).
    rewrite NTH in HN. cbn [h_n] in HN.
    assert (SB0 : Forall (fun b => 0 <= b < 256) stream).
    { pose proof (di_bytes _ DI) as DB. rewrite Forall_forall in DB.
      apply (DB (nthN i (d_h d) h_empty)); [| rewrite HPo; destruct OB as [-> | ->]; [left| right]; reflexivity].
      rewrite KitFacts.nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). lia. }
    assert (LEN : Z.of_nat (length (to_bytes stream)) = n) by (rewrite HN; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    assert (ZN : 0 <= zlength stream) by (unfold zlength; lia).
    assert (INLA : In (p, A0, t) LA).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.lib_arenaA in INA.
      rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact INA. }
    assert (INH : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A0 t) LB).
    { subst LB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. apply in_or_app. left.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABHeap p) A0 t)
        with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (p, A0, t)).
      apply in_map. apply in_or_app. right. apply in_or_app. left. exact INLA. }

    assert (N3 : nshz (ac_sp F + SAU_S_OFF) 20 = 3%nat).
    { apply Nat2Z.inj. rewrite ShzArithA.nshz_val by (unfold SAU_S_OFF; lia).
      clear - S8S A32 ALO AL. unfold SAU_S_OFF in *. Z.div_mod_to_equations. lia. }
    assert (SZSS : bytes_at psegsAUS m (shadow_of (ac_sp F + SAU_S_OFF)) (repeat (Z_to_bv 8 0) 3)).
    { unfold shz0, u8ro in SZSR. rewrite N3 in SZSR. exact SZSR. }
    assert (RSSH : ExecF.rng RNG (shadow_of (ac_sp F + SAU_S_OFF)) 3).
    { apply (shadow_sub_rngL6 RNG (ac_lo F) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top (ac_L F)) (ac_sp F + SAU_S_OFF));
        [unfold SAU_S_OFF; lia| exact S8S| exact AT4096| unfold SAU_S_OFF; lia| exact RSTKSH]. }
    assert (KR : kind = 1 \/ kind = 2) by (unfold K_RAW, K_ZBUF in KK; exact KK).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.PS_cells0SAU in PS0.
    subst sp tp a0 a1 a2 a3.
    replace (Z_to_bv 64 SAU_DSL_SERIALIZE) with (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serfrSAU.A_DSL_SER) by reflexivity.
    eapply ExecF.evtF_mono.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serrawSAU.ser_rawz_rawSA AI FREL RTMS HSM FFLAG RNG (ac_L F) (psa_m st) LB m
                (ac_sp F) (ac_lo F) ARM_STACK_A kind (ac_sp F + SAU_S_OFF) (nthN i (pws c) 0) n 0 (to_bytes stream)
                ra gp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc).
      - exact LOI.
      - exact ALO.
      - lia.
      - exact AS1.
      - exact AS32.
      - lia.
      - exact A32.
      - exact STK.
      - exact MEMI.
      - exact SHB0.
      - exact UAR0.
      - exact UGOT.
      - exact HPL.
      - exact LKB.
      - exact FKR.
      - exact STOP.
      - exact SZS0.
      - exact SMF.
      - exact RSTK.
      - exact RIMG.
      - exact RFK.
      - exact KR.
      - exact S8S.
      - unfold SAU_S_OFF. lia.
      - unfold SAU_S_OFF. lia.
      - exact PS0.
      - exact SZSS.
      - exact RSSH.
      - exact LEN.
      - exact BY.
      - exists p, A0, t. split; [exact INH|]. lia. }
    intros ms' POST.
    destruct POST as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & EMS & MU & WM & MI' & ST' & SZ' & HA' & FK' & SC').
    subst ms'.

    assert (OUTK : forall x, ((0 <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI)
                              \/ (ac_sp F <= x < 2^47 /\ ~ (ac_sp F + SAU_S_OFF <= x < ac_sp F + SAU_S_OFF + 20))
                              \/ (exists a', ((0 <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) \/ (ac_sp F <= a' < 2^47))
                                             /\ x = shadow_of a')) ->
                     m' (Mem.wa x) = m (Mem.wa x)).
    { intros x HX. assert (X0 : 0 <= x < 2^64).
      { destruct HX as [HX|[HX|(a' & HA & ->)]];
          [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HX; lia | lia
          | apply SerBadSAU_proof.shadow_of_rangeL6; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HA; lia ]. }
      apply MU. rewrite Mem.wa_unsigned by lia.
      assert (S8F : ac_sp F mod 8 = 0) by (clear - A32; Z.div_mod_to_equations; lia).
      apply outside_app_introL6.
      - apply (SerBadSAU_proof.ser_entW_keep_outside (ac_L F) (ac_lo F) (ac_sp F) x); [lia| lia| lia| exact S8F| exact FKR|].
        destruct HX as [HX|[HX|HX]]; [left; exact HX| right; left; lia| right; right; exact HX].
      - cbn [outside]. split; [| exact I].
        destruct HX as [HX|[(HX1 & HX2)|(a' & HA & ->)]].
        + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HX. unfold SAU_S_OFF in *. lia.
        + lia.
        + pose proof (shadow_below_loL6 a' (ac_lo F)
                        ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HA; lia) ALO) as SBL.
          unfold SAU_S_OFF. lia. }
    assert (FKX : forall x, 0 <= x < 2^64 ->
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block LB x
                     \/ exists a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake LB a' /\ x = shadow_of a') ->
                    m' (Mem.wa x) = m (Mem.wa x)).
    { intros x Hx KB. exact (FK' x Hx KB). }
    assert (INLB : forall b, In b (ac_lb F ++ LA ++ LBL) ->
                     In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b) LB).
    { intros b Hb. subst LB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. apply in_or_app. left. apply in_map. exact Hb. }
    assert (INFK : forall b, In b (ac_fk F) -> In b LB).
    { intros b Hb. subst LB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa. apply in_or_app. right. exact Hb. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_postSAU.
    exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM0|].
    split.
    {
      exists c. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI). exists LA, LBL, errv.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serMinvSAU.minv_keepSA librep hp AI LR_FRAME GS_FRAME F F RNG d st m c LA LBL errv m').
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.fk_onlyA. repeat split.
      - exact (actx_okA_site F AOK).
      - exact MO.
      - intros x Hx KX. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameSAU.rawkeepA.
        split; [| intros X; apply WM; exact X].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_serMinvSAU.keepSA in KX.
        destruct KX as [KX|[KX|[KX|[KX|(a' & KA & ->)]]]].
        + apply OUTK. left. lia.
        + apply OUTK. right. left. split; [lia|]. unfold SAU_S_OFF in *. lia.
        + apply FKX; [exact Hx|]. left. destruct KX as (b & Hb & B1 & B2).
          exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b). split; [exact (INLB b Hb)|].
          destruct b as [[q A1] n0]. cbn. unfold ab3_addr, ab3_size in *. cbn in B1, B2. lia.
        + apply FKX; [exact Hx|]. left.
          exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)).
          split; [exact (INFK _ INF)|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024 cf) as FS.
          assert (1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
            by (apply FS; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
          lia.
        + destruct KA as [KA|KA].
          * apply OUTK. right. right. exists a'. split; [left; exact KA| reflexivity].
          * apply FKX; [exact Hx|]. right. exists a'. split; [| reflexivity].
            exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf).
            split; [exact (INFK _ INF)|].
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.fk_fsize_1024 cf) as FS.
            assert (1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf)
              by (apply FS; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
            lia.
      - exact MI'.
      - exact ST'.
      - exact SZ'.
      - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.stk_shw, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw in *.
        eapply wr_at_transport; [exact SW0| exact WM].
      - exact HA'.
      - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepSAU.penvA_m_munchSAU
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_vnvA.vnv_entW (ac_L F) (ac_lo F) (ac_sp F)
                   ++ [(ac_sp F + SAU_S_OFF, ac_sp F + SAU_S_OFF + 20)]) m m');
          [| | exact MU| exact WM| exact (proj1 PEN)].
        + intros A n' H1 H2 H3. apply disjoint_from_appL6.
          * apply (SerBadSAU_proof.ser_entW_dj_imgL6 (ac_L F) (ac_lo F) (ac_sp F) A n'); [lia| lia| lia| exact FKR| left; split; lia| exact H3].
          * cbn [disjoint_from]. split; [| exact I]. left. unfold SAU_S_OFF. lia.
        + intros A n' H1 H2 H3. apply disjoint_from_appL6.
          * apply (SerBadSAU_proof.ser_entW_dj_imgL6 (ac_L F) (ac_lo F) (ac_sp F) A n'); [lia| lia| lia| exact FKR| right; split; lia| exact H3].
          * cbn [disjoint_from]. split; [| exact I]. left.
            pose proof (shadow_below_loL6 0 (ac_lo F) ltac:(lia) ALO) as SB0'.
            pose proof (shadow_below_loL6 (AddrAUS.img_hi) (ac_lo F) ltac:(lia) ALO) as SB1'.
            rewrite !ShzArithA.shadow_of_div in SB0', SB1'. unfold SAU_S_OFF. clear - H1 H2 H3 SB1' LOI ALS AS1. lia. }

    split.
    { rewrite (to_bytes_unsignedL6 stream SB0) in SC'. rewrite HN in SC'. exact (ps_cellsN_ofF_L6 m' F stream SC'). }
    split.
    {
      intros a Ha HC. split; [| intros X; apply WM; exact X].
      unfold aclientA in HC.
      destruct HC as [(H1 & NW)|[(b & Hb & B1 & B2)|[(b & Hb & (B1 & B2) & _)|[(IR & _)|(a' & (HA1 & _ & ->))]]]].
      - apply OUTK. right. left. split; [lia|]. intro HS. apply NW.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.winSerSAU. right. exact HS.
      - apply FKX; [exact Ha|]. left.
        exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock b).
        split; [apply INLB; apply in_or_app; left; exact Hb|].
        destruct b as [[q A1] n0]. cbn. unfold ab3_addr, ab3_size in *. cbn in B1, B2. lia.
      - apply FKX; [exact Ha|]. left. exists b. split; [exact (INFK _ Hb)| lia].
      - apply OUTK. left. destruct IR as (iv & Hiv & Hr).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as I1.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as I0. lia.
      - destruct HA1 as [HA1|(b & Hb & B1 & B2)].
        + apply OUTK. right. right. exists a'. split; [right; lia| reflexivity].
        + destruct b as [kd A1 n0]. destruct kd as [q|cls].
          * cbn in B1, B2.
            exact (SerBadSAU_proof.heap_shadow_keepL6 AI (ac_L F) RNG (psa_m st) LB m m' q A1 n0 a' HPL HA' (INFK _ Hb) ltac:(lia)).
          * apply FKX; [exact Ha|]. right. exists a'. split; [| reflexivity].
            exists cls, A1, n0. split; [exact (INFK _ Hb)| cbn in B1, B2; lia]. }

    intros a Ha. split; [| intros X; apply WM; exact X].
    apply OUTK. right. right. exists a. split; [right; unfold SAU_S_OFF in *; lia| reflexivity].
  Qed.

  Theorem SER_RAW_siteSAU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_stmtSAU librep hp AI K_RAW
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_bytes_streamfSAU.
  Proof. exact (ser_rawz_siteSAU_gen K_RAW (or_introl eq_refl)). Qed.

  Theorem SER_ZBUF_siteSAU : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_stmtSAU librep hp AI K_ZBUF
                               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_ser_callS.ser_bytes_streamfSAU.
  Proof. exact (ser_rawz_siteSAU_gen K_ZBUF (or_intror eq_refl)). Qed.
End SerRawzSiteSAU.
