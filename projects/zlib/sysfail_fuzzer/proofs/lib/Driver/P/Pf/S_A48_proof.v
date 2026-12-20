(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate S_A48_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/AD_diag.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12: use linked contracts for gzip queries. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectPlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import Strings.String.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts ZHooksS GzPrintf_m GzCompFrame SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_lib PA_model PA_minv P_u16_u64.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP ExitKitP GzRepsC GzCallConcP GzVprintfS GzPrintfSw GzLocaleP GzRocDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A11_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_vfprintf P_fr_lib GzArmCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzWrite_m GzWriteRun LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapLawsP GzCallP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require zalloc_siteAS_proof zinl_mallocO_r2 LibRepGrant_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_zsite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require hget0_siteS note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require u32_siteS u32_siteS_proof cstr_siteG_S cstr_siteG_S_proof RF_mallocE F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A48_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A48.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintfPieces48 GzPrintfRunPf GzGrowS GzBoundS_proof GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSRefileP ZliftSExitP SysCellsP Stdio_kit2 ExitKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallPf GzRefileMachS GzVprintfNarrowS HStoreKitS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzStrArgHeapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPostFootS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RDriver_ctx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require AstrArgP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitErrnoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require LocalePresS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

 
Module GRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.

 
Lemma rw_cells_CB1_C1 : forall segs (m : word -> option byte) A b, rw_cells segs m A [CB 1 [b]] -> rw_cells segs m A [C1 b].
Proof. intros segs m A b [[Hwf Hb] Hw]. split; [split|]; cbn in *; tauto. Qed.

 
Lemma astr_byte0 : forall segs (m : word -> option byte) A (sa : list byte),
  rw_cells segs m A [CB 40001 sa] -> exists b0, rw_cells segs m A [C1 b0] /\ exists rest, sa = b0 :: rest.
Proof.
  intros segs m A sa H.
  pose proof (rw_cells_split_CB segs m A [] 40001 sa [] [1%nat; 40000%nat] H eq_refl) as H2. cbn [app mk_CB_cells] in H2.
  destruct (proj1 (Startup_kit.rw_cells_app segs m A [_] _) H2) as [H3 _].
  destruct sa as [|b sa'].
  - exfalso. destruct H as [[Hwf _] _]. destruct Hwf as [Hl _]. discriminate Hl.
  - exists b. split; [apply rw_cells_CB1_C1; exact H3| exists sa'; reflexivity].
Qed.

 
Lemma rw_cells_CB_join1 : forall segs (m : word -> option byte) A (n : nat) (x : list byte) b,
  rw_cells segs m A [CB n x] -> rw_cells segs m (A + Z.of_nat n) [C1 b] -> rw_cells segs m A [CB (S n) (x ++ [b])].
Proof.
  intros segs m A n x b H1 H2.
  assert (H : rw_cells segs m A ([CB n x] ++ [C1 b])).
  { apply (proj2 (Startup_kit.rw_cells_app segs m A _ _)). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  destruct H as [[Hwf Hb] Hw]. destruct H1 as [[Hwf1 _] _]. destruct Hwf1 as [Hl1 _].
  split; [split|].
  - split; [| exact I]. cbn [cell_wf]. rewrite length_app. cbn [length]. rewrite Hl1. lia.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite ?app_nil_r in *. rewrite <- ?app_assoc in *. cbn [app] in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. rewrite Nat.add_0_r. replace (S n) with (n + 1)%nat by lia. exact Hw.
Qed.

 
Lemma z2n_astr_max48 : Z.to_nat GzPrintfArmS.ASTR_MAX = 40000%nat.
Proof. reflexivity. Qed.
Lemma z2n_astr_max1_48 : Z.to_nat (GzPrintfArmS.ASTR_MAX + 1) = 40001%nat.
Proof. reflexivity. Qed.
 
Lemma sum_astr48 : sum_nat [40000%nat; 1%nat] = 40001%nat.
Proof. reflexivity. Qed.
Lemma z2n_40000_48 : Z.to_nat 40000 = 40000%nat.
Proof. reflexivity. Qed.
Lemma n2z_40000_48 : Z.of_nat 40000 = 40000.
Proof. reflexivity. Qed.
Lemma s40000_48 : S 40000 = 40001%nat.
Proof. reflexivity. Qed.
Lemma cs_40000_48 : forall (l : list byte), Z.of_nat (cells_size [CB 40000 l]) = 40000.
Proof. intros l. reflexivity. Qed.



#[local] Abbreviation mem48 := (word -> option byte).
#[local] Abbreviation WA48 := [(S_SC_ASTR, S_SC_ASTR + 40001)].
Local Ltac u48c := unfold S_TR_FRAME, S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_SC_ASTR in *.
Local Ltac djW48 := u48c; cbn [disjoint_from outside cells_size csize Nat.add Nat.mul Z.of_nat Pos.of_succ_nat Pos.succ];
  repeat split; try exact I; lia.

Local Lemma to_bytes_length48 : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Local Lemma In_lib_arena48 : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

Local Lemma arena_chain_keep48 : forall (m m' : mem48) head ar LA,
  (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegsS m A cs -> rw_cells psegsS m' A cs) ->
  arena_chain psegsS m head ar LA -> arena_chain psegsS m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
  - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
Qed.

Local Lemma arena_chain_blocks_of48 : forall (m : mem48) head (d : DS) LA, arena_chain psegsS m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.

Local Lemma astr_sys_cells48 : forall (m m' : mem48) z,
    munch WA48 m m' -> wmono psegsS m m' -> TrampSysStmtS.sys_cells m z -> TrampSysStmtS.sys_cells m' z.
Proof.
  intros m m' z MU WM SC.
  unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junkS & S5) & WFS).
  pose proof WFS as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|xx l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|xx l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. djW48.
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn [Nat.mul Nat.add]. djW48.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. djW48.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). djW48.
  - exists junkS. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 4096 junkS])) with 4096 by reflexivity. djW48.
  - exact WFS.
Qed.

Local Lemma astr_sbufs3_48 : forall (m m' : mem48),
    munch WA48 m m' -> wmono psegsS m m' ->
    (exists io, rw_cells psegsS m S_SC_IO [CB 32769 io]) /\ (exists fb, rw_cells psegsS m S_SC_FILE [CB 65536 fb])
      /\ (exists sw, rw_cells psegsS m S_SER_WIN [CB 32768 sw]) ->
    (exists io, rw_cells psegsS m' S_SC_IO [CB 32769 io]) /\ (exists fb, rw_cells psegsS m' S_SC_FILE [CB 65536 fb])
      /\ (exists sw, rw_cells psegsS m' S_SER_WIN [CB 32768 sw]).
Proof.
  intros m m' MU WM ((io & B1) & (fb & B2) & (sw & B4)).
  split; [| split].
  - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). unfold S_SC_IO. djW48.
  - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). unfold S_SC_FILE. djW48.
  - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). unfold S_SER_WIN. djW48.
Qed.

Local Lemma astr_aef48 : forall (m m' : mem48) (d : DS),
    munch WA48 m m' -> wmono psegsS m m' ->
    aef_cells psegsS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' d MU WM (A1 & A2 & A3 & rest & LRS & A4). unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [| split; [| split]].
  - eapply rw_cells_transport; [exact A1| exact MU| exact WM|]. djW48.
  - eapply rw_cells_transport; [exact A2| exact MU| exact WM|]. djW48.
  - eapply rw_cells_transport; [exact A3| exact MU| exact WM|]. djW48.
  - exists rest. split; [exact LRS|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
    change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. djW48.
Qed.

Lemma minvc_astr_store48 {rc : runConstT} (librep : mem48 -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlibS.zobj -> Z -> Prop) :
  LR_FRAME_S_lawS librep ->
  forall F d st (m m' : mem48) c sa',
    sactx_ok F -> MemInvSc librep hp F d st m c ->
    munch [(S_SC_ASTR, S_SC_ASTR + 40001)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    rw_cells psegsS m' S_SC_ASTR [CB 40001 sa'] -> AstrOk.astr_ok sa' ->
    MemInvSc librep hp F d st m' c.
Proof.
  intros LRS F d st m m' c sa' AOK MI MU WM MI' CELLS AOKS.
  pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                    & SYS & SBF & MEMI & ST & AUX & GZB & AST).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  assert (HEAPD : forall b A0 n, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= A0 -> A0 + n <= blk_addr b + blk_size b ->
            disjoint_from WA48 A0 n).
  { intros b A0 n Hb B1 B2. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb)
      as (R1 & _ & _ & R4 & R5).
    clear - R1 R4 R5 B1 B2. djW48. }
  assert (INLA : forall b, In b LA -> In b (ac_lb F ++ LA ++ LBL)) by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
  assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c).
  { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
    clear - CE AL ALO. djW48. }
  assert (CH' : arena_chain psegsS m' (mv_arena c) (d_arena d) LA).
  { eapply arena_chain_keep48; [| exact CH].
    intros b A0 cs Hb B1 B2 H. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. eapply HEAPD; [apply INLA; exact Hb| exact B1| exact B2]. }
  assert (SCR' : scratch_ok m' d LA).
  { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    assert (I1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
    split. { eapply rw_cells_transport; [exact SCC| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
             unfold PDSL_STATICS. djW48. }
    split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
             eapply HEAPD; [exact I1| cbn; lia| cbn; lia]. }
    split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
             eapply HEAPD; [exact I2| cbn; lia| cbn; lia]. }
    eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
    eapply HEAPD; [exact I3| cbn; lia| cbn; lia]. }
  assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
    unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
    constructor; [right; left; cbn; u48c; lia| constructor]. }
  assert (LR' : librep m' d (pws c) LA LBL).
  { apply (LRS m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of48; exact CH].
    intros a Ha.
    assert (R : 0 <= a < 2^64 /\ outside WA48 a).
    { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Ha]].
      - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5).
        split; [lia|]. clear - Hr R1 R4 R5 AL. djW48.
      - apply In_lib_arena48 in Hb.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                      ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
        split; [lia|]. clear - Hr R1 R4 R5 AL. djW48.
      - unfold PDSL_STATICS in Ha. split; [lia|]. clear - Ha. djW48. }
    destruct R as [Ra Ro]. apply MU. rewrite wa_unsigned by exact Ra. exact Ro. }
  assert (AEF' : aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d) by exact (astr_aef48 m m' d MU WM AEF).
  assert (SO' : stdout_file m' (ps_so st)).
  { eapply RDriver_ctx.stdout_file_munch; [exact MU| exact WM| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha.
    clear - Ha. djW48. }
  assert (PAY' : bytes_at psegsS m' (ac_pay F) (to_bytes (d_prog d))).
  { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length48.
    eapply (HEAPD (ac_buf F)); [apply in_or_app; left; exact INB| unfold zlength in *; lia| unfold zlength in *; lia]. }
  assert (CFG' : bytes_at psegsS m' (ac_cfg F) (to_bytes (d_cfg d))).
  { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length48.
    eapply (HEAPD (ac_buf F)); [apply in_or_app; left; exact INB| exact IB1| unfold zlength in *; lia]. }
  assert (ERR' : rw_cells psegsS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
  { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. unfold RERRNO. djW48. }
  assert (UP' : stdout_ptr_cells m').
  { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM|]. djW48.
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM|]. djW48. }
  assert (UR' : prelro_cells0 m').
  { intros a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
    clear - Ha. djW48. }
  assert (SYS' : TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys (d_t d))) by exact (astr_sys_cells48 m m' _ MU WM SYS).
  assert (SB' : sbufs_cellsS m').
  { destruct SBF as (IO & FB & _ & SW).
    destruct (astr_sbufs3_48 m m' MU WM (conj IO (conj FB SW))) as (IO' & FB' & SW').
    unfold sbufs_cellsS. split; [exact IO'|]. split; [exact FB'|]. split; [exists sa'; exact CELLS| exact SW']. }
  assert (STF' : stk psegsS m' (ac_lo F) (ac_sp F)).
  { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. clear - CE AL ALO. djW48. }
  assert (AUX' : rauxv_ok m' (ac_ab F)).
  { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
    constructor; [cbn; clear - AAB AL CE ALO; u48c; lia| constructor]. }
  assert (AST' : astr_okS m') by (exists sa'; split; [exact CELLS| exact AOKS]).
  exists LA, LBL.
  split; [exact V'|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
  split; [exact BRK|]. split; [exact LR'|]. split; [exact AEF'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
  split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR'|].
  split; [exact UP'|]. split; [exact UR'|]. split; [exact SYS'|]. split; [exact SB'|].
  split; [exact MI'|]. split; [exact STF'|]. split; [exact AUX'|]. split; [exact GZB| exact AST'].
Qed.

Lemma mf_sd_pc48 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc48 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc48 : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. destruct DI as [W L A H0 B I]. constructor.
  - apply vm_wf_sd_pc48; [exact W| exact R].
  - destruct d; exact L.
  - destruct d; exact A.
  - destruct d; exact H0.
  - destruct d; exact B.
  - destruct d; exact I.
Qed.
Lemma sd_pc_h48 : forall (d : DS) x, d_h (sd_pc d x) = d_h d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma cells_size_map_C8_48 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma ro_bytes_b_rom48 : forall segs (bs : list byte) A, ro_bytes_b segs A bs = true ->
  forall i, 0 <= i < Z.of_nat (length bs) -> seg_rom segs (Mem.wa (A + i)) <> None.
Proof.
  intros segs bs. induction bs as [|b bs IH]; intros A H i Hi; cbn [length] in Hi; [lia|].
  cbn [ro_bytes_b] in H. destruct (seg_rom segs (Mem.wa A)) as [b'|] eqn:E; [|discriminate H].
  apply andb_prop in H as [_ H].
  destruct (Z.eq_dec i 0) as [->|NZ].
  - rewrite Z.add_0_r, E. discriminate.
  - replace (A + i) with (A + 1 + (i - 1)) by lia. apply (IH (A + 1) H). lia.
Qed.

 
Lemma stall_ro48 : forall x,
  GzVprintfS.STALL_A <= x < GzVprintfS.STALL_A + (Prelim.zlength GzPrintf_m.STALL_MSG + 1) ->
  ro_addr psegsS (wz x) = true.
Proof.
  intros x Hx.
  assert (H : forallb (fun i => ro_addr psegsS (wz (GzVprintfS.STALL_A + Z.of_nat i)))
                (seq 0 (Z.to_nat (Prelim.zlength GzPrintf_m.STALL_MSG + 1))) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H (Z.to_nat (x - GzVprintfS.STALL_A))).
  rewrite Z2Nat.id in H by lia.
  replace (GzVprintfS.STALL_A + (x - GzVprintfS.STALL_A)) with x in H by lia.
  apply H. apply in_seq. lia.
Qed.

Lemma forallb_byte48 : forall l, forallb (fun c => (0 <=? c) && (c <? 256))%bool l = true -> Forall (fun c => 0 <= c < 256) l.
Proof.
  induction l as [|c l IH]; intros H; [apply Forall_nil|]. cbn [forallb] in H. apply andb_prop in H. destruct H as [H1 H2].
  apply andb_prop in H1. destruct H1 as [Ha Hb]. apply Z.leb_le in Ha. apply Z.ltb_lt in Hb.
  apply Forall_cons; [lia | apply IH; exact H2].
Qed.

 
Definition S48_FMTA (k : N) : Z :=
  match k with
  | 0%N => AddrPS.a_dsl_step_15 | 1%N => AddrPS.a_dsl_step_91 | 2%N => AddrPS.a_dsl_step_88
  | 3%N => AddrPS.a_dsl_step_89 | 4%N => AddrPS.a_dsl_step_87 | 5%N => AddrPS.a_dsl_step_92
  | 6%N => AddrPS.a_dsl_step_93 | 7%N => AddrPS.a_dsl_step_90 | _ => AddrPS.a_dsl_step_94
  end.

 
Lemma fmt_ro48 : forall k : N, (k < 9)%N ->
  ro_bytes_b psegsS (S48_FMTA k) (F_fmt_fp_lib.zb (GzPrintfArmS.pf_fmt k)) = true
  /\ Printf_model2.pass1_ok2 (GzPrintfArmS.pf_fmt k) = true
  /\ 65536 <= S48_FMTA k
  /\ S48_FMTA k + Prelim.zlength (GzPrintfArmS.pf_fmt k) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.STATIC_SPLIT
  /\ Forall (fun c => 0 <= c < 256) (GzPrintfArmS.pf_fmt k)
  /\ AddrPS.img_lo <= S48_FMTA k /\ S48_FMTA k + Prelim.zlength (GzPrintfArmS.pf_fmt k) <= AddrPS.img_hi.
Proof.
  intros k Hk.
  assert (K : k = 0%N \/ k = 1%N \/ k = 2%N \/ k = 3%N \/ k = 4%N \/ k = 5%N \/ k = 6%N \/ k = 7%N \/ k = 8%N) by lia.
  destruct K as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]];
    (split; [vm_compute; reflexivity|]); (split; [vm_compute; reflexivity|]);
    (split; [apply Z.leb_le; vm_compute; reflexivity|]); (split; [apply Z.leb_le; vm_compute; reflexivity|]);
    (split; [apply forallb_byte48; vm_compute; reflexivity|]);
    (split; apply Z.leb_le; vm_compute; reflexivity).
Qed.



Ltac if48 H := match type of H with context [if ?b then _ else _] => destruct b end.
Lemma gzv_res48 : forall {G : Type} (hk : ZHooksS.gzhooks G) g0 out r0 s p s',
  GzPrintf_m.gzvprintf_x hk g0 out r0 s = Prog.MRet (p, s') ->
  fst p = GzStateS.gz_err (snd p) \/ fst p = 0 \/ fst p = GzPrintf_m.Z_STREAM_ERROR \/ fst p = r0.
Proof.
  intros G hk g0 out r0 s p s' H. unfold GzPrintf_m.gzvprintf_x in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; right; right; left; reflexivity|].
  apply GzCompFrame.sbind_ret in H as (g1 & s1 & _ & H). cbv beta in H.
  apply GzCompFrame.sbind_ret in H as ([ri g2] & s2 & _ & H). cbv beta iota in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; left; reflexivity|].
  apply GzCompFrame.sbind_ret in H as ([rz g3] & s3 & _ & H). cbv beta iota in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; left; reflexivity|].
  apply GzCompFrame.sbind_ret in H as ([v g4] & s4 & _ & H). cbv beta iota zeta in H.
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; left; reflexivity|].
  if48 H.
  { unfold GzPrintf_m.gzv_stall in H. apply GzCompFrame.sbind_ret in H as (g5 & s5 & _ & H).
    apply GzCompFrame.sret_ret in H as (E & _). subst p. left; reflexivity. }
  if48 H; [apply GzCompFrame.sret_ret in H as (E & _); subst p; right; left; reflexivity|].
  unfold GzPrintf_m.gzv_tail in H. apply GzCompFrame.sbind_ret in H as ([v2 g6] & s6 & _ & H). cbv beta iota zeta in H.
  if48 H.
  - if48 H.
    + unfold GzPrintf_m.gzv_stall in H. apply GzCompFrame.sbind_ret in H as (g7 & s7 & _ & H).
      apply GzCompFrame.sret_ret in H as (E & _). subst p. left; reflexivity.
    + apply GzCompFrame.sret_ret in H as (E & _). subst p. left; reflexivity.
  - if48 H; apply GzCompFrame.sret_ret in H as (E & _); subst p; [left; reflexivity | right; right; right; reflexivity].
Qed.

Lemma zgrant_mf48 : forall (d : DS) p t, d_pc d <= d_fe d ->
  mf 0 d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zinl_mallocO_r2.zgrant d p t).
Proof.
  intros d p t LE. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zinl_mallocO_r2.zgrant. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; [exists []; reflexivity| exists [(p, t)]; reflexivity].
Qed.

 
Lemma cstr_split48 : forall bs : list Z, In 0 bs ->
  exists rest, bs = GzPutArmsS.cstr_before_nul bs ++ 0 :: rest.
Proof.
  induction bs as [|b t IH]; intros H; [destruct H|]. cbn [GzPutArmsS.cstr_before_nul].
  destruct (Z.eqb_spec b 0) as [->|NZ].
  - exists t. reflexivity.
  - destruct H as [E|H]; [exfalso; apply NZ; exact E|].
    destruct (IH H) as (rest & E). exists rest. cbn [app]. f_equal. exact E.
Qed.

Lemma cstr_bytes48 : forall bs : list Z, Forall (fun v => 0 <= v < 256) bs ->
  Forall (fun v => 0 < v < 256) (GzPutArmsS.cstr_before_nul bs).
Proof.
  induction bs as [|b t IH]; intros H; [constructor|]. inversion H as [|b' t' Hb Ht]; subst.
  cbn [GzPutArmsS.cstr_before_nul]. destruct (Z.eqb_spec b 0) as [->|NZ]; [constructor|].
  constructor; [lia| exact (IH Ht)].
Qed.

Lemma cstr_len48 : forall bs : list Z, In 0 bs ->
  (length (GzPutArmsS.cstr_before_nul bs) + 1 <= length bs)%nat.
Proof.
  intros bs H. destruct (cstr_split48 bs H) as (rest & E). rewrite E at 2.
  rewrite length_app. cbn [length]. lia.
Qed.

 
Lemma nodup_app_ne48 : forall (l1 l2 : list block) a b, List.NoDup (map blk_id (l1 ++ l2)) -> In a l1 -> In b l2 ->
  blk_id a <> blk_id b.
Proof.
  intros l1 l2 a b ND Ha Hb E. rewrite map_app in ND.
  induction l1 as [|x l1 IH]; [destruct Ha|]. cbn [map app] in ND. inversion ND as [|y l Hn ND' ]; subst.
  destruct Ha as [<-|Ha].
  - apply Hn. apply in_or_app. right. rewrite E. apply in_map. exact Hb.
  - exact (IH ND' Ha).
Qed.

Lemma choice_valN48 : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n H. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

Lemma sd_pc_same48 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc48 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.

 
Lemma choice_state48 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd ->
  (if d_fe dd <=? d_pc dd then dd else sd_pc dd (d_pc dd + 1)) = sd_pc dd (u8_pc c').
Proof.
  intros dd c' E3 E5. unfold u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe dd) (d_pc dd)); destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); try lia;
    [rewrite sd_pc_same48; reflexivity | reflexivity].
Qed.
Lemma choice_pc48 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd -> vm_wf dd ->
  d_op_off dd <= u8_pc c' <= d_fe dd /\ d_pc dd <= u8_pc c'.
Proof.
  intros dd c' E3 E5 WF. pose proof (vw_cur _ WF) as CUR. unfold u8_pc. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); lia.
Qed.
Lemma choice_val48 : forall (dd : DS) c', mv_pc c' = d_pc dd -> mv_frame_end c' = d_fe dd -> vm_wf dd ->
  u8_val c' (to_bytes (d_prog dd)) = (if d_fe dd <=? d_pc dd then 0 else znth (d_prog dd) (d_pc dd)).
Proof.
  intros dd c' E3 E5 WF. pose proof WF as WFc. destruct WFc as [WP _ WPL _ WCUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
  unfold u8_val. rewrite E3, E5.
  destruct (Z.ltb_spec (d_pc dd) (d_fe dd)); destruct (Z.leb_spec (d_fe dd) (d_pc dd)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; [exact WP | lia].
Qed.

 
Lemma mod64_mod32_48 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma swrap_sx32_48 : forall x, 0 <= x < 2^32 -> bv_swrap 32 x = GzPrintfArmS.sx32 x.
Proof.
  intros x H. unfold bv_swrap, bv_wrap, GzPrintfArmS.sx32.
  change (bv_half_modulus 32) with 2147483648. change (bv_modulus 32) with 4294967296.
  destruct (Z.leb_spec 2147483648 x).
  - replace (x + 2147483648) with ((x - 2147483648) + 1 * 4294967296) by lia.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
  - rewrite Z.mod_small by lia. lia.
Qed.
Lemma sx32_range48 : forall x, 0 <= x < 2^32 -> -2^31 <= GzPrintfArmS.sx32 x < 2^31.
Proof. intros x H. unfold GzPrintfArmS.sx32. destruct (Z.leb_spec 2147483648 x); lia. Qed.
Lemma slot_sw_48 : forall x, 0 <= x < 2^32 ->
  bv_unsigned (Z_to_bv 64 (bv_swrap 32 x)) mod 2^32 = GzPrintfArmS.sx32 x mod 2^32.
Proof.
  intros x H. rewrite Z_to_bv_unsigned. change (bv_wrap 64 (bv_swrap 32 x)) with ((bv_swrap 32 x) mod 2^64).
  rewrite mod64_mod32_48, swrap_sx32_48 by exact H. reflexivity.
Qed.
Lemma slot_swu_48 : forall x, 0 <= x < 2^32 -> bv_unsigned (Z_to_bv 64 (bv_swrap 32 x)) mod 2^32 = x.
Proof.
  intros x H. rewrite (slot_sw_48 x H). unfold GzPrintfArmS.sx32. destruct (Z.leb_spec 2147483648 x).
  - replace (x - 4294967296) with (x + (-1) * 2^32) by lia. rewrite Z.mod_add by lia. apply Z.mod_small; lia.
  - apply Z.mod_small; lia.
Qed.
Lemma slot_swli_48 : forall x, 0 <= x < 2^32 -> bv_unsigned (Z_to_bv 64 (bv_swrap 32 x)) = GzPrintfArmS.sx32 x mod 2^64.
Proof.
  intros x H. rewrite Z_to_bv_unsigned. change (bv_wrap 64 (bv_swrap 32 x)) with ((bv_swrap 32 x) mod 2^64).
  rewrite swrap_sx32_48 by exact H. reflexivity.
Qed.
Lemma slot_small48 : forall v, 0 <= v < 2^31 -> -2^31 <= v < 2^31 /\ bv_unsigned (Z_to_bv 64 v) mod 2^32 = v mod 2^32.
Proof.
  intros v H. split; [lia|]. rewrite Z_to_bv_unsigned. change (bv_wrap 64 v) with (v mod 2^64). apply mod64_mod32_48.
Qed.
Lemma half16_48 : forall x, 0 <= x < 2^32 -> Z.land (Z.shiftr x 16) 65535 = Z.shiftr x 16.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536. change 65535 with (Z.ones 16).
  rewrite Z.land_ones by lia. apply Z.mod_small. split; [apply Z.div_pos; lia|].
  change (2^16) with 65536. apply Z.div_lt_upper_bound; lia.
Qed.
 
Lemma ztinv_t48 : forall (d : DS) sy e, - 2 ^ 31 <= e < 2 ^ 31 -> ZtInvU.ztinv d ->
  ZtInvU.ztinv (sd_t d (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) sy) e)).
Proof.
  intros d sy e R (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13).
  destruct d. destruct d_t.
  refine (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11 (conj Z12 _)))))))))))).
  unfold ZtInvU.ZT_ERRNO_RANGE. exact R.
Qed.
Lemma mf_zexit48 : forall (d d' : DS) hs k, ZliftSExitP.zexit_shape d d' ->
  d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + k -> d_pc d <= d_fe d -> 0 <= k -> mf k d (sd_h d' hs).
Proof.
  intros d d' hs k E A P K. rewrite E. destruct d. cbn in *.
  constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).
Qed.
Lemma nodup_flat_map_in48 : forall {A B} (f : A -> list B) (l : list A) x, List.NoDup (flat_map f l) -> In x l ->
  List.NoDup (f x).
Proof.
  intros A B f l x. induction l as [|a l IH]; intros ND Hin; [destruct Hin|]. cbn in ND.
  destruct Hin as [<-|H]; [exact (NoDup_app_remove_r _ _ ND)| exact (IH (NoDup_app_remove_l _ _ ND) H)].
Qed.
 
Lemma rpres_mono48 : GzPostFootS.RPRES_MONO PSpPres.rpres.
Proof.
  unfold GzPostFootS.RPRES_MONO. intros LB sp X1 X2 m m' RP HX a H1 H2 NX.
  apply (RP a H1 H2). intros Y. apply NX. exact (HX a Y).
Qed.
 
Lemma slot_u48 : forall u, 0 <= u < 2^32 -> bv_unsigned (Z_to_bv 64 u) mod 2^32 = u.
Proof.
  intros u H. rewrite Z_to_bv_unsigned. change (bv_wrap 64 u) with (u mod 2^64).
  rewrite mod64_mod32_48. apply Z.mod_small. exact H.
Qed.
Lemma slot_i48 : forall i, bv_unsigned (Z_to_bv 64 i) mod 2^32 = i mod 2^32.
Proof. intros i. rewrite Z_to_bv_unsigned. change (bv_wrap 64 i) with (i mod 2^64). apply mod64_mod32_48. Qed.
 
Definition FMT48 : list Z := str "gz_printf fmt=%u w=%u rc=%d err=%d" ++ [10; 0].
Definition line48 (f w rv er : Z) : list Z :=
  s"gz_printf fmt=" ++ udecZ f ++ s" w=" ++ udecZ w ++ s" rc=" ++ sdecZ rv ++ s" err=" ++ sdecZ er ++ [10].
Lemma line48_renders : forall f w rv er, 0 <= f < 2^32 -> 0 <= w < 2^32 -> -2^31 <= rv < 2^31 -> -2^31 <= er < 2^31 ->
  Printf_lines.renders FMT48 [Printf_model.PA_u f; Printf_model.PA_u w; Printf_model.PA_i rv; Printf_model.PA_i er]
    (line48 f w rv er).
Proof. intros f w rv er R1 R2 R3 R4. unfold FMT48, line48. Printf_lines.pp_line. Qed.
Lemma line48_len : forall f w rv er, 1 <= zlength (line48 f w rv er) <= 239.
Proof.
  intros f w rv er. unfold line48, zlength. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length f) as L1. pose proof (PA_model.udecZ_length w) as L2.
  pose proof (PA_model.sdecZ_length rv) as L3. pose proof (PA_model.sdecZ_length er) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ f). generalize dependent (udecZ w). generalize dependent (sdecZ rv).
  generalize dependent (sdecZ er). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma line48_bytes : forall f w rv er, Forall (fun ch => 0 <= ch < 256) (line48 f w rv er).
Proof.
  intros. unfold line48.
  repeat first [apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
Lemma shr16_lt48 : forall x, 0 <= x < 2^32 -> 0 <= Z.shiftr x 16 < 2^31.
Proof.
  intros x H. rewrite Z.shiftr_div_pow2 by lia. change (2^16) with 65536.
  split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Section ArmP48.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
   
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawS GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ARENA : LR_ARENA_lawS librep.
  Hypothesis Z48S : zstepS 48%N = GzPrintfArmS.op_gz_printf raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK48S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 48%N.
  Hypothesis BKK48S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 48%N.
  Hypothesis HGET0 : hget0_siteS.hget0_siteS_stmt.
  Hypothesis NOTE : note_siteGS.note_siteGS_stmt.
   
  Hypothesis GZPRINTF : forall F LA, @GzPrintfSw.gzprintf_stmtS rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B
      GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_bmap GzCallConcP.gzc_sched_rep
      GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP
      GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRocDS.GZERROR_STACK_INST_P.
   
  Lemma LOC : forall F (m m' : mem), ExitKitP.exit_kitP m -> presS F (winArmS F) m m' ->
    GzLocaleP.LOCALE_OK psegsS m' (Z_to_bv 64 RATP).
  Proof using.
    intros F m m' (_ & _ & LO) PR. exact (LocalePresS.LOCALE_OK_presS F (winArmS F) m m' PR LO).
  Qed.

   
  Lemma presS_astr48 : forall F (W : Z -> Prop) (m m' : mem),
    (forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ (S_SC_ASTR <= a < S_SC_ASTR + 40001)) ->
    S_SC_ASTR + 40001 <= ac_sp F - S_DS_FRAME ->
    munch [(S_SC_ASTR, S_SC_ASTR + 40001)] m m' -> wmono psegsS m m' -> presS F W m m'.
  Proof using.
    intros F W m m' KB SPA MU WM a Ha HC. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    cbn [outside]. split; [| exact I]. intros [X1 X2].
    unfold pclientS in HC. destruct HC as [[H1 _]|[(b & Hb & Hr)|[H1 H2]]].
    - lia.
    - exact (KB b a Hb Hr (conj X1 X2)).
    - apply H2. unfold plib_wS. left. unfold PLIB_W_LO, PLIB_W_HI, S_SC_ASTR in *. lia.
  Qed.

   
  Lemma minvc_ungrant48 : forall F (d : DS) st m c,
    MemInvSc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepGrant_r2.librepG librep) hp F d st m c ->
    MemInvSc librep hp F d st m c.
  Proof using LR_ARENA.
    intros F d st m c H. apply MemInvSc_NL in H. destruct H as (LA & LBL & NL & LG).
    apply MemInvSc_NL. exists LA, LBL. split; [exact NL|].
    destruct LG as (p & A & n & LA0 & b & -> & E1 & E2 & E3 & E4 & LB).
    exact (LR_ARENA _ _ _ _ _ _ _ _ _ E1 E2 E3 E4 LB).
  Qed.

  

  Lemma u16_stepS48 : forall {B : Type} (k : Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
      (F : actxS) (d : DS) st (m : mem) c (Q : B * DS -> PState -> machine_state -> Prop)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> MemInvSc librep hp F d st m c -> dinv d -> d_pc d <= d_fe d ->
    (forall (m' : mem) (y11 y12 y13 y14 : word),
       MemInvSc librep hp F (snd (A26D.u16D d)) st m'
         (set_pc c (snd (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)))) ->
       munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m m' -> wmono psegsS m m' ->
       mf 0 d (snd (A26D.u16D d)) -> dinv (snd (A26D.u16D d)) -> 0 <= fst (A26D.u16D d) < 65536 ->
       PA_model.dkeep d (snd (A26D.u16D d)) ->
       implM psegsS (k (fst (A26D.u16D d)) (snd (A26D.u16D d))) st Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (fst (A26D.u16D d))) y11 y12 y13 y14 x15 x16 x17 x18 x19 x20 x21 x22
                  x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    implM psegsS (bindD dsl_u16 k d) st Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
               x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 S_DSL_U16) fc None m (seg_rom psegsS)).
  Proof using LR_FRAME LR_VM.
    intros B k F d st m c Q x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC DI PC K.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof (S_A11_proof.opnd_pre_ofS hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & OPR & PPOS & PTOP).
    pose proof REL as (E1 & _).
    pose proof (S_A11_proof.u16_simS hp (ac_pay F) (ac_cfg F) d c REL WF) as (UV & REL' & WF' & K').
    eapply (PA_lib.implMD_run_bind _ A26D.u16D); [intros st0; apply A26D.dsl_u16_run|].
    apply PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc);
        [exact V| rewrite E1; unfold u8ro; exact PAY| exact MEMI| exact OPR]. }
    cbv beta. intros ms3 (z11 & z12 & z13 & z14 & m3 & -> & MU3 & WM3 & MI3 & V3 & PB3).
    rewrite UV.
    set (d3 := snd (A26D.u16D d)) in *.
    assert (MD3 : mf 0 d d3 /\ dinv d3).
    { unfold d3, A26D.u16D. pose proof (PA_model.u8D_prstep d) as S1. destruct (A26D.u8D d) as [ub1 ue1]. cbn [snd] in S1.
      pose proof (PA_model.prstep_mf _ _ S1 PC) as M1. pose proof (PA_model.prstep_dinv _ _ S1 PC DI) as D1.
      assert (PE1 : d_pc ue1 <= d_fe ue1) by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
      pose proof (PA_model.u8D_prstep ue1) as S2. destruct (A26D.u8D ue1) as [ub2 ue2]. cbn [snd] in S2 |- *.
      split; [replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact M1| exact (PA_model.prstep_mf _ _ S2 PE1)| lia| lia]|].
      exact (PA_model.prstep_dinv _ _ S2 PE1 D1). }
    destruct MD3 as [MF3 DI3].
    assert (DST3 : d_steps d3 = d_steps d)
      by exact (af_steps _ _ (mf_arm_frame 0 d d3 MF3 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof K' as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC3 : MemInvSc librep hp F d3 st m3 (set_pc c (snd (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d3 st m m3 _ c _ AOK MC MU3 WM3);
        try first [exact MI3| exact V3| exact REL'| exact WF'| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                  | exact KS| exact KN| exact DST3| exact (Z.eq_le_incl _ _ (eq_sym DST3))| reflexivity].
      - unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
        cbn. pose proof AOK as (A16 & ALO & ARS & _). unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia.
      - eapply (stk_transport_disjoint psegsS); [exact ST | exact MU3 | exact WM3 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia]. }
    assert (U16R : 0 <= fst (A26D.u16D d) < 65536).
    { rewrite <- UV. apply S_A11_proof.u16_valS. }
    apply evt_done.
    exact (K m3 z11 z12 z13 z14 MC3 MU3 WM3 MF3 DI3 U16R K').
  Qed.

   
  Lemma memset48_body :
    forall (F : actxS),
    forall (d : DS),
    forall (s : PState),
    forall (s8 s9 s10 s11 : word),
    forall (sv : list word),
    forall (loc : list byte),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (w : option (N * handle zobj)),
    forall (d1 : DS),
    let c1 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    forall (A0R : 0 <= hget0_siteS.hget0_a0S c w < 2 ^ 64),
    let b0 : Z := if @d_fe bptr zt zobj d1 <=? @d_pc bptr zt zobj d1 then 0 else znth (@d_prog bptr zt zobj d1) (@d_pc bptr zt zobj d1) in
    forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d1) <= ac_pay F),
    forall (IB3 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d1) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (ALO : @ATOP rc <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME),
    forall (ATR : ac_sp F + S_TR_FRAME <= ac_ab F),
    forall (AB48 : ac_ab F <= 2 ^ 47),
    let P : list byte := to_bytes (@d_prog bptr zt zobj d1) in
    forall (UPC1 : @d_op_off bptr zt zobj d1 <= u8_pc c1 <= @d_fe bptr zt zobj d1),
    forall (UPC2 : @d_pc bptr zt zobj d1 <= u8_pc c1),
    let c2 : vmc := set_pc c1 (u8_pc c1) in
    let d2 : DS := @sd_pc bptr zt zobj d1 (u8_pc c1) in
    forall (IB21 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d2) <= ac_pay F),
    forall (IB23 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (PPOS2 : 0 < ac_pay F),
    forall (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc),
    let av : Z := (S_A11_proof.u32D d2).1 in
    let d3 : DS := (S_A11_proof.u32D d2).2 in
    forall (U32R : 0 <= av < 2 ^ 32),
    forall (CUR0 : 0 <= @d_op_off bptr zt zobj d <= @d_pc bptr zt zobj d ∧ @d_pc bptr zt zobj d <= @d_fe bptr zt zobj d <= @zlength Z (@d_prog bptr zt zobj d)),
    forall (PC2 : @d_pc bptr zt zobj d2 <= @d_fe bptr zt zobj d2),
    forall (CSV : Z.of_nat (cells_size (@map word cell C8 sv)) = 8 * Z.of_nat 13),
    forall (CDD : cstr_siteG_S.CSTR_DEPTH_S <= 20608),
    forall (bs : list Z),
    forall (st5 : PState),
    forall (q0 q1 q2 qa5 qa6 qa7 q3 q4 q5 q6 : word),
    forall (m5 : mem),
    forall (p : bptr),
    forall (A : Z),
    forall (RBR : @rblock_range rc A (16 + @zlength Z bs)),
    forall (LIVE : @d_live bptr zt zobj (A26D.takeD 255 d3).2 + (16 + @zlength Z bs) <= 4194304),
    let dg : DS := @zinl_mallocO_r2.zgrant zt zobj (A26D.takeD 255 d3).2 p (16 + @zlength Z bs) in
    forall (CBS : rw_cells psegsS m5 (A + 16) [CB (length bs) (@map Z byte (λ v : Z, Z_to_bv 8 v) bs)]),
    forall (BSL : 1 <= @zlength Z bs <= Z.of_N 255 + 1),
    forall (BSB : @Forall Z (λ v : Z, 0 <= v < 256) bs),
    forall (PCg : @d_pc bptr zt zobj dg <= @d_fe bptr zt zobj dg),
    forall (m6 : mem),
    forall (v13 v14 : word),
    let c6 : vmc := set_pc (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs)) (P_u16_u64.u16_fun (mv_frame_end (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs))) (to_bytes (@d_prog bptr zt zobj dg)) (mv_pc (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs)))).2 in
    forall (MC6 : @MemInvSc rc librep hp F (A26D.u16D dg).2 st5 m6 c6),
    forall (MU6 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (WR6 : 0 <= (A26D.u16D dg).1 < 65536),
    forall (SV6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (@map word cell C8 sv)),
    forall (LC6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME) [CB 232 loc]),
    forall (LA6 LBL6 : list block),
    forall (HP6 : @RHEAP rc st5 (ac_lb F ++ LA6 ++ LBL6) m6),
    forall (IB16 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj (A26D.u16D dg).2) <= ac_pay F),
    forall (IB36 : ac_pay F + @zlength Z (@d_prog bptr zt zobj (A26D.u16D dg).2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (MEMI6 : mem_inv psegsS m6),
    forall (sa6 : list byte),
    forall (SA6 : rw_cells psegsS m6 S_SC_ASTR [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D4 (Decimal.D0 (Decimal.D0 (Decimal.D0 (Decimal.D1 Decimal.Nil))))))) sa6]),
    forall (b06 : byte),
    forall (PRA6 : presS F (winArmS F) m m6),
    forall (B06R : 0 <= @bv_unsigned 8 b06 < 2 ^ 8),
    forall (ARNG : 0 < A + 16 < 2 ^ 64),
    let Q48 : machine_state → Prop := λ ms' : machine_state, @implM PState psegsS (Z * DS) (match GzPrintfArmS.gz_of w with | @Some _ (slot, hn, g) => ' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPrintf_m.gzprintf_x ZHooksS.zgS hk g (GzPrintfArmS.pf_fmt (Z.to_N b0 mod 9)) (GzPrintfArmS.pf_args (Z.to_N b0 mod 9) av (GzPutArmsS.cstr_before_nul bs) (if GzPrintfArmS.ASTR_MAX <? (A26D.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26D.u16D dg).1)));; @GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') hn;;; @znote PState bptr ps_so set_so_ps (DslBytes.s "gz_printf fmt=" ++ udecZ (Z.of_N (Z.to_N b0 mod 9)) ++ DslBytes.s " w=" ++ udecZ (if GzPrintfArmS.ASTR_MAX <? (A26D.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26D.u16D dg).1) ++ DslBytes.s " rc=" ++ sdecZ r ++ DslBytes.s " err=" ++ sdecZ (GzPrintfArmS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <=? 0 then DSL_LIBERR else DSL_OK) | @None _ => @ret PState bptr zt zobj Z DSL_SKIP end (A26D.u16D dg).2) st5 (@arm_postS rc librep hp F 48 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms' in
    forall (DISP : ∀ (m' : mem) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word), @MemInvSc rc librep hp F (A26D.u16D dg).2 st5 m' c6 → mem_inv psegsS m' → rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (@map word cell C8 sv) → rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc] → presS F (winArmS F) m m' → hget0_siteS.hget0_a0S c w ≠ 0 → rw_cells psegsS m' (A + 16) [CB (length bs) (@map Z byte (λ v : Z, Z_to_bv 8 v) bs)] → rw_cells psegsS m' S_SC_ASTR [CB (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D4 (Decimal.D0 (Decimal.D0 (Decimal.D0 (Decimal.D1 Decimal.Nil))))))) (@repeat byte (Z_to_bv 8 65) (Init.Nat.of_num_uint (Number.UIntDecimal (Decimal.D4 (Decimal.D0 (Decimal.D0 (Decimal.D0 (Decimal.D0 Decimal.Nil))))))) ++ [Z_to_bv 8 0])] → evt psegsS Q48 (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (hget0_siteS.hget0_a0S c w)) (Z_to_bv 64 (u8_val c1 P mod 9)) (Z_to_bv 64 ((A26D.u16D dg).1 `min` 40000)) (Z_to_bv 64 av) (Z_to_bv 64 (A + 16)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 S48_SW) fc (@None word) m' (seg_rom psegsS))),
    hget0_siteS.hget0_a0S c w ≠ 0 → A + 16 ≠ 0 → @bv_unsigned 8 b06 ≠ 65 → evt psegsS Q48 (MS (mkR (Z_to_bv 64 S48_RET_MEMSET) (wz (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) q0 q1 q2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 S48_ASTR) (Z_to_bv 64 S48_ASTR) (Z_to_bv 64 65) (Z_to_bv 64 40000) v13 v14 qa5 qa6 qa7 (Z_to_bv 64 (hget0_siteS.hget0_a0S c w)) (Z_to_bv 64 (u8_val c1 P mod 9)) (Z_to_bv 64 ((A26D.u16D dg).1 `min` 40000)) (Z_to_bv 64 av) (Z_to_bv 64 (A + 16)) (Z_to_bv 64 40960) s8 s9 s10 s11 q3 q4 q5 q6) FR (Z_to_bv 64 AddrPS.f_memset) fc (@None word) m6 (seg_rom psegsS)).
  Proof.
    intros F d s s8 s9 s10 s11 sv loc FR fc m AOK c w d1 c1 A0R b0 IB1 IB2 IB3 ALO ARS ATR AB48 P UPC1 UPC2 c2 d2 IB21 IB22 IB23 PPOS2 PTOP2 av d3 U32R CUR0 PC2 CSV CDD bs st5 q0 q1 q2 qa5 qa6 qa7 q3 q4 q5 q6 m5 p A RBR LIVE dg CBS BSL BSB PCg m6 v13 v14 c6 MC6 MU6 WM6 WR6 SV6 LC6 LA6 LBL6 HP6 IB16 IB26 IB36 MEMI6 sa6 SA6 b06 PRA6 B06R ARNG Q48 DISP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
        intros HVN _ BNA.
        pose proof (rw_cells_split_CB psegsS m6 S_SC_ASTR [] 40001 sa6 [] [40000%nat; 1%nat] SA6 sum_astr48) as SP2.
        cbn [app mk_CB_cells] in SP2.
        destruct (proj1 (Startup_kit.rw_cells_app psegsS m6 S_SC_ASTR [_] _) SP2) as [SLO SHI].
        assert (E40 : Z.of_nat (cells_size [CB 40000 (firstn 40000 sa6)]) = 40000) by exact (cs_40000_48 _).
        rewrite E40 in SHI.
        assert (EA : bv_unsigned (Z_to_bv 64 S48_ASTR) = S_SC_ASTR) by (unfold S48_ASTR, S_SC_ASTR; apply unsigned_lit; lia).
        assert (EN : bv_unsigned (Z_to_bv 64 40000) = 40000) by (apply unsigned_lit; lia).
        assert (EZ : Z.to_nat 40000 = 40000%nat) by exact z2n_40000_48.
         
        eapply evt_cut.
        { eapply F_memset.memset_spec; [| exact MEMI6]. rewrite EA, EN, EZ. exact SLO. }
        cbv beta. intros ms7 PO7. unfold F_memset.memset_post in PO7.
        destruct PO7 as (z70 & z71 & z72 & za1 & za2 & za3 & za4 & za5 & za6 & za7 & z73 & z74 & z75 & z76 & m7
                         & -> & MU7 & WM7 & MI7 & FILL7).
        rewrite EA, EN in MU7. rewrite EA, EN, EZ in FILL7.
        rewrite (MState.ret_pc_even S48_RET_MEMSET) by (unfold S48_RET_MEMSET; cbn; lia).
         
        assert (SHI7 : rw_cells psegsS m7 (S_SC_ASTR + 40000) [CB 1 (firstn 1 (skipn 40000 sa6))]).
        { eapply (rw_cells_transport psegsS); [exact SHI| exact MU7| exact WM7| cbn [cells_size csize disjoint_from]; lia]. }
        destruct (skipn 40000 sa6) as [|w7 rest7] eqn:SK.
        { exfalso. destruct SA6 as [[Hwf _] _]. destruct Hwf as [Hl _]. change (length sa6 = 40001%nat) in Hl.
          pose proof (f_equal (@length _) SK) as L. rewrite length_skipn, Hl in L. vm_compute in L. discriminate L. }
        cbn [firstn] in SHI7.
        pose proof (rw_cells_CB1_C1 _ _ _ _ SHI7) as C17.
         
        eapply (s48_s5 _ w7 m7 FR fc); [exact MI7| unfold S48_ASTR; unfold S_SC_ASTR in C17; exact C17|].
        intros m8 MU8 WM8 MI8 NUL8.
         
        assert (FILL8 : rw_cells psegsS m8 S_SC_ASTR [CB 40000 (repeat (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 65) mod 256)) 40000)]).
        { eapply (rw_cells_transport psegsS); [exact FILL7| exact MU8| exact WM8| cbn [cells_size csize disjoint_from]; unfold S48_ASTR, S_SC_ASTR; lia]. }
        assert (CELL8 : rw_cells psegsS m8 S_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 65) 40000 ++ [Z_to_bv 8 0])]).
        { assert (NUL8' : rw_cells psegsS m8 (S_SC_ASTR + Z.of_nat 40000) [C1 (Z_to_bv 8 0)]).
          { rewrite n2z_40000_48. unfold S48_ASTR, S_SC_ASTR in *. exact NUL8. }
          pose proof (rw_cells_CB_join1 _ _ _ 40000 _ (Z_to_bv 8 0) FILL8 NUL8') as J8. rewrite s40000_48 in J8. exact J8. }
        assert (MU68 : munch [(S_SC_ASTR, S_SC_ASTR + 40001)] m6 m8).
        { eapply munch_trans.
          - eapply munch_weaken; [| exact MU7]. intros x X. cbn in X |- *. split; [| exact I].
            intros [Xa Xb]. apply (proj1 X). lia.
          - eapply munch_weaken; [| exact MU8]. intros x X. cbn in X |- *. split; [| exact I].
            intros [Xa Xb]. apply (proj1 X). unfold S48_ASTR, S_SC_ASTR in *. lia. }
        assert (WM68 : wmono psegsS m6 m8) by (eapply wmono_trans; [exact WM7| exact WM8]).
        pose proof (minvc_astr_store48 librep hp LR_FRAME_S F _ st5 m6 m8 _ _ AOK MC6 MU68 WM68 MI8 CELL8 AstrOk.astr_ok_fill) as MC8.
        assert (SPA : S_SC_ASTR + 40001 <= ac_sp F - S_DS_FRAME).
        { unfold S_SC_ASTR, ARM_STACK_S, S_DS_FRAME in *. lia. }
        assert (SV8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
        { eapply (rw_cells_transport psegsS); [exact SV6| exact MU68| exact WM68
            | rewrite CSV; cbn [disjoint_from]; unfold S_DS_SAVES_OFF in *; lia]. }
        assert (LC8 : rw_cells psegsS m8 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
        { eapply (rw_cells_transport psegsS); [exact LC6| exact MU68| exact WM68| cbn [cells_size csize disjoint_from]; lia]. }
        assert (KB8 : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b ->
                        ~ (S_SC_ASTR <= a < S_SC_ASTR + 40001)).
        { intros b a Hb Hr.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ b HP6
                        (in_or_app _ _ _ (or_introl Hb))) as RR.
          destruct RR as (A0 & _ & N0 & RA & IMG). unfold S_SC_ASTR in *. lia. }
        assert (PRA8 : presS F (winArmS F) m m8).
        { eapply PA_fr_lib.presS_trans; [exact PRA6|]. exact (presS_astr48 F _ m6 m8 KB8 SPA MU68 WM68). }
        assert (CBS8 : rw_cells psegsS m8 (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)]).
        { assert (CBS6 : rw_cells psegsS m6 (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)]).
          { pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
            eapply (rw_cells_transport psegsS); [exact CBS| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]].
            rewrite ?length_map. unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S, zlength in *. lia. }
          pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
          eapply (rw_cells_transport psegsS); [exact CBS6| exact MU68| exact WM68| cbn [cells_size csize disjoint_from]].
          rewrite ?length_map. unfold S_SC_ASTR, zlength in *. lia. }
        eapply DISP; [exact MC8| exact MI8| exact SV8| exact LC8| exact PRA8| exact HVN| exact CBS8| exact CELL8].
  Qed.

   
  Lemma call48_body :
    forall (F : actxS),
    forall (d : DS),
    forall (s : PState),
    forall (t0 : word),
    forall (sv : list word),
    forall (loc : list byte),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (AR : arm_room d),
    forall (LSV : length sv = 13%nat),
    forall (FC : frm0 fc),
    forall (GR1 : 1 <= @d_steps bptr zt zobj d),
    forall (XK : ExitKitP.exit_kitP m),
    forall (slot : N),
    forall (e : handle zobj),
    forall (d1 : DS),
    forall (y13 y14 y15 y16 : word),
    let c1 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    let pv : Z := hget0_siteS.hget0_a0S c (@Some (N * handle zobj) (slot, e)) in
    forall (A0R : 0 <= pv < 2 ^ 64),
    forall (SL : (slot < 16)%N),
    forall (EE : e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj)),
    forall (HK : @h_kind zobj e = K_GZ),
    forall (P0 : 0 < pv),
    let b0 : Z := if @d_fe bptr zt zobj d1 <=? @d_pc bptr zt zobj d1 then 0 else znth (@d_prog bptr zt zobj d1) (@d_pc bptr zt zobj d1) in
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : @ATOP rc <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME),
    forall (ATR : ac_sp F + S_TR_FRAME <= ac_ab F),
    forall (AB48 : ac_ab F <= 2 ^ 47),
    let P : list byte := to_bytes (@d_prog bptr zt zobj d1) in
    let c2 : vmc := set_pc c1 (u8_pc c1) in
    let d2 : DS := @sd_pc bptr zt zobj d1 (u8_pc c1) in
    forall (PPOS2 : 0 < ac_pay F),
    forall (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc),
    let av : Z := (S_A11_proof.u32D d2).1 in
    let d3 : DS := (S_A11_proof.u32D d2).2 in
    forall (U32R : 0 <= av < 2 ^ 32),
    forall (CDD : cstr_siteG_S.CSTR_DEPTH_S <= 20608),
    forall (bs : list Z),
    forall (st5 : PState),
    forall (p : bptr),
    forall (A : Z),
    forall (LIVE : @d_live bptr zt zobj (A26D.takeD 255 d3).2 + (16 + @zlength Z bs) <= 4194304),
    let dg : DS := @zinl_mallocO_r2.zgrant zt zobj (A26D.takeD 255 d3).2 p (16 + @zlength Z bs) in
    forall (BSL : 1 <= @zlength Z bs <= Z.of_N 255 + 1),
    forall (BSB : @Forall Z (λ v : Z, 0 <= v < 256) bs),
    forall (PCg : @d_pc bptr zt zobj dg <= @d_fe bptr zt zobj dg),
    let c6 : vmc := set_pc (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs)) (P_u16_u64.u16_fun (mv_frame_end (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs))) (to_bytes (@d_prog bptr zt zobj dg)) (mv_pc (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs)))).2 in
    let d7 : DS := (A26D.u16D dg).2 in
    forall (DI6 : dinv d7),
    forall (WR6 : 0 <= (A26D.u16D dg).1 < 65536),
    forall (IB16 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d7) <= ac_pay F),
    forall (IB36 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d7) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (b06 : byte),
    forall (B06R : 0 <= @bv_unsigned 8 b06 < 2 ^ 8),
    forall (ARNG : 0 < A + 16 < 2 ^ 64),
    let str : list Z := GzPutArmsS.cstr_before_nul bs in
    let Q48 : machine_state → Prop := λ ms' : machine_state, @implM PState psegsS (Z * DS) (match GzPrintfArmS.gz_of (@Some (N * handle zobj) (slot, e)) with | @Some _ (slot, hn, g) => ' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPrintf_m.gzprintf_x ZHooksS.zgS hk g (GzPrintfArmS.pf_fmt (Z.to_N b0 mod 9)) (GzPrintfArmS.pf_args (Z.to_N b0 mod 9) av str (if GzPrintfArmS.ASTR_MAX <? (A26D.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26D.u16D dg).1)));; @GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') hn;;; @znote PState bptr ps_so set_so_ps (DslBytes.s "gz_printf fmt=" ++ udecZ (Z.of_N (Z.to_N b0 mod 9)) ++ DslBytes.s " w=" ++ udecZ (if GzPrintfArmS.ASTR_MAX <? (A26D.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26D.u16D dg).1) ++ DslBytes.s " rc=" ++ sdecZ r ++ DslBytes.s " err=" ++ sdecZ (GzPrintfArmS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <=? 0 then DSL_LIBERR else DSL_OK) | @None _ => @ret PState bptr zt zobj Z DSL_SKIP end d7) st5 (@arm_postS rc librep hp F 48 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms' in
    forall (m' : mem),
    forall (x5 x6 x7 x9 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (MI' : mem_inv psegsS m'),
    forall (SV' : rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (@map word cell C8 sv)),
    forall (LC' : rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc]),
    forall (PR' : presS F (winArmS F) m m'),
    forall (DH7 : @d_h bptr zt zobj d7 = @d_h bptr zt zobj d),
    forall (EIN : @In (handle zobj) e (@d_h bptr zt zobj d7)),
    forall (g : GzStateS.gzst),
    forall (HPG : @h_p zobj e = @Some zobj (ZO_gz g)),
    forall (HPG7 : @h_p zobj (@nthN (handle zobj) slot (@d_h bptr zt zobj d7) (@h_empty zobj)) = @Some zobj (ZO_gz g)),
    forall (LA8' LBL8 : list block),
    forall (LR8 : librep m' d7 (pws c6) ((p, mv_arena c6, 16 + @zlength Z bs) :: LA8') LBL8),
    forall (MNL8 : @MemInvScNL rc hp F d7 st5 m' c6 ((p, mv_arena c6, 16 + @zlength Z bs) :: LA8') LBL8 (Z_to_bv 64 (zt_errno (@d_t bptr zt zobj d7)))),
    forall (WF8 : @vm_wf zt zobj d7),
    forall (HP8 : @RHEAP rc st5 (ac_lb F ++ ((p, mv_arena c6, 16 + @zlength Z bs) :: LA8') ++ LBL8) m'),
    forall (B18 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (B28 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d7) <= ac_pay F),
    forall (B38 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d7) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (SYS8 : TrampSysStmtS.sys_cells m' (zt_sys (@d_t bptr zt zobj d7))),
    forall (GZB8 : ∀ (i : N) (g : GzStateS.gzst), (i < 16)%N → @h_p zobj (@nthN (handle zobj) i (@d_h bptr zt zobj d7) (@h_empty zobj)) = @Some zobj (ZO_gz g) → GzBoundS.gz_runU (@d_steps bptr zt zobj d7) g),
    let blk0 : block := ((p, A, 16 + @zlength Z bs) : block) in
    forall (HINV8 : GzStateP.gz_handle_inv psegsS GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC m' (LibBlkMap.bmap (@d_blocks bptr zt zobj d7) LBL8) pv g),
    forall (PTR : 0 < pv ∧ pv mod 8 = 0),
    forall (PERM8 : @Permutation.Permutation N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d7)) (Spec.DslSpec.LibInvD.slots_blks (@d_h bptr zt zobj d7))),
    forall (LBLR8 : LibBlkMap.lbl_rel (@d_blocks bptr zt zobj d7) LBL8),
    forall (ND8 : @List.NoDup N (@map (N * (bptr * Z)) N (@fst N (bptr * Z)) (@d_blocks bptr zt zobj d7))),
    forall (GIH : GzStateP.gz_in_heap (LibBlkMap.bmap (@d_blocks bptr zt zobj d7) LBL8) g ([] ++ LBL8)),
    forall (M7 : mf (0 + (0 + 0) + 0) d d7),
    forall (MN7 : @d_alloc_n bptr zt zobj d <= @d_alloc_n bptr zt zobj d7 <= @d_alloc_n bptr zt zobj d + (0 + (0 + 0) + 0)),
    forall (MO7 : @d_out_bytes bptr zt zobj d <= @d_out_bytes bptr zt zobj d7 <= @d_out_bytes bptr zt zobj d + 239 * (0 + (0 + 0) + 0)),
    forall (MS7 : @d_steps bptr zt zobj d7 = @d_steps bptr zt zobj d),
    forall (ROOM8 : arm_room d7),
    forall (SPR : ac_lo F + GzPrintfSw.GZPRINTF_STACK_S GzRocDS.GZERROR_STACK_INST_P <= ac_sp F - S_DS_FRAME),
    forall (SP16 : (ac_sp F - S_DS_FRAME) mod 16 = 0),
    forall (RUNg : GzBoundS.gz_runU (@d_steps bptr zt zobj d - 1) g),
    forall (STP8 : 0 <= @d_steps bptr zt zobj d7 <= @d_budget bptr zt zobj d7),
    forall (BUD8 : 0 <= @d_budget bptr zt zobj d7 <= @d_step_max bptr zt zobj d7),
    forall (SUM62 : GzBoundS.gz_sum g < 2 ^ 62),
    forall (STRB : @Forall Z (λ v : Z, 0 < v < 256) str),
    forall (BSL' : 1 <= @zlength Z bs <= 256),
    forall (BLS : GzWrite_m.byte_list str),
    forall (SLEN : Z.of_nat (length str) + 1 <= @zlength Z bs),
    forall (SR : 0 < A + 16 ∧ A + 16 + Z.of_nat (length str) + 1 <= A + 16 + @zlength Z bs < 2 ^ 64),
    forall (XIN : ∀ a : Z, GzStateP.gzfp (LibBlkMap.bmap (@d_blocks bptr zt zobj d7) LBL8) pv g a → in_block LBL8 a),
    forall (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE → GzWriteRun.gz_wokw g),
    let wc : Z := if GzPrintfArmS.ASTR_MAX <? (A26D.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26D.u16D dg).1 in
    forall (WCR : 0 <= wc <= 40000),
    forall (SLN255 : (length str ≤ 255)%nat),
    forall (STALL8 : str_out F (blk0 :: LA8') GzVprintfS.STALL_A (@zlength Z GzPrintf_m.STALL_MSG + 1)),
    forall (can8 : word),
    forall (SSP8 : ssp_cells m' can8),
    forall (B0R : 0 <= b0 < 256),
    forall (AVR : 0 <= av < 2 ^ 32),
    forall (k : N) (RA : Z) (rg2 rg3 rg4 rg5 rg6 rg7 : word), (Z.to_N b0 mod 9)%N = k -> (k < 9)%N -> bv_unsigned (Z_to_bv 64 RA) mod 2 = 0 -> MState.ret_pc (Z_to_bv 64 RA) = Z_to_bv 64 RA -> (forall (Q : machine_state -> Prop) (m0 : mem) (F0 : bvmap 5 word) (fc0 : bv 32) (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word), evt psegsS Q (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F0 (Z_to_bv 64 S48_RET_PF) fc0 None m0 (seg_rom psegsS)) -> evt psegsS Q (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F0 (Z_to_bv 64 RA) fc0 None m0 (seg_rom psegsS))) -> GzVprintfS.args_vp GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient m' (GzCallConcP.gzc_bmap (d_blocks d7) LBL8) pv g ((ac_lb F ++ blk0 :: LA8') ++ LBL8) (wz (ac_sp F - S_DS_FRAME)) (wz RATP) [rg2; rg3; rg4; rg5; rg6; rg7] (GzPrintfArmS.pf_args k av str wc) -> Printf_ref2s.star_args_ok (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k av str wc) -> Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) (GzPrintfArmS.pf_args k av str wc) -> evt psegsS Q48 (MS (mkR (Z_to_bv 64 RA) (wz (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 pv) (Z_to_bv 64 (S48_FMTA k)) rg2 rg3 rg4 rg5 rg6 rg7 (Z_to_bv 64 pv) (Z_to_bv 64 (Z.of_N k)) (Z_to_bv 64 wc) (Z_to_bv 64 av) (Z_to_bv 64 (A + 16)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m' (seg_rom psegsS)).
  Proof.
    intros F d s t0 sv loc FR fc m AOK c AR LSV FC GR1 XK slot e d1 y13 y14 y15 y16 c1 pv A0R SL EE HK P0 b0 A16 ALO ARS ATR AB48 P c2 d2 PPOS2 PTOP2 av d3 U32R CDD bs st5 p A LIVE dg BSL BSB PCg c6 d7 DI6 WR6 IB16 IB26 IB36 b06 B06R ARNG str Q48 m' x5 x6 x7 x9 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI' SV' LC' PR' DH7 EIN g HPG HPG7 LA8' LBL8 LR8 MNL8 WF8 HP8 B18 B28 B38 SYS8 GZB8 blk0 HINV8 PTR PERM8 LBLR8 ND8 GIH M7 MN7 MO7 MS7 ROOM8 SPR SP16 RUNg STP8 BUD8 SUM62 STRB BSL' BLS SLEN SR XIN WOKW wc WCR SLN255 STALL8 can8 SSP8 B0R AVR.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    intros k RA rg2 rg3 rg4 rg5 rg6 rg7 FK KR RAE RPC RAW AVP STAR NOG.
          unfold Q48. apply evt_done.
          cbn [GzPrintfArmS.gz_of]. rewrite HPG. cbv iota zeta. rewrite FK. fold wc.
           
          destruct (GzPrintfPieces48.pf48_pieces2_some k av str wc KR AVR STRB SLN255 WCR) as (ps & r0 & EPS & R0B).
          pose proof (GzPrintfRunPf.pr_runP g k av str wc WOKW BLS) as RUNL.
          pose proof (GzRunFacts.gz_runS_of_runL _ _ _ _ _ _ RUNL) as RUNS.
          pose proof (SysCellsP.sys_cells_wf _ _ _ _ SYS8) as SWF8.
          destruct (RUNS (ZHooksS.gs0 d7) eq_refl SWF8) as (a0' & gh' & EQR & S32R & CFGR & EVR & TKR & NTR & RQR & PKR & SWR & RR).
          idtac "S48_RUN".
           
          destruct (fmt_ro48 k KR) as (ROB & P1 & FLO & FHI & FBY & ILO & IHI).
          assert (SSB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.STATIC_SPLIT <= 2^64)
            by (apply Z.leb_le; vm_compute; reflexivity).
          assert (FBA : bytes_at psegsS m' (S48_FMTA k) (F_fmt_fp_lib.zb (GzPrintfArmS.pf_fmt k))).
          { apply Stdio_kit2.fmt_bytes_at; [exact MI' | exact ROB | clear - FLO; lia | clear - FHI SSB; unfold Prelim.zlength in *; lia]. }
          assert (FROM : forall i, 0 <= i < Prelim.zlength (GzPrintfArmS.pf_fmt k) ->
                           seg_rom psegsS (Mem.wa (S48_FMTA k + i)) <> None).
          { intros i Hi. apply (ro_bytes_b_rom48 _ _ _ ROB). rewrite F_fmt_fp_lib.zb_length.
            unfold Prelim.zlength in Hi. clear - Hi. lia. }
          assert (FNF : forall x, S48_FMTA k <= x < S48_FMTA k + Prelim.zlength (GzPrintfArmS.pf_fmt k) ->
                          ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d7) LBL8) pv g x).
          { intros x Hx FP. apply XIN in FP. destruct FP as (kb & Hk & Hr).
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8
                          (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk))))) as (_ & _ & _ & _ & R5).
            clear - R5 Hr Hx ILO IHI. lia. }
          assert (POSB : GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g + r0 <= GzStateS.GZ_OFF_MAX).
          { unfold GzBoundS.gz_sum in SUM62. clear - SUM62 R0B. unfold GzStateS.GZ_OFF_MAX. lia. }
          idtac "S48_FMT".
           
          assert (SPA : ATOP <= ac_sp F - S_DS_FRAME) by (clear - ALO ARS; unfold ARM_STACK_S in ARS; lia).
          assert (TK : 0 <= GzVprintfS.GZVPRINTF_TICKS_S <= ARM_TICKS_MAX) by (split; apply Z.leb_le; vm_compute; reflexivity).
          assert (DP : 0 <= GzPrintfSw.GZPRINTF_STACK_S GzRocDS.GZERROR_STACK_INST_P) by (apply Z.leb_le; vm_compute; reflexivity).
          pose proof (GzArmCallP.minv_gz_call_pre librep hp F d7 st5 m' c6 (blk0 :: LA8') LBL8 (ac_sp F - S_DS_FRAME)
                        (GzPrintfSw.GZPRINTF_STACK_S GzRocDS.GZERROR_STACK_INST_P) GzVprintfS.GZVPRINTF_TICKS_S (Z_to_bv 64 RA) fc
                        AOK MNL8 LR8 LR_BLKS DI6 ROOM8 DP SPR ltac:(unfold GzArmCallP.gzarm_sp; lia) SP16 TK RAE FC
                        (LOC F m m' XK PR')) as CP.
          idtac "S48_PRE".
           
          assert (XS48 : forall x, bv_unsigned (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) - 48 <= x <
                                   bv_unsigned (Z_to_bv 64 (ac_sp F - S_DS_FRAME)) ->
                           ~ GzCallP.gz_xsys AddrPS.d_fabsent GzCallConcP.gzc_sched_fp (Z_to_bv 64 RATP) x).
          { pose proof CP as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _).
            assert (D48 : 48 <= GzPrintfSw.GZPRINTF_STACK_S GzRocDS.GZERROR_STACK_INST_P) by (apply Z.leb_le; vm_compute; reflexivity).
            intros x Hx. pose proof (@ATOP_lo rc) as HA0.
            unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
            intros [H|[H|H]].
            - clear - H Hx LOD SAP EAP HATOP HA0 D48. lia.
            - clear - H Hx LOD SAP EAP HATOP HA0 D48. lia.
            - pose proof (GzCallConcP.gzc_sched_below _ H) as SB. clear - SB Hx LOD SAP EAP HATOP HA0 D48. lia. }
          idtac "S48_XS48".
          destruct a0' as [r g'].
           
          eapply implMD_bind.
          { refine (@ZliftSRefileP.zliftS_refile _ raw_malloc raw_free psegsS _ ZHooksD.G0 _ snd (GzPrintfRunPf.pr_post g) 16 16 d7
                      slot g st5 _ _ RUNL _ SWF8 HPG7 PERM8 ND8 (proj1 (di_ids _ DI6)) _ _ _).
            - intros a kept (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
              + exact (proj1 (proj2 (RW WM))).
              + destruct (RN WM) as [-> PK]. exact PK.
            - pose proof (vw_alloc_n _ WF8) as AN8. clear - AN8. lia.
            - destruct ROOM8 as (_ & RM82 & _). unfold ARM_TICKS_MAX in RM82. clear - RM82. lia.
            - refine (ZliftSExitErrnoP.zliftS_exit_implM_errno psegsS _ ZHooksD.G0 _ d7 (r, g') gh' st5 _ _ EQR _).
              idtac "S48_BIND".
              unfold GzPrintf_m.gzprintf_x. rewrite EPS.
              lazymatch goal with
              | |- Monad.implM _ _ _ _ (MS (mkR ?w1 ?w2 ?w3 ?w4 ?w5 ?w6 ?w7 ?w8 ?w9 ?w10 ?w11 ?w12 ?w13 ?w14 ?w15 ?w16 ?w17 ?w18
                                              ?w19 ?w20 ?w21 ?w22 ?w23 ?w24 ?w25 ?w26 ?w27 ?w28 ?w29 ?w30 ?w31) _ _ _ _ _ _) =>
                  eapply (GZPRINTF F (blk0 :: LA8') w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21
                            w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 FR fc m' st5 d7 (ac_lb F ++ blk0 :: LA8') LBL8 pv g
                            (ac_lo F) (ac_ab F) (S48_FMTA k) (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k av str wc)
                            ps r0 can8)
              end.
              all: first
                [ (apply unsigned_lit; first [ exact A0R | (clear - SR; lia) ])
                | exact (proj1 PTR)
                | exact (conj HINV8 GIH)
                | exact CP
                | exact FBA
                | exact FBY
                | exact P1
                | exact FLO
                | exact FHI
                | exact FROM
                | exact FNF
                | exact XS48
                | exact AVP
                | exact EPS
                | exact POSB
                | exact STAR
                | exact NOG
                | exact SSP8
                | exact STALL8
                | reflexivity
                | (match goal with |- ?G => idtac "S48_GZPRINTF_LEFT" G end; fail 1) ]. }
          idtac "S48_CALL_POST".
           
          cbv beta. intros rg d9 st9 ms9 ((PO9 & EA9 & ZX9 & AN9 & SO9 & ZE9) & RF9).
          cbn [fst snd] in EA9, ZX9, AN9, RF9, ZE9. subst rg. cbn [fst snd] in RF9, ZE9.
          unfold GzVprintfS.gzv_post in PO9. cbv beta iota zeta in PO9.
          destruct PO9 as (o9a & o9b & o9c & o9d & o9e & o9f & o9g & o9h & o9i & o9j & o9k & o9l & o9m & o9n & F9 & fc9 & m9 & LBL9
                           & -> & POST9 & BKEEP9 & LKEEP9 & AH9).
          idtac "S48_POST_FACTS".
           
          assert (HA9 : ATOP <= bv_unsigned (Z_to_bv 64 (ac_sp F - S_DS_FRAME))).
          { pose proof CP as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _ & _ & HATOP & _) & _). clear - LOD HATOP DP. lia. }
          pose proof (GzVprintfNarrowS.gz_call_post_narrowS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HA9 POST9) as POST9n.
          assert (XIN9 : forall a, (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d7) LBL8) pv g a
                                    \/ (GzStateP.gzfp (LibBlkMap.bmap (d_blocks d9) LBL9) pv g' a /\ in_block LBL8 a)) ->
                                   in_block LBL8 a).
          { intros a [Ha|[_ Ha]]; [exact (XIN a Ha)| exact Ha]. }
           
          assert (AN79 : d_alloc_n d7 <= d_alloc_n d9 <= d_alloc_n d7 + 16 /\ d_alloc_n d9 < 2^31).
          { rewrite AN9, TKR. cbn [ZHooksS.gs_tick ZHooksS.gs0].
            destruct ROOM8 as (_ & RM82 & _). unfold ARM_TICKS_MAX in RM82.
            pose proof (vw_alloc_n _ WF8) as AN8.
            first
              [ (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - AN8 RM82 NTR; lia);
                 clear - AN8 RM82 NTR; lia)
              | (lazymatch goal with
                 | |- context [?TKf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunS.gz_ntick ?l) ?t0] =>
                     assert (TSM : forall n t, 0 <= t -> t + Z.of_nat n < 2^32 -> TKf n t = t + Z.of_nat n)
                       by (clear; induction n as [|n IH]; intros t H0 H1; cbn [TKf]; [lia|];
                           rewrite IH by lia; rewrite ZliftSRefileP.rf_m32_small by lia; lia)
                 end;
                 rewrite TSM by (clear - AN8 RM82 NTR; lia); clear - AN8 RM82 NTR; lia)
              | (match goal with |- ?G => idtac "AN79_LEFT" G end; fail 1) ]. }
          assert (AN9R : 0 <= d_alloc_n d9 < 2^31) by (pose proof (vw_alloc_n _ WF8) as AN8; clear - AN79 AN8; lia).
          idtac "S48_AN79".
           
          assert (SPR9 : ac_lo F <= ac_sp F - S_DS_FRAME <= GzArmCallP.gzarm_sp F)
            by (unfold GzArmCallP.gzarm_sp, ARM_STACK_S in *; lia).
          destruct (GzArmCallPf.minv_of_gz_call_post hp F d7 d9 st5 st9 m' m9 c6 (blk0 :: LA8') LBL8 LBL9 _
                      (ac_sp F - S_DS_FRAME) fc9 AOK SPR9 MNL8 POST9n XIN9 ZX9 AN9R SO9) as (MNL9 & PRC9 & MAG9 & FRM9 & NDB9 & IDS9).
          idtac "S48_POST_MINV".
           
          assert (MODEg' : GzStateS.gz_mode g' = GzStateS.gz_mode g).
          { destruct RR as (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
            - destruct (RW WM) as (WK' & _). cbn [snd] in WK'. rewrite WM. exact (proj1 (proj1 WK')).
            - destruct (RN WM) as [EG _]. injection EG as _ EG. rewrite EG. reflexivity. }
          assert (SELFEQ : GzStateS.gz_self g' = GzStateS.gz_self g).
          { destruct RR as (RW & RN & _). destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
            - destruct (RW WM) as (_ & _ & SE & _). exact SE.
            - destruct (RN WM) as [EG _]. injection EG as _ EG. rewrite EG. reflexivity. }
          idtac "S48_MODE".
          assert (NDG : List.NoDup (GzStateS.gz_blks g)).
          { pose proof (Permutation.Permutation_NoDup PERM8 ND8) as NDS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks in NDS.
            pose proof (nodup_flat_map_in48 _ _ e NDS EIN) as X. cbv beta in X. rewrite HPG in X. exact X. }
          assert (GE : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzGrowS.gz_entry g).
          { intros WM. pose proof (WOKW WM) as (WK & WX). split.
            - split; [exact NDG|]. split; [right; split; [exact WM| exact (conj WK WX)]|]. split.
              + intros SZ. pose proof WK as (_ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _).
                destruct (SZ0 SZ) as (I0 & O0 & _). split; [exact I0| exact O0].
              + exact (proj1 WX).
            - intros RM. exfalso. rewrite WM in RM. unfold GzStateS.GZ_WRITE, GzStateS.GZ_READ in RM.
              first [discriminate RM | lia]. }
          assert (BNDg : GzBoundS.gz_bndU g).
          { split; [exact (proj1 RUNg)|]. unfold GzBoundS.gz_sum in *. clear - SUM62. unfold GzBoundS.GZ_BND. lia. }
          assert (GROW : GzGrowS.grow (Z.max 0 r0) g g').
          { destruct (Z.eq_dec (GzStateS.gz_mode g) GzStateS.GZ_WRITE) as [WM|WM].
            - pose proof (GzPrintfRunPf.gzprintf_grow g (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k av str wc)
                            (ZHooksS.gs0 d7) (r, g') gh' (GE WM) BNDg
                            (fun _ => proj1 (proj2 (proj2 HINV8) WM)) SWF8 EQR) as G.
              unfold GzGrowS.gzprintf_bound in G. rewrite EPS in G. exact G.
            - destruct RR as (_ & RN & _). destruct (RN WM) as [EG _]. injection EG as _ EG. subst g'.
              unfold GzGrowS.grow. intros L. split; [exact L| clear; lia]. }
          idtac "S48_GROW".
           
          pose proof POST9n as ((MI9 & STK9 & AUX9' & RH9 & LRB9 & RP9 & SYSC9 & ERRC9 & SCH9 & KEEP9) & XP9 & NDB9' & IDS9').
          pose proof RF9 as (FB & nb & INCF & EB9 & DH9 & PERM9 & NDB9r & FRESH9).
          assert (NDL9 : List.NoDup (map blk_id LBL9)).
          { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH9) as ND.
            rewrite !map_app in ND. exact (HStoreKitS.nodup_app_r37 _ _ ND). }
          destruct (ZliftSRefileP.refile_lbl d7 d9 FB nb LBL8 LBL9 EB9 LBLR8 LRB9 ND8 NDB9' NDL9 LKEEP9) as (NL & EL9 & LRNB).
          pose proof HINV8 as ((pa8 & ma8 & ia8 & oa8 & nx8 & sq8 & jk8 & hw8 & ef8 & rs8 & fn8 & ni8 & no8 & ao8 & pd18 & pd28
                                & zr18 & zr28 & BI8 & _) & _).
           
          assert (LT7 : Forall (fun x => Z.of_N (fst x) < d_alloc_n d7) (d_blocks d7)) by exact (proj1 (di_ids _ DI6)).
          assert (HLEN : (N.to_nat slot < length (d_h d7))%nat) by (rewrite (vw_h_len _ WF8); lia).
           
          pose proof (proj1 AH9) as H9h.
          pose proof H9h as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BI9 & _) & _).
          assert (DJ9 : forall k1 k2, In k1 LBL9 -> In k2 LBL9 -> blk_id k1 <> blk_id k2 ->
                          blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1).
          { intros k1 k2 I1 I2 NE.
            exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k1 k2 RH9
                     (in_or_app _ _ _ (or_intror I1)) (in_or_app _ _ _ (or_intror I2)) NE). }
          pose proof (GzPostFootS.gzfp_narrow_entryS d7 d9 LBL8 LBL9 slot g g' 16 pv ND8 LBLR8 LT7 PERM8 HLEN HPG7 BI8 RF9
                        LRB9 NDL9 LKEEP9 BI9 SELFEQ DJ9) as XSUB.
          idtac "S48_XSUB".
          pose proof (GzPostFootS.gz_call_post_monoS _ _ _ _ _ _ _ _ rpres_mono48 _ _ _ _ _ _ _ _ _ _ _ _ _ _ XSUB POST9n)
            as POST9e.
          destruct (GzRefileMachS.refile_mach hp F d7 d9 st5 st9 m' m9 c6 (blk0 :: LA8') LBL8 LBL9 (ac_sp F - S_DS_FRAME) fc9
                      slot g g' 16 AOK SPR9 MNL8 POST9e SL HPG7 BI8 PERM8 ND8 LBLR8 RF9) as (M2 & M3).
          idtac "S48_REFILE_MACH".
          set (HE4 := {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |} : handle DslZlibS.zobj).
          set (HS4 := set_nthN slot (d_h d9) HE4).
          set (d4 := sd_h d9 HS4).
          assert (EN : nthN slot (d_h d7) h_empty = e) by (rewrite DH7; symmetry; exact EE).
          assert (ET9 : d_t d9 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d7) (DslZlibS.zt_sys (d_t d9)))
                                                  (DslZlibS.zt_errno (d_t d9))) by exact (f_equal d_t ZX9).
          assert (EA9' : d_arena d9 = d_arena d7) by exact (f_equal d_arena ZX9).
          assert (OB9 : d_out_bytes d9 = d_out_bytes d7) by exact (f_equal d_out_bytes ZX9).
          assert (PC4 : d_pc d4 <= d_fe d4).
          { change (d_pc d4 <= d_fe d4) with (d_pc d9 <= d_fe d9). rewrite ZX9. exact (proj1 ROOM8). }
           
          assert (ER9 : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d9) < 2 ^ 31).
          { pose proof (LR_ZTINV _ _ _ _ _ LR8) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ER8).
            change (GzRdErrno.erange (DslZlibS.zt_errno (d_t d9))).
            refine (eq_ind_r GzRdErrno.erange (GzWrErrno.gzprintf_x_errno ZHooksD.G0 _ _ _ (ZHooksS.gs0 d7) _ gh' _ EQR) ZE9).
            exact ER8. }
          assert (ZT4 : ZtInvU.ztinv d4).
          { pose proof (ztinv_t48 d7 (DslZlibS.zt_sys (d_t d9)) (DslZlibS.zt_errno (d_t d9)) ER9 (LR_ZTINV _ _ _ _ _ LR8)) as ZT7.
            refine (HStoreKitS.ztinv_refile37 _ d4 slot HE4 ZT7 _ _ _ _ _).
            - change (d_t d4) with (d_t d9). rewrite ET9. reflexivity.
            - change (d_h d4) with HS4. unfold HS4. rewrite DH9. reflexivity.
            - intros z ds H. unfold HE4 in H. discriminate H.
            - intros z st0 H. unfold HE4 in H. discriminate H.
            - intros g0 Hp. unfold HE4 in Hp. cbn [h_p] in Hp. injection Hp as Eg0. subst g0.
              unfold HE4. cbn [h_n].
              pose proof (LR_ZTINV _ _ _ _ _ LR8) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _).
              destruct (ZSM e g EIN HPG) as [[MM NN]|[MM NN]]; [left | right];
                (split; [rewrite MODEg'; exact MM | exact NN]). }
          idtac "S48_ZT4".
          assert (LR4 : librep m9 d4 (pws c6) (blk0 :: LA8') LBL9).
          { refine (LR_REFILE_GZ m' m9 d7 d4 (pws c6) (blk0 :: LA8') LBL8 LBL9 slot g g' (DslZlibS.zt_sys (d_t d9))
                      (DslZlibS.zt_errno (d_t d9)) FB nb NL LR8 SL HPG7 _ _ _ INCF _ EL9 LRNB ND8 _ _ ZT4 _ M2 M3).
            - change (d_h d4) with HS4. unfold HS4, HE4. rewrite DH9, EN. reflexivity.
            - change (d_t d4) with (d_t d9). exact ET9.
            - change (d_arena d4) with (d_arena d9). exact EA9'.
            - change (d_blocks d4) with (d_blocks d9). exact EB9.
            - change (d_blocks d4) with (d_blocks d9). exact NDB9'.
            - change (d_blocks d4) with (d_blocks d9). change (d_h d4) with HS4.
              unfold HS4, HE4. rewrite DH9. unfold ZliftSRefileP.gz_refile_h in PERM9. rewrite EN in PERM9. exact PERM9.
            - exact (proj1 AH9). }
          idtac "S48_LR4".
           
          pose proof MNL9 as (V9 & REL9 & WF9 & _ & _ & HP9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI9 & ST9 & _).
          pose proof WF9 as WF90. destruct WF90 as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ WHL9 WH9 _ _ _ _].
          assert (HSR9 : hs_rel hp (d_h d9) (mv_h c6)).
          { pose proof REL9 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                & _ & _ & H & _). exact H. }
          assert (EN9 : nthN slot (d_h d9) h_empty = e) by (rewrite DH9; exact EN).
          assert (HSR4 : hs_rel hp HS4 (mv_h c6)).
          { unfold HS4. rewrite set_nthN_set_nth. apply (HStoreKitS.hs_rel_set_nth37 hp _ _ _ HE4 h_empty HSR9).
            intros [[kq p0] n] HR. rewrite <- nthN_nth, EN9 in HR. unfold HE4. cbn in HR |- *.
            destruct HR as (Hk & Hhp & Hp & Hn). rewrite HPG in Hhp. pose proof (LR_HP_NZ _ _ Hhp) as PNZ4.
            split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ4 Hp; lia|]. split; [exact Hp | exact Hn]. }
          assert (WF4 : vm_wf d4).
          { apply HStoreKitS.vm_wf_sd_h37; [exact WF9 | unfold HS4; rewrite length_set_nthN; exact WHL9 |].
            unfold HS4. rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.Forall_set_nth; [exact WH9 |].
            assert (EIN9 : In e (d_h d9)) by (rewrite DH9; exact EIN).
            pose proof (proj1 (Forall_forall _ _) WH9 e EIN9) as (W1 & W2). cbv beta in W1, W2 |- *. unfold HE4.
            cbn [h_kind h_n]. rewrite <- HK. split; [exact W1 | exact W2]. }
          idtac "S48_WF4".
          assert (SS9 : d_steps d9 = d_steps d7) by exact (f_equal d_steps ZX9).
          assert (GB4 : forall i g0, (i < 16)%N -> h_p (nthN i (d_h (sd_h d9 HS4)) h_empty) = Some (ZO_gz g0) ->
                          GzBoundS.gz_runU (d_steps (sd_h d9 HS4)) g0).
          { intros i g0 Hi Hg0. change (d_h (sd_h d9 HS4)) with HS4 in Hg0. change (d_steps (sd_h d9 HS4)) with (d_steps d9).
            rewrite SS9. unfold HS4 in Hg0. rewrite set_nthN_set_nth, nthN_nth in Hg0.
            destruct (N.eq_dec i slot) as [->|NE].
            - rewrite nth_set_nth_same in Hg0 by (rewrite WHL9; clear - SL; lia).
              unfold HE4 in Hg0. cbn [h_p] in Hg0. injection Hg0 as <-.
              rewrite MS7.
              destruct (GROW (proj1 RUNg)) as (LOWg' & SUMg').
              replace (d_steps d) with (d_steps d - 1 + 1) by lia.
              apply (GzBoundS_proof.gz_runU_step (d_steps d - 1) g g'); [lia| exact RUNg| exact LOWg'|].
              unfold GzBoundS.GZ_STEP. clear - SUMg' R0B. lia.
            - rewrite nth_set_nth_other in Hg0 by (intros HH; apply NE; apply N2Nat.inj; exact HH).
              rewrite <- nthN_nth, DH9 in Hg0. exact (GZB8 i g0 Hi Hg0). }
          idtac "S48_GB4".
          pose proof (HStoreKitS.minvnl_hstore37 hp F d9 HS4 st9 m9 m9 c6 (blk0 :: LA8') LBL9 _ [] AOK MNL9 (munch_refl [] m9)
                        (wmono_refl psegsS m9) MEMI9 (Forall_nil _) (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL9 HSR4) WF4 GB4) as NL4.
          assert (MC4 : MemInvSc librep hp F d4 st9 m9 c6)
            by (apply MemInvSc_NL; exists (blk0 :: LA8'), LBL9; split; [exact NL4 | exact LR4]).
          idtac "S48_MC4".
           
          rewrite RPC.
          apply PA_fr_lib.implM_prefix'.
          apply RAW.
           
          assert (LOC9 : rw_cells psegsS m9 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
          { eapply DrvAgree.rw_cells_magree; [exact MAG9 | exact LC' |].
            intros a Ha. cbn [cells_size csize] in Ha. try unfold GzArmCallP.gzarm_sp. clear - Ha. lia. }
          destruct (WriteKitP.rw_cells_CB_split2 _ _ _ 232 loc 112 ltac:(lia) LOC9) as (L112 & L120).
          destruct (WriteKitP.rw_cells_CB_split2 _ _ _ (232 - 112) (skipn 112 loc) 4 ltac:(lia) L120) as (L4 & L116).
          pose proof (S_A11_proof.rw_cells_cb4_c4S _ _ _ L4) as C4w.
          change (Z.of_nat 112) with 112 in C4w, L120, L4.
          idtac "S48_LOC9".
          eapply (s48_err _ (ac_sp F - S_DS_FRAME) _ m9 F9 fc9);
            [ (clear - SPA AL; lia)
            | (clear - ATR AB48; unfold S_DS_FRAME, S_TR_FRAME in *; lia)
            | (clear - A16; unfold S_DS_FRAME; Z.div_mod_to_equations; lia)
            | exact MEMI9 | exact C4w | ].
          intros mZ MUZ WMZ MIZ CZ.
          idtac "S48_ERR".
           
          pose proof (proj1 AH9) as (GR9 & _ & _).
          pose proof (HStoreKitS.gzrep_cells37 GRC.gz_defrepC GRC.gz_infrepC m9 _ pv g' GR9)
            as (CM' & CS' & CW' & CE' & (ma' & CMSG') & BIS' & P0' & P248' & GRG' & GMODE').
          pose proof GRG' as (_ & _ & RMODE' & _ & RSIZE' & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RERR' & _ & _).
          assert (PVA : pv + 248 <= ATOP).
          { pose proof BI8 as (k0 & K0 & A0 & S0).
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8
                          (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror (LibBlkMap.bmap_In _ _ _ _ K0))))))
              as (_ & _ & _ & R4 & _).
            clear - A0 S0 R4. lia. }
          assert (TRH : forall Aq cs, rw_cells psegsS m9 Aq cs -> Aq + Z.of_nat (cells_size cs) <= pv + 248 ->
                          rw_cells psegsS mZ Aq cs).
          { intros Aq cs H H2. eapply rw_cells_transport; [exact H | exact MUZ | exact WMZ |].
            cbn [disjoint_from]. split; [| exact I]. left. clear - H2 PVA SPA. lia. }
          assert (STT : GzqLeaf.gzerror_stores pv (GzStateS.gz_mode g') (ac_sp F - S_DS_FRAME + 112) = true).
          { unfold GzqLeaf.gzerror_stores, GzqLeaf.gz_mode_ok.
            rewrite (proj2 (Z.eqb_neq pv 0)) by (clear - PTR; lia).
            rewrite (proj2 (Z.eqb_neq (ac_sp F - S_DS_FRAME + 112) 0)) by (clear - SPA AL; lia).
            destruct GMODE' as [E0|E0]; rewrite E0; reflexivity. }
          idtac "S48_STT".
           
          eapply (InspectPlain.error _ pv (ac_sp F - S_DS_FRAME + 112) (GzStateS.gz_mode g') (GzStateS.gz_err g')
                    (ma' mod 2^64) mZ).
          + exact MIZ.
          + right. unfold GzqLeaf.gzerror_cells.
            split; [clear - PTR; lia|]. split; [exact P248'|]. split; [exact RMODE'|]. split; [exact RERR'|].
            split; [apply Z.mod_pos_bound; lia|].
            split; [exact (TRH _ _ CM' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
            split; [exact (TRH _ _ CE' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia))|].
            rewrite Z_to_bv_mod64.
            exact (TRH _ _ CMSG' ltac:(cbn [cells_size csize GzStateP.c4 GzStateP.c8]; clear - P0'; lia)).
          + right. split; [clear - SPA AL; lia|].
            split; [clear - ATR AB48; unfold S_TR_FRAME, S_DS_FRAME in *; lia|].
            split; [exists (Z_to_bv 64 0); exact CZ|]. right. clear - PVA SPA. lia.
          + intros w11 w12 w13 HNS. exfalso. rewrite STT in HNS. discriminate HNS.
          + intros mG w11 w12 w13 HS CQ MUG WMG MIG.
            idtac "S48_GZERR".
             
            rewrite (MState.ret_pc_even S48_RET_GZERR) by (unfold S48_RET_GZERR; cbn; lia).
            eapply (s48_note _ (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) (GzStateS.gz_err g') mG);
              [ first [exact RERR' | (unfold GzStateS.gz_s32 in RERR'; exact RERR')] | exact CQ |].
            apply evt_done. cbv beta.
            idtac "S48_NOTE_ENTRY".
             
            unfold GzPrintfArmS.gz_hstore. apply PA_fr_lib.implMD_modify_bind. cbv beta.
            change (sd_h d9 (set_nthN slot (d_h d9) HE4)) with d4.
            idtac "S48_MODIFY".
             
            replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in MUG by lia.
            pose proof (munch_trans _ _ _ _ MUZ MUG) as MU9G.
            pose proof (wmono_trans psegsS _ _ _ WMZ WMG) as WM9G.
            assert (VG : VAT psegsS mG (ac_sp F + S_V_OFF) c6).
            { unfold VAT in *. eapply rw_cells_transport; [exact V9 | exact MU9G | exact WM9G |]. rewrite vcells_size.
              cbn [disjoint_from]. split; [| exact I]. right. clear - A16. unfold S_V_OFF, S_DS_FRAME. lia. }
            assert (STG : stk psegsS mG (ac_lo F) (ac_sp F)).
            { destruct (stk_split psegsS m9 _ (ac_sp F - S_DS_FRAME + 112) _ ST9
                          ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [SA SBC].
              destruct (stk_split psegsS m9 _ (ac_sp F - S_DS_FRAME + 116) _ SBC
                          ltac:(clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia)) as [_ SC].
              pose proof (stk_of_rw_cells psegsS mG _ _ CQ) as SB5.
              cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in SB5.
              replace (ac_sp F - S_DS_FRAME + 112 + 4) with (ac_sp F - S_DS_FRAME + 116) in SB5 by (clear; lia).
              eapply (stk_merge psegsS mG _ (ac_sp F - S_DS_FRAME + 112)); [| | clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
              - eapply stk_transport_disjoint; [exact SA | exact MU9G | exact WM9G |].
                cbn [disjoint_from]. split; [| exact I]. left. clear; lia.
              - eapply (stk_merge psegsS mG _ (ac_sp F - S_DS_FRAME + 116)); [exact SB5 | |
                                                                            clear - ARS; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
                eapply stk_transport_disjoint; [exact SC | exact MU9G | exact WM9G |].
                cbn [disjoint_from]. split; [| exact I]. right. clear; lia. }
            assert (MCN : MemInvSc librep hp F d4 st9 mG c6).
            { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F _ _ st9 m9 mG
                        [(ac_sp F - S_DS_FRAME + 112, ac_sp F - S_DS_FRAME + 116)] c6 c6
                        AOK MC4 MU9G WM9G _ MIG STG VG (HStoreKitS.vm_rel_sd_h37 _ _ _ _ _ _ REL9 HSR4) WF4
                        eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (Z.le_refl _)).
              unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil]. cbn.
              clear - ARS. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia. }
            idtac "S48_MC5".
             
            change (232 - 112 - 4)%nat with 116%nat in L116.
            replace (ac_sp F - S_DS_FRAME + Z.of_nat 112 + Z.of_nat 4) with (ac_sp F - S_DS_FRAME + 116) in L116 by lia.
            assert (FR5 : rw_cells psegsS mG (ac_sp F - S_DS_FRAME)
                            [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 (skipn 4 (skipn 112 loc))]).
            { change [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 (skipn 4 (skipn 112 loc))]
                with ([CB 112 (firstn 112 loc)] ++ ([C4 (Z_to_bv 64 (GzStateS.gz_err g'))] ++ [CB 116 (skipn 4 (skipn 112 loc))])).
              apply HStoreKitS.rw_cells_join37.
              - eapply rw_cells_transport; [exact L112 | exact MU9G | exact WM9G |].
                cbn [disjoint_from cells_size csize]. split; [| exact I]. left. clear. lia.
              - match goal with |- rw_cells _ _ ?Ad _ => replace Ad with (ac_sp F - S_DS_FRAME + 112)
                                                           by (cbn [cells_size csize]; clear; lia) end.
                apply HStoreKitS.rw_cells_join37; [exact CQ|].
                match goal with |- rw_cells _ _ ?Ad _ => replace Ad with (ac_sp F - S_DS_FRAME + 116)
                                                           by (cbn [cells_size csize]; clear; lia) end.
                eapply rw_cells_transport; [exact L116 | exact MU9G | exact WM9G |].
                cbn [disjoint_from cells_size csize]. split; [| exact I]. right. clear. lia. }
            idtac "S48_FR5".
             
            assert (EQ9' : GzPrintf_m.gzvprintf_x (ZHooksS.hooksS ZHooksD.G0) g (concat ps) r0 (ZHooksS.gs0 d7)
                             = Prog.MRet ((r, g'), gh')).
            { pose proof EQR as E. cbv beta in E. unfold GzPrintf_m.gzprintf_x in E. rewrite EPS in E. exact E. }
            pose proof (gzv_res48 _ _ _ _ _ _ _ EQ9') as RES9. cbn [fst snd] in RES9.
            assert (ERR9 : -2^31 <= GzStateS.gz_err g' < 2^31)
              by (first [exact RERR' | (unfold GzStateS.gz_s32 in RERR'; exact RERR') | (unfold GzStateS.gz_s32 in RERR'; lia)]).
            assert (RVR : -2^31 <= r < 2^31).
            { destruct RES9 as [ER|[ER|[ER|ER]]]; rewrite ER;
                [exact ERR9 | lia | (unfold GzPrintf_m.Z_STREAM_ERROR; lia) | lia]. }
            assert (KR32 : 0 <= Z.of_N k < 2^32) by lia.
            assert (WC32 : 0 <= wc < 2^32) by lia.
            idtac "S48_RVR".
            eapply implMD_bind.
            { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof F
                        (ac_sp F - S_DS_FRAME) _ st9 mG c6 FMT48 (line48 (Z.of_N k) wc r (GzStateS.gz_err g'))
                        [Printf_model.PA_u (Z.of_N k); Printf_model.PA_u wc; Printf_model.PA_i r;
                         Printf_model.PA_i (GzStateS.gz_err g')] S48_NFMT []
                        [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 (skipn 4 (skipn 112 loc))]);
                first [ exact AOK | exact MCN | exact FR5 | exact FRM9
                      | (cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; unfold S_DS_FRAME; clear; lia)
                      | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
                      | (clear; lia)
                      | (clear - ARS; unfold ARM_STACK_S, S_DS_FRAME, S_VNOTE_DEPTH in *; lia)
                      | (apply bytes_at_nil; clear - SPA AL ATR AB48; unfold S_TR_FRAME, S_DS_FRAME in *; lia)
                      | (match goal with |- note_siteGS.fmt_static_S _ _ = true => vm_compute; reflexivity end)
                      | (match goal with |- note_siteGS.args_static_S _ _ => idtac end;
                         cbn [note_siteGS.args_static_S Pf_iface.args_static Pf_iface.arg_static app];
                         split; [split; [exact KR32 | apply slot_u48; exact KR32] |];
                         split; [split; [exact WC32 | apply slot_u48; exact WC32] |];
                         split; [split; [exact RVR | apply slot_i48] |];
                         split; [| exact I]; split; [exact ERR9 | apply slot_i48])
                      | (apply line48_renders; [exact KR32 | exact WC32 | exact RVR | exact ERR9])
                      | (match goal with |- _ = @nil _ => vm_compute; reflexivity end)
                      | apply line48_len | apply line48_bytes
                      | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF, S_DS_FRAME;
                         clear; lia)
                      | (match goal with |- d_out_bytes ?x + 239 < 2^63 => change (d_out_bytes x) with (d_out_bytes d9) end;
                         rewrite OB9;
                         first [ (destruct ROOM8 as (RM1 & RM2 & RM3); clear - RM3; unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3; lia)
                               | (destruct ROOM8 as (RM1 & RM2 & RM3); clear - RM3; lia)
                               | (destruct AR as (RM1 & RM2 & RM3); clear - RM3 MO7; lia)
                               | (destruct ROOM8 as (RM1 & RM2 & RM3); match type of RM3 with ?T => idtac "RM3T" T end;
                                  match type of MO7 with ?T => idtac "MO7T" T end; fail 1) ])
                      | (match goal with |- ?G => idtac "S48_NOTE_LEFT" G end; fail 1) ]. }
            idtac "S48_NOTE".
             
            cbv beta. intros [] d5' st6 ms6 PO6.
            destruct PO6 as (nt0 & nt1 & nt2 & na0 & na1 & na2 & na3 & na4 & na5 & na6 & na7 & nt3 & nt4 & nt5 & nt6 & FRN6 & fcN6
                             & mN & ->
                             & FRMN6 & Ed6 & MCN6 & FCN6 & PRN6 & MUN6 & WMN6).
            cbn [snd] in Ed6, MCN6. subst d5'.
            apply implMD_ret.
            rewrite (MState.ret_pc_even S48_RET_NOTE) by (unfold S48_RET_NOTE; cbn; lia).
            eapply (s48_tail _ r mN); [exact RVR |]. apply evt_done.
            idtac "S48_TAIL".
            assert (MFX4 : mf 16 d7 d4) by (exact (mf_zexit48 d7 d9 HS4 16 ZX9 (proj1 AN79) (proj1 ROOM8) ltac:(clear; lia))).
            pose proof (line48_len (Z.of_N k) wc r (GzStateS.gz_err g')) as LLN.
            assert (RCE : (if r <? 1 then 1 else 0) = (if r <=? 0 then DSL_LIBERR else DSL_OK)).
            { clear - r. unfold DSL_LIBERR, DSL_OK. destruct (Z.ltb_spec r 1); destruct (Z.leb_spec r 0); first [reflexivity | lia]. }
            rewrite RCE.
            unfold arm_postS. do 27 eexists.
            exists FRN6, fcN6, mN,
              (cells_bytes [CB 112 (firstn 112 loc); C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 (skipn 4 (skipn 112 loc))]).
            split; [reflexivity|].
            split; [exact FRMN6|].
            split; [match goal with |- context [if ?c then _ else _] => destruct c end; unfold DSL_OK, DSL_LIBERR; clear; lia|].
            split; [eexists; exact MCN6|].
            idtac "S48_POST_A".
            split.
            {  
              assert (SVM : rw_cells psegsS m9 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
              { eapply DrvAgree.rw_cells_magree; [exact MAG9 | exact SV' |]. intros a Ha.
                unfold S_DS_SAVES_OFF in *. try unfold GzArmCallP.gzarm_sp. clear - Ha. lia. }
              assert (SVN : rw_cells psegsS mG (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
              { eapply rw_cells_transport; [exact SVM | exact MU9G | exact WM9G |].
                cbn [disjoint_from]. split; [| exact I]. right. clear. unfold S_DS_SAVES_OFF. lia. }
              eapply (HStoreKitS.rw_cells_presS37 F (winVS F)); [exact SVN | exact PRN6 | unfold S_DS_SAVES_OFF; clear; lia |].
              intros q Hq X. rewrite cells_size_map_C8_48, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *.
              clear - Hq X; lia. }
            idtac "S48_POST_SV".
            split.
            {  
              pose proof (HStoreKitS.rw_cells_merge37 _ _ _ FCN6) as M. cbn [cells_size csize Nat.add] in M. exact M. }
            idtac "S48_POST_LOC".
            split.
            {  
              apply (PA_fr_lib.presS_trans F (winArmS F) m m' mN); [exact PR'|].
              apply (PA_fr_lib.presS_trans F (winArmS F) m' m9 mN); [exact PRC9|].
              apply (PA_fr_lib.presS_trans F (winArmS F) m9 mG mN).
              + eapply (HStoreKitS.presS_win37 F (winArmS F) st9 ((blk0 :: LA8') ++ LBL9) _ m9 mG);
                  [exact HP9 | exact SPA | exact MU9G | exact WM9G |].
                apply Forall_cons; [| apply Forall_nil]. cbn. intros a Ha.
                split; [right; unfold winDS, S_DS_SAVES_OFF; clear - Ha; lia | clear - Ha; lia].
              + eapply P_fr_lib.presS_mono; [| exact PRN6]. intros q X. left. exact X. }
            idtac "S48_POST_PRES".
             
            pose proof (mf_trans _ 16 _ _ _ M7 MFX4 ltac:(clear; lia) ltac:(clear; lia)) as MFX5.
            pose proof (mf_trans _ 1 _ _ _ MFX5 (PA_model.vnote_d_mf true (line48 (Z.of_N k) wc r (GzStateS.gz_err g')) _
                                                   ltac:(clear - LLN; lia) PC4)
                          ltac:(clear; lia) ltac:(clear; lia)) as MFX6.
            exact (mf_arm_frame _ _ _ MFX6 ltac:(unfold ARM_OUT_MAX, ARM_NOTES_MAX; clear; lia)).
  Qed.

   
  Lemma disp48_body :
    forall (F : actxS),
    forall (d : DS),
    forall (s : PState),
    forall (t0 a2 a7 : word),
    forall (sv : list word),
    forall (loc : list byte),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (AR : arm_room d),
    forall (LSV : length sv = 13%nat),
    forall (FC : frm0 fc),
    forall (GZROOM : gz_roomS d),
    forall (XK : ExitKitP.exit_kitP m),
    forall (w : option (N * handle zobj)),
    forall (d1 : DS),
    forall (y13 y14 y15 y16 : word),
    forall (ED : d1 = @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d)),
    let c1 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    forall (A0R : 0 <= hget0_siteS.hget0_a0S c w < 2 ^ 64),
    forall (FOUND : match w with | @Some _ (slot, e) => (slot < 16)%N ∧ e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj) ∧ @h_kind zobj e = K_GZ ∧ @h_p zobj e ≠ @None zobj ∧ hp (@h_p zobj e) (hget0_siteS.hget0_a0S c w) ∧ 0 < hget0_siteS.hget0_a0S c w | @None _ => True end),
    let b0 : Z := if @d_fe bptr zt zobj d1 <=? @d_pc bptr zt zobj d1 then 0 else znth (@d_prog bptr zt zobj d1) (@d_pc bptr zt zobj d1) in
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : @ATOP rc <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME),
    forall (ATR : ac_sp F + S_TR_FRAME <= ac_ab F),
    forall (AB48 : ac_ab F <= 2 ^ 47),
    let P : list byte := to_bytes (@d_prog bptr zt zobj d1) in
    forall (U8V : u8_val c1 P = b0),
    let c2 : vmc := set_pc c1 (u8_pc c1) in
    let d2 : DS := @sd_pc bptr zt zobj d1 (u8_pc c1) in
    forall (PPOS2 : 0 < ac_pay F),
    forall (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc),
    let av : Z := (S_A11_proof.u32D d2).1 in
    let d3 : DS := (S_A11_proof.u32D d2).2 in
    forall (U32R : 0 <= av < 2 ^ 32),
    forall (MF3 : mf 0 d d3),
    forall (E3H : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2),
    forall (CDD : cstr_siteG_S.CSTR_DEPTH_S <= 20608),
    forall (bs : list Z),
    forall (st5 : PState),
    forall (DK5 : PA_model.dkeep d3 (A26D.takeD 255 d3).2),
    forall (p : bptr),
    forall (A : Z),
    forall (RBR : @rblock_range rc A (16 + @zlength Z bs)),
    forall (LIVE : @d_live bptr zt zobj (A26D.takeD 255 d3).2 + (16 + @zlength Z bs) <= 4194304),
    let dg : DS := @zinl_mallocO_r2.zgrant zt zobj (A26D.takeD 255 d3).2 p (16 + @zlength Z bs) in
    forall (BSL : 1 <= @zlength Z bs <= Z.of_N 255 + 1),
    forall (BSB : @Forall Z (λ v : Z, 0 <= v < 256) bs),
    forall (BS0 : @In Z 0 bs),
    forall (MFg : mf (0 + 0) d3 dg),
    forall (PCg : @d_pc bptr zt zobj dg <= @d_fe bptr zt zobj dg),
    let c6 : vmc := set_pc (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs)) (P_u16_u64.u16_fun (mv_frame_end (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs))) (to_bytes (@d_prog bptr zt zobj dg)) (mv_pc (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs)))).2 in
    forall (MF6 : mf 0 dg (A26D.u16D dg).2),
    forall (DI6 : dinv (A26D.u16D dg).2),
    forall (WR6 : 0 <= (A26D.u16D dg).1 < 65536),
    forall (DK6 : PA_model.dkeep dg (A26D.u16D dg).2),
    forall (IB16 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB26 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj (A26D.u16D dg).2) <= ac_pay F),
    forall (IB36 : ac_pay F + @zlength Z (@d_prog bptr zt zobj (A26D.u16D dg).2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (b06 : byte),
    forall (B06R : 0 <= @bv_unsigned 8 b06 < 2 ^ 8),
    forall (ARNG : 0 < A + 16 < 2 ^ 64),
    let Q48 : machine_state → Prop := λ ms' : machine_state, @implM PState psegsS (Z * DS) (match GzPrintfArmS.gz_of w with | @Some _ (slot, hn, g) => ' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPrintf_m.gzprintf_x ZHooksS.zgS hk g (GzPrintfArmS.pf_fmt (Z.to_N b0 mod 9)) (GzPrintfArmS.pf_args (Z.to_N b0 mod 9) av (GzPutArmsS.cstr_before_nul bs) (if GzPrintfArmS.ASTR_MAX <? (A26D.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26D.u16D dg).1)));; @GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') hn;;; @znote PState bptr ps_so set_so_ps (DslBytes.s "gz_printf fmt=" ++ udecZ (Z.of_N (Z.to_N b0 mod 9)) ++ DslBytes.s " w=" ++ udecZ (if GzPrintfArmS.ASTR_MAX <? (A26D.u16D dg).1 then GzPrintfArmS.ASTR_MAX else (A26D.u16D dg).1) ++ DslBytes.s " rc=" ++ sdecZ r ++ DslBytes.s " err=" ++ sdecZ (GzPrintfArmS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <=? 0 then DSL_LIBERR else DSL_OK) | @None _ => @ret PState bptr zt zobj Z DSL_SKIP end (A26D.u16D dg).2) st5 (@arm_postS rc librep hp F 48 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms' in
    forall (m' : mem) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word), MemInvSc librep hp F (snd (A26D.u16D dg)) st5 m' c6 -> mem_inv psegsS m' -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) -> rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc] -> presS F (winArmS F) m m' -> hget0_siteS.hget0_a0S c w <> 0 -> rw_cells psegsS m' (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)] -> rw_cells psegsS m' S_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 65) 40000 ++ [Z_to_bv 8 0])] -> evt psegsS Q48 (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7 (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (hget0_siteS.hget0_a0S c w)) (Z_to_bv 64 (u8_val c1 P mod 9)) (Z_to_bv 64 (Z.min (fst (A26D.u16D dg)) 40000)) (Z_to_bv 64 av) (Z_to_bv 64 (A + 16)) x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (Z_to_bv 64 S48_SW) fc None m' (seg_rom psegsS)).
  Proof.
    intros F d s t0 a2 a7 sv loc FR fc m AOK c AR LSV FC GZROOM XK w d1 y13 y14 y15 y16 ED c1 A0R FOUND b0 A16 ALO ARS ATR AB48 P U8V c2 d2 PPOS2 PTOP2 av d3 U32R MF3 E3H CDD bs st5 DK5 p A RBR LIVE dg BSL BSB BS0 MFg PCg c6 MF6 DI6 WR6 DK6 IB16 IB26 IB36 b06 B06R ARNG Q48.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    intros m' x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31
               MC' MI' SV' LC' PR' PNZ CBS' SCF'.
         
        destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
        set (pv := hget0_siteS.hget0_a0S c (Some (slot, e))) in *.
        assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
        destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
        set (d7 := snd (A26D.u16D dg)) in *.
         
        assert (DH7 : d_h d7 = d_h d).
        { pose proof DK6 as (_ & _ & _ & KH6 & _).
          pose proof DK5 as (_ & _ & _ & KHt & _).
          pose proof (PA_zsite.zgrant_fields (snd (A26D.takeD 255%N d3)) p (16 + zlength bs)) as (ZA & ZH & _).
          unfold d7. rewrite KH6. unfold dg. rewrite ZH, KHt. unfold d3. rewrite E3H. unfold d2.
          rewrite sd_pc_h48, ED, sd_pc_h48. reflexivity. }
         
        pose proof MC' as (LA7 & LBL7 & V7 & REL7 & WF7 & CH7 & SCR7 & HP7 & CB7 & LR7 & _).
        destruct (LR_KINDS m' d7 (pws c6) LA7 LBL7 LR7) as (KE & KG & _).
        assert (EIN : In e (d_h d7)).
        { rewrite DH7, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF7) as HL. rewrite DH7 in HL. lia. }
        pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
        destruct (proj1 KGZ HK) as (g & HPG).
        assert (HPG7 : h_p (nthN slot (d_h d7) h_empty) = Some (ZO_gz g)) by (rewrite DH7, <- EE; exact HPG).
        assert (PWS7 : pws c6 = pws c) by (unfold pws; reflexivity).
         
        destruct (proj1 (MemInvSc_NL librep hp F d7 st5 m' c6) MC') as (LA8 & LBL8 & MNL8 & LR8).
        pose proof MNL8 as (V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & BRK8 & AEF8 & SO8 & PAY8 & CFG8 & B18 & B28 & B38 & ERR8
                            & SOP8 & PRE8 & SYS8 & SB8 & MEMI8 & ST8 & AUX8 & GZB8 & AST8).
        pose proof DK6 as (_ & _ & _ & _ & KT6 & KA6 & KB6 & KS6 & KN6 & KOB6 & _).
        pose proof (PA_zsite.zgrant_fields (snd (A26D.takeD 255%N d3)) p (16 + zlength bs)) as (ZA & _).
        unfold d7 in CH8. rewrite KA6 in CH8. unfold dg in CH8. rewrite ZA in CH8.
        destruct LA8 as [|[[bk0 A0] nk0] LA8']; [cbn in CH8; contradiction|].
        cbn [arena_chain] in CH8. destruct CH8 as (Eb0 & En0 & EA0 & _). subst bk0 nk0.
        assert (EA' : A0 = A) by (rewrite <- EA0; reflexivity). subst A0.
        set (blk0 := (p, A, 16 + zlength bs) : block) in *.
        destruct (LR_KINDS m' d7 (pws c6) _ LBL8 LR8) as (_ & KG8 & _).
        pose proof (KG8 slot g SL HPG7) as HINV8. rewrite PWS7, <- PVE in HINV8.
        assert (HPGd : h_p (nthN slot (d_h d) h_empty) = Some (ZO_gz g)) by (rewrite <- EE; exact HPG).
        assert (PTR : 0 < pv /\ pv mod 8 = 0).
        { split; [lia|].
          destruct HINV8 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                              & BI & _) & _).
          destruct BI as (k & Lk & Ak & Sk).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as KIN.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP8
                        (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror KIN))))) as (R1 & R2 & _).
          rewrite <- Ak. Z.div_mod_to_equations. lia. }
        destruct (LR_BLKS _ _ _ _ _ LR8) as [PERM8 LBLR8].
        assert (NDL8 : List.NoDup (map blk_id LBL8)).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP8) as ND.
          rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_l in ND. exact ND. }
        assert (ND8 : List.NoDup (map fst (d_blocks d7))) by exact (proj2 (di_ids _ DI6)).
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzInHeapS.gz_in_heap_slotS d7 [] LBL8 slot g HPG7 ND8 PERM8 LBLR8 NDL8)
          as GIH.
         
        assert (M7 : mf (0 + (0 + 0) + 0) d d7).
        { assert (Mg : mf (0 + (0 + 0)) d dg) by (apply (mf_trans 0 (0 + 0) d d3 dg); [exact MF3| exact MFg| lia| lia]).
          apply (mf_trans (0 + (0 + 0)) 0 d dg d7); [exact Mg| exact MF6| lia| lia]. }
        pose proof (mf_alloc_n _ _ _ M7) as MN7. pose proof (mf_out_bytes _ _ _ M7) as MO7. pose proof (mf_steps _ _ _ M7) as MS7.
        assert (ROOM8 : arm_room d7).
        { pose proof (vw_cur _ WF8) as CUR8. destruct AR as (RM1 & RM2 & RM3). split; [lia|]. split; lia. }
        pose proof (GzArmCallP.gzarm_sp_room F (GzPrintfSw.GZPRINTF_STACK_S GzRocDS.GZERROR_STACK_INST_P) AOK
                      ltac:(split; apply Z.leb_le; vm_compute; reflexivity)) as (SPR & SP16).
        unfold GzArmCallP.gzarm_sp in SPR, SP16.
         
        destruct GZROOM as (GR1 & GR2).
        pose proof (GR2 slot g SL HPGd) as RUNg.
        pose proof (vw_steps _ WF8) as STP8. pose proof (vw_budget _ WF8) as BUD8. pose proof (vw_step_max _ WF8) as SMX8.
        assert (SUM62 : GzBoundS.gz_sum g < 2^62).
        { destruct RUNg as (_ & SUMg). unfold GzBoundS.GZ_STEP in SUMg. rewrite MS7 in STP8.
          destruct SMX8 as [SX|[SX|[SX|SX]]]; rewrite SX in BUD8; lia. }
         
        destruct (cstr_split48 bs BS0) as (rest & BSE).
        pose proof (cstr_bytes48 bs BSB) as STRB.
        pose proof (cstr_len48 bs BS0) as STRL.
        set (str := GzPutArmsS.cstr_before_nul bs) in *.
        assert (BSL' : 1 <= zlength bs <= 256) by (change (Z.of_N 255) with 255 in BSL; lia).
        assert (BLS : GzWrite_m.byte_list str).
        { unfold GzWrite_m.byte_list. refine (Forall_impl _ _ STRB). intros v Hv. cbv beta in *. lia. }
        assert (SLEN : Z.of_nat (length str) + 1 <= zlength bs) by (unfold zlength; lia).
        assert (BYS : bytes_at psegsS m' (A + 16) (map (Z_to_bv 8) (str ++ [0]))).
        { destruct CBS' as [[_ X] _]. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X.
          replace (map (fun v => Z_to_bv 8 v) bs) with (map (Z_to_bv 8) (str ++ [0]) ++ map (Z_to_bv 8) rest) in X
            by (rewrite <- map_app, <- app_assoc; cbn [app]; rewrite <- BSE; reflexivity).
          exact (proj1 (proj1 (bytes_at_app psegsS m' (A + 16) _ _) X)). }
        assert (SR : 0 < A + 16 /\ A + 16 + Z.of_nat (length str) + 1 <= A + 16 + zlength bs /\ A + 16 + zlength bs < 2^64).
        { pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5). unfold zlength in *. lia. }
        assert (INH0 : In blk0 (ac_lb F ++ (blk0 :: LA8') ++ LBL8)).
        { apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
        assert (RX0 : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                        blk_addr blk0 <= x < blk_addr blk0 + blk_size blk0).
        { intros x Hx. unfold blk0. cbn. lia. }
        assert (XS0 : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                        ~ GzCallP.gz_xsys AddrPS.d_fabsent GzCallConcP.gzc_sched_fp (Z_to_bv 64 RATP) x).
        { intros x Hx. unfold GzCallP.gz_xsys.
          exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRheapLawsP.gz_heap_apart_xsys_P st5 _ m' x HP8
                   (ex_intro _ blk0 (conj INH0 (RX0 x Hx)))). }
        assert (XIN : forall a, GzStateP.gzfp (LibBlkMap.bmap (d_blocks d7) LBL8) pv g a -> in_block LBL8 a).
        { intros a [Ha|(b & k & Hb & _ & Lk & Hr)].
          - destruct HINV8 as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                                & BI & _) & _).
            destruct BI as (k & Lk & Ak & Sk). exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| lia].
          - exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Lk)| exact Hr]. }
        assert (NOTFP : forall x, A + 16 <= x < A + 16 + Z.of_nat (length str) + 1 ->
                          ~ GzStateP.gzfp (LibBlkMap.bmap (d_blocks d7) LBL8) pv g x).
        { intros x Hx FP. apply XIN in FP. destruct FP as (k & Hk & Hr).
          assert (NDA : List.NoDup (map blk_id ((blk0 :: LA8') ++ LBL8))).
          { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP8) as ND.
            rewrite map_app in ND. apply NoDup_app_remove_l in ND. exact ND. }
          pose proof (nodup_app_ne48 _ _ blk0 k NDA (or_introl eq_refl) Hk) as NE.
          pose proof (RX0 x Hx) as R0.
          destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ blk0 k HP8 INH0
                      (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hk)))) NE) as [DJ|DJ]; lia. }
         
        assert (INB0 : In blk0 ((ac_lb F ++ blk0 :: LA8') ++ LBL8)).
        { apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
        assert (FPK : forall a, GzStateP.gzfp (GzCallConcP.gzc_bmap (d_blocks d7) LBL8) pv g a ->
                        exists k, In k (ac_lb F ++ (blk0 :: LA8') ++ LBL8) /\ blk_id k <> blk_id blk0
                                  /\ blk_addr k <= a < blk_addr k + blk_size k).
        { intros a FP. destruct (XIN a FP) as (k & Hk & Hr).
          assert (NDA : List.NoDup (map blk_id ((blk0 :: LA8') ++ LBL8))).
          { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP8) as ND.
            rewrite map_app in ND. apply NoDup_app_remove_l in ND. exact ND. }
          pose proof (nodup_app_ne48 _ _ blk0 k NDA (or_introl eq_refl) Hk) as NE.
          exists k. split; [apply in_or_app; right; apply in_or_app; right; exact Hk|].
          split; [intros E; apply NE; first [exact E | exact (eq_sym E)] | exact Hr]. }
        pose proof (GzStrArgHeapP.strarg_heapP st5 (ac_lb F ++ (blk0 :: LA8') ++ LBL8) ((ac_lb F ++ blk0 :: LA8') ++ LBL8) m'
                      p A (zlength bs) str (GzCallConcP.gzc_bmap (d_blocks d7) LBL8) pv g (wz (ac_sp F - S_DS_FRAME)) (wz RATP)
                      HP8 INH0 INB0 SLEN BYS STRB XS0 FPK) as STRARG.
        assert (WOKW : GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzWriteRun.gz_wokw g).
        { intros WM. destruct HINV8 as (_ & _ & HW). exact (proj1 (proj2 (HW WM))). }
         
        set (wc := if GzPrintfArmS.ASTR_MAX <? fst (A26D.u16D dg) then GzPrintfArmS.ASTR_MAX else fst (A26D.u16D dg)).
        assert (WCR : 0 <= wc <= 40000).
        { unfold wc, GzPrintfArmS.ASTR_MAX. destruct (Z.ltb_spec 40000 (fst (A26D.u16D dg))); lia. }
        assert (WCE : Z.min (fst (A26D.u16D dg)) 40000 = wc).
        { unfold wc, GzPrintfArmS.ASTR_MAX. destruct (Z.ltb_spec 40000 (fst (A26D.u16D dg))); lia. }
        rewrite WCE.
        assert (SLN255 : (length str <= 255)%nat) by lia.
        assert (STALL8 : ArmStmtS.str_out F (blk0 :: LA8') GzVprintfS.STALL_A (Prelim.zlength GzPrintf_m.STALL_MSG + 1)).
        { split; [unfold Prelim.zlength; lia|]. intros x Hx. right; right; right. exact (stall_ro48 x Hx). }
         
        assert (SSP8 : exists can, StdioFiles.ssp_cells m' can).
        { pose proof HP8 as (st0 & LB0 & _ & _ & MREP & _). destruct MREP as (_ & _ & (_ & _ & _ & G1 & G2) & _).
          eexists. unfold StdioFiles.ssp_cells. split; [exact G1| exact G2]. }
        destruct SSP8 as (can8 & SSP8).
        assert (B0R : 0 <= b0 < 256) by (rewrite <- U8V; apply u8_val_range).
        assert (FKG : forall j : N, b0 mod 9 = Z.of_N j -> (Z.to_N b0 mod 9)%N = j).
        { intros j Hj. apply N2Z.inj. rewrite (choice_valN48 b0 9 ltac:(lia)). exact Hj. }
        assert (AVR : 0 <= av < 2^32) by (first [exact U32R | lia]).
         
        assert (CALL : forall (k : N) (RA : Z) (rg2 rg3 rg4 rg5 rg6 rg7 : word),
            (Z.to_N b0 mod 9)%N = k -> (k < 9)%N -> bv_unsigned (Z_to_bv 64 RA) mod 2 = 0 ->
            MState.ret_pc (Z_to_bv 64 RA) = Z_to_bv 64 RA ->
            (forall (Q : machine_state -> Prop) (m0 : mem) (F0 : bvmap 5 word) (fc0 : bv 32)
                    (y1 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30
                     y31 : word),
               evt psegsS Q (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F0 (Z_to_bv 64 S48_RET_PF) fc0 None m0 (seg_rom psegsS)) ->
               evt psegsS Q (MS (mkR y1 (wz (ac_sp F - S_DS_FRAME)) y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17
                                 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                    F0 (Z_to_bv 64 RA) fc0 None m0 (seg_rom psegsS))) ->
            GzVprintfS.args_vp GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient m'
              (GzCallConcP.gzc_bmap (d_blocks d7) LBL8) pv g ((ac_lb F ++ blk0 :: LA8') ++ LBL8)
              (wz (ac_sp F - S_DS_FRAME)) (wz RATP) [rg2; rg3; rg4; rg5; rg6; rg7] (GzPrintfArmS.pf_args k av str wc) ->
            Printf_ref2s.star_args_ok (GzPrintfArmS.pf_fmt k) (GzPrintfArmS.pf_args k av str wc) ->
            Forall (fun a => match a with Printf_model.PA_g _ => False | _ => True end) (GzPrintfArmS.pf_args k av str wc) ->
            evt psegsS Q48 (MS (mkR (Z_to_bv 64 RA) (wz (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7
                                    (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 (Z_to_bv 64 pv) (Z_to_bv 64 (S48_FMTA k))
                                    rg2 rg3 rg4 rg5 rg6 rg7
                                    (Z_to_bv 64 pv) (Z_to_bv 64 (Z.of_N k)) (Z_to_bv 64 wc) (Z_to_bv 64 av) (Z_to_bv 64 (A + 16))
                                    x23 x24 x25 x26 x27 x28 x29 x30 x31)
                               FR (Z_to_bv 64 AddrPS.f_gzprintf) fc None m' (seg_rom psegsS))).
        { exact (call48_body F d s t0 sv loc FR fc m AOK c AR LSV FC GR1 XK slot e d1 y13 y14 y15 y16 A0R SL EE HK P0 A16 ALO ARS ATR AB48 PPOS2 PTOP2 U32R CDD bs st5 p A LIVE BSL BSB PCg DI6 WR6 IB16 IB26 IB36 b06 B06R ARNG m' x5 x6 x7 x9 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI' SV' LC' PR' DH7 EIN g HPG HPG7 LA8' LBL8 LR8 MNL8 WF8 HP8 B18 B28 B38 SYS8 GZB8 HINV8 PTR PERM8 LBLR8 ND8 GIH M7 MN7 MO7 MS7 ROOM8 SPR SP16 RUNg STP8 BUD8 SUM62 STRB BSL' BLS SLEN SR XIN WOKW WCR SLN255 STALL8 can8 SSP8 B0R AVR). }
        idtac "S48_CALL_STATED".
         
        apply (s48_sw _ (u8_val c1 P mod 9) m' FR fc);
          [rewrite U8V; apply Z.mod_pos_bound; lia | exact MI' | | | | | | | | | ].
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f0 _ av m' FR fc); [exact AVR|].
          apply (CALL 0%N S48_RET_PFA (Z_to_bv 64 (bv_swrap 32 av)) x13 x14 x15 x16 x17 (FKG 0%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PFA; cbn; lia.
          + intros. apply s48_j1. assumption.
          + cbn [GzVprintfS.args_vp GzVprintfS.arg_vp GzPrintfArmS.pf_args].
            split; [| exact I]. split; [apply sx32_range48; exact AVR| apply slot_sw_48; exact AVR].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f1 _ av m' FR fc); [exact AVR|].
          apply (CALL 1%N S48_RET_PFA (Z_to_bv 64 (bv_swrap 32 av)) x13 x14 x15 x16 x17 (FKG 1%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PFA; cbn; lia.
          + intros. apply s48_j1. assumption.
          + cbn [GzVprintfS.args_vp GzVprintfS.arg_vp GzPrintfArmS.pf_args].
            split; [| exact I]. split; [exact AVR| apply slot_swu_48; exact AVR].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f2 _ av m' FR fc); [exact AVR|].
          apply (CALL 2%N S48_RET_PFA (Z_to_bv 64 (bv_swrap 32 av)) x13 x14 x15 x16 x17 (FKG 2%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PFA; cbn; lia.
          + intros. apply s48_j1. assumption.
          + cbn [GzVprintfS.args_vp GzVprintfS.arg_vp GzPrintfArmS.pf_args].
            split; [| exact I]. split; [exact AVR| apply slot_swu_48; exact AVR].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f3 _ av m' FR fc); [exact AVR|].
          apply (CALL 3%N S48_RET_PFA (Z_to_bv 64 (A + 16)) x13 x14 x15 x16 x17 (FKG 3%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PFA; cbn; lia.
          + intros. apply s48_j1. assumption.
          + cbn [GzVprintfS.args_vp GzPrintfArmS.pf_args]. split; [exact STRARG | exact I].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f4 _ av m' FR fc); [exact AVR|].
          apply (CALL 4%N S48_RET_PFA (Z_to_bv 64 (av mod 256)) x13 x14 x15 x16 x17 (FKG 4%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PFA; cbn; lia.
          + intros. apply s48_j1. assumption.
          + cbn [GzVprintfS.args_vp GzVprintfS.arg_vp GzPrintfArmS.pf_args].
            split; [| exact I]. rewrite (land255 av) by lia.
            apply slot_small48. pose proof (Z.mod_pos_bound av 256 ltac:(lia)). lia.
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f5 _ av m' FR fc); [exact AVR|].
          apply (CALL 5%N S48_RET_PFB (Z_to_bv 64 (bv_swrap 32 av)) (Z_to_bv 64 (Z.shiftr av 8 mod 256))
                   (Z_to_bv 64 (Z.shiftr av 16)) x15 x16 x17 (FKG 5%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PFB; cbn; lia.
          + intros. apply s48_j2. assumption.
          + cbn [GzVprintfS.args_vp GzVprintfS.arg_vp GzPrintfArmS.pf_args].
            split; [split; [pose proof (sx32_range48 av AVR); lia| apply slot_swli_48; exact AVR]|].
            split; [rewrite (land255 (Z.shiftr av 8)) by (apply Z.shiftr_nonneg; lia); apply slot_small48;
                    pose proof (Z.mod_pos_bound (Z.shiftr av 8) 256 ltac:(lia)); lia|].
            split; [rewrite (half16_48 av AVR); apply slot_small48; exact (shr16_lt48 av AVR)| exact I].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f6 _ av m' FR fc); [exact AVR|].
          apply (CALL 6%N S48_RET_PF (Z_to_bv 64 wc) (Z_to_bv 64 S48_ASTR) x14 x15 x16 x17 (FKG 6%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PF; cbn; lia.
          + intros; assumption.
          + 

            cbn [GzVprintfS.args_vp GzPrintfArmS.pf_args].
            split; [cbn [GzVprintfS.arg_vp]; apply slot_small48; clear - WCR; lia|].
            split; [| exact I].
            assert (FPLB : forall x, GzStateP.gzfp (GzCallConcP.gzc_bmap (d_blocks d7) LBL8) pv g x ->
                             in_block (ac_lb F ++ (blk0 :: LA8') ++ LBL8) x).
            { intros x FP. destruct (XIN x FP) as (k & Hk & Hr). exists k.
              split; [apply in_or_app; right; apply in_or_app; right; exact Hk| exact Hr]. }
            assert (LBSUB : forall b, In b ((ac_lb F ++ blk0 :: LA8') ++ LBL8) -> In b (ac_lb F ++ (blk0 :: LA8') ++ LBL8)).
            { intros b Hb. rewrite <- app_assoc in Hb. exact Hb. }
            assert (ATSP : ATOP <= bv_unsigned (wz (ac_sp F - S_DS_FRAME))).
            { pose proof AOK as (_ & AL0 & ALO0 & AAB0 & AB470 & _). pose proof (@ATOP_lo rc) as HA0.
              unfold wz. rewrite unsigned_lit by (clear - AL0 ALO0 AAB0 AB470 HA0; unfold S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia).
              clear - AL0 ALO0. unfold ARM_STACK_S in ALO0. lia. }
            refine (AstrArgP.astr_arg_vpP st5 (ac_lb F ++ (blk0 :: LA8') ++ LBL8) _ m' _ pv g _ _ _ HP8 FPLB LBSUB ATSP eq_refl).
            rewrite z2n_astr_max1_48, z2n_astr_max48. exact SCF'.
          +  
            cbn [GzPrintfArmS.pf_args]. generalize (repeat 65 (Z.to_nat GzPrintfArmS.ASTR_MAX)) as sA. intros sA.
            unfold Printf_ref2s.star_args_ok. cbn.
            first [ exact I | (split; [clear - WCR; lia | exact I]) | (clear - WCR; intuition lia) ].
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK y10 y11. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f7 _ av m' FR fc); [exact AVR|].
          apply (CALL 7%N S48_RET_PF (Z_to_bv 64 (A + 16)) (Z_to_bv 64 (A + 16)) x14 x15 x16 x17 (FKG 7%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PF; cbn; lia.
          + intros; assumption.
          + cbn [GzVprintfS.args_vp GzPrintfArmS.pf_args]. split; [exact STRARG |]. split; [exact STRARG | exact I].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
        -  
          intros KK. pose proof KK as KB. rewrite U8V in KB. rewrite KK.
          apply (s48_f8 _ av m' FR fc); [exact AVR|].
          apply (CALL 8%N S48_RET_PF (Z_to_bv 64 (bv_swrap 32 av)) (Z_to_bv 64 (bv_swrap 32 av)) x14 x15 x16 x17
                   (FKG 8%N KB) ltac:(lia)).
          + vm_compute. reflexivity.
          + apply MState.ret_pc_even; unfold S48_RET_PF; cbn; lia.
          + intros; assumption.
          + cbn [GzVprintfS.args_vp GzVprintfS.arg_vp GzPrintfArmS.pf_args].
            split; [split; [exact AVR| apply slot_swu_48; exact AVR]|].
            split; [split; [exact AVR| apply slot_swu_48; exact AVR]| exact I].
          + unfold Printf_ref2s.star_args_ok. vm_compute. exact I.
          + cbn [GzPrintfArmS.pf_args]. repeat (apply Forall_cons; [exact I|]). apply Forall_nil.
  Qed.

   
  Lemma granted48_body :
    forall (F : actxS),
    forall (d : DS),
    forall (s : PState),
    forall (t0 a2 a7 s4 s6 s7 s8 s9 s10 s11 : word),
    forall (sv : list word),
    forall (loc : list byte),
    forall (FR : bvmap 5 word),
    forall (fc : bv 32),
    forall (m : mem),
    forall (AOK : @sactx_ok rc F),
    forall (c : vmc),
    forall (AR : arm_room d),
    forall (LSV : length sv = 13%nat),
    forall (FC : frm0 fc),
    forall (GZROOM : gz_roomS d),
    forall (XK : ExitKitP.exit_kitP m),
    forall (w : option (N * handle zobj)),
    forall (d1 : DS),
    forall (y13 y14 y15 y16 : word),
    forall (m1 : mem),
    forall (ED : d1 = @sd_pc bptr zt zobj d (hget0_siteS.hget0_pcS d)),
    let c1 : vmc := set_pc c (hget0_siteS.hget0_pcS d) in
    forall (A0R : 0 <= hget0_siteS.hget0_a0S c w < 2 ^ 64),
    forall (FOUND : match w with | @Some _ (slot, e) => (slot < 16)%N ∧ e = @nthN (handle zobj) slot (@d_h bptr zt zobj d) (@h_empty zobj) ∧ @h_kind zobj e = K_GZ ∧ @h_p zobj e ≠ @None zobj ∧ hp (@h_p zobj e) (hget0_siteS.hget0_a0S c w) ∧ 0 < hget0_siteS.hget0_a0S c w | @None _ => True end),
    forall (PR1 : presS F (winVS F) m m1),
    let b0 : Z := if @d_fe bptr zt zobj d1 <=? @d_pc bptr zt zobj d1 then 0 else znth (@d_prog bptr zt zobj d1) (@d_pc bptr zt zobj d1) in
    forall (LA LBL : list block),
    forall (HP1 : @RHEAP rc s (ac_lb F ++ LA ++ LBL) m1),
    forall (IB1 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB2 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d1) <= ac_pay F),
    forall (IB3 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d1) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (A16 : ac_sp F mod 16 = 0),
    forall (ALO : @ATOP rc <= ac_lo F),
    forall (ARS : ac_lo F + ARM_STACK_S <= ac_sp F - S_DS_FRAME),
    forall (ATR : ac_sp F + S_TR_FRAME <= ac_ab F),
    forall (AB48 : ac_ab F <= 2 ^ 47),
    let P : list byte := to_bytes (@d_prog bptr zt zobj d1) in
    forall (m2 : mem),
    forall (MU2 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m1 m2),
    forall (WM2 : wmono psegsS m1 m2),
    forall (UPC1 : @d_op_off bptr zt zobj d1 <= u8_pc c1 <= @d_fe bptr zt zobj d1),
    forall (UPC2 : @d_pc bptr zt zobj d1 <= u8_pc c1),
    forall (U8V : u8_val c1 P = b0),
    let c2 : vmc := set_pc c1 (u8_pc c1) in
    let d2 : DS := @sd_pc bptr zt zobj d1 (u8_pc c1) in
    forall (LA2 LBL2 : list block),
    forall (HP2 : @RHEAP rc s (ac_lb F ++ LA2 ++ LBL2) m2),
    forall (IB21 : blk_addr (ac_buf F) <= ac_cfg F),
    forall (IB22 : ac_cfg F + @zlength Z (@d_cfg bptr zt zobj d2) <= ac_pay F),
    forall (IB23 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F)),
    forall (PPOS2 : 0 < ac_pay F),
    forall (PTOP2 : ac_pay F + @zlength Z (@d_prog bptr zt zobj d2) <= @ATOP rc),
    forall (m3 : mem),
    forall (MU3 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - S_DS_FRAME - 32, ac_sp F - S_DS_FRAME)] m2 m3),
    forall (WM3 : wmono psegsS m2 m3),
    let av : Z := (S_A11_proof.u32D d2).1 in
    let d3 : DS := (S_A11_proof.u32D d2).2 in
    forall (U32R : 0 <= av < 2 ^ 32),
    forall (CUR0 : 0 <= @d_op_off bptr zt zobj d <= @d_pc bptr zt zobj d ∧ @d_pc bptr zt zobj d <= @d_fe bptr zt zobj d <= @zlength Z (@d_prog bptr zt zobj d)),
    forall (PC2 : @d_pc bptr zt zobj d2 <= @d_fe bptr zt zobj d2),
    forall (MF3 : mf 0 d d3),
    forall (E3H : @d_h bptr zt zobj d3 = @d_h bptr zt zobj d2),
    forall (CSV : Z.of_nat (cells_size (@map word cell C8 sv)) = 8 * Z.of_nat 13),
    forall (CDD : cstr_siteG_S.CSTR_DEPTH_S <= 20608),
    forall (bs : list Z),
    forall (d5 : DS),
    forall (st5 : PState),
    forall (q0 q1 q2 qa0 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 : word),
    forall (m5 : mem),
    forall (FRM5 : rw_cells psegsS m5 (ac_sp F - S_DS_FRAME) ([CB 232 loc] ++ @map word cell C8 sv)),
    forall (PR5 : presS F (winVS F) m3 m5),
    forall (DK5 : PA_model.dkeep d3 (A26D.takeD 255 d3).2),
    forall (MF5 : mf 0 d3 (A26D.takeD 255 d3).2),
    forall (DIt : dinv (A26D.takeD 255 d3).2),
    forall (RES5 : ∃ (p : bptr) (A : Z), d5 = @zinl_mallocO_r2.zgrant zt zobj (A26D.takeD 255 d3).2 p (16 + @zlength Z bs) ∧ qa0 = wz (A + 16) ∧ @rblock_range rc A (16 + @zlength Z bs) ∧ @d_live bptr zt zobj (A26D.takeD 255 d3).2 + (16 + @zlength Z bs) <= 4194304 ∧ @MemInvSc rc (LibRepGrant_r2.librepG librep) hp F d5 st5 m5 (zinl_grantO_r2.zgrow_c (TakeModelS.take_vmc (set_pc c2 (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (@d_prog bptr zt zobj d2)) (mv_pc c2)).2) (to_bytes (@d_prog bptr zt zobj d3)) (Z.of_N 255)) A (16 + @zlength Z bs)) ∧ rw_cells psegsS m5 (A + 16) [CB (length bs) (@map Z byte (λ v : Z, Z_to_bv 8 v) bs)] ∧ 1 <= @zlength Z bs <= Z.of_N 255 + 1 ∧ @Forall Z (λ v : Z, 0 <= v < 256) bs ∧ @In Z 0 bs),
    @implM PState psegsS (Z * DS) ((wv <- @dsl_u16 PState bptr zt zobj;; match GzPrintfArmS.gz_of w with | @Some _ (slot, hn, g) => ' (r, g') <- @ZHooksS.zliftS PState bptr raw_malloc raw_free (Z * GzStateS.gzst) ZHooksD.G0 (λ hk : ZHooksS.gzhooks ZHooksS.zgS, @GzPrintf_m.gzprintf_x ZHooksS.zgS hk g (GzPrintfArmS.pf_fmt (Z.to_N b0 mod 9)) (GzPrintfArmS.pf_args (Z.to_N b0 mod 9) av (GzPutArmsS.cstr_before_nul bs) (if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv)));; @GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') hn;;; @znote PState bptr ps_so set_so_ps (DslBytes.s "gz_printf fmt=" ++ udecZ (Z.of_N (Z.to_N b0 mod 9)) ++ DslBytes.s " w=" ++ udecZ (if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv) ++ DslBytes.s " rc=" ++ sdecZ r ++ DslBytes.s " err=" ++ sdecZ (GzPrintfArmS.gz_errS g') ++ [10]);;; @ret PState bptr zt zobj Z (if r <=? 0 then DSL_LIBERR else DSL_OK) | @None _ => @ret PState bptr zt zobj Z DSL_SKIP end) d5) st5 (@arm_postS rc librep hp F 48 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S48_RET_CSTR) (wz (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) q0 q1 q2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 2) qa0 qa1 qa2 qa3 qa4 qa5 qa6 qa7 (Z_to_bv 64 (hget0_siteS.hget0_a0S c w)) (Z_to_bv 64 (u8_val c1 P mod 9)) s4 (Z_to_bv 64 av) s6 s7 s8 s9 s10 s11 q3 q4 q5 q6) FR (Z_to_bv 64 S48_RET_CSTR) fc (@None word) m5 (seg_rom psegsS)).
  Proof.
    intros F d s t0 a2 a7 s4 s6 s7 s8 s9 s10 s11 sv loc FR fc m AOK c AR LSV FC GZROOM XK w d1 y13 y14 y15 y16 m1 ED c1 A0R FOUND PR1 b0 LA LBL HP1 IB1 IB2 IB3 A16 ALO ARS ATR AB48 P m2 MU2 WM2 UPC1 UPC2 U8V c2 d2 LA2 LBL2 HP2 IB21 IB22 IB23 PPOS2 PTOP2 m3 MU3 WM3 av d3 U32R CUR0 PC2 MF3 E3H CSV CDD bs d5 st5 q0 q1 q2 qa0 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m5 FRM5 PR5 DK5 MF5 DIt RES5.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
      destruct RES5 as (p & A & -> & -> & RBR & LIVE & MCG & CBS & BSL & BSB & BS0).
      match type of MCG with MemInvSc _ _ _ ?dd _ _ _ => set (dg := dd) in * end.
      pose proof (minvc_ungrant48 F dg st5 m5 _ MCG) as MC5.
      assert (DIg : dinv dg) by (unfold dg; apply PA_zsite.zgrant_dinv; [exact DIt| unfold zlength in *; lia| exact LIVE]).
      assert (MFg : mf (0 + 0) d3 dg).
      { apply (mf_trans 0 0 d3 (snd (A26D.takeD 255%N d3)) dg); [exact MF5| unfold dg; apply zgrant_mf48;
          pose proof (vw_cur _ (di_wf _ DIt)); lia| lia| lia]. }
      assert (PCg : d_pc dg <= d_fe dg) by (pose proof (vw_cur _ (di_wf _ DIg)); lia).
       
      apply PA_fr_lib.implM_prefix'.
      apply s48_s3. apply evt_done.
      eapply (u16_stepS48 _ F dg st5 m5 _ _); [exact AOK| exact MC5| exact DIg| exact PCg| ].
      intros m6 v11 v12 v13 v14 MC6 MU6 WM6 MF6 DI6 WR6 DK6.
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsS _ _ [_] _) FRM5) as [LC5 SV5].
      match type of SV5 with rw_cells _ _ ?A' _ =>
        replace A' with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) in SV5 by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
      assert (SV6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsS); [exact SV5| exact MU6| exact WM6
          | rewrite CSV; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia]. }
      assert (LC6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply (rw_cells_transport psegsS); [exact LC5| exact MU6| exact WM6
          | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia]. }
       
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26
                         & IB36 & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & G236 & AST6).
      destruct AST6 as (sa6 & SA6 & AOK6).
      destruct (astr_byte0 _ _ _ _ SA6) as (b06 & B06 & SAE6).
       
      pose proof MC5 as (LA5 & LBL5 & _ & _ & _ & _ & _ & HP5 & _).
      assert (PR12 : presS F (winArmS F) m1 m2).
      { eapply (PA_minv.presS_arm F s LA LBL m1 m2 _ []); [exact HP1| exact AOK| exact MU2| exact WM2| |
          apply S_A11_proof.scr_ivs_nilS].
        apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PR23 : presS F (winArmS F) m2 m3).
      { eapply (PA_minv.presS_arm F s LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| |
          apply S_A11_proof.scr_ivs_nilS].
        apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_stk; [unfold S_DS_FRAME, ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PR56 : presS F (winArmS F) m5 m6).
      { eapply (PA_minv.presS_arm F st5 LA5 LBL5 m5 m6 _ []); [exact HP5| exact AOK| exact MU6| exact WM6| |
          apply S_A11_proof.scr_ivs_nilS].
        apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PRA6 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR1]; intros q X; left; exact X|].
        eapply PA_fr_lib.presS_trans; [exact PR12|].
        eapply PA_fr_lib.presS_trans; [exact PR23|].
        eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR5]; intros q X; left; exact X|].
        exact PR56. }
      assert (AF6 : arm_frame d (snd (A26D.u16D dg))).
      { assert (Mg : mf (0 + (0 + 0)) d dg) by (apply (mf_trans 0 (0 + 0) d d3 dg); [exact MF3| exact MFg| lia| lia]).
        assert (M6 : mf (0 + (0 + 0) + 0) d (snd (A26D.u16D dg)))
          by (apply (mf_trans (0 + (0 + 0)) 0 d dg _); [exact Mg| exact MF6| lia| lia]).
        apply (mf_arm_frame _ d _ M6). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
      pose proof (bv_unsigned_in_range _ b06) as B06R. unfold bv_modulus in B06R. cbn in B06R.
      assert (ARNG : 0 < A + 16 < 2^64) by (unfold rblock_range in RBR; lia).
       
      apply PA_fr_lib.implM_prefix'.
      rewrite (MState.ret_pc_even S48_RET_U16) by (unfold S48_RET_U16; cbn; lia).
      match type of MC6 with MemInvSc _ _ _ _ _ _ ?cc => set (c6 := cc) in * end.
      match goal with |- evt psegsS ?QQ _ => set (Q48 := QQ) end.
       
      assert (DISP : forall (m' : mem) (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
          MemInvSc librep hp F (snd (A26D.u16D dg)) st5 m' c6 -> mem_inv psegsS m' ->
          rw_cells psegsS m' (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv) ->
          rw_cells psegsS m' (ac_sp F - S_DS_FRAME) [CB 232 loc] ->
          presS F (winArmS F) m m' -> hget0_siteS.hget0_a0S c w <> 0 ->
          rw_cells psegsS m' (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)] ->
          rw_cells psegsS m' S_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 65) 40000 ++ [Z_to_bv 8 0])] ->
          evt psegsS Q48 (MS (mkR x1 (wz (ac_sp F - S_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (wz RATP) x5 x6 x7
                                  (Z_to_bv 64 (ac_sp F + S_V_OFF)) x9 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 (hget0_siteS.hget0_a0S c w)) (Z_to_bv 64 (u8_val c1 P mod 9))
                                  (Z_to_bv 64 (Z.min (fst (A26D.u16D dg)) 40000)) (Z_to_bv 64 av) (Z_to_bv 64 (A + 16))
                                  x23 x24 x25 x26 x27 x28 x29 x30 x31)
                              FR (Z_to_bv 64 S48_SW) fc None m' (seg_rom psegsS))).
      { exact (disp48_body F d s t0 a2 a7 sv loc FR fc m AOK c AR LSV FC GZROOM XK w d1 y13 y14 y15 y16 ED A0R FOUND A16 ALO ARS ATR AB48 U8V PPOS2 PTOP2 U32R MF3 E3H CDD bs st5 DK5 p A RBR LIVE BSL BSB BS0 MFg PCg MF6 DI6 WR6 DK6 IB16 IB26 IB36 b06 B06R ARNG). }
      eapply (s48_s4 _ (hget0_siteS.hget0_a0S c w) (A + 16) (fst (A26D.u16D dg)) (bv_unsigned b06) m6 FR fc);
        [exact A0R| lia| lia| lia| exact MEMI6
        | replace (Z_to_bv 8 (bv_unsigned b06)) with b06; [unfold S48_ASTR; exact B06|];
          apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; rewrite Z.mod_small; [reflexivity| cbn; lia]
        | | | |].
      +  
        intros HV0. apply evt_done.
        destruct w as [[slot e]|]; [destruct FOUND as (_ & _ & _ & _ & _ & HPOS); exfalso; lia|].
        cbn [GzPrintfArmS.gz_of]; cbv iota; apply implMD_ret; apply evt_done;
          unfold arm_postS; do 31 eexists;
          (split; [reflexivity|]); (split; [exact FC|]); (split; [unfold DSL_SKIP; lia|]);
          (split; [eexists; exact MC6|]); (split; [exact SV6|]); (split; [exact LC6|]); (split; [exact PRA6| exact AF6]).
      + intros _ CZ. exfalso. lia.
      +  
        intros HVN _ BA.
        assert (CBS6 : rw_cells psegsS m6 (A + 16) [CB (length bs) (map (fun v : Z => Z_to_bv 8 v) bs)]).
        { pose proof RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
          eapply (rw_cells_transport psegsS); [exact CBS| exact MU6| exact WM6| cbn [cells_size csize disjoint_from]].
          rewrite ?length_map. unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S, zlength in *. lia. }
         
        assert (SCF6 : rw_cells psegsS m6 S_SC_ASTR [CB 40001 (repeat (Z_to_bv 8 65) 40000 ++ [Z_to_bv 8 0])]).
        { destruct AOK6 as (_ & [(bz & restz & SE & BN)| SF]).
          - exfalso. destruct SAE6 as (rest6 & SE6). rewrite SE6 in SE. injection SE as EB0 _. subst bz. exact (BN BA).
          - rewrite SF in SA6. exact SA6. }
        eapply DISP; [exact MC6| exact MEMI6| exact SV6| exact LC6| exact PRA6| exact HVN| exact CBS6| exact SCF6].
      +  
        exact (memset48_body F d s s8 s9 s10 s11 sv loc FR fc m AOK c w d1 A0R IB1 IB2 IB3 ALO ARS ATR AB48 UPC1 UPC2 IB21 IB22 IB23 PPOS2 PTOP2 U32R CUR0 PC2 CSV CDD bs st5 q0 q1 q2 qa5 qa6 qa7 q3 q4 q5 q6 m5 p A RBR LIVE CBS BSL BSB PCg m6 v13 v14 MC6 MU6 WM6 WR6 SV6 LC6 LA6 LBL6 HP6 IB16 IB26 IB36 MEMI6 sa6 SA6 b06 PRA6 B06R ARNG DISP).
  Qed.

  Theorem s48_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 48%N.
  Proof.
    unfold arm_stmtSx.
    intros F d s ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
      AOK MI DI AR NB LSV SVC LOC0 -> -> FC FS GZROOM XK.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e].
    unfold z_stepS. cbn [N.eqb N.leb Pos.eqb Pos.leb Pos.compare].
    replace ((28 <=? 48)%N) with true by reflexivity.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX (SysState.sysm_file_size (zt_sys (d_t d)))) (proj1 (FS ltac:(lia)))).
    rewrite Z48S. unfold GzPrintfArmS.op_gz_printf.
    destruct MI as [c MC].
     
    rewrite <- s48_entry_arm. unfold wz.
    apply PA_fr_lib.implM_prefix'.
    apply s48_s0. apply evt_done.
    eapply implMD_bind.
    { eapply (HGET0 GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC librep hp LR_FRAME LR_VM LR_KINDS
                LR_HP_NZ F d s m c K_GZ);
        [exact AOK | exact MC | cbn; tauto]. }
    intros w d1 s1 ms1 HPO.
    destruct HPO as (y13 & y14 & y15 & y16 & m1 & -> & -> & ED & MC1 & A0R & FOUND & MU1 & WM1 & PR1).
    cbn [fst snd] in ED, MC1, A0R, FOUND |- *.
     
    set (b0 := if d_fe d1 <=? d_pc d1 then 0 else znth (d_prog d1) (d_pc d1)).
    set (d2 := if d_fe d1 <=? d_pc d1 then d1 else sd_pc d1 (d_pc d1 + 1)).
    unfold dsl_choice.
    match goal with |- implM _ _ _ _ ?MS0 =>
      eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b0 mod 9)%N, d2) /\ s' = s /\ ms' = MS0);
      [ eapply implMD_bind with (Q1 := fun r s' ms' => r = (b0, d2) /\ s' = s /\ ms' = MS0);
        [ unfold dsl_u8; apply implMD_pure; apply evt_done; split; [| split; reflexivity];
          unfold b0, d2; destruct (d_fe d1 <=? d_pc d1); reflexivity
        | intros a d' s' ms' (EA & -> & ->); injection EA as -> ->;
          apply implMD_ret; apply evt_done; split; [reflexivity | split; reflexivity] ]
      | ] end.
    intros fmtv d2' s2' ms2 (ES & -> & ->). injection ES as -> ->.
     
    pose proof MC1 as (LA & LBL & V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & LR1 & AEF1 & SO1 & PAY1 & CFG1 & IB1 & IB2 & IB3
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & _).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB48 & INB & PKC).
    pose proof REL1 as (E1 & E2 & E3 & E4 & E5 & _).
    set (c1 := set_pc c (hget0_siteS.hget0_pcS d)) in *.
    set (P := to_bytes (d_prog d1)).
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct (PA_lib.u8_pre_ofA hp F d1 s m1 c1 LA LBL AOK V1 REL1 WF1 CH1 HP1 IB1 IB2 IB3) as (WFC1 & PRE & _ & _).
    assert (PB : u8ro psegsS m1 (mv_prog c1) P) by (unfold u8ro; rewrite E1; exact PAY1).
     
    rewrite (MState.ret_pc_even S48_RET_HGET) by (unfold S48_RET_HGET; cbn; lia).
    unfold wz.
    apply PA_fr_lib.implM_prefix'.
    eapply (s48_s1 _ (ac_sp F + S_V_OFF) c1 P m1); [exact V1 | exact PB | exact MEMI1 | exact PRE |].
    intros m2 z11 z12 V2 MI2 MU2 WM2.
    assert (D2E : d2 = sd_pc d1 (u8_pc c1)) by (unfold d2; exact (choice_state48 d1 c1 E3 E5)).
    pose proof (choice_pc48 d1 c1 E3 E5 WF1) as UPC.
    assert (U8V : u8_val c1 P = b0) by (unfold P, b0; exact (choice_val48 d1 c1 E3 E5 WF1)).
    clearbody d2. subst d2.
    set (c2 := set_pc c1 (u8_pc c1)).
    assert (MC2 : MemInvSc librep hp F (sd_pc d1 (u8_pc c1)) s m2 c2).
    { refine (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 (sd_pc d1 (u8_pc c1)) s m1 m2
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c1 c2
                AOK MC1 MU2 WM2 _ MI2 _ V2 (vm_rel_sd_pc48 _ _ _ _ _ _ REL1) _ eq_refl eq_refl _ _ _ _ _ _ _ _ _);
        try (destruct d1; reflexivity); try (destruct d1; apply Z.le_refl).
      - unfold PA_fr_lib.wbelow. apply Forall_cons; [| apply Forall_nil].
        cbn. unfold ARM_STACK_S, S_DS_FRAME, S_V_OFF in *. lia.
      - eapply (stk_transport_disjoint psegsS); [exact ST1 | exact MU2 | exact WM2 |].
        eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
          [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia | unfold S_V_OFF; lia].
      - apply vm_wf_sd_pc48; [exact WF1 | lia]. }
     
    set (d2 := sd_pc d1 (u8_pc c1)) in *.
    pose proof MC2 as (LA2 & LBL2 & V2' & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB21 & IB22
                       & IB23 & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & _).
    pose proof (S_A11_proof.opnd_pre_ofS hp F d2 s m2 c2 LA2 LBL2 AOK V2' REL2 WF2 CH2 HP2 IB21 IB22 IB23)
      as (WFC2 & OPR2 & PPOS2 & PTOP2).
    pose proof REL2 as (F1 & F2 & _).
    eapply evt_cut.
    { eapply (u32_siteS_proof.P_dsl_u32_S (ac_sp F - S_DS_FRAME) (ac_sp F + S_V_OFF) c2 (to_bytes (d_prog d2)) (ac_lo F) m2 FR fc);
        [ exact V2'
        | rewrite F1; unfold u8ro; exact PAY2
        | exact MEMI2
        | exact OPR2
        | destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST2 ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia)) as [SS _]; exact SS
        | unfold S_DS_FRAME, ARM_STACK_S in *; lia
        | unfold S_DS_FRAME, S_V_OFF in *; lia
        | rewrite F1, F2; unfold zlength in *; lia ]. }
    intros ms3 (x1u & u11 & u12 & u13 & u14 & m3 & -> & MU3 & WM3 & MI3 & V3 & U8R3 & ST3a).
    apply evt_done.
     
    eapply (PA_lib.implMD_run_bind _ S_A11_proof.u32D); [intros st0; apply S_A11_proof.dsl_u32_run|].
    pose proof (S_A11_proof.u32_simS hp (ac_pay F) (ac_cfg F) d2 c2 REL2 WF2) as (U32V & REL3 & WF3 & K23).
    rewrite (MState.ret_pc_even S48_RET_U32) by (unfold S48_RET_U32; cbn; lia).
    pose proof (S_A11_proof.u32_valS (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2)) as U32R.
    rewrite U32V in U32R |- *.
    set (d3 := snd (S_A11_proof.u32D d2)) in *.
    set (av := fst (S_A11_proof.u32D d2)) in *.
     
    pose proof (vw_cur _ (di_wf _ DI)) as CUR0.
    destruct UPC as [UPC1 UPC2].
    assert (MF1 : mf 0 d d1).
    { rewrite ED. apply mf_sd_pc48. unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (DI1 : dinv d1).
    { rewrite ED. apply dinv_sd_pc48; [exact DI|]. unfold hget0_siteS.hget0_pcS. destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (MF12 : mf 0 d1 d2) by (unfold d2; apply mf_sd_pc48; lia).
    assert (DI2 : dinv d2) by (unfold d2; apply dinv_sd_pc48; [exact DI1| lia]).
    assert (MF2 : mf 0 d d2) by (replace 0 with (0 + 0) by reflexivity; eapply mf_trans; [exact MF1| exact MF12| lia| lia]).
    pose proof (S_A11_proof.u32D_prstepS d2) as PS3.
    pose proof (PA_model.mf_pcfe _ _ _ MF2) as PC2.
    pose proof (PA_model.prstep_dinv _ _ PS3 PC2 DI2) as DI3.
    assert (MF3 : mf 0 d d3).
    { replace 0 with (0 + 0) by reflexivity.
      eapply mf_trans; [exact MF2| apply PA_model.prstep_mf; [exact PS3| exact PC2]| lia| lia]. }
    pose proof K23 as (E3P & E3C & E3F & E3H & E3T & E3A & E3B & E3S & E3N & E3OB & E3OW & E3DG & E3TE).
    assert (E3ST : d_steps d3 = d_steps d2).
    { pose proof PS3 as (p3 & r3 & E3R & _). unfold d3. rewrite E3R. destruct d2; reflexivity. }
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m2 (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F) ST2 ltac:(unfold S_DS_FRAME, ARM_STACK_S in *; lia)) as [_ SH].
      eapply (stk_merge psegsS m3 (ac_lo F) (ac_sp F - S_DS_FRAME) (ac_sp F)); [exact ST3a| | unfold S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (stk_transport_disjoint psegsS _ m2 m3); [exact SH| exact MU3| exact WM3|].
      cbn. unfold S_DS_FRAME, S_V_OFF in *. first [ (repeat split; lia) | intuition lia ]. }
    assert (MC3 : MemInvSc librep hp F d3 s m3
                    (set_pc c2 (snd (u32_siteS.u32_fun (mv_frame_end c2) (to_bytes (d_prog d2)) (mv_pc c2))))).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 _ s m2 m3 _ c2 _);
        try first [exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL3| exact WF3
                  | exact E3P| exact E3C| exact E3H| exact E3T| exact E3A| exact E3B| exact E3S| exact E3N| exact E3ST
                  | reflexivity| (clear - E3ST; lia)].
      unfold PA_fr_lib.wbelow; repeat constructor; cbn; unfold S_DS_FRAME, S_V_OFF, ARM_STACK_S in *; lia. }
     
    pose proof (cells_size_map_C8_48 sv) as CSV. rewrite LSV in CSV.
    assert (SV3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3
        | rewrite CSV; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2
        | rewrite CSV; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [exact SVC| exact MU1| exact WM1
        | rewrite CSV; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia]. }
    assert (LOC3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
    { eapply (rw_cells_transport psegsS); [| exact MU3| exact WM3
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [| exact MU2| exact WM2
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (rw_cells_transport psegsS); [exact LOC0| exact MU1| exact WM1
        | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia]. }
    assert (FR3 : rw_cells psegsS m3 (ac_sp F - S_DS_FRAME) ([CB 232 loc] ++ map C8 sv)).
    { apply (proj2 (Startup_kit.rw_cells_app psegsS m3 _ _ _)). split; [exact LOC3|].
      match goal with |- rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
      exact SV3. }
     
    apply PA_fr_lib.implM_prefix'.
    apply s48_s2. apply evt_done.
    assert (CDD : cstr_siteG_S.CSTR_DEPTH_S <= 20608) by (vm_compute; discriminate).
    eapply implMD_bind.
    { eapply (cstr_siteG_S_proof.cstr_siteG_S_gen librep hp LR_FRAME LR_VM LR_ARENA RF_mallocE.rmalloc_spec_e
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_vfprintf.towrite_proof
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.zalloc_siteAS_proof.zalloc_siteAS_proof librep hp)
                F 255%N d3 s m3 _ (ac_sp F - S_DS_FRAME) ([CB 232 loc] ++ map C8 sv)).
      all: try first [ exact AOK | exact MC3 | exact DI3 | exact FR3 | exact FC ].
      all: first [ lia
                 | (cbn [app cells_size csize]; rewrite Nat2Z.inj_add, CSV; unfold S_DS_FRAME; lia)
                 | (unfold S_DS_FRAME; rewrite Zminus_mod, A16; reflexivity)
                 | (unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *; lia)
                 | (vm_compute; reflexivity)
                 | (match goal with |- ?G => idtac "S48_CSTR_LEFT" G end; fail 1) ]. }
    cbv beta. intros r d5 st5 ms5 PO5.
    unfold cstr_siteG_S.cstrS_post in PO5. cbv beta iota zeta in PO5.
    destruct PO5 as (q0 & q1 & q2 & qa0 & qa1 & qa2 & qa3 & qa4 & qa5 & qa6 & qa7 & q3 & q4 & q5 & q6 & m5
                     & -> & SO5 & FRM5 & PR5 & RP5 & DK5 & MF5 & DIt & RES5).
    rewrite (MState.ret_pc_even S48_RET_CSTR) by (unfold S48_RET_CSTR; cbn; lia).
    destruct r as [bs|].
    -  
      exact (granted48_body F d s t0 a2 a7 s4 s6 s7 s8 s9 s10 s11 sv loc FR fc m AOK c AR LSV FC GZROOM XK w d1 y13 y14 y15 y16 m1 ED A0R FOUND PR1 LA LBL HP1 IB1 IB2 IB3 A16 ALO ARS ATR AB48 m2 MU2 WM2 UPC1 UPC2 U8V LA2 LBL2 HP2 IB21 IB22 IB23 PPOS2 PTOP2 m3 MU3 WM3 U32R CUR0 PC2 MF3 E3H CSV CDD bs d5 st5 q0 q1 q2 qa0 qa1 qa2 qa3 qa4 qa5 qa6 qa7 q3 q4 q5 q6 m5 FRM5 PR5 DK5 MF5 DIt RES5).
    -  
      destruct RES5 as (-> & -> & MC5).
      assert (PC5 : d_pc (snd (A26D.takeD 255%N d3)) <= d_fe (snd (A26D.takeD 255%N d3)))
        by (pose proof (vw_cur _ (di_wf _ DIt)); lia).
       
      apply PA_fr_lib.implM_prefix'.
      apply s48_s3. apply evt_done.
      eapply (u16_stepS48 _ F _ st5 m5 _ _); [exact AOK| exact MC5| exact DIt| exact PC5| ].
      intros m6 v11 v12 v13 v14 MC6 MU6 WM6 MF6 DI6 WR6 DK6.
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsS _ _ [_] _) FRM5) as [LC5 SV5].
      match type of SV5 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) in SV5 by (cbn [cells_size csize]; unfold S_DS_SAVES_OFF; lia) end.
      assert (SV6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_transport psegsS); [exact SV5| exact MU6| exact WM6
          | rewrite CSV; cbn [disjoint_from]; unfold S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia]. }
      assert (LC6 : rw_cells psegsS m6 (ac_sp F - S_DS_FRAME) [CB 232 loc]).
      { eapply (rw_cells_transport psegsS); [exact LC5| exact MU6| exact WM6
          | cbn [cells_size csize disjoint_from]; unfold S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia]. }
       
      pose proof MC6 as (LA6 & LBL6 & V6 & REL6 & WF6 & CH6 & SCR6 & HP6 & CB6 & LR6 & AEF6 & SO6 & PAY6 & CFG6 & IB16 & IB26
                         & IB36 & ERR6 & UP6 & UR6 & SYS6 & SB6 & MEMI6 & ST6 & AUX6 & _).
      pose proof SB6 as (_ & _ & (sa6 & SA6) & _).
      destruct (astr_byte0 _ _ _ _ SA6) as (b06 & B06 & _).
       
      pose proof MC5 as (LA5 & LBL5 & _ & _ & _ & _ & _ & HP5 & _).
      assert (PR12 : presS F (winArmS F) m1 m2).
      { eapply (PA_minv.presS_arm F s LA LBL m1 m2 _ []); [exact HP1| exact AOK| exact MU2| exact WM2| |
          apply S_A11_proof.scr_ivs_nilS].
        apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PR23 : presS F (winArmS F) m2 m3).
      { eapply (PA_minv.presS_arm F s LA2 LBL2 m2 m3 _ []); [exact HP2| exact AOK| exact MU3| exact WM3| |
          apply S_A11_proof.scr_ivs_nilS].
        apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_stk; [unfold S_DS_FRAME, ARM_STACK_S in *; lia| unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PR56 : presS F (winArmS F) m5 m6).
      { eapply (PA_minv.presS_arm F st5 LA5 LBL5 m5 m6 _ []); [exact HP5| exact AOK| exact MU6| exact WM6| |
          apply S_A11_proof.scr_ivs_nilS].
        apply PA_minv.wpres_cons_V; [unfold S_V_OFF in *; lia| unfold S_V_OFF in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (PRA6 : presS F (winArmS F) m m6).
      { eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR1]; intros q X; left; exact X|].
        eapply PA_fr_lib.presS_trans; [exact PR12|].
        eapply PA_fr_lib.presS_trans; [exact PR23|].
        eapply PA_fr_lib.presS_trans; [eapply P_fr_lib.presS_mono; [| exact PR5]; intros q X; left; exact X|].
        exact PR56. }
       
      assert (AF6 : arm_frame d (snd (A26D.u16D (snd (A26D.takeD 255%N d3))))).
      { assert (M5 : mf (0 + 0) d (snd (A26D.takeD 255%N d3))) by (apply (mf_trans 0 0 d d3 _); [exact MF3| exact MF5| lia| lia]).
        assert (M6 : mf (0 + 0 + 0) d (snd (A26D.u16D (snd (A26D.takeD 255%N d3)))))
          by (apply (mf_trans (0 + 0) 0 d (snd (A26D.takeD 255%N d3)) _); [exact M5| exact MF6| lia| lia]).
        apply (mf_arm_frame _ d _ M6). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
       
      pose proof (bv_unsigned_in_range _ b06) as B06R. unfold bv_modulus in B06R. cbn in B06R.
      apply PA_fr_lib.implM_prefix'.
      rewrite (MState.ret_pc_even S48_RET_U16) by (unfold S48_RET_U16; cbn; lia).
      eapply (s48_s4 _ (hget0_siteS.hget0_a0S c w) 0 (fst (A26D.u16D (snd (A26D.takeD 255%N d3)))) (bv_unsigned b06) m6 FR fc);
        [exact A0R| lia| lia| lia| exact MEMI6
        | replace (Z_to_bv 8 (bv_unsigned b06)) with b06; [unfold S48_ASTR; exact B06|];
          apply bv_eq; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; rewrite Z.mod_small; [reflexivity| cbn; lia]
        | | | |].
      + intros _. apply evt_done.
        destruct (GzPrintfArmS.gz_of w) as [[[slot hn] g]|]; cbv iota; apply implMD_ret; apply evt_done;
          unfold arm_postS; do 31 eexists;
          (split; [reflexivity|]); (split; [exact FC|]); (split; [unfold DSL_SKIP; lia|]);
          (split; [eexists; exact MC6|]); (split; [exact SV6|]); (split; [exact LC6|]); (split; [exact PRA6| exact AF6]).
      + intros _ _. apply evt_done.
        destruct (GzPrintfArmS.gz_of w) as [[[slot hn] g]|]; cbv iota; apply implMD_ret; apply evt_done;
          unfold arm_postS; do 31 eexists;
          (split; [reflexivity|]); (split; [exact FC|]); (split; [unfold DSL_SKIP; lia|]);
          (split; [eexists; exact MC6|]); (split; [exact SV6|]); (split; [exact LC6|]); (split; [exact PRA6| exact AF6]).
      + intros _ SZ. exfalso. apply SZ. reflexivity.
      + intros _ SZ. exfalso. apply SZ. reflexivity.
  Qed.

   
  Theorem S_A48_proof : S_A48.S_A48_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 48%N s48_core
             BK48S BKK48S).
  Qed.
End ArmP48.
