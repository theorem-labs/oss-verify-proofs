(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP RDriver_ctx TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Instance Op_SU_TR_FRAME_i : ZifyClasses.CstOp SU_TR_FRAME := { TCst := 1184 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_TR_FRAME_i.
#[local] Instance Op_SU_V_OFF_i : ZifyClasses.CstOp SU_V_OFF := { TCst := 432 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_V_OFF_i.
#[local] Instance Op_SU_DS_FRAME_i : ZifyClasses.CstOp SU_DS_FRAME := { TCst := 352 ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_DS_FRAME_i.
#[local] Instance Op_ARM_STACK_SU_i : ZifyClasses.CstOp ARM_STACK_SU := { TCst := 65536 ; TCstInj := eq_refl }.
Add Zify CstOp Op_ARM_STACK_SU_i.
#[local] Instance Op_VSIZE_i : ZifyClasses.CstOp VSIZE := { TCst := 648 ; TCstInj := eq_refl }.
Add Zify CstOp Op_VSIZE_i.
#[local] Instance Op_SU_SC_ASTR_i : ZifyClasses.CstOp SU_SC_ASTR := { TCst := AddrUS.d_sc_astr ; TCstInj := eq_refl }.
Add Zify CstOp Op_SU_SC_ASTR_i.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
#[local] Abbreviation WA := [(SU_SC_ASTR, SU_SC_ASTR + 40001)].

 
Local Ltac djW := cbn [disjoint_from outside cells_size csize Nat.add Nat.mul Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; try exact I; lia.

Local Lemma to_bytes_length_A : forall l, length (to_bytes l) = length l.
Proof. intros. unfold to_bytes. apply length_map. Qed.

Local Lemma In_lib_arena_A : forall (b : block) LA, In b (lib_arena LA) -> In b LA.
Proof. intros b LA H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.

Local Lemma arena_chain_keep_A : forall m m' head ar LA,
  (forall b A cs, In b LA -> blk_addr b <= A -> A + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegsUS m A cs -> rw_cells psegsUS m' A cs) ->
  arena_chain psegsUS m head ar LA -> arena_chain psegsUS m' head ar LA.
Proof.
  intros m m' head ar. revert head. induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] K CH; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & AP & TR & next & RC & CH'). subst.
  repeat (split; [first [reflexivity| assumption]|]). exists next. split.
  - apply (K (b, A, t) A); [left; reflexivity| cbn; lia| cbn; lia| exact RC].
  - apply IH; [| exact CH']. intros b0 A0 cs Hb. apply K. right. exact Hb.
Qed.

Local Lemma arena_chain_blocks_of_A : forall m head (d : DS) LA, arena_chain psegsUS m head (d_arena d) LA -> arena_blocks_of d LA.
Proof.
  intros m head d LA. unfold arena_blocks_of. generalize (d_arena d) as ar. intros ar. revert head LA.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH; cbn in CH |- *; try contradiction; [reflexivity|].
  destruct CH as (-> & _ & _ & _ & _ & next & _ & CH'). f_equal. eapply IH. exact CH'.
Qed.

 
Local Lemma astr_sys_cells : forall m m' z,
    munch WA m m' -> wmono psegsUS m m' -> TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
Proof.
  intros m m' z MU WM SC.
  unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junkS & S5) & WFS).
  pose proof WFS as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|xx l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|xx l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. djW.
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn [Nat.mul Nat.add]. djW.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. djW.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). djW.
  - exists junkS. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 4096 junkS])) with 4096 by reflexivity. djW.
  - exact WFS.
Qed.

Local Lemma astr_sbufs3 : forall m m',
    munch WA m m' -> wmono psegsUS m m' ->
    (exists io, rw_cells psegsUS m SU_SC_IO [CB 32769 io]) /\ (exists fb, rw_cells psegsUS m SU_SC_FILE [CB 65536 fb])
      /\ (exists sw, rw_cells psegsUS m SU_SER_WIN [CB 32768 sw]) ->
    (exists io, rw_cells psegsUS m' SU_SC_IO [CB 32769 io]) /\ (exists fb, rw_cells psegsUS m' SU_SC_FILE [CB 65536 fb])
      /\ (exists sw, rw_cells psegsUS m' SU_SER_WIN [CB 32768 sw]).
Proof.
  intros m m' MU WM ((io & B1) & (fb & B2) & (sw & B4)).
  split; [| split].
  - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). unfold SU_SC_IO. djW.
  - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). unfold SU_SC_FILE. djW.
  - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). unfold SU_SER_WIN. djW.
Qed.

Local Lemma astr_mcxkeepSU : forall m m' (d : DS),
    munch WA m m' -> wmono psegsUS m m' ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros m m' d MU WM (A1 & A2 & A3 & rest & LRS & A4). unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [| split; [| split]].
  - eapply rw_cells_transport; [exact A1| exact MU| exact WM|]. djW.
  - eapply rw_cells_transport; [exact A2| exact MU| exact WM|]. djW.
  - eapply rw_cells_transport; [exact A3| exact MU| exact WM|]. djW.
  - exists rest. split; [exact LRS|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
    change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096. djW.
Qed.

Theorem minvc_astr_store {rc : runConstT} (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (hp : option DslZlibS.zobj -> Z -> Prop) :
  LR_FRAME_S_lawSU librep ->
  forall F d st m m' c sa',
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    munch [(SU_SC_ASTR, SU_SC_ASTR + 40001)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    rw_cells psegsUS m' SU_SC_ASTR [CB 40001 sa'] -> AstrOk.astr_ok sa' ->
    MemInvSUc librep hp F d st m' c.
Proof.
  intros LRS F d st m m' c sa' AOK MI MU WM MI' CELLS AOKS.
  pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & MCXK & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                    & SYS & SBF & MEMI & ST & AUX & GZB & AST).
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
   
  assert (HEAPD : forall b A0 n, In b (ac_lb F ++ LA ++ LBL) -> blk_addr b <= A0 -> A0 + n <= blk_addr b + blk_size b ->
            disjoint_from WA A0 n).
  { intros b A0 n Hb B1 B2. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & _ & _ & R4 & R5).
    clear - R1 R4 R5 B1 B2. djW. }
  assert (INLA : forall b, In b LA -> In b (ac_lb F ++ LA ++ LBL)) by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
   
  assert (V' : VmCells.VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
  { unfold VmCells.VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite VmCells.vcells_size.
    clear - CE AL ALO. djW. }
  assert (CH' : arena_chain psegsUS m' (mv_arena c) (d_arena d) LA).
  { eapply arena_chain_keep_A; [| exact CH].
    intros b A0 cs Hb B1 B2 H. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. eapply HEAPD; [apply INLA; exact Hb| exact B1| exact B2]. }
  assert (SCR' : scratch_ok m' d LA).
  { destruct SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    assert (I1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
    split. { eapply rw_cells_transport; [exact SCC| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ].
             unfold PDSL_STATICS. djW. }
    split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
             eapply HEAPD; [exact I1| cbn; lia| cbn; lia]. }
    split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
             eapply HEAPD; [exact I2| cbn; lia| cbn; lia]. }
    eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
    eapply HEAPD; [exact I3| cbn; lia| cbn; lia]. }
  assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
  { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
    unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP.
    constructor; [right; left; cbn; lia| constructor]. }
  assert (LR' : librep m' d (pws c) LA LBL).
  { apply (LRS m m' d (pws c) LA LBL LR); [| eapply arena_chain_blocks_of_A; exact CH].
    intros a Ha.
    assert (R : 0 <= a < 2^64 /\ outside WA a).
    { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Ha]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5).
        split; [lia|]. clear - Hr R1 R4 R5 AL. djW.
      - apply In_lib_arena_A in Hb.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
        split; [lia|]. clear - Hr R1 R4 R5 AL. djW.
      - unfold PDSL_STATICS in Ha. split; [lia|]. clear - Ha. djW. }
    destruct R as [Ra Ro]. apply MU. rewrite wa_unsigned by exact Ra. exact Ro. }
  assert (MCXK' : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d) by exact (astr_mcxkeepSU m m' d MU WM MCXK).
  assert (SO' : stdout_file m' (ps_so st)).
  { eapply RDriver_ctx.stdout_file_munch; [exact MU| exact WM| | exact SO]. intros a Ha. unfold RDriver_ctx.stdout_addr in Ha.
    clear - Ha. djW. }
  assert (PAY' : bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d))).
  { eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite to_bytes_length_A.
    eapply (HEAPD (ac_buf F)); [apply in_or_app; left; exact INB| unfold zlength in *; lia| unfold zlength in *; lia]. }
  assert (CFG' : bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d))).
  { eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite to_bytes_length_A.
    eapply (HEAPD (ac_buf F)); [apply in_or_app; left; exact INB| exact IB1| unfold zlength in *; lia]. }
  assert (ERR' : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
  { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. unfold RERRNO. djW. }
  assert (UP' : stdout_ptr_cells m').
  { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM|]. djW.
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM|]. djW. }
  assert (UR' : prelro_cells0 m').
  { intros a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha). apply MU. unfold wz. rewrite unsigned_lit by lia.
    clear - Ha. djW. }
  assert (SYS' : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d))) by exact (astr_sys_cells m m' _ MU WM SYS).
  assert (SB' : sbufs_cellsSU m').
  { destruct SBF as (IO & FB & _ & SW).
    destruct (astr_sbufs3 m m' MU WM (conj IO (conj FB SW))) as (IO' & FB' & SW').
    unfold sbufs_cellsSU. split; [exact IO'|]. split; [exact FB'|]. split; [exists sa'; exact CELLS| exact SW']. }
  assert (STF' : stk psegsUS m' (ac_lo F) (ac_sp F)).
  { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. clear - CE AL ALO. djW. }
  assert (AUX' : rauxv_ok m' (ac_ab F)).
  { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
    constructor; [cbn; clear - AAB AL CE ALO; lia| constructor]. }
  assert (AST' : astr_okSU m') by (exists sa'; split; [exact CELLS| exact AOKS]).
  exists LA, LBL.
  split; [exact V'|]. split; [exact REL|]. split; [exact WF|]. split; [exact CH'|]. split; [exact SCR'|]. split; [exact HP'|].
  split; [exact BRK|]. split; [exact LR'|]. split; [exact MCXK'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
  split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR'|].
  split; [exact UP'|]. split; [exact UR'|]. split; [exact SYS'|]. split; [exact SB'|].
  split; [exact MI'|]. split; [exact STF'|]. split; [exact AUX'|]. split; [exact GZB| exact AST'].
Qed.
