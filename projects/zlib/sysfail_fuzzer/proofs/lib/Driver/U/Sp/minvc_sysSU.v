(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Definition sys_winSU : list (Z * Z) :=
  [(TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (RERRNO, RERRNO + 4)].

Section MinvcSysU.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Definition minvc_sysSUNL_stmt : Prop :=
    forall F (d d' : DS) st m m' W (c c' : vmc) (LA LBL : list block) (s' : SysState.sysS) (e' : Z),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    munch (W ++ sys_winSU) m m' -> wmono psegsUS m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    TrampSysStmtSU.sys_cells m' s' -> rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 e')] ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' ->
    d_blocks d' = d_blocks d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvSUcNL hp F d' st m' c' LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))).

   
  Definition minvc_sysSU_stmt : Prop :=
    forall F (d d' : DS) st m m' W (c c' : vmc) (LA LBL : list block) (s' : SysState.sysS) (e' : Z),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    munch (W ++ sys_winSU) m m' -> wmono psegsUS m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    TrampSysStmtSU.sys_cells m' s' -> rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 e')] ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' ->
    d_blocks d' = d_blocks d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    librep m' d' (pws c') LA LBL ->
    MemInvSUc librep hp F d' st m' c'.
End MinvcSysU.

 
 
 
Lemma outside_app_sysU : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x O1 O2; cbn [app outside] in *; [exact O2|].
  destruct O1 as [O O1]. split; [exact O| exact (IH W2 x O1 O2)].
Qed.

Lemma disjoint_from_app_sysU : forall (W1 W2 : list (Z * Z)) A n, disjoint_from W1 A n -> disjoint_from W2 A n ->
  disjoint_from (W1 ++ W2) A n.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 A n D1 D2; cbn [app disjoint_from] in *; [exact D2|].
  destruct D1 as [D D1]. split; [exact D| exact (IH W2 A n D1 D2)].
Qed.

Section MinvcSysUPf.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

   
  Lemma arena_chain_sysU : forall st L m m' W' head ar LA,
    arena_chain psegsUS m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W' m m' -> wmono psegsUS m m' ->
    (forall A n, A + n <= ATOP -> (A + n <= AddrUS.img_lo \/ AddrUS.img_hi <= A) -> disjoint_from W' A n) ->
    arena_chain psegsUS m' head ar LA.
  Proof using.
    intros st L m m' W' head ar LA CH HP SUB MU WM DJH. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5).
      cbn in R4, R5. apply DJH; cbn [cells_size csize Nat.add]; lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma minvc_sysSUNL : minvc_sysSUNL_stmt hp.
  Proof using librep.
    unfold minvc_sysSUNL_stmt.
    intros F d d' st m m' W c c' LA LBL s' e' AOK MI MU WM WB MI' ST' SYS' ERR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
     
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
     
    assert (SWI : AddrUS.img_lo <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent
                  /\ TrampSysStmt.SYS_END AddrUS.d_fabsent <= AddrUS.img_hi
                  /\ AddrUS.img_lo <= RERRNO /\ RERRNO + 4 <= AddrUS.img_hi).
    { unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
     
    assert (DJ : forall A n, A + n <= ac_lo F ->
                 (A + n <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent \/ TrampSysStmt.SYS_END AddrUS.d_fabsent <= A) ->
                 (A + n <= RERRNO \/ RERRNO + 4 <= A) -> disjoint_from (W ++ sys_winSU) A n).
    { intros A n H1 H2 H3. apply disjoint_from_app_sysU.
      - eapply PA_fr_lib.wbelow_disjoint; [exact WB| left; exact H1].
      - unfold sys_winSU. cbn [disjoint_from]. split; [exact H2| split; [exact H3| exact I]]. }
     
    assert (DJH : forall A n, A + n <= ATOP -> (A + n <= AddrUS.img_lo \/ AddrUS.img_hi <= A) ->
                  disjoint_from (W ++ sys_winSU) A n).
    { intros A n H1 H2. apply DJ; lia. }
    assert (SUBA : forall b, In b LA -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    assert (LTB : forall l, Z.of_nat (length (to_bytes l)) = zlength l).
    { intros l. unfold to_bytes, zlength. rewrite length_map. reflexivity. }
    assert (ZP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (ZC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl INB))) as (Q1 & _ & Q3 & Q4 & Q5).
     
    assert (CH' : arena_chain psegsUS m' (mv_arena c') (d_arena d') LA).
    { rewrite EAR, EA. exact (arena_chain_sysU st _ m m' _ _ _ LA CH HP SUBA MU WM DJH). }
     
    assert (SC' : scratch_ok m' d' LA).
    { destruct SC as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCS & J1 & J2 & J3).
      unfold scratch_ok. rewrite ET.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (BRA : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrUS.img_lo \/ AddrUS.img_hi <= A)).
      { intros p A sz HIN. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUBA _ HIN)) as (R1 & _ & _ & R4 & R5).
        cbn in R1, R4, R5. lia. }
      assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
      pose proof (BRA _ _ _ I1) as K1. pose proof (BRA _ _ _ I2) as K2. pose proof (BRA _ _ _ I3) as K3. clear BRA.
      split. { eapply rw_cells_transport; [exact SCS| exact MU| exact WM|]. unfold PDSL_STATICS.
               apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO;
                 cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
      split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 8192 j1])) with 8192 by reflexivity. apply DJH; lia. }
      split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 16384 j2])) with 16384 by reflexivity. apply DJH; lia. }
      eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32768 j3])) with 32768 by reflexivity. apply DJH; lia. }
     
    assert (HP' : RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. apply Forall_app. split.
      - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn [fst snd] in F1 |- *. lia.
      - unfold sys_winSU. constructor; [| constructor; [| constructor]]; right; left; cbn [fst snd];
          unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; lia. }
     
    assert (AEF' : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d').
    { unfold aef_cells. rewrite EC, ES, EN.
      destruct AEF as (G1 & G2 & G3 & rest & LR & G4). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact G1| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact G2| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact G3| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact G4| exact MU| exact WM|].
        change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia. }
     
    assert (SOF' : stdout_file m' (ps_so st)).
    { destruct SOF as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact F3| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia. }
    assert (SOP' : stdout_ptr_cells m').
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct SOP as [U1 U2]. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia. }
    assert (PRE' : prelro_cells0 m').
    { intros a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (PRE a Ha). apply MU. unfold wz.
      rewrite unsigned_lit by lia. apply outside_app_sysU.
      - eapply PA_fr_lib.wbelow_outside; [exact WB| left; lia].
      - unfold sys_winSU, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. cbn [outside]. repeat split; lia. }
    assert (SB' : sbufs_cellsSU m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      unfold sbufs_cellsSU, SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply rw_cells_transport; [exact S1| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia.
      - exists fb. eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia.
      - exists sa. eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia.
      - exists sw. eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia. }
     
    assert (PAY' : bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite LTB. apply DJH; unfold zlength in *; lia. }
    assert (CFG' : bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite LTB. apply DJH; unfold zlength in *; lia. }
     
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. apply Forall_app. split.
      - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn [fst snd] in F1, F2 |- *.
        unfold RAUXV_CELL, SU_TR_FRAME, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia.
      - unfold sys_winSU. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
          unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, RAUXV_CELL in *.
        + unfold SU_TR_FRAME, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in AAB, AROOM. split; [lia| left; lia].
        + unfold SU_TR_FRAME, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in AAB, AROOM. split; [lia| left; lia]. }
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact B2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact B3).
    assert (ERR2 : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))]) by (rewrite ET; exact ERR').
    assert (SYS2 : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d'))) by (rewrite ET; exact SYS').
     
    assert (GZB' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) ->
                     GzBoundS.gz_runU (d_steps d') g).
    { intros i g Hi Hg. rewrite EST. rewrite EH in Hg. exact (GZB i g Hi Hg). }
     
    first
      [ exact (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj BRK (conj AEF' (conj SOF' (conj PAY'
                 (conj CFG' (conj B1 (conj B2' (conj B3' (conj ERR2 (conj SOP' (conj PRE' (conj SYS2 (conj SB' (conj MI'
                 (conj ST' (conj AUX' GZB'))))))))))))))))))))))
      | refine (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj BRK (conj AEF' (conj SOF' (conj PAY'
                  (conj CFG' (conj B1 (conj B2' (conj B3' (conj ERR2 (conj SOP' (conj PRE' (conj SYS2 (conj SB' (conj MI'
                  (conj ST' (conj AUX' (conj GZB' _)))))))))))))))))))))));
        destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
        unfold SU_SC_ASTR in CK |- *;
        eapply rw_cells_transport; [exact CK| exact MU| exact WM|];
        replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia ].
  Qed.

  Lemma minvc_sysSU : minvc_sysSU_stmt librep hp.
  Proof using.
    unfold minvc_sysSU_stmt.
    intros F d d' st m m' W c c' LA LBL s' e' AOK MI MU WM WB MI' ST' SYS' ERR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST LR'.
    apply (proj2 (MemInvSUc_NL librep hp F d' st m' c')). exists LA, LBL. split; [| exact LR'].
    exact (minvc_sysSUNL F d d' st m m' W c c' LA LBL s' e' AOK MI MU WM WB MI' ST' SYS' ERR' V' REL' WF'
                         EAR EHV EA EH ET EB EP EC ES EN EST).
  Qed.
End MinvcSysUPf.
