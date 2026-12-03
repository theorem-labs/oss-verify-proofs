(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate SU_S09_E_proof to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/ubsan_ca_sound/MrP0/S0RdLib.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From stdpp Require Import list.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep DriverD DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE RF_freeE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S09_E_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame SUSpInv ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_tramp_sysm_reset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require Import SU_S09_E.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Section FragsSUproof.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_EMPTY : LR_EMPTY_lawSU librep.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.

   
  Lemma byte_cells_agree : forall m A x y, rw_cells psegsUS m A [C1 (Z_to_bv 8 x)] -> rw_cells psegsUS m A [CB 1 [Z_to_bv 8 y]] ->
    0 <= x < 256 -> 0 <= y < 256 -> x = y.
  Proof.
    intros m A x y [[_ (_ & _ & B1)] _] [[_ (_ & _ & B2)] _] HX HY.
    specialize (B1 0%nat ltac:(cbn; lia)). specialize (B2 0%nat ltac:(cbn; lia)). cbn in B1, B2. rewrite B1 in B2.
    assert (E : bv_unsigned (Z_to_bv 8 x : bv 8) = bv_unsigned (Z_to_bv 8 y : bv 8)) by congruence.
    rewrite !USpTac.unsigned_lit8 in E by assumption. exact E.
  Qed.

  

  Lemma sys_cells_statics : forall m m' (z : SysState.sysS),
    TrampSysStmtSU.sys_cells m z -> munch [(PDSL_STATICS + 8, PDSL_STATICS + 88)] m m' -> wmono psegsUS m m' ->
    TrampSysStmtSU.sys_cells m' z.
  Proof.
    intros m m' z SC MU WM.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK, PDSL_STATICS in *.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM| cbn; lia].
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
      rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
    - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. cbn. lia.
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). cbn. lia.
    - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. cbn. lia.
    - exact WF.
  Qed.

   
  Lemma sys_cells_img : forall m m' (z : SysState.sysS) (P : Z -> Z -> Prop),
    (forall A1 cs, rw_cells psegsUS m A1 cs -> P A1 (Z.of_nat (cells_size cs)) -> rw_cells psegsUS m' A1 cs) ->
    (forall A1 n, TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= A1 -> A1 + n <= TrampSysStmt.SYS_END AddrUS.d_fabsent -> P A1 n) ->
    TrampSysStmtSU.sys_cells m z -> TrampSysStmtSU.sys_cells m' z.
  Proof.
    intros m m' z P TR IMG SC.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - apply (TR _ _ S1). apply IMG; cbn; lia.
    - apply (TR _ _ S2). apply IMG; [cbn; lia|].
      rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
    - apply (TR _ _ S3). apply IMG; [cbn; lia|].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. cbn. lia.
    - apply (TR _ _ S4). apply IMG; [cbn; lia|].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). cbn. lia.
    - exists junk. apply (TR _ _ S5). apply IMG; [cbn; lia|].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. cbn. lia.
    - exact WF.
  Qed.

   
  Ltac dvcbn :=
    cbn [d_prog d_pc d_op_off d_fe d_cfg d_repeats d_terse d_step_max d_budget d_steps d_n_ok d_n_liberr d_n_skip d_saw_liberr d_last_rc
         d_n_chk d_n_fail d_failed d_alloc_base d_out_bytes d_out_written d_digest d_out d_rng d_arena d_live d_arena_calls d_h d_blocks d_bits
         d_nbits d_sched32 d_alloc_n d_t
         sd_prog sd_pc sd_op_off sd_fe sd_cfg sd_repeats sd_terse sd_step_max sd_budget sd_steps sd_n_ok sd_n_liberr sd_n_skip sd_saw_liberr
         sd_last_rc sd_n_chk sd_n_fail sd_failed sd_alloc_base sd_out_bytes sd_out_written sd_digest sd_out sd_rng sd_arena sd_live sd_arena_calls
         sd_h sd_blocks sd_bits sd_nbits sd_sched32 sd_alloc_n sd_t fst snd].

  

  Lemma arena_chain_frame_gen : forall st L m m' W head ar LA,
    arena_chain psegsUS m head ar LA -> RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W m m' -> wmono psegsUS m m' ->
    Forall (fun iv : Z * Z => ATOP <= fst iv \/ (AddrUS.img_lo <= fst iv /\ snd iv <= AddrUS.img_hi)) W ->
    arena_chain psegsUS m' head ar LA.
  Proof.
    intros st L m m' W head ar LA CH HP SUB MU WM WB. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      clear -WB R4 R5 TR E2. induction W as [|[l h] W IHW]; cbn; [exact I|]. inversion WB as [|iv W' F1 F2]; subst. cbn in F1.
      split; [lia| apply IHW; exact F2].
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma frag_E0a_proofSU : SU_S09_E.frag_E0a_stmtSU librep hp.
  Proof.
    unfold SU_S09_E.frag_E0a_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP MI SPR SL DC H0 (cs & CSS & STC) FRM.
    destruct MI as (c & LA & LBL & V & REL & WF & CH & SCR & HP & BRK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF
                    & MEMI & ST & AUX & GZB).
    pose proof (LR_EMPTY m d (pws c) LA LBL LR H0) as [-> DB0]. rewrite app_nil_r in HP.
    destruct (statics_recast m cs STC CSS) as (armed & far & pad1 & pad2 & a & b & c0 & e & ih & AR & FAR0 & L1 & L2 & LIH & STC').
    assert (FAR : far = 1).
    { pose proof (LR_FA_READY _ _ _ _ _ LR) as FA1.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS m PDSL_STATICS [C1 (Z_to_bv 8 armed); CB 3 pad1] _) STC') as [_ X]. cbn [cells_size csize Nat.add] in X.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS m _ [C1 (Z_to_bv 8 far)] _) X) as [X1 _].
      replace (PDSL_STATICS + Z.of_nat 4) with (PDSL_STATICS + 4) in X1 by lia.
      exact (byte_cells_agree m _ far 1 X1 FA1 FAR0 ltac:(lia)). }
    pose proof SPR as ((scr & SCRT) & BD & (line & LINE) & SAV).
    pose proof SP as ((A16 & ALO & ALO2 & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    unfold lregsSU.
    assert (SPLO : AddrUS.img_hi <= ac_sp F).
    { clear -ALO ALO2.
      pose proof ATOP_lo as AL.
      assert (E1 : AddrUS.img_hi <= 2^40) by (vm_compute; discriminate).
      assert (E2 : 0 <= ARM_STACK_SU) by (vm_compute; discriminate).
      assert (E3 : 0 <= SU_DS_FRAME) by (vm_compute; discriminate).
      lia. }
    pose proof ATOP_lo as AL.
    assert (E1 : AddrUS.img_hi <= 2^40) by (vm_compute; discriminate).
    assert (EST : PDSL_STATICS + 88 <= AddrUS.img_hi) by (vm_compute; discriminate).
    assert (E2 : 0 <= ARM_STACK_SU) by (vm_compute; discriminate).
    assert (E3 : 0 <= SU_DS_FRAME) by (vm_compute; discriminate).
    assert (E5 : SU_DS_FRAME = 352) by reflexivity.
    assert (SPB0 : ac_sp F + 1184 <= 2^64) by (unfold SU_TR_FRAME in *; lia).
    eapply (tr_E0a _ (ac_sp F) rep (ac_k F) (ps_af s) armed far a b c0 e pad1 pad2 ih m FR fc);
      [exact SPLO| unfold SU_TR_FRAME in *; lia| exact LIH| exact BD| exact STC'| exact MEMI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 BD' STC2 MU WM MI'.
    pose proof F_tramp_sysm_reset.tramp_sysm_resetSU_spec as TR. unfold TrampSysStmtSU.tramp_sysm_resetSU_stmt, TrampSysStmt.tramp_sysm_reset_stmt in TR.
    unfold slregsSU, SU_RESET.
    eapply evt_mono; [eapply (TR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m' (DslZlibS.zt_sys (d_t d)) (ac_lo F))|].
    { unfold TrampSysStmt.sys_pre.
      assert (SPB : ac_sp F + SU_TR_FRAME <= 2^64) by (unfold SU_TR_FRAME in *; lia).
      unfold SU_TR_FRAME in SPB.
      rewrite (unsigned_lit (ac_sp F)) by lia.
      split; [exact (sys_cells_statics m m' _ SYS MU WM)|].
      split; [eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]|].
      split; [lia|]. split; [exact MI'|].
      split; [left; assert (E4 : TrampSysStmt.SYS_END AddrUS.d_fabsent <= AddrUS.img_hi) by (vm_compute; discriminate); unfold TrampSysStmt.SYS_END in *; lia|].
      vm_compute. discriminate. }
    intros ms' [r PO]. unfold TrampSysStmt.sys_post in PO.
    destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SYS2).
    exists t0, t1, t2, (Z_to_bv 64 r), a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m2.
    split.
    { replace (ret_pc (Z_to_bv 64 SU_E0_RET)) with (Z_to_bv 64 SU_E0_RET) by (symmetry; apply ret_pc_even; [unfold SU_E0_RET; lia| reflexivity]).
      unfold SU_E0_RET, SU_E0_FREE, wz. reflexivity. }
     
    rewrite (unsigned_lit (ac_sp F)) in MU2, ST2 by lia. rewrite app_nil_r in MU2.
    assert (E4 : TrampSysStmt.SYS_END AddrUS.d_fabsent <= AddrUS.img_hi) by (vm_compute; discriminate).
    assert (MUT : munch [(PDSL_STATICS + 8, PDSL_STATICS + 88); (ac_sp F - 16, ac_sp F);
                         (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent)] m m2).
    { eapply munch_trans; eapply munch_weaken; [| exact MU| | exact MU2]; unfold sub_fp; cbn [outside]; intros; lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in E4, MUT, MU2.
    assert (WMT : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM| exact WM2]).
    split; [exact FRM|].
    assert (LSP : ATOP <= ac_sp F - 16) by lia.
    split; [| split].
    -  
      exists c, LA. split.
      { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MUT| exact WMT|].
        rewrite vcells_size. unfold VSIZE, SU_V_OFF. cbn. lia. }
      split; [exact REL|]. split; [destruct WF; constructor; dvcbn; assumption|].
      split. { eapply (arena_chain_frame_gen st); [exact CH| exact HP| intros b0 Hb0; apply in_or_app; right; exact Hb0| exact MUT| exact WMT|].
               constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd]; unfold PDSL_STATICS in *;
                 [right; lia| left; lia| right; lia]. }
      split. { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUT| exact WMT|].
               unfold rclient_write_ok, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, PDSL_STATICS in *.
               constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
                 [right; left; lia| left; lia| right; left; lia]. }
      split. { exists armed, far. exists pad1, pad2. split; [exact AR|]. split; [exact FAR|]. split; [exact L1|]. split; [exact L2|].
               eapply rw_cells_transport; [exact STC2| exact MU2| exact WM2|]. unfold PDSL_STATICS in *. cbn. lia. }
       
      unfold BasePSU. dvcbn.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
      pose proof DC as (DP & DCF & _).
      split. { unfold aef_cells in *. dvcbn. unfold PAEF_BLOCK, PAEF_EXT, PDSL_STATICS in *.
               destruct AEF as (AEF1 & AEF2 & AEF3 & rest & LR' & AEF4).
               split; [| split; [| split]].
               - eapply rw_cells_transport; [exact AEF1| exact MUT| exact WMT| cbn; lia].
               - eapply rw_cells_transport; [exact AEF2| exact MUT| exact WMT| cbn; lia].
               - eapply rw_cells_transport; [exact AEF3| exact MUT| exact WMT| cbn; lia].
               - exists rest. split; [exact LR'|]. eapply rw_cells_transport; [exact AEF4| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 4096 rest])) with 4096 by (vm_compute; reflexivity). cbn. lia. }
      split. { unfold PDSL_STATICS in *. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
               exists flags, mode, tail, bufbytes.
               split; [eapply rw_cells_transport; [exact F1| exact MUT| exact WMT| cbn; lia]|]. split; [exact F2|].
               split; [eapply rw_cells_transport; [exact F3| exact MUT| exact WMT| cbn; lia]| auto]. }
      split. { eapply bytes_at_transport; [exact PAY| exact MUT|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *.
               unfold PDSL_STATICS in *. cbn. lia. }
      split. { eapply bytes_at_transport; [exact CFG| exact MUT|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *.
               unfold PDSL_STATICS in *. cbn. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [eapply rw_cells_transport; [exact ERR| exact MUT| exact WMT| unfold RERRNO, PDSL_STATICS in *; cbn; lia]|].
      split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST, PDSL_STATICS in *. destruct UP as [U1 U2].
               split; [eapply rw_cells_transport; [exact U1| exact MUT| exact WMT| cbn; lia]| eapply rw_cells_transport; [exact U2| exact MUT| exact WMT| cbn; lia]]. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI, PDSL_STATICS in *. intros a0 Ha. rewrite <- (UR a0 Ha). apply MUT.
               unfold wz. rewrite unsigned_lit by lia. cbn. lia. }
      split; [exact SYS2|].
      split. { destruct SBUF as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
               unfold sbufs_cellsSU, SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN, PDSL_STATICS in *.
               split; [| split; [| split]].
               - exists io. eapply rw_cells_transport; [exact B1| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). cbn. lia.
               - exists fb. eapply rw_cells_transport; [exact B2| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). cbn. lia.
               - exists sa. eapply rw_cells_transport; [exact B3| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). cbn. lia.
               - exists sw. eapply rw_cells_transport; [exact B4| exact MUT| exact WMT|].
                 replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). cbn. lia. }
      split; [exact BRK|]. split; [exact MI2|]. split; [exact ST2|].
      eapply rauxv_ok_frame; [exact AUX| exact MUT| exact WMT|].
      unfold PDSL_STATICS in *. apply Forall_forall. intros iv Hiv. cbn in Hiv.
      destruct Hiv as [<-|[<-|[<-|[]]]]; cbn [fst snd]; unfold RAUXV_CELL, SU_TR_FRAME in *; lia.
    -  
      unfold sprivSU. split; [| split; [| split]].
      + exists scr. eapply rw_cells_transport; [exact SCRT| exact MUT| exact WMT| unfold PDSL_STATICS in *; cbn; lia].
      + unfold SUCONSTS in *. eapply rw_cells_transport; [exact BD'| exact MU2| exact WM2|].
        rewrite const_cellsSU_size. unfold SU_BAND_OFF. cbn. lia.
      + exists line. eapply rw_cells_transport; [exact LINE| exact MUT| exact WMT| unfold SU_S_OFF, PDSL_STATICS in *; cbn; lia].
      + eapply rw_cells_transport; [exact SAV| exact MUT| exact WMT| unfold SU_SAVES_OFF, PDSL_STATICS in *; cbn; lia].
    -  
      eapply (presSU_of_munch2 F st LA); [exact HP| lia| lia| exact MUT| exact WMT|].
      unfold PLIB_W_LO, PLIB_W_HI, PDSL_STATICS in *.
      constructor; [| constructor; [| constructor; [| constructor]]]; cbn [fst snd];
        [right; lia| left; unfold SU_TR_FRAME; lia| right; lia].
  Qed.

   
   
   
  Lemma bptr_eqb_true : forall p q : bptr, bptr_eqb p q = true -> p = q.
  Proof.
    intros [c1 z1] [c2 z2] E. unfold bptr_eqb in E. cbn in E. apply andb_prop in E. destruct E as [E1 E2].
    apply KEv.aptr_eqb_eq in E1. apply Z.eqb_eq in E2. subst. reflexivity.
  Qed.

  Lemma lb_remove_notin' : forall p LB, ~ In p (map blk_id LB) -> lb_remove p LB = LB.
  Proof.
    intros p LB. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
    rewrite filter_cons. cbn [map In] in H. destruct (decide _) as [Y|N].
    - rewrite IH; [reflexivity|]. intros H'. apply H. right. exact H'.
    - exfalso. destruct (bptr_eqb (blk_id b) p) eqn:E.
      + apply H. left. apply bptr_eqb_true in E. exact E.
      + apply N. cbn [negb]. exact I.
  Qed.

  Lemma lb_remove_mid : forall L1 b L2, List.NoDup (map blk_id (L1 ++ b :: L2)) -> lb_remove (blk_id b) (L1 ++ b :: L2) = L1 ++ L2.
  Proof.
    intros L1 b L2 ND. pose proof (List.NoDup_remove_2 _ _ _ ltac:(rewrite map_app in ND; cbn [map] in ND; exact ND)) as NI.
    rewrite in_app_iff in NI.
    induction L1 as [|x L1 IH]; cbn [app].
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + exfalso. unfold bptr_eqb in Y. rewrite (proj2 (KEv.aptr_eqb_eq _ _) eq_refl), Z.eqb_refl in Y. exact Y.
      + apply lb_remove_notin'. intros H. apply NI. right. exact H.
    - unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
      + f_equal. apply IH. { cbn in ND. inversion ND; assumption. } intros [H|H]; apply NI; [left; right; exact H| right; exact H].
      + exfalso. apply N. destruct (bptr_eqb (blk_id x) (blk_id b)) eqn:E; [| exact I].
        apply bptr_eqb_true in E. exfalso. apply NI. left. left. exact E.
  Qed.

  Lemma rheap_pres_rpres : forall L SP (X : Z -> Prop) m m', rheap_pres L SP m m' -> rpres L SP X m m'.
  Proof. intros L SP X m m' H a Ha HC _. exact (H a Ha HC). Qed.

  Lemma arena_chain_rpres : forall L SP X m m' head ar LA,
    arena_chain psegsUS m head ar LA -> rpres L SP X m m' -> (forall b, In b LA -> In b L) -> (forall a, X a -> SP <= a) ->
    SP >= AddrUS.img_hi -> (forall b, In b L -> blk_addr b + blk_size b <= SP) ->
    arena_chain psegsUS m' head ar LA.
  Proof.
    intros L SP X m m' head ar LA CH PR SUB XS SPL BND. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - pose proof (BND _ (SUB _ (or_introl eq_refl))) as BB. cbn in BB.
      eapply rpres_rw_cells; [exact PR| exact CELLS| |].
      + right; right. exists (b', A, sz). split; [apply SUB; left; reflexivity| cbn; lia].
      + cbn. intros a Ha Xa. pose proof (XS a Xa). lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Ltac crng := unfold rclient_range, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO, RMallocRep.RSSP_GUARD,
                 RMallocRep.RGOT_SSP, PDSL_STATICS, PAEF_BLOCK, PAEF_EXT, PGOT_STDOUT, PSTDOUT_CONST in *; right; left; cbn; lia.

  Lemma e0_loop : forall ar LA F K (d : DS) st (m m0 : mem) (c : vmc) head (s : pslotsSU) sv rep
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 : word) FR fc,
    spctx_okSU F K -> dconstSU K d ->
    arena_chain psegsUS m head ar LA -> head <> 0 -> RHEAP st (ac_lb F ++ LA) m ->
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> 0 <= mv_arena c < 2^64 ->
    statics0SU m -> BasePSU F d st m ->
    sprivSU F s sv m -> presSU F (winSpSU F) m0 m -> frm0 fc ->
    implM psegsUS (free_blocksD raw_free ar d) st
      (fun r st' ms' => exists (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
           ms' = MS (lregsSU F rep y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 x25 x27 y28 y29 y30 y31) FR' (wz SU_S0) fc' None m' (seg_rom psegsUS)
           /\ frm0 fc' /\ snd r = d /\ FreedPSU hp F d st' m' /\ sprivSU F s sv m' /\ presSU F (winSpSU F) m0 m')
      (MS (lregsSU F rep x1 x5 x6 x7 (wz head) x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31) FR (wz SU_E0_BODY) fc None m (seg_rom psegsUS)).
  Proof.
    induction ar as [|[p t] ar IH]; intros LA F K d st m m0 c head s sv rep x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP DC CH HNZ HP V REL WF AR S0 BASE SPR PR0 FRM.
    { destruct (arena_chain_nil_inv _ _ _ _ CH) as [_ E0]. exfalso. exact (HNZ E0). }
    destruct LA as [|[[p' A] sz] LA]; [cbn in CH; contradiction|].
    cbn in CH. destruct CH as (-> & -> & -> & A0 & TR & next & CELLS & CH').
    pose proof SP as ((A16 & CE & ALO2 & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    pose proof ATOP_lo as AL.
    assert (E1 : AddrUS.img_hi <= 2^40) by (vm_compute; discriminate).
    assert (E5 : SU_DS_FRAME = 352) by reflexivity.
    assert (E2 : 0 <= ARM_STACK_SU) by (vm_compute; discriminate).
    unfold SU_TR_FRAME in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    pose proof (arena_head_range st _ m next ar LA CH' HP ltac:(intros b Hb; apply in_or_app; right; right; exact Hb)) as NR.
    unfold lregsSU, wz in *.
    cbn [free_blocksD].
    apply implM_prefix'.
    eapply (tr_E0_body _ (ac_sp F) rep A next t m FR fc); [lia| lia| exact B2| exact NR| exact CELLS|].
    intros y11. apply evt_done.
    pose proof BASE as (AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SBUF & BRK & MEMI & ST & AUX).
    eapply implMD_bind with (Q1 := fun q st' ms' =>
        RMallocE.rfree_post_e (Z_to_bv 64 SU_E0_TAIL) (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                   (Z_to_bv 64 (ac_sp F + SU_VH_END)) (Z_to_bv 64 (ac_sp F + SU_VH_OFF)) (Z_to_bv 64 SU_FNV_BASIS) (Z_to_bv 64 255)
                   (Z_to_bv 64 next) (Z_to_bv 64 16) (Z_to_bv 64 SU_FNV_PRIME) (Z_to_bv 64 1) (Z_to_bv 64 PDSL_STATICS) x25
                   (Z_to_bv 64 rep) x27
                   FR fc st (ac_lb F ++ (p, A, t) :: LA) p (ac_lo F) (ac_ab F) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) m (fst q) st' ms'
        /\ snd q = d).
    { eapply implMD_liftP.
      - pose proof RF_freeE.rfree_spec_e as FREE. unfold RMallocE.rfree_stmt_e in FREE. unfold SU_FREE.
        eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc m st (ac_lb F ++ (p, A, t) :: LA) p A t
                     (ac_lo F) (ac_ab F) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
          rewrite ?unsigned_lit by lia.
        + exact HP.
        + apply in_or_app. right. left. reflexivity.
        + exact AUX.
        + lia.
        + exact ST.
        + exact CE.
        + assert (EA : RFREE_STACK <= ARM_STACK_SU + SU_DS_FRAME) by (vm_compute; discriminate). lia.
        + unfold RATP, RERRNO in *. exact ERR.
        + exact MEMI.
        + reflexivity.
        + reflexivity.
      - intros a st' ms' PO. apply evt_done. split; [exact PO| reflexivity]. }
    cbv beta. intros [] d2 st2 ms2 [PO EQD]. cbn [fst snd] in PO, EQD. subst d2.
    destruct PO as (PO & BRKM). unfold rfree_post in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MI' & ST' & ERR' & AUX' & HPR & FA & SOE & HEAP').
    rewrite (unsigned_lit (ac_sp F)) in ST', HPR by lia.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    change p with (blk_id (p, A, t)) in HPR, HEAP'. rewrite (lb_remove_mid _ _ _ ND) in HPR, HEAP'.
    unfold SU_E0_TAIL. rewrite (ret_pc_even (addr! (AddrUS.f_target_run + 0xacc))) by lia.
    pose proof (rheap_pres_rpres _ _ (fun _ => False) _ _ HPR) as PR.
    assert (BND : forall b, In b (ac_lb F ++ LA) -> blk_addr b + blk_size b <= ac_sp F).
    { intros b Hb. assert (Hb' : In b (ac_lb F ++ (p, A, t) :: LA)) by (apply in_or_app; apply in_app_or in Hb; destruct Hb; [left; assumption| right; right; assumption]).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (_ & _ & _ & R4 & _). lia. }
    assert (T : forall A1 cs, rw_cells psegsUS m A1 cs -> rclient_range (ac_lb F ++ LA) (ac_sp F) A1 (Z.of_nat (cells_size cs)) -> rw_cells psegsUS m' A1 cs).
    { intros A1 cs H R. eapply rpres_rw_cells; [exact PR| exact H| exact R| intros; exact (fun x => x)]. }
    assert (CH2 : arena_chain psegsUS m' next ar LA).
    { eapply (arena_chain_rpres (ac_lb F ++ LA) (ac_sp F) (fun _ => False)); [exact CH'| exact PR| intros b Hb; apply in_or_app; right; exact Hb| intros a Fa; destruct Fa| lia| exact BND]. }
    assert (V2 : VAT psegsUS m' (ac_sp F + SU_V_OFF) c) by (unfold VAT in *; apply (T _ _ V); left; unfold SU_V_OFF; lia).
    assert (S02 : statics0SU m').
    { destruct S0 as (armed & far & pad1 & pad2 & AR1 & FAR & L1 & L2 & STC). exists armed, far, pad1, pad2. repeat (split; [assumption|]).
      apply (T _ _ STC). crng. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    pose proof DC as (DP & DCF & _).
    assert (BASE2 : BasePSU F d st2 m').
    { split. { destruct AEF as (Q1 & Q2 & Q3 & rest & LR' & Q4). unfold aef_cells.
               split; [apply (T _ _ Q1); crng|]. split; [apply (T _ _ Q2); crng|]. split; [apply (T _ _ Q3); crng|].
               exists rest. split; [exact LR'|]. apply (T _ _ Q4).
               replace (Z.of_nat (cells_size [CB 4096 rest])) with 4096 by (vm_compute; reflexivity). crng. }
      split. { rewrite SOE. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6). exists flags, mode, tail, bufbytes.
               split; [apply (T _ _ F1); crng|]. split; [exact F2|]. split; [apply (T _ _ F3); crng| auto]. }
      split. { eapply rpres_bytes_at; [exact PR| exact PAY| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
               split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DP in *. unfold zlength in *. lia. }
      split. { eapply rpres_bytes_at; [exact PR| exact CFG| | intros; exact (fun x => x)]. right; right. exists (ac_buf F).
               split; [apply in_or_app; left; exact INB|]. rewrite to_bytes_length. rewrite DCF in *. unfold zlength in *. lia. }
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
      split; [unfold RATP, RERRNO in *; exact ERR'|].
      split. { unfold stdout_ptr_cells in *. destruct UP as [U1 U2]. split; [apply (T _ _ U1)| apply (T _ _ U2)]; crng. }
      split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. eapply rpres_none; [exact PR| lia| | intros X; exact X| apply UR; exact Ha].
               right; left. unfold ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP, RMallocRep.RERRNO. lia. }
      split. { apply (sys_cells_img m m' _ _ T); [intros A1 n L1 L2; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in L1, L2; crng| exact SYS]. }
      split. { destruct SBUF as ((io & SB1) & (fb & SB2) & (sa & SB3) & (sw & SB4)).
               unfold sbufs_cellsSU, SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
               split; [| split; [| split]].
               - exists io. apply (T _ _ SB1).
                 replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity). crng.
               - exists fb. apply (T _ _ SB2).
                 replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). crng.
               - exists sa. apply (T _ _ SB3).
                 replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). crng.
               - exists sw. apply (T _ _ SB4).
                 replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). crng. }
      split; [apply BRKM; exact BRK|].
      split; [exact MI'|]. split; [exact ST'|]. exact AUX'. }
    assert (SPR2 : sprivSU F s sv m').
    { destruct SPR as ((scr & Q1) & Q2 & (line & Q3) & Q4). unfold SUCONSTS in *.
      split; [exists scr; apply (T _ _ Q1); left; lia|].
      split; [apply (T _ _ Q2); left; unfold SU_BAND_OFF; lia|].
      split; [exists line; apply (T _ _ Q3); left; unfold SU_S_OFF; lia| apply (T _ _ Q4); left; unfold SU_SAVES_OFF; lia]. }
    assert (PR2 : presSU F (winSpSU F) m0 m').
    { eapply presSU_trans; [exact PR0|]. eapply (presSU_of_rpres F st ((p, A, t) :: LA) (fun _ => False)); [exact HP| | lia| intros a Fa; destruct Fa].
      eapply rpres_weaken; [exact PR| lia| intros b Hb; apply in_or_app; left; exact Hb| intros a Fa; exact Fa]. }
    clear T PR HPR V S0 SPR PR0 BASE.
    apply implM_prefix'.
    eapply (tr_E0_tail _ (ac_sp F) rep next m' FR fc); [exact NR| |].
    -  
      intros NZ. apply evt_done.
      eapply (IH LA F K d st2 m' m0 c next s sv rep); try eassumption.
    -  
      intros ->. apply evt_done.
      destruct ar as [|[b0 tb0] ar']; [| destruct LA as [|[[b' A'] sz'] LA']; cbn in CH2; [contradiction| destruct CH2 as (_ & _ & E0 & A0' & _); lia]].
      destruct (arena_chain_nil_inv _ _ _ _ CH2) as [-> _]. rewrite app_nil_r in HEAP'.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      do 20 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR2| exact PR2]].
      exists c. split; [exact V2|]. split; [exact REL|]. split; [exact WF|]. split; [exact AR|]. split; [exact HEAP'|]. split; [exact S02| exact BASE2].
  Qed.

  Lemma frag_E0_proofSU : SU_S09_E.frag_E0_stmtSU hp.
  Proof.
    unfold SU_S09_E.frag_E0_stmtSU. intros F K d st m s sv rep x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x25 x27 x28 x29 x30 x31 FR fc
      SP EN SPR SL DC DINV FRM.
    destruct EN as (c & LA & V & REL & WF & CH & HP & S0 & BASE).
    pose proof SP as ((A16 & CE & ALO2 & AAB & AB47 & INB & KCF) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM).
    pose proof ATOP_lo as AL.
    assert (E1 : AddrUS.img_hi <= 2^40) by (vm_compute; discriminate).
    assert (E5 : SU_DS_FRAME = 352) by reflexivity.
    assert (E2 : 0 <= ARM_STACK_SU) by (vm_compute; discriminate).
    unfold SU_TR_FRAME in *.
    pose proof (arena_head_range st _ m _ _ _ CH HP ltac:(intros b Hb; apply in_or_app; right; exact Hb)) as HR.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { pose proof DC as (DP & DCF & _).
      eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (rewrite DP; lia). all: try (rewrite DCF; lia). all: exact (proj1 (VAT_lengths _ _ _ V)). }
    unfold lregsSU, KLink.wz in *.
    unfold arena_releaseD. apply implMD_getD.
    apply implM_prefix'.
    replace SU_E0_FREE with SU_E0_RET by (unfold SU_E0_RET, SU_E0_FREE; reflexivity).
    eapply (tr_E0_head _ (ac_sp F) rep c m FR fc); [lia| unfold SU_TR_FRAME; lia| exact V| exact WFC| |].
    -  
      intros E0. apply evt_done. rewrite E0 in CH. destruct (d_arena d) as [|[b t] ar] eqn:EA.
      2:{ destruct LA as [|[[b' A] sz] LA']; cbn in CH; [contradiction| destruct CH as (_ & _ & E00 & A0 & _); lia]. }
      destruct (arena_chain_nil_inv _ _ _ _ CH) as [-> _]. rewrite app_nil_r in HP.
      cbn [free_blocksD]. apply implMD_ret. apply evt_done.
      do 20 eexists. split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [| split; [exact SPR| apply presSU_refl]].
      exists c. split; [exact V|]. split; [exact REL|]. split; [exact WF|]. split; [exact HR|]. split; [exact HP|]. split; [exact S0| exact BASE].
    -  
      intros NZ. apply evt_done.
      eapply (e0_loop (d_arena d) LA F K d st m m c (mv_arena c) s sv rep); try eassumption. apply presSU_refl.
  Qed.
End FragsSUproof.
