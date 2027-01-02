(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InflateIeq Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetCurWU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS ZHooksSFacts ZiResetNoDenyS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZcW.
  Context {rc : runConstT}.

  

  Local Lemma zi_hook_post_e_dt : forall (X : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem) (errv : word)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo ab rcv : Z) (d' : DS) (st' : PState)
      (P P' : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop) (ms' : machine_state),
    ZiStmt2DUE.zi_hook_post_e X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P ms' ->
    (forall m' L' nb fr, P m' L' nb fr -> d_t d' = d_t d -> P' m' L' nb fr) ->
    ZiStmt2DUE.zi_hook_post_e X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P' ms'.
  Proof.
    intros X d st LB LBL m errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st' P P' ms' H HP.
    unfold ZiStmt2DUE.zi_hook_post_e in H |- *.
    destruct H as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & fr & LBL' & EMS & CB & FM & RC & ED & AN & NBI & ND & LR1 & LR2 & FRC & RH & SO & AEF
                   & MI & STK & ERR & AUX & RP & PP).
    assert (DT : d_t d' = d_t d) by (rewrite ED; first [reflexivity | destruct d; reflexivity]).
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', nb, NL, fr, LBL'.
    split; [exact EMS|]. split; [exact CB|]. split; [exact FM|]. split; [exact RC|]. split; [exact ED|].
    split; [exact AN|]. split; [exact NBI|]. split; [exact ND|]. split; [exact LR1|]. split; [exact LR2|].
    split; [exact FRC|]. split; [exact RH|]. split; [exact SO|]. split; [exact AEF|]. split; [exact MI|].
    split; [exact STK|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact RP|].
    exact (HP _ _ _ _ PP DT).
  Qed.

  Definition inflateReset_stmtU_cur_zcW : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state)
           (s' : inflate_state) (S W h : Z),
      ZiResetCurWU.zi_hook_pre_cW d st LB LBL m errv ra sp tp fc lo ab ->
      errv = Z_to_bv 64 (DslZlibS.zt_errno (d_t d)) ->
      Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried ->
      InflateIeq.SEQ ist s' -> ZiSeqR.rqp s' = ZiSeqR.rqp ist ->
      (ZiRepU.srep_inf_at_h ZRepU.HK_ZC) m (bmap (d_blocks d) LBL) HA pv z s' S W h ->
      InflateCarReq.CARq ist -> InflateCarReq.CARw ist ->
      pv + ZiStmtDU.ZSTRM_SIZE' <= ab ->
      (exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> bmap (d_blocks d) LBL i <> Some b)) /\ blk_addr b <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsUS (ZHooksS.zliftZC raw_malloc raw_free ZHooksD.req_zc G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiStmt2DUE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             errv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (exists st3 W3 h3, ZiSeqR.SEQr ist' st3 /\ (ZiRepU.srep_inf_at_h ZRepU.HK_ZC) m' L' HA pv z' st3 S W3 h3
                                      /\ is_check st3 = is_check s')
                /\ InflateCarReq.CARq ist'
                /\ ZiResetCurWU.cur_keep m pv m'
                /\ DslZlibS.zt_errno (d_t d') = DslZlibS.zt_errno (d_t d))
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 ZiStmtDU.U_INFLATERESET) fc None m (seg_rom psegsUS)).

  Hypothesis FREE : rfree_stmt.

   
  Local Lemma HZA_zc : 0 < ZRepU.hk_za ZRepU.HK_ZC < 2^64.
  Proof. cbv [ZRepU.HK_ZC ZRepU.hk_za]. lia. Qed.
  Local Lemma HZF_zc : 0 < ZRepU.hk_zf ZRepU.HK_ZC < 2^64.
  Proof. cbv [ZRepU.HK_ZC ZRepU.hk_zf]. lia. Qed.
  Local Lemma HHDR_zc : 0 <= ZRepU.hk_hdr ZRepU.HK_ZC <= 32.
  Proof. cbv [ZRepU.HK_ZC ZRepU.hk_hdr]. lia. Qed.
  Local Lemma HZF2_zc : ZRepU.hk_zf ZRepU.HK_ZC mod 2 = 0.
  Proof. cbv [ZRepU.HK_ZC ZRepU.hk_zf]. reflexivity. Qed.

  Theorem zi_resetH_cur_zcW : inflateReset_stmtU_cur_zcW.
  Proof.
    pose proof (@ZiResetCurWU.zi_resetH_cur_e_hW rc ZRepU.HK_ZC ZHooksD.req_zc) as T.
    repeat first [ specialize (T HZA_zc) | specialize (T HZF_zc) | specialize (T HHDR_zc) | specialize (T HZF2_zc) ].
    lazymatch type of T with
    | ?P -> _ =>
        assert (ZF : P);
          [ clear T; intros;
            change (ZRepU.hk_hdr ZRepU.HK_ZC) with 0; rewrite Z.add_0_r;
            change (ZRepU.hk_zf ZRepU.HK_ZC) with AddrUS.f_zcfree;
            pose proof (ZcHookU.zc_zfree_raw_ok FREE) as Z0; unfold ZcHookU.zc_zfree_raw in Z0;
            eapply Z0; eassumption
          | specialize (T ZF); clear ZF ]
    | _ => idtac
    end.
    unfold inflateReset_stmtU_cur_zcW.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist s' S W h PRE ERV CB SQ RQ SAt CQ CW PAB PVB.
    apply (proj2 (ZHooksSFacts.zliftZC_implM_nodeny raw_malloc raw_free psegsUS _ ZHooksD.req_zc G0
                    (fun hk => InflateSync.inflateResetH_m hk ist z) d st _ _
                    (ZiResetNoDenyS.inflateResetH_m_nodeny ZHooksD.req_zc G0 ist z d))).
    eapply implM_mono;
      [exact (T d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc lo ab pv errv z ist s' S W h PRE CB SQ RQ SAt CQ CW PAB PVB)|].
    intros [[[ist' z'] rcv] d'] st' ms' H. cbv beta iota zeta in H |- *.
    eapply zi_hook_post_e_dt; [exact H|]. cbv beta.
    intros m' L' nb fr (E1 & E2 & E3 & E4 & E5 & E6) DT.
    split; [exact E1|]. split; [exact E2|]. split; [exact E3|]. split; [exact E4|]. split; [exact E5|].
    split; [exact E6|]. rewrite DT. reflexivity.
  Qed.
End ZcW.
