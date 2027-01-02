(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateSync InflateInvW InflateCarReq.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU HookU HookHdrU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU ZiRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof HookUProof ZiUpdU ZiEndWalkUProof ZiSetdictRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiResetU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdLawsU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require A_closeL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import H_reset2U H_ir2RunU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiReset2Rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiReset2Mem ZiReset2U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiResetHkKitU H_ir2RunHkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep BrkKeepMalloc BrkKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiResetCurWU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].
Local Ltac dlia1 H := first [ solve [ revert H; clear_disj; intros H; lia ] | lia ].
Local Ltac dlia2 H1 H2 := first [ solve [ revert H1 H2; clear_disj; intros H1 H2; lia ] | lia ].
Local Ltac dlia3 H1 H2 H3 := first [ solve [ revert H1 H2 H3; clear_disj; intros H1 H2 H3; lia ] | lia ].

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiR2UE.
  Context {rc : runConstT}.

  Variable hk : ZRepU.hook_kind.
  Variable req : Z -> Z -> Z.
  Hypothesis HZA : 0 < ZRepU.hk_za hk < 2^64.
  Hypothesis HZF : 0 < ZRepU.hk_zf hk < 2^64.
  Hypothesis HHDR : 0 <= ZRepU.hk_hdr hk <= 32.
  Hypothesis HZF2 : ZRepU.hk_zf hk mod 2 = 0.

  Hypothesis ZFR : forall (st : PState) (LB : list block) (m : mem)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (p : bptr) (A n : Z),
    RHEAP st LB m -> In (p, A, n) LB ->
    rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HookU.HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
    ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
    implM psegsUS (raw_free p) st
      (fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
         ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  FR (ret_pc ra) fc None m' (seg_rom psegsUS)
         /\ RHEAP st' (lb_remove p LB) m' /\ ps_so st' = ps_so st
         /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
         /\ rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + ZRepU.hk_hdr hk)) a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 (ZRepU.hk_zf hk)) fc None m (seg_rom psegsUS)).

   
  Ltac feed T := repeat first [ specialize (T HZA) | specialize (T HZF) | specialize (T HHDR) | specialize (T HZF2)
                              | specialize (T ZFR) ].

   
  Lemma zi_hook_pre_cW_of : forall d st LB LBL m errv ra sp tp fc lo ab,
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab -> ZiResetCurWU.zi_hook_pre_cW d st LB LBL m errv ra sp tp fc lo ab.
  Proof.
    intros d st LB LBL m errv ra sp tp fc lo ab
      (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG & IDS).
    unfold ZiResetCurWU.zi_hook_pre_cW. unfold ZI_STACK_U, ZI2_TICKS in *.
    repeat (split; [first [assumption | dlia]|]). assumption.
  Qed.

   
  Lemma pvb_lb : forall (LB LBL : list block) (L : N -> option block) (ist : inflate_state) (pv : Z),
    (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
    (exists b, (In b LB \/ (In b LBL /\ forall i, In i (inf_blks ist) -> L i <> Some b)) /\ blk_addr b <= pv
               /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b).
  Proof. intros LB LBL L ist pv (b & IB & H1 & H2). exists b. split; [left; exact IB|]. split; assumption. Qed.

   
  Definition inflateReset2_stmtU10W : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      (ZiRepU.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->    
      -2^31 <= wb < 2^31 ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiResetCurWU.zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepU.srep_inf_h hk) m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET2) fc None m (seg_rom psegsUS)).

  Theorem zi_reset2_U10W : inflateReset2_stmtU10W.
  Proof.
    unfold inflateReset2_stmtU10W.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb
      errv z ist PRE SREP PAB PVB WBR.
    apply zi_hook_pre_cW_of in PRE.
    apply (pvb_lb _ LBL (bmap (d_blocks d) LBL) ist) in PVB.
    destruct SREP as (s' & (SQ & RQ) & S & W & h & SAt).
    pose proof ZiResetCurWU.ir2_case_badW as CB0. feed CB0.
    pose proof ZiResetCurWU.ir2_case_keepW as CK0. feed CK0.
    pose proof ZiResetCurWU.ir2_case_freeW as CF0. feed CF0.
    destruct (ir2_wb wb) as [[bad wr] w] eqn:OK.
    destruct bad.
    { eapply CB0; try eassumption. unfold ir2_ok. rewrite OK. intros (E & _). discriminate. }
    destruct (Z.eq_dec w 0) as [W0|WN0]; [| destruct (Z_le_gt_dec 8 w) as [W8|W8]; [destruct (Z_le_gt_dec w 15) as [W15|W15]|]].
    all: try (eapply CB0; try eassumption; unfold ir2_ok; rewrite OK; intros (_ & [E|E]); dlia).
    all: assert (WOK : w = 0 \/ 8 <= w <= 15) by dlia.
    all: assert (WBx : is_window_blk ist = None \/ exists bw, is_window_blk ist = Some bw) by (destruct (is_window_blk ist); eauto).
    all: destruct WBx as [WB|(bw & WB)].
    all: try (eapply CK0; try eassumption; rewrite WB; exact I).
    all: destruct (ZiReset2U.ir2_mfree ist w) eqn:MF.
    all: first [eapply CF0; eassumption | eapply CK0; try eassumption; rewrite WB; exact MF].
  Qed.

  

  Definition inflateReset_stmtU_hk0W : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      (ZiRepU.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->    
      InflateCarReq.CARw ist ->   

      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiResetCurWU.zi_hook_post_w errv (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepU.srep_inf_h hk) m' L' HA pv z' ist'
                /\ InflateCarReq.CARq ist')    
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET) fc None m (seg_rom psegsUS)).

  Theorem zi_resetHU : inflateReset_stmtU_hk0W.
  Proof.
    unfold inflateReset_stmtU_hk0W.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist PRE SREP CQ CW PAB PVB.
    destruct SREP as (s' & (SQ & RQ) & S & W & h & SAt).
    pose proof (@ZiResetCurWU.zi_resetH_curW rc hk req) as T. feed T.
    eapply implM_mono;
      [exact (T d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6 FR fc lo ab pv errv z ist s' S W h (zi_hook_pre_cW_of _ _ _ _ _ _ _ _ _ _ _ _ PRE) SQ RQ SAt CQ CW PAB
                (pvb_lb _ LBL (bmap (d_blocks d) LBL) ist pv PVB))|].
    intros [[[ist' z'] rcv] d'] st' ms' H. cbv beta iota zeta in H |- *.
    eapply ZiResetCurWU.zi_hook_post_w_mono; [| exact H].
    intros m' L' nb fr (A1 & A2 & A3 & (st3 & W3 & h3 & SQR & SA & _) & A5 & _).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|].
    split; [exists st3; split; [exact SQR|]; exists S, W3, h3; exact SA| exact A5].
  Qed.

  

  Definition inflateReset2_stmtU_e_h : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv wb : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      (ZiRepU.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->    
      -2^31 <= wb < 2^31 ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateApi2.inflateReset2_m hk ist z wb) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiStmt2DUE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepU.srep_inf_h hk) m' L' HA pv z' ist')
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 wb) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET2) fc None m (seg_rom psegsUS)).

  Definition inflateReset_stmtU_e_h : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv : Z) (errv : word) (z : zstrm) (ist : inflate_state),
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st))
        <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
      (ZiRepU.srep_inf_h hk) m (bmap (d_blocks d) LBL) HA pv z ist ->
      InflateCarReq.CARq ist ->    
      InflateCarReq.CARw ist ->   

      pv + ZSTRM_SIZE' <= ab ->
      (exists b, In b LB /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b) ->
      implM psegsUS (zliftD raw_malloc raw_free req G0 (fun hk => InflateSync.inflateResetH_m hk ist z) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ist_z, rcv) := res in let '(ist', z') := ist_z in
           ZiStmt2DUE.zi_hook_post_e (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m errv
             ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv d' st'
             (fun m' L' nb fr => nb = []
                /\ fr = match is_window_blk ist, is_window_blk ist' with Some bw, None => [bw] | _, _ => [] end
                /\ Permutation (inf_blks ist) (fr ++ inf_blks ist')
                /\ (ZiRepU.srep_inf_h hk) m' L' HA pv z' ist'
                /\ InflateCarReq.CARq ist')    
             ms')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 U_INFLATERESET) fc None m (seg_rom psegsUS)).

  Theorem zi_reset2U_e_h : inflateReset2_stmtU_e_h.
  Proof.
    unfold inflateReset2_stmtU_e_h.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv wb
      errv z ist PRE CB SREP PAB PVB WBR.
    eapply implM_mono;
      [exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
                _ _ _ _ _ _ _ _
                (zi_reset2_U10W d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   FR fc lo ab pv wb errv z ist PRE SREP PAB PVB WBR) CB)|].
    intros [[[ist' z'] rcv] d'] st' ms' (H & T). cbv beta iota zeta in H |- *.
    exact (ZiResetCurWU.zi_hook_post_e_of_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T).
  Qed.

  Theorem zi_resetHU_e_h : inflateReset_stmtU_e_h.
  Proof.
    unfold inflateReset_stmtU_e_h.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab pv
      errv z ist PRE CB SREP CQ CW PAB PVB.
    eapply implM_mono;
      [exact (BrkKeepD.c_brk_keep_zliftD raw_malloc raw_free BrkKeepMalloc.brk_keeps_raw_malloc BrkKeepMalloc.brk_keeps_raw_free
                _ _ _ _ _ _ _ _
                (zi_resetHU d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   FR fc lo ab pv errv z ist PRE SREP CQ CW PAB PVB) CB)|].
    intros [[[ist' z'] rcv] d'] st' ms' (H & T). cbv beta iota zeta in H |- *.
    exact (ZiResetCurWU.zi_hook_post_e_of_w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T).
  Qed.
End ZiR2UE.

 
 
 
Section DischargeUE.
  Context {rc : runConstT}.
  Hypothesis FREE : rfree_stmt.

   
  Lemma HZA_fa : 0 < ZRepU.hk_za ZRepU.HK_FA < 2^64.
  Proof. split; vm_compute; first [reflexivity | discriminate]. Qed.
  Lemma HZF_fa : 0 < ZRepU.hk_zf ZRepU.HK_FA < 2^64.
  Proof. split; vm_compute; first [reflexivity | discriminate]. Qed.
  Lemma HHDR_fa : 0 <= ZRepU.hk_hdr ZRepU.HK_FA <= 32.
  Proof. split; vm_compute; first [reflexivity | discriminate]. Qed.
  Lemma HZF2_fa : ZRepU.hk_zf ZRepU.HK_FA mod 2 = 0.
  Proof. vm_compute. reflexivity. Qed.

  Ltac feedfa T := repeat first [ specialize (T HZA_fa) | specialize (T HZF_fa) | specialize (T HHDR_fa)
                                | specialize (T HZF2_fa) | specialize (T (HookRawUProof.zfree_hook_raw_ok FREE)) ].

  Theorem zi_reset2U_e_ok : ZiStmt2DUE.inflateReset2_stmtU_e ZiRepU.srep_inf.
  Proof. pose proof (@zi_reset2U_e_h rc ZRepU.HK_FA req_fa) as T. feedfa T. exact T. Qed.

  Theorem zi_resetHU_e_ok : ZiStmt2DUE.inflateReset_stmtU_e ZiRepU.srep_inf.
  Proof. pose proof (@zi_resetHU_e_h rc ZRepU.HK_FA req_fa) as T. feedfa T. exact T. Qed.
End DischargeUE.
