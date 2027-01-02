(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface Prog InflateState DeflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts
  GzReadRun GzPathS SysState GzRunS GzReadRunPf GzReadFuelSPf GzReadDecTurn.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzCallP GzOpenS GzBmapLawsP GzKeepSeqP ZliftSeqDP
  GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDecompWalkU GzErrorNullU GzErrCallSegU.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation IR := ((InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header)%type.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section DLoopU.
  Context {rc : runConstT}.
  Variable tgt : GzReadM.gz_target.
  Variable p : Z.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
  Hypothesis HP8 : p mod 8 = 0.
  Variables (spk gp tp s10 s11 : word).
  Variable f : nat.
   
  Variable Q : Z -> (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop.
   
  Variable INVX : mem -> PState -> DS -> list block -> bv 32 -> gzst -> Z -> list Z -> Prop.
   
  Variable LOOPOK : gzst -> DS -> Z -> Z -> list Z -> Prop.

   
  Definition dprog (had ret : Z) (acc : list Z) (g : gzst) : GH -> ZIface.SM ZHooksS.zgS (Z * list Z * gzst) :=
    fun hk => ZIface.sbind (GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) hk f had ret acc g)
                (fun r => GzDcL0.dtail tgt r).

   
  Definition head_ms (had ret : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (fc : bv 32) (m : mem) (pc : Z) : machine_state :=
    MS (mkR ra spk gp tp t0 t1 t2 (wz p) (wz ret) a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1))
            (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6)
       F (wz pc) fc None m (seg_rom psegsUS).

  Hypothesis HLOOP : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> LOOPOK g d had ret acc ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (dprog had ret acc g) d) st (Q had)
      (head_ms had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_60).

  Hypothesis KEXIT : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> gz_s32 ret ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzDcL0.dtail tgt (ret, acc, g)) d) st (Q had)
      (head_ms had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_140).

  

  Lemma L_disp_other : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc ri <> ZIface.Z_NEED_DICT ->
    GzDcL0.drc ri <> ZIface.Z_MEM_ERROR -> GzDcL0.drc ri <> ZIface.Z_DATA_ERROR ->
    -2^31 <= GzDcL0.drc ri < 2^31 ->
    0 <= had - Z.of_nat (length (GzDcL0.dacc acc ri)) < 2^31 ->
    (had - Z.of_nat (length (GzDcL0.dacc acc ri)) <> 0 -> GzDcL0.drc ri <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 ri) d had (GzDcL0.drc ri) (GzDcL0.dacc acc ri)) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri))
         (wz (had - Z.of_nat (length (GzDcL0.dacc acc ri)))) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_98).
  Proof using KEXIT HLOOP.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV N1 N2 N3 N4 RR RM OK.
    set (r := GzDcL0.drc ri) in *. set (ao := had - Z.of_nat (length (GzDcL0.dacc acc ri))) in *.
    unfold ZIface.Z_STREAM_ERROR, ZIface.Z_NEED_DICT, ZIface.Z_MEM_ERROR, ZIface.Z_DATA_ERROR in N1, N2, N3, N4.
    destruct (orb (ao =? 0) (r =? ZIface.Z_STREAM_END)) eqn:EX.
    -  
      apply (GzErrorNullU.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (r, GzDcL0.dacc acc ri, GzDcL0.dg2 acc g1 ri))).
      { cbv beta. rewrite (GzDcL0.dafter_other _ f had acc g1 ri N1 N2 N3 N4). fold r ao. rewrite EX. reflexivity. }
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms.
      eapply GzDecompWalkU.gd_rgen; [exact RR | exact N3 | exact N4 | exact N1 | exact N2 |].
      apply orb_true_iff in EX. destruct (Z.eq_dec ao 0) as [A0 | A0].
      + rewrite A0. apply GzDecompWalkU.gd_b0full. apply evt_done.
        rewrite <- A0.
        exact (KEXIT had r (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc ra t0 t1 t2 (wz r) (wz ao)
                 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV RR).
      + destruct EX as [E | E]; [apply Z.eqb_eq in E; exfalso; exact (A0 E) |].
        apply Z.eqb_eq in E. unfold ZIface.Z_STREAM_END in E.
        rewrite E. apply GzDecompWalkU.gd_b0end; [exact RM | exact A0 |]. apply evt_done.
        exact (KEXIT had 1 (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc ra t0 t1 t2 (wz 1) (wz ao)
                 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV ltac:(unfold gz_s32; lia)).
    -  
      apply (GzErrorNullU.zliftS_run_eq _ (dprog had r (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri))).
      { cbv beta. unfold dprog. rewrite (GzDcL0.dafter_other _ f had acc g1 ri N1 N2 N3 N4). fold r ao. rewrite EX.
        reflexivity. }
      apply orb_false_iff in EX. destruct EX as [E1 E2]. apply Z.eqb_neq in E1. apply Z.eqb_neq in E2.
      unfold ZIface.Z_STREAM_END in E2.
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms.
      eapply GzDecompWalkU.gd_rgen; [exact RR | exact N3 | exact N4 | exact N1 | exact N2 |].
      apply GzDecompWalkU.gd_b0loop; [exact RR | exact E2 | exact RM | exact E1 |]. apply evt_done.
      exact (HLOOP had r (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc ra t0 t1 t2 (wz r) (wz ao)
               a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV (OK E1 E2)).
  Qed.

   
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables (LB : list block) (lo B GZERROR_STACK_S : Z).
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMAP_IN : GzCallP.BMAP_IN bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis HGERR : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.

  

  Hypothesis HX_err : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    GzCallP.gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GZERROR_STACK_S
      GzOpenS.GZERROR_TICKS m st d LB LBL (wz GzDecompWalkU.GD_140) spk tp fc lo B
    /\ (exists cs, rw_cells psegsUS m (bv_unsigned spk) cs /\ Z.of_nat (cells_size cs) = 96)
    /\ (forall a, bv_unsigned spk <= a < bv_unsigned spk + 96 ->
          ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g a
          /\ ~ GzCallP.gz_xsys AddrUS.d_fabsent sched_fp tp a)
    /\ GzPathS.gz_path_ok g
    /\ gzrep psegsUS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g
    /\ gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL)
    /\ GzReadRun.gz_msgok g
    /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)).
   
  Hypothesis HX_post_err : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (err : Z) (msg : option (list Z)) (cs : list cell) (g1 : gzst) (d1 : DS)
      (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32),
    INVX m st d LBL fc g had acc ->
    In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
    rw_cells psegsUS m (bv_unsigned spk) cs ->
    (exists alloc, g1 = gz_error_m g err msg alloc) ->
    GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS spk tp LB LBL
      (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) lo m st1 d1 m1 LBL1 fc1 B ->
    GzCallP.gz_bkeep d d1 LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) ->
    GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
    GzOpenS.gz_error_lookup_keep g d d1 ->
    gzrep psegsUS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
    gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1 ->
    rw_cells psegsUS m1 (bv_unsigned spk) cs ->
    DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
    DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
    (-2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31) ->
    GzKeepSeqP.gz_oldkeep d d1 ->
    (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
    INVX m1 st1 d1 LBL1 fc1 g1 had acc.

   
  Lemma dtail_runL : forall (r : Z * list Z * gzst) (own : list N),
    GzRunFacts.gz_runL 0 0 ZHooksD.G0 (fun hk => GzDcL0.dtail tgt r) own (fun _ _ => True).
  Proof using.
    intros [[ret bytes] g1] own. unfold GzDcL0.dtail.
    destruct (ret =? ZIface.Z_STREAM_END); (apply GzRunFacts.gz_runL_ret; [lia | lia | exact I]).
  Qed.
  Lemma dtail_lfr : forall (r : Z * list Z * gzst), GzRunFacts.gz_lfr ZHooksD.G0 (fun hk => GzDcL0.dtail tgt r).
  Proof using.
    intros [[ret bytes] g1]. unfold GzDcL0.dtail.
    destruct (ret =? ZIface.Z_STREAM_END); apply GzRunFacts.gz_lfr_ret.
  Qed.

   
  Lemma L_err : forall (had ret : Z) (acc : list Z) (g : gzst) (err : Z) (msg : option (list Z)) (m : mem)
      (st : PState) (d : DS) (LBL : list block) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
      (F : bvmap 5 word),
    INVX m st d LBL fc g had acc ->
    bv_signed a1 = err -> gz_s32 err ->
    In err [ZIface.Z_OK; ZIface.Z_BUF_ERROR; ZIface.Z_ERRNO; ZIface.Z_STREAM_ERROR; ZIface.Z_DATA_ERROR; ZIface.Z_MEM_ERROR] ->
    match msg with
    | Some s =>
        GzOpenS.cstr psegsUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
        /\ (exists slack : list byte,
              GzOpenS.msg_slack psegsUS m (bv_unsigned a2) s slack
              /\ GzOpenS.kept_ro psegsUS AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) spk tp (bv_unsigned a2)
                   (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                   (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2 ^ 47)
    | None => bv_unsigned a2 = 0
    end ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    gz_s32 ret ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg)
                                  (fun g3 => GzDcL0.dtail tgt (ret, acc, g3))) d)
      st (Q had)
      (MS (mkR (wz GzDecompWalkU.GD_140) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
               (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_gz_error) fc None m (seg_rom psegsUS)).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HPB HP8 HX_err HX_post_err KEXIT.
    intros had ret acc g err msg m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV Ha1 Herr EIN HM TK ERT.
    destruct (HX_err had acc g m st d LBL fc INV TK) as (PRE & (cs & CS & CSZ) & FX & PATH & REP & HEAP & MOK & SW).
    eapply (@GzErrCallSegU.gz_error_call_segU_next rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
              bmapS rclientS str_out gz_defrep gz_infrep GZERROR_STACK_S GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE BMAP_IN
              GZ_BMAP_LOOKUP HGERR _ (fun g3 hk => GzDcL0.dtail tgt (ret, acc, g3)) err msg 0 0 (fun g3 => gz_blks g3)
              (fun _ _ _ => True) 96 m st d LB LBL (wz GzDecompWalkU.GD_140) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p)
              a1 a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
              s10 s11 t3 t4 t5 t6 F fc lo B (bv_unsigned spk + 96) p g cs (Q had) PRE).
    - lia.
    - replace (bv_unsigned spk + 96 - 96) with (bv_unsigned spk) by lia. exact CS.
    - exact CSZ.
    - intros a Ha. apply FX. lia.
    - apply unsigned_lit. lia.
    - destruct HPB as [HP0 _]. exact (conj HP0 HP8).
    - exact Ha1.
    - exact Herr.
    - exact HM.
    - exact PATH.
    - exact REP.
    - exact HEAP.
    - exact MOK.
    - exact SW.
    - intros g1 kept _. exact (dtail_runL (ret, acc, g1) (gz_blks g1)).
    - intros g1. exact (dtail_lfr (ret, acc, g1)).
    - intros g1 d1 st1 m1 LBL1 F1 fc1 u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6
        AL HF1 CP BK LK LKP REP1 IH1 CS1 HS1 HC1 HAN1 HSYS1 HER1 OLD1 NEW1.
      replace (bv_unsigned spk + 96 - 96) with (bv_unsigned spk) in CS1 by lia.
      pose proof (HX_post_err had acc g m st d LBL fc err msg cs g1 d1 st1 m1 LBL1 fc1 INV EIN CS AL CP BK LK LKP REP1 IH1
                    CS1 HS1 HC1 HAN1 HSYS1 HER1 OLD1 NEW1) as INV1.
      rewrite (ret_pc_even GzDecompWalkU.GD_140); [| unfold GzDecompWalkU.GD_140; lia | reflexivity].
      exact (KEXIT had ret acc g1 m1 st1 d1 LBL1 fc1 (wz GzDecompWalkU.GD_140) u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5
               ua6 ua7 u3 u4 u5 u6 F1 INV1 ERT).
  Qed.

   
  Lemma err_then_ret_run : forall (g : gzst) (err : Z) (msg : option (list Z)) (r : Z) (acc : list Z) (gh : ZHooksS.zgS)
      (g3 : gzst) (gh1 : ZHooksS.zgS),
    GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg gh = Prog.MRet (g3, gh1) ->
    ZIface.sbind (ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg)
                    (fun g3 => ZIface.sret (r, acc, g3))) (fun r0 => GzDcL0.dtail tgt r0) gh
    = ZIface.sbind (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err msg)
        (fun g3 => GzDcL0.dtail tgt (r, acc, g3)) gh.
  Proof using. intros g err msg r acc gh g3 gh1 E. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

   
  Definition lit_pre (m : mem) (LBL : list block) (d : DS) (g : gzst) (a : Z) (s : list Z) : Prop :=
    GzOpenS.cstr psegsUS str_out m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
    /\ exists slack : list byte, GzOpenS.msg_slack psegsUS m a s slack
         /\ GzOpenS.kept_ro psegsUS AddrUS.d_fabsent sched_fp rclientS (LB ++ LBL) spk tp a
              (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
         /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47.

   
  Lemma err_run_at : forall (g : gzst) (err : Z) (s : list Z) (d : DS),
    GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 -> GzReadRun.gz_msgok g ->
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    exists g3 gh1, GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err (Some s) (ZHooksS.gs0 d) = Prog.MRet (g3, gh1).
  Proof using.
    intros g err s d PATH LEN MOK SW.
    assert (RQ : forall sm, Some s = Some sm -> forall b,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g sm))).
    { intros sm E b. injection E as <-. exact (GzErrCallSegU.gzerr_req_ok g s PATH LEN b). }
    destruct (GzErrorRun.gz_error_runL ZHooksD.G0 g err (Some s) (gz_blks g) MOK (Permutation_refl _) RQ
                (ZHooksS.gs0 d) SW) as (g3 & gh1 & es & E1 & _).
    exists g3, gh1. exact E1.
  Qed.

  

  Lemma L_disp_corrupt : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_STREAM_ERROR \/ GzDcL0.drc ri = ZIface.Z_NEED_DICT ->
    lit_pre m LBL d (GzDcL0.dg2 acc g1 ri) AddrUS.a_gz_decomp_1 GzReadM.msg_inflate_corrupt ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
         GzDecompWalkU.GD_98).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HPB HP8 HX_err HX_post_err KEXIT.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao INV RC HM TK.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *. set (r := GzDcL0.drc ri) in *.
    destruct (HX_err had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV TK) as (_ & _ & _ & PATH & _ & _ & MOK & SW).
    pose proof HM as (_ & _ & LEN & _).
    destruct (err_run_at g2 ZIface.Z_STREAM_ERROR GzReadM.msg_inflate_corrupt d PATH LEN MOK SW) as (g3 & gh1 & E1).
    apply (GzErrorNullU.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt))
                          (fun g3 => GzDcL0.dtail tgt (r, GzDcL0.dacc acc ri, g3)))).
    { cbv beta. rewrite (GzDcL0.dafter_corrupt _ f had acc g1 ri RC). fold g2 r.
      exact (err_then_ret_run _ _ _ _ _ _ _ _ E1). }
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    unfold head_ms. eapply GzDecompWalkU.gd_rse.
    { unfold ZIface.Z_STREAM_ERROR, ZIface.Z_NEED_DICT in RC. exact RC. }
    apply evt_done.
    exact (L_err had r (GzDcL0.dacc acc ri) g2 ZIface.Z_STREAM_ERROR (Some GzReadM.msg_inflate_corrupt) m st d LBL fc
             t0 t1 t2 (wz (-2)) (wz AddrUS.a_gz_decomp_1) a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
             ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy) ltac:(cbn [In]; repeat first [left; reflexivity | right])
             ltac:(rewrite unsigned_lit by lia; exact HM) TK
             ltac:(unfold gz_s32; unfold ZIface.Z_STREAM_ERROR, ZIface.Z_NEED_DICT in RC; destruct RC as [E | E];
                   rewrite E; lia)).
  Qed.

  Lemma L_disp_oom : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_MEM_ERROR ->
    lit_pre m LBL d (GzDcL0.dg2 acc g1 ri) AddrUS.a_gz_decomp_2 GzReadM.msg_oom ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
         GzDecompWalkU.GD_98).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HPB HP8 HX_err HX_post_err KEXIT.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao INV RC HM TK.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *.
    destruct (HX_err had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV TK) as (_ & _ & _ & PATH & _ & _ & MOK & SW).
    pose proof HM as (_ & _ & LEN & _).
    destruct (err_run_at g2 ZIface.Z_MEM_ERROR GzReadM.msg_oom d PATH LEN MOK SW) as (g3 & gh1 & E1).
    apply (GzErrorNullU.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom))
                          (fun g3 => GzDcL0.dtail tgt (ZIface.Z_MEM_ERROR, GzDcL0.dacc acc ri, g3)))).
    { cbv beta. rewrite (GzDcL0.dafter_oom _ f had acc g1 ri RC). fold g2. rewrite RC.
      exact (err_then_ret_run _ _ _ _ _ _ _ _ E1). }
    rewrite RC. unfold ZIface.Z_MEM_ERROR.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    unfold head_ms. apply GzDecompWalkU.gd_rm4. apply evt_done.
    exact (L_err had (-4) (GzDcL0.dacc acc ri) g2 ZIface.Z_MEM_ERROR (Some GzReadM.msg_oom) m st d LBL fc
             t0 t1 t2 (wz (-4)) (wz AddrUS.a_gz_decomp_2) a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
             ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy) ltac:(cbn [In]; repeat first [left; reflexivity | right])
             ltac:(rewrite unsigned_lit by lia; exact HM) TK ltac:(unfold gz_s32; lia)).
  Qed.

   
  Hypothesis HX_junk : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    rw_cells psegsUS m (p + 68) [C4 (wz (gz_junk g))] /\ -2^31 <= gz_junk g < 2^31 /\ mem_inv psegsUS m.
   
  Hypothesis HX_junkw : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    exists w72 w88 w144 : word,
      rw_cells psegsUS m (p + 72) [C4 w72] /\ rw_cells psegsUS m (p + 88) [C4 w88]
      /\ rw_cells psegsUS m (p + 144) [C4 w144]
      /\ (forall m' : mem,
            munch [(p + 72, p + 76); (p + 88, p + 92); (p + 144, p + 148)] m m' -> wmono psegsUS m m' ->
            mem_inv psegsUS m' -> rw_cells psegsUS m' (p + 72) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 88) [C4 (wz 1)] ->
            rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
            INVX m' st d LBL fc (gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g))) had acc).
  Hypothesis HX_mw : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state),
    INVX m st d LBL fc g had acc -> gz_strm g = GzInf z ist ->
    exists mw, rw_cells psegsUS m (p + 184) [C8 (wz mw)] /\ 0 <= mw < 2^64
      /\ (mw =? 0) = (ZIface.zs_msg z =? ZIface.MSG_NULL)
      /\ (mw <> 0 -> lit_pre m LBL d g mw (ZApiMisc.zmsg (ZIface.zs_msg z))).
   
  Hypothesis HX_lit : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    lit_pre m LBL d g AddrUS.a_gz_decomp_1 GzReadM.msg_inflate_corrupt
    /\ lit_pre m LBL d g AddrUS.a_gz_decomp_2 GzReadM.msg_oom
    /\ lit_pre m LBL d g AddrUS.a_gz_decomp_3 GzReadM.msg_data_error.

   
  Lemma L_disp_junk : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_DATA_ERROR -> gz_junk (GzDcL0.dg2 acc g1 ri) = 1 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
         GzDecompWalkU.GD_98).
  Proof using HPB HX_junk HX_junkw KEXIT.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao INV RC J.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *.
    set (g' := gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g2))).
    apply (GzErrorNullU.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (ZIface.Z_OK, GzDcL0.dacc acc ri, g'))).
    { cbv beta. rewrite (GzDcL0.dafter_junk _ f had acc g1 ri RC J). reflexivity. }
    destruct (HX_junk had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV) as (C68 & _ & MI).
    destruct (HX_junkw had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV) as (w72 & w88 & w144 & C72 & C88 & C144 & HST).
    rewrite J in C68.
    rewrite RC. unfold ZIface.Z_DATA_ERROR.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    destruct HPB as [HP0 HPB'].
    unfold head_ms. apply (GzDecompWalkU.gd_rm3p _ p ao w72 w88 w144); [exact (wz 0) | exact HP0 | lia | exact MI | exact C68
                                                                       | exact C72 | exact C88 | exact C144 |].
    intros m' MU WM MI' C72' C88' C144'. apply evt_done.
    exact (KEXIT had ZIface.Z_OK (GzDcL0.dacc acc ri) g' m' st d LBL fc ra t0 t1 t2 (wz 1) (wz 1) a2 a3 a4 a5 a6 a7
             t3 t4 t5 t6 F (HST m' MU WM MI' C72' C88' C144') ltac:(unfold gz_s32, ZIface.Z_OK; lia)).
  Qed.

  

  Lemma L_disp_data : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (ao mw : Z),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    GzDcL0.drc ri = ZIface.Z_DATA_ERROR -> gz_junk (GzDcL0.dg2 acc g1 ri) <> 1 ->
    rw_cells psegsUS m (p + 184) [C8 (wz mw)] -> 0 <= mw < 2^64 ->
    (mw =? 0) = (ZIface.zs_msg (ZIface.zr_strm (snd (fst ri))) =? ZIface.MSG_NULL) ->
    lit_pre m LBL d (GzDcL0.dg2 acc g1 ri) (if mw =? 0 then AddrUS.a_gz_decomp_3 else mw)
      (if ZIface.zs_msg (ZIface.zr_strm (snd (fst ri))) =? ZIface.MSG_NULL then GzReadM.msg_data_error
       else ZApiMisc.zmsg (ZIface.zs_msg (ZIface.zr_strm (snd (fst ri))))) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri)) (wz ao) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m
         GzDecompWalkU.GD_98).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HPB HP8 HX_err HX_junk HX_post_err KEXIT.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F ao mw INV RC J HMW MWR EMW HM TK.
    set (g2 := GzDcL0.dg2 acc g1 ri) in *.
    set (zm := ZIface.zs_msg (ZIface.zr_strm (snd (fst ri)))) in *.
    set (s := if zm =? ZIface.MSG_NULL then GzReadM.msg_data_error else ZApiMisc.zmsg zm) in *.
    destruct (HX_err had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV TK) as (_ & _ & _ & PATH & _ & _ & MOK & SW).
    pose proof HM as (_ & _ & LEN & _).
    destruct (err_run_at g2 ZIface.Z_DATA_ERROR s d PATH LEN MOK SW) as (g3 & gh1 & E1).
    apply (GzErrorNullU.zliftS_run_eq _
             (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g2 ZIface.Z_DATA_ERROR (Some s))
                          (fun g3 => GzDcL0.dtail tgt (ZIface.Z_DATA_ERROR, GzDcL0.dacc acc ri, g3)))).
    { cbv beta. rewrite (GzDcL0.dafter_data _ f had acc g1 ri RC J). fold g2 zm s. rewrite RC.
      exact (err_then_ret_run _ _ _ _ _ _ _ _ E1). }
    destruct (HX_junk had (GzDcL0.dacc acc ri) g2 m st d LBL fc INV) as (C68 & JR & _).
    rewrite RC. unfold ZIface.Z_DATA_ERROR.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    destruct HPB as [HP0 HPB'].
    unfold head_ms. destruct (Z.eq_dec mw 0) as [M0 | M0].
    - rewrite M0 in HMW. replace (mw =? 0) with true in HM by (symmetry; apply Z.eqb_eq; exact M0).
      apply (GzDecompWalkU.gd_rm3d _ p ao (gz_junk g2));
        [exact (wz 0) | exact HP0 | lia | clear - JR; lia | exact J | exact C68 | exact HMW |].
      apply evt_done.
      exact (L_err had (-3) (GzDcL0.dacc acc ri) g2 ZIface.Z_DATA_ERROR (Some s) m st d LBL fc
               t0 t1 t2 (wz (-3)) (wz AddrUS.a_gz_decomp_3) a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
               ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy) ltac:(cbn [In]; repeat first [left; reflexivity | right])
               ltac:(rewrite unsigned_lit by lia; exact HM) TK ltac:(unfold gz_s32; lia)).
    - replace (mw =? 0) with false in HM by (symmetry; apply Z.eqb_neq; exact M0).
      apply (GzDecompWalkU.gd_rm3m _ p ao (gz_junk g2) mw);
        [exact (wz 0) | exact HP0 | lia | clear - JR; lia | exact J | lia | exact C68 | exact HMW |].
      apply evt_done.
      exact (L_err had (-3) (GzDcL0.dacc acc ri) g2 ZIface.Z_DATA_ERROR (Some s) m st d LBL fc
               t0 t1 t2 (wz (-3)) (wz mw) a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
               ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy) ltac:(cbn [In]; repeat first [left; reflexivity | right])
               ltac:(rewrite unsigned_lit by lia; exact HM) TK ltac:(unfold gz_s32; lia)).
  Qed.

   
  Lemma L_disp : forall (had : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc (GzDcL0.dg2 acc g1 ri) had (GzDcL0.dacc acc ri) ->
    -2^31 <= GzDcL0.drc ri < 2^31 ->
    0 <= had - Z.of_nat (length (GzDcL0.dacc acc ri)) < 2^31 ->
    (GzDcL0.drc ri <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc ri <> ZIface.Z_NEED_DICT ->
     GzDcL0.drc ri <> ZIface.Z_MEM_ERROR -> GzDcL0.drc ri <> ZIface.Z_DATA_ERROR ->
     had - Z.of_nat (length (GzDcL0.dacc acc ri)) <> 0 -> GzDcL0.drc ri <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 ri) d had (GzDcL0.drc ri) (GzDcL0.dacc acc ri)) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had (GzDcL0.drc ri) ra t0 t1 t2 (wz (GzDcL0.drc ri))
         (wz (had - Z.of_nat (length (GzDcL0.dacc acc ri)))) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_98).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HLOOP HPB HP8 HX_err HX_junk HX_junkw HX_lit
    HX_mw HX_post_err KEXIT.
    intros had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV RR RM OK TK.
    destruct (HX_lit had (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc INV) as (C1 & C2 & C3).
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_STREAM_ERROR) as [E|N1];
      [eapply L_disp_corrupt; [exact INV | left; exact E | exact C1 | exact TK]|].
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_NEED_DICT) as [E|N2];
      [eapply L_disp_corrupt; [exact INV | right; exact E | exact C1 | exact TK]|].
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_MEM_ERROR) as [E|N3];
      [eapply L_disp_oom; [exact INV | exact E | exact C2 | exact TK]|].
    destruct (Z.eq_dec (GzDcL0.drc ri) ZIface.Z_DATA_ERROR) as [E|N4].
    - destruct (Z.eq_dec (gz_junk (GzDcL0.dg2 acc g1 ri)) 1) as [J|J]; [eapply L_disp_junk; eassumption|].
      destruct (HX_mw had (GzDcL0.dacc acc ri) (GzDcL0.dg2 acc g1 ri) m st d LBL fc _ _ INV (GzDcL0.dg2_strm acc g1 ri))
        as (mw & HMW & MWR & EMW & CL).
      apply (L_disp_data had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F _ mw INV E J
               HMW MWR EMW); [| exact TK].
      destruct (mw =? 0) eqn:M0.
      + rewrite <- EMW. exact C3.
      + rewrite <- EMW. apply Z.eqb_neq in M0. exact (CL M0).
    - exact (L_disp_other had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV N1 N2 N3 N4 RR RM
               (OK N1 N2 N3 N4)).
  Qed.

   
   
  Hypothesis HX_aout : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> rw_cells psegsUS m (p + 168) [C4 (wz (had - Z.of_nat (length acc)))].
   
  Hypothesis HX_junk0 : forall (had : Z) (acc : list Z) (g : gzst) (m m' : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    munch [(p + 68, p + 72)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    rw_cells psegsUS m' (p + 68) [C4 (wz 0)] ->
    INVX m' st d LBL fc (gz_set_junk 0 g) had acc.

  Lemma L_after_infl : forall (had ret : Z) (acc : list Z) (g1 : gzst) (ri : IR) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc (GzDcL0.dg2c g1 ri) had (GzDcL0.dacc acc ri) ->
    -2^31 <= GzDcL0.drc ri < 2^31 ->
    0 <= had < 2^31 -> 0 <= had - Z.of_nat (length (GzDcL0.dacc acc ri)) ->
    (GzDcL0.drc ri <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc ri <> ZIface.Z_NEED_DICT ->
     GzDcL0.drc ri <> ZIface.Z_MEM_ERROR -> GzDcL0.drc ri <> ZIface.Z_DATA_ERROR ->
     had - Z.of_nat (length (GzDcL0.dacc acc ri)) <> 0 -> GzDcL0.drc ri <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 ri) d had (GzDcL0.drc ri) (GzDcL0.dacc acc ri)) ->
    DState.d_alloc_n d + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (head_ms had ret ra t0 t1 t2 (wz (GzDcL0.drc ri)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_88).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HLOOP HPB HP8 HX_aout HX_err HX_junk
    HX_junk0 HX_junkw HX_lit HX_mw HX_post_err KEXIT.
    intros had ret acc g1 ri m st d LBL fc ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV RR HH HR0 OK TK.
    pose proof (HX_aout had (GzDcL0.dacc acc ri) (GzDcL0.dg2c g1 ri) m st d LBL fc INV) as CAO.
    destruct (HX_junk had (GzDcL0.dacc acc ri) (GzDcL0.dg2c g1 ri) m st d LBL fc INV) as (C68 & _ & MI).
    set (ao := had - Z.of_nat (length (GzDcL0.dacc acc ri))) in *.
    destruct HPB as [HP0 HPB'].
    destruct (0 <? Z.of_nat (length (GzDcL0.dacc acc ri))) eqn:E0.
    -  
      apply Z.ltb_lt in E0.
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDecompWalkU.gd_88lt _ p (GzDcL0.drc ri) had ao (wz (gz_junk (GzDcL0.dg2c g1 ri))));
        [exact HP0 | lia | exact RR | exact HH | lia | lia | exact MI | exact CAO | exact C68 |].
      intros m' MU WM MI' C68'. apply evt_done.
      pose proof (HX_junk0 had (GzDcL0.dacc acc ri) (GzDcL0.dg2c g1 ri) m m' st d LBL fc INV MU WM MI' C68') as INV'.
      assert (EG : gz_set_junk 0 (GzDcL0.dg2c g1 ri) = GzDcL0.dg2 acc g1 ri)
        by (rewrite GzDcL0.dg2_eq, (proj2 (Z.ltb_lt _ _) E0); reflexivity).
      rewrite EG in INV'.
      exact (L_disp had acc g1 ri m' st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV' RR ltac:(lia) OK TK).
    -  
      apply Z.ltb_ge in E0.
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDecompWalkU.gd_88ge _ p (GzDcL0.drc ri) had ao);
        [exact HP0 | lia | exact RR | exact HH | lia | lia | exact CAO |].
      apply evt_done.
      assert (EG : GzDcL0.dg2c g1 ri = GzDcL0.dg2 acc g1 ri)
        by (rewrite GzDcL0.dg2_eq, (proj2 (Z.ltb_ge _ _) E0); reflexivity).
      rewrite EG in INV.
      exact (L_disp had acc g1 ri m st d LBL fc ra t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV RR ltac:(lia) OK TK).
  Qed.

   
   
  Variable ZI_TICKS : Z.
  

  Hypothesis HX_infl : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (a : IR) (tk : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
      (K : IR -> GH -> ZIface.SM ZHooksS.zgS (Z * list Z * gzst))
      (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
    INVX m st d LBL fc g had acc -> gz_strm g = GzInf z ist -> 0 < gz_avail_in g -> Z.of_nat (length acc) < had ->
    DState.d_alloc_n d + ZI_TICKS < 2^31 ->
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
      (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero
      (ZHooksS.gs0 d) = Prog.MRet (a, ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l1) ->
    (forall l, K a (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
               = Prog.MRet (a2', ZHooksS.mkGS tk2 (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 (l2 ++ l))) ->
     
    GzReadRunPf.dinv (GzDcL0.dg2c g a) -> 0 <= ZIface.zr_consumed (snd (fst a)) ->
    (forall (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (fc1 : bv 32)
            (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word) (F1 : bvmap 5 word),
       DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy1) e1 ->
       INVX m1 st1 d1 LBL1 fc1 (GzDcL0.dg2c g a) had (GzDcL0.dacc acc a) ->
       implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K a) d1) st1 (Q had)
         (head_ms had ret (wz GzDecompWalkU.GD_88) u0 u1 u2 (wz (GzDcL0.drc a)) ua1 ua2 ua3 ua4 ua5 ua6 ua7
            u3 u4 u5 u6 F1 fc1 m1 GzDecompWalkU.GD_88)) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                                (ZIface.mkZCall (GzReadM.gz_in_bytes g) (had - Z.of_nat (length acc)) z)
                                                ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                                  (fun ri => K ri hk)) d) st (Q had)
      (MS (mkR (wz GzDecompWalkU.GD_88) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136)) (wz ZIface.Z_NO_FLUSH)
               a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
               s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_inflate) fc None m (seg_rom psegsUS)).

  Lemma L_infl : forall (had ret : Z) (acc : list Z) (g1 : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (z : ZIface.zstrm) (ist : InflateState.inflate_state)
      (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word)
      (a : IR) (tk : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
      (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
    INVX m st d LBL fc g1 had acc -> gz_strm g1 = GzInf z ist -> 0 < gz_avail_in g1 -> Z.of_nat (length acc) < had ->
    InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
      (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero
      (ZHooksS.gs0 d) = Prog.MRet (a, ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l1) ->
    (forall l, ZIface.sbind (GzDcL0.dafter (ZHooksS.hooksS ZHooksD.G0) f had acc g1 a) (fun r => GzDcL0.dtail tgt r)
                 (ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
               = Prog.MRet (a2', ZHooksS.mkGS tk2 (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 (l2 ++ l))) ->
    GzReadRunPf.dinv (GzDcL0.dg2c g1 a) -> 0 <= ZIface.zr_consumed (snd (fst a)) ->
    In (GzDcL0.drc a) [0; 1; 2; -2; -3; -4; -5] ->
    0 <= had < 2^31 -> 0 <= had - Z.of_nat (length (GzDcL0.dacc acc a)) ->
    (forall d1, DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy1) e1 ->
       GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT ->
       GzDcL0.drc a <> ZIface.Z_MEM_ERROR -> GzDcL0.drc a <> ZIface.Z_DATA_ERROR ->
       had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 -> GzDcL0.drc a <> 1 ->
       LOOPOK (GzDcL0.dg2 acc g1 a) d1 had (GzDcL0.drc a) (GzDcL0.dacc acc a)) ->
    DState.d_alloc_n d + ZI_TICKS < 2^31 -> tk + GzOpenS.GZERROR_TICKS < 2^31 ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                                (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)
                                                ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                                  (fun ri => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri)
                                               (fun r => GzDcL0.dtail tgt r))) d) st (Q had)
      (MS (mkR (wz GzDecompWalkU.GD_88) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136)) (wz ZIface.Z_NO_FLUSH)
               a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
               s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_inflate) fc None m (seg_rom psegsUS)).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HLOOP HPB HP8 HX_aout HX_err HX_infl
    HX_junk HX_junk0 HX_junkw HX_lit HX_mw HX_post_err KEXIT.
    intros had ret acc g1 m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F a tk sy1 e1 l1 a2' tk2 sy2 e2 l2
      INV HS HA0 HLT RUN KRUN DV KZ RCS HH HR0 OK TKI TKE.
    apply (HX_infl had ret acc g1 m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F a tk sy1 e1 l1
             (fun ri hk => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r))
             a2' tk2 sy2 e2 l2 INV HS HA0 HLT TKI RUN KRUN DV KZ).
    intros d1 st1 m1 LBL1 fc1 u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F1 Ean Esc Ecf Edt INV1.
    assert (RR : -2^31 <= GzDcL0.drc a < 2^31) by (cbn [In] in RCS; lia).
    exact (L_after_infl had ret acc g1 a m1 st1 d1 LBL1 fc1 (wz GzDecompWalkU.GD_88) u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7
             u3 u4 u5 u6 F1 INV1 RR HH HR0 (OK d1 Ean Esc Ecf Edt) ltac:(rewrite Ean; exact TKE)).
  Qed.

  

  Definition IOK (had ret : Z) (acc : list Z) (g1 : gzst) (gh : ZHooksS.zgS) : Prop :=
    exists (z : ZIface.zstrm) (ist : InflateState.inflate_state) (a : IR) (tk : Z) (sy1 : SysState.sysS) (e1 : Z)
           (l1 : list ZHooksD.zev) (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z)
           (l2 : list ZHooksD.zev),
      gz_strm g1 = GzInf z ist
      /\ InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
           (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH
           GzHeader.gz_header_zero gh
         = Prog.MRet (a, ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l1)
      /\ (forall l, ZIface.sbind (GzDcL0.dafter (ZHooksS.hooksS ZHooksD.G0) f had acc g1 a) (fun r => GzDcL0.dtail tgt r)
                      (ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l)
                    = Prog.MRet (a2', ZHooksS.mkGS tk2 (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy2 e2 (l2 ++ l)))
      /\ GzReadRunPf.dinv (GzDcL0.dg2c g1 a) /\ 0 <= ZIface.zr_consumed (snd (fst a))
      /\ In (GzDcL0.drc a) [0; 1; 2; -2; -3; -4; -5]
      /\ 0 <= had < 2^31 /\ 0 <= had - Z.of_nat (length (GzDcL0.dacc acc a))
      /\ ZHooksS.gs_tick gh + ZI_TICKS < 2^31 /\ tk + GzOpenS.GZERROR_TICKS < 2^31
      /\ Z.of_nat (length acc) < had
      /\ (forall d1, DState.d_alloc_n d1 = tk -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh ->
            DState.d_cfg d1 = ZHooksS.gs_cfg gh -> DslZlibS.zt_sys (DState.d_t d1) = sy1 ->
            DslZlibS.zt_errno (DState.d_t d1) = e1 ->
            GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT ->
            GzDcL0.drc a <> ZIface.Z_MEM_ERROR -> GzDcL0.drc a <> ZIface.Z_DATA_ERROR ->
            had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 -> GzDcL0.drc a <> 1 ->
            LOOPOK (GzDcL0.dg2 acc g1 a) d1 had (GzDcL0.drc a) (GzDcL0.dacc acc a)).

  Lemma L_infl' : forall (had ret : Z) (acc : list Z) (g1 : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g1 had acc -> 0 < gz_avail_in g1 -> IOK had ret acc g1 (ZHooksS.gs0 d) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzDcL0.drest hk f had ret acc (0, g1)) (fun r => GzDcL0.dtail tgt r)) d) st (Q had)
      (MS (mkR (wz GzDecompWalkU.GD_88) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz (p + 136)) (wz ZIface.Z_NO_FLUSH)
               a2 a3 a4 a5 a6 a7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2)
               s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_inflate) fc None m (seg_rom psegsUS)).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HLOOP HPB HP8 HX_aout HX_err HX_infl
    HX_junk HX_junk0 HX_junkw HX_lit HX_mw HX_post_err KEXIT.
    intros had ret acc g1 m st d LBL fc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HA0
      (z & ist & a & tk & sy1 & e1 & l1 & a2' & tk2 & sy2 & e2 & l2 & HS & RUN & KRUN & DV & KZ & RCS & HH & HR0 & TKI & TKE
       & HLT & OK).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick] in TKI.
    cbn [ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg] in RUN, KRUN, OK.
     
    apply (GzErrorNullU.zliftS_run_eq _
             (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                        (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z)
                                        ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                          (fun ri => ZIface.sbind (GzDcL0.dafter hk f had acc g1 ri) (fun r => GzDcL0.dtail tgt r)))).
    { cbv beta. rewrite (GzDcL0.drest_infl _ f had ret acc 0 g1 z ist ltac:(lia) ltac:(lia) HS).
      unfold ZIface.sbind at 1 2 3. cbn [ZHooksS.gs0]. rewrite RUN. reflexivity. }
    apply (L_infl had ret acc g1 m st d LBL fc z ist t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F a tk sy1 e1 l1 a2' tk2 sy2
             e2 l2 INV HS HA0 HLT RUN KRUN DV KZ RCS HH HR0); [| exact TKI | exact TKE].
    intros d1 E1 E2 E3 E4. apply OK; [exact E1 | exact E2 | exact E3 | rewrite E4; reflexivity | rewrite E4; reflexivity].
  Qed.

   
   
  Hypothesis HX_ain : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    rw_cells psegsUS m (p + 144) [C4 (wz (gz_avail_in g))] /\ 0 <= gz_avail_in g < 2^31.
  Hypothesis HX_errc : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    rw_cells psegsUS m (p + 120) [C4 (wz (gz_err g))] /\ -2^31 <= gz_err g < 2^31.
  Hypothesis HX_ag : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    rw_cells psegsUS m (p + 76) [C4 (wz (gz_again g))] /\ -2^31 <= gz_again g < 2^31.
   
  Hypothesis HX_avail : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS)
      (LBL : list block) (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> gz_avail_in g = 0 -> DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S < 2^31 ->
    exists QA : (Z * gzst) * DS -> PState -> machine_state -> Prop,
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                       (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) d) st QA
        (MS (mkR (wz GzDecompWalkU.GD_70) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
                 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6)
            F (wz AddrUS.f_gz_avail) fc None m (seg_rom psegsUS))
      /\ (forall rc g1 d1 st1 ms1, QA ((rc, g1), d1) st1 ms1 ->
            GzKeepSeqP.gz_oldkeep d d1 ->
            (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
            DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
            DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S ->
            SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
            exists (m' : mem) (LBL' : list block) (fc' : bv 32) (u0 u1 u2 ua1 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 : word)
                   (F' : bvmap 5 word),
              ms1 = MS (mkR (wz GzDecompWalkU.GD_70) spk gp tp u0 u1 u2 (wz p) (wz ret) (wz rc) ua1 ua2 ua3 ua4
                            ua5 ua6 ua7 (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2))
                            (wz 2) s10 s11 u3 u4 u5 u6)
                       F' (wz GzDecompWalkU.GD_70) fc' None m' (seg_rom psegsUS)
              /\ INVX m' st1 d1 LBL' fc' g1 had acc).
   
  Hypothesis HX_tab : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc ->
    List.NoDup (gz_blks g) /\ incl (gz_blks g) (map fst (DState.d_blocks d))
    /\ List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d)
    /\ 0 <= DState.d_alloc_n d.
  Hypothesis HX_lit4 : forall (had : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32),
    INVX m st d LBL fc g had acc -> lit_pre m LBL d g AddrUS.a_gz_decomp_4 GzReadM.msg_unexpected_eof.

   
  Definition AOK (had ret : Z) (acc : list Z) (g : gzst) (gh : ZHooksS.zgS) : Prop :=
    exists (rc : Z) (g1 : gzst) (tk : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
           (a2' : Z * list Z * gzst) (tk2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
      GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g gh
        = Prog.MRet ((rc, g1), ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l1)
      /\ (forall l, ZIface.sbind (GzDcL0.drest (ZHooksS.hooksS ZHooksD.G0) f had ret acc (rc, g1))
                      (fun r => GzDcL0.dtail tgt r) (ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 l)
                    = Prog.MRet (a2', ZHooksS.mkGS tk2 (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy2 e2 (l2 ++ l)))
      /\ (rc = -1 \/ rc = 0)
      /\ gz_s32 ret
      /\ (rc = 0 -> gz_avail_in g1 <> 0 ->
            0 < gz_avail_in g1 < 2^31 /\ IOK had ret acc g1 (ZHooksS.mkGS tk (ZHooksS.gs_sched32 gh) (ZHooksS.gs_cfg gh) sy1 e1 []))
      /\ (rc = 0 -> gz_avail_in g1 = 0 -> 0 <= gz_again g1 < 2^31)
      /\ ZHooksS.gs_tick gh + GzReadP.GZAVAIL_TICKS_S < 2^31 /\ tk + GzOpenS.GZERROR_TICKS < 2^31
      /\ exists es : list ZHooksD.zev,
           l1 = rev es ++ ZHooksS.gs_log gh
           /\ GzRunS.gz_events_ok (ZHooksS.gs_tick gh) (gz_blks g) [] es
           /\ Z.of_nat (GzRunS.gz_ntick es) <= GzReadP.GZAVAIL_TICKS_S
           /\ Permutation (gz_blks g1) (GzRunS.gz_kept (gz_blks g) es)
           /\ tk = GzRunFacts.gz_tick_end (ZHooksS.gs_tick gh) es
           /\ SysState.sys_wf sy1.

  Lemma L_avail : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc -> gz_avail_in g = 0 -> AOK had ret acc g (ZHooksS.gs0 d) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                     (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
                                  (fun ra => ZIface.sbind (GzDcL0.drest hk f had ret acc ra)
                                               (fun r => GzDcL0.dtail tgt r))) d)
      st (Q had)
      (MS (mkR (wz GzDecompWalkU.GD_70) spk gp tp t0 t1 t2 (wz p) (wz ret) (wz p) a1 a2 a3 a4 a5 a6 a7
               (wz (p + 136)) (wz had) (wz (-1)) (wz (-3)) (wz (-4)) (wz 1) (wz (-2)) (wz 2) s10 s11 t3 t4 t5 t6)
          F (wz AddrUS.f_gz_avail) fc None m (seg_rom psegsUS)).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HLOOP HPB HP8 HX_ag HX_ain HX_aout HX_avail
    HX_err HX_errc HX_infl HX_junk HX_junk0 HX_junkw HX_lit HX_lit4 HX_mw HX_post_err HX_tab KEXIT.
    intros had ret acc g m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HA0
      (rcv & g1 & tk & sy1 & e1 & l1 & a2' & tk2 & sy2 & e2 & l2 & RUN & KRUN & RC & S32R & HINF & _ & TKA & TKE &
       es & EL & EV & ENT & PERM & ETK & SW1).
    cbn [ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_log] in TKA, EL, EV, ETK.
    rewrite app_nil_r in EL.
    destruct (HX_tab had acc g m st d LBL fc INV) as (NDO & INC & ND & LT & T0).
    cbn [ZHooksS.gs0 ZHooksS.gs_sched32 ZHooksS.gs_cfg] in RUN, KRUN, HINF.
    destruct (HX_avail had ret acc g m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HA0 TKA)
      as (QA & HC0 & HPOST).
    assert (TAV : 0 <= GzReadP.GZAVAIL_TICKS_S) by (unfold GzReadP.GZAVAIL_TICKS_S; lia).
    pose proof (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsUS _ ZHooksD.G0
                  (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g) GzReadP.GZAVAIL_TICKS_S
                  d (gz_blks g) st QA _ (rcv, g1) _ es RUN EL EV ENT NDO INC ND LT T0 ltac:(lia) HC0) as HC.
    eapply (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsUS _ _ ZHooksD.G0
              (fun hk => GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
              (fun ra hk => ZIface.sbind (GzDcL0.drest hk f had ret acc ra) (fun r => GzDcL0.dtail tgt r))
              d (rcv, g1) tk sy1 e1 l1 a2' tk2 sy2 e2 l2 st _ (Q had) _ RUN KRUN HC).
    intros d1 st1 ms1 [HQ OK] Ean Esc Ecf Edt _.
    assert (BREL : forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
    { intros b Hb. apply (Permutation_in _ PERM) in Hb.
      exact (GzErrCallSegU.gzerr_kept_fresh es (DState.d_alloc_n d) (gz_blks g) b T0 ltac:(lia) EV Hb). }
    assert (AM : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzReadP.GZAVAIL_TICKS_S).
    { assert (ET : DState.d_alloc_n d1 = DState.d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
      { rewrite Ean, ETK. unfold GzRunFacts.gz_tick_end. apply ZLiftFacts.ticks_eq; [exact T0 | lia]. }
      lia. }
    assert (SW3 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite Edt; exact SW1).
    destruct (HPOST rcv g1 d1 st1 ms1 HQ OK BREL Esc Ecf AM SW3)
      as (m' & LBL' & fc' & u0 & u1 & u2 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & F' & Ems & INV1).
    subst ms1.
    assert (G0d1 : ZHooksS.gs0 d1 = ZHooksS.mkGS tk (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 [])
      by (unfold ZHooksS.gs0; rewrite Ean, Esc, Ecf, Edt; reflexivity).
    destruct HPB as [HP0 HPB'].
    destruct (HX_ain had acc g1 m' st1 d1 LBL' fc' INV1) as (CAIN & AINR).
    destruct RC as [-> | ->].
    -  
      destruct (HX_errc had acc g1 m' st1 d1 LBL' fc' INV1) as (CERR & ERRR).
      apply (GzErrorNullU.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (gz_err g1, acc, g1))).
      { cbv beta. rewrite GzDcL0.drest_fail. reflexivity. }
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      apply (GzDecompWalkU.gd_avm1 _ p (gz_err g1)); [exact HP0 | lia | exact ERRR | exact CERR |].
      apply evt_done.
      exact (KEXIT had (gz_err g1) acc g1 m' st1 d1 LBL' fc' (wz GzDecompWalkU.GD_70) u0 u1 u2 (wz (-1)) ua1 ua2
               ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1 ERRR).
    - destruct (Z.eq_dec (gz_avail_in g1) 0) as [E0 | E0].
      +  
        destruct (HX_ag had acc g1 m' st1 d1 LBL' fc' INV1) as (CAG & AGR).
        rewrite E0 in CAIN.
        destruct (Z.eq_dec (gz_again g1) 0) as [AG | AG].
        *  
          assert (TK1 : DState.d_alloc_n d1 + GzOpenS.GZERROR_TICKS < 2^31) by (rewrite Ean; exact TKE).
          destruct (HX_err had acc g1 m' st1 d1 LBL' fc' INV1 TK1) as (_ & _ & _ & PATH & _ & _ & MOK & SW).
          pose proof (HX_lit4 had acc g1 m' st1 d1 LBL' fc' INV1) as HM.
          pose proof HM as (_ & _ & LEN & _).
          destruct (err_run_at g1 ZIface.Z_BUF_ERROR GzReadM.msg_unexpected_eof d1 PATH LEN MOK SW) as (g3 & gh3 & E3).
          apply (GzErrorNullU.zliftS_run_eq _
                   (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof))
                                (fun g3 => GzDcL0.dtail tgt (ret, acc, g3)))).
          { cbv beta. rewrite (GzDcL0.drest_eof _ f had ret acc 0 g1 ltac:(lia) E0). rewrite AG. cbn [Z.eqb].
            exact (err_then_ret_run _ _ _ _ _ _ _ _ E3). }
          refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
          rewrite AG in CAG.
          apply (GzDecompWalkU.gd_av0n _ p 0); [exact HP0 | lia | lia | lia | exact CAIN | exact CAG |].
          apply evt_done.
          exact (L_err had ret acc g1 ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) m' st1 d1 LBL' fc'
                   u0 u1 u2 (wz (-5)) (wz AddrUS.a_gz_decomp_4) ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1
                   ltac:(reflexivity) ltac:(unfold gz_s32; split; vm_compute; easy) ltac:(cbn [In]; repeat first [left; reflexivity | right])
                   ltac:(rewrite unsigned_lit by lia; exact HM) TK1 S32R).
        *  
          apply (GzErrorNullU.zliftS_run_eq _ (fun hk => GzDcL0.dtail tgt (ret, acc, g1))).
          { cbv beta. rewrite (GzDcL0.drest_eof _ f had ret acc 0 g1 ltac:(lia) E0).
            rewrite (proj2 (Z.eqb_neq _ _) AG). reflexivity. }
          refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
          apply (GzDecompWalkU.gd_av0e _ p 0 (gz_again g1)); [exact HP0 | lia | lia | lia | exact AGR | exact AG
                                                              | exact CAIN | exact CAG |].
          apply evt_done.
          exact (KEXIT had ret acc g1 m' st1 d1 LBL' fc' (wz GzDecompWalkU.GD_70) u0 u1 u2 (wz (gz_again g1)) ua1 ua2
                   ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1 S32R).
      +  
        destruct (HINF eq_refl E0) as (ALT & IK).
        refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
        apply (GzDecompWalkU.gd_av1 _ p 0 (gz_avail_in g1)); [exact HP0 | lia | lia | lia | lia | exact E0 | exact CAIN |].
        apply evt_done.
        rewrite <- G0d1 in IK.
        exact (L_infl' had ret acc g1 m' st1 d1 LBL' fc' u0 u1 u2 ua2 ua3 ua4 ua5 ua6 ua7 u3 u4 u5 u6 F' INV1
                 ltac:(lia) IK).
  Qed.

   
  Definition dprogS (had ret : Z) (acc : list Z) (g : gzst) : GH -> ZIface.SM ZHooksS.zgS (Z * list Z * gzst) :=
    fun hk => ZIface.sbind (GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) hk (S f) had ret acc g)
                (fun r => GzDcL0.dtail tgt r).

  Lemma L_head : forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
    INVX m st d LBL fc g had acc ->
    (if gz_avail_in g =? 0 then AOK had ret acc g (ZHooksS.gs0 d)
     else 0 < gz_avail_in g < 2^31 /\ IOK had ret acc g (ZHooksS.gs0 d)) ->
    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (dprogS had ret acc g) d) st (Q had)
      (head_ms had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_60).
  Proof using BMAP_IN GZ_BMAP_LOOKUP GZ_RCLIENT_ABOVE GZ_RPRES_CLIENT HGERR HLOOP HPB HP8 HX_ag HX_ain HX_aout HX_avail
    HX_err HX_errc HX_infl HX_junk HX_junk0 HX_junkw HX_lit HX_lit4 HX_mw HX_post_err HX_tab KEXIT.
    intros had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV HM.
    destruct (HX_ain had acc g m st d LBL fc INV) as (CAIN & AINR).
    destruct HPB as [HP0 HPB'].
    destruct (gz_avail_in g =? 0) eqn:E.
    -  
      apply Z.eqb_eq in E.
      pose proof HM as (rcv & g1 & tk & sy1 & e1 & l1 & a2' & tk2 & sy2 & e2 & l2 & RUN & _).
      apply (GzErrorNullU.zliftS_run_eq _
               (fun hk => ZIface.sbind (GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g)
                            (fun ra => ZIface.sbind (GzDcL0.drest hk f had ret acc ra) (fun r => GzDcL0.dtail tgt r)))).
      { cbv beta. unfold dprogS. rewrite GzDcL0.dloop_S. rewrite (proj2 (Z.eqb_eq _ _) E).
        unfold ZIface.sbind at 1 2 3. rewrite RUN. reflexivity. }
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      rewrite E in CAIN.
      unfold head_ms. apply (GzDecompWalkU.gd_ain0 _ p); [exact HP0 | lia | exact CAIN |].
      apply evt_done.
      exact (L_avail had ret acc g m st d LBL fc t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV E HM).
    -  
      apply Z.eqb_neq in E. destruct HM as (HAV & IK).
      apply (GzErrorNullU.zliftS_run_eq _
               (fun hk => ZIface.sbind (GzDcL0.drest hk f had ret acc (0, g)) (fun r => GzDcL0.dtail tgt r))).
      { cbv beta. unfold dprogS. rewrite GzDcL0.dloop_S. rewrite (proj2 (Z.eqb_neq _ _) E). reflexivity. }
      refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
      unfold head_ms. apply (GzDecompWalkU.gd_ain1 _ p (gz_avail_in g)); [exact HP0 | lia | lia | exact E | exact CAIN |].
      apply evt_done.
      exact (L_infl' had ret acc g m st d LBL fc t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV ltac:(lia) IK).
  Qed.
End DLoopU.





Definition LOOP5 (f : nat) (g : gzst) (d : DS) (had : Z) (acc : list Z) : Prop :=
  GzReadFuelSPf.dm g (ZHooksS.gs0 d) had acc < Z.of_nat f
  /\ GzReadRunPf.dinv g /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
  /\ Z.of_nat (length acc) < had /\ had < 2^31.
 
Definition FINB (TB : Z) (f : nat) (had ret : Z) (acc : list Z) (g : gzst) (gh : ZHooksS.zgS) : Prop :=
  forall r ghF,
    GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) f had ret acc g gh
    = Prog.MRet (r, ghF) ->
    ZHooksS.gs_tick ghF <= TB.


Definition LOOPOKc (TB : Z) (f : nat) (g : gzst) (d : DS) (had ret : Z) (acc : list Z) : Prop :=
  LOOP5 f g d had acc /\ 0 <= DState.d_alloc_n d <= TB /\ TB + 2 < 2^31 /\ FINB TB f had ret acc g (ZHooksS.gs0 d)
  /\ gz_s32 ret.

 
Lemma dm_nonneg : forall g gh had acc, GzReadRunPf.dinv g -> Z.of_nat (length acc) <= had ->
  0 <= GzReadFuelSPf.dm g gh had acc.
Proof.
  intros g gh had acc D HA. unfold GzReadFuelSPf.dm.
  pose proof (GzReadFuelSPf.qm_nonneg g gh (proj1 (proj1 D))). lia.
Qed.

Lemma loopok0 : forall TB g d had ret acc, ~ LOOPOKc TB 0 g d had ret acc.
Proof.
  intros TB g d had ret acc ((M & D & _ & HA & _) & _).
  pose proof (dm_nonneg g (ZHooksS.gs0 d) had acc D ltac:(lia)).
  cbn in M. lia.
Qed.



Lemma next_loopok : forall (f : nat) (g : gzst) (gh0 : ZHooksS.zgS) (had : Z) (acc : list Z) (rc0 : Z) (g1 : gzst)
    (gh1 : ZHooksS.zgS) (z : ZIface.zstrm) (st : InflateState.inflate_state)
    (a : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) (gh2 : ZHooksS.zgS) (d1 : DS),
  GzReadRunPf.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh0) -> Z.of_nat (length acc) <= had -> had < 2^31 ->
  GzReadFuelSPf.dm g gh0 had acc < Z.of_nat (S f) ->
  (if gz_avail_in g =? 0
   then GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g
   else ZIface.sret (0, g)) gh0 = Prog.MRet ((rc0, g1), gh1) ->
  rc0 <> -1 -> gz_avail_in g1 <> 0 -> gz_strm g1 = GzInf z st ->
  InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) st
    (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero gh1
  = Prog.MRet (a, gh2) ->
  GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT ->
  GzDcL0.drc a <> ZIface.Z_MEM_ERROR -> GzDcL0.drc a <> ZIface.Z_DATA_ERROR -> GzDcL0.drc a <> ZIface.Z_STREAM_END ->
  had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 ->
  DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh2 ->
  LOOP5 f (GzDcL0.dg2 acc g1 a) d1 had (GzDcL0.dacc acc a).
Proof.
  intros f g gh0 had acc rc0 g1 gh1 z st [[st' zr] hd'] gh2 d1 D W HA HH DM E1 RC A1 HS E2 N1 N2 N3 N4 N5 RM ES.
  unfold GzDcL0.drc, GzDcL0.dacc in *. cbn [fst snd] in *.
  destruct (GzReadDecTurn.dl_turn ZHooksD.G0 g gh0 had acc rc0 g1 gh1 z st st' zr hd' gh2 D W HA ltac:(lia) E1 RC A1 HS
              E2 N1 N2 N3 N4 N5 RM) as (DM2 & D2 & HA2 & W2).
  unfold LOOP5.
  rewrite (GzReadDecTurn.dm_sys (GzDcL0.dg2 acc g1 ((st', zr), hd')) gh2 (ZHooksS.gs0 d1) had
             (acc ++ ZIface.zr_output zr) ltac:(cbn [ZHooksS.gs0 ZHooksS.gs_sys]; exact ES)).
  unfold GzDcL0.dg2, GzDcL0.dacc. cbn [fst snd].
  rewrite ES. rewrite Nat2Z.inj_succ in DM.
  split; [lia|]. split; [exact D2|]. split; [exact W2|]. split; [lia| exact HH].
Qed.

 
Lemma avail_rc : forall (hk : ZHooksS.gzhooks ZHooksS.zgS) g gh rc0 g1 gh',
  GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g gh = Prog.MRet ((rc0, g1), gh') ->
  rc0 = -1 \/ rc0 = 0.
Proof.
  intros hk g gh rc0 g1 gh' E. unfold GzReadM.gz_avail_m in E.
  destruct (negb ((gz_err g =? ZIface.Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR))).
  { unfold ZIface.sret in E. injection E as <- _ _. left; reflexivity. }
  destruct (negb (gz_eof g =? 0)).
  { unfold ZIface.sret in E. injection E as <- _ _. right; reflexivity. }
  destruct (gz_in g) as [[bi ii]|].
  2:{ unfold ZIface.sret in E. injection E as <- _ _. right; reflexivity. }
  unfold ZIface.sbind in E.
  destruct (GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk _ _ gh); cbn in E; try discriminate.
  match goal with x : (_ * list Z * gzst * ZHooksS.zgS)%type |- _ => destruct x as [[[r bytes] g2] gh2] end.
  cbn in E. destruct (r =? -1); unfold ZIface.sret in E; injection E as <- _ _; [left| right]; reflexivity.
Qed.

Section DIndU.
  Context {rc : runConstT}.
  Variable tgt : GzReadM.gz_target.
  Variable p : Z.
  Variables (spk gp tp s10 s11 : word).
   
  Variable Q : Z -> (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop.
  Variable INVX : mem -> PState -> DS -> list block -> bv 32 -> gzst -> Z -> list Z -> Prop.
  Variable ZI_TICKS : Z.

   
  Definition HEADT (f : nat) (LOOPOK : gzst -> DS -> Z -> Z -> list Z -> Prop) : Prop :=
    forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
           (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      INVX m st d LBL fc g had acc -> LOOPOK g d had ret acc ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (dprog tgt f had ret acc g) d) st (Q had)
        (head_ms p spk gp tp s10 s11 had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_60).

   
  Definition STEPT : Prop :=
    forall (f : nat) (LOOPOK : gzst -> DS -> Z -> Z -> list Z -> Prop), HEADT f LOOPOK ->
    forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
           (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      INVX m st d LBL fc g had acc ->
      (if gz_avail_in g =? 0 then AOK tgt f LOOPOK ZI_TICKS had ret acc g (ZHooksS.gs0 d)
       else 0 < gz_avail_in g < 2^31 /\ IOK tgt f LOOPOK ZI_TICKS had ret acc g (ZHooksS.gs0 d)) ->
      implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (dprogS tgt f had ret acc g) d) st (Q had)
        (head_ms p spk gp tp s10 s11 had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m GzDecompWalkU.GD_60).

   
  Definition MODELT : Prop :=
    forall (TB : Z) (f : nat) (had ret : Z) (acc : list Z) (g : gzst) (d : DS),
      LOOPOKc TB (S f) g d had ret acc ->
      if gz_avail_in g =? 0 then AOK tgt f (LOOPOKc TB f) ZI_TICKS had ret acc g (ZHooksS.gs0 d)
      else 0 < gz_avail_in g < 2^31 /\ IOK tgt f (LOOPOKc TB f) ZI_TICKS had ret acc g (ZHooksS.gs0 d).

   
  Lemma dloop_all : STEPT -> MODELT -> forall TB f, HEADT f (LOOPOKc TB f).
  Proof using.
    intros STEP MODEL TB f. induction f as [|f IH].
    - intros had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV LOK.
      exfalso. exact (loopok0 TB g d had ret acc LOK).
    - intros had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV LOK.
      exact (STEP f (LOOPOKc TB f) IH had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
               (MODEL TB f had ret acc g d LOK)).
  Qed.
End DIndU.

 
Definition step_of_head {rc : runConstT} tgt p HPB HP8 spk gp tp s10 s11 Q INVX KEXIT RHEAP rpresS lbl_relS sched_rep
    sched_fp rauxv_okS RATPS prelro0S rclientS bmapS str_out gz_defrep gz_infrep LB lo B GZERROR_STACK_S GZ_RPRES_CLIENT
    GZ_RCLIENT_ABOVE BMAP_IN GZ_BMAP_LOOKUP HGERR HX_err HX_post_err HX_junk HX_junkw HX_mw HX_lit HX_aout HX_junk0
    ZI_TICKS HX_infl HX_ain HX_errc HX_ag HX_avail HX_tab HX_lit4
    : STEPT tgt p spk gp tp s10 s11 Q INVX ZI_TICKS :=
  fun f LOOPOK HLOOP =>
    @L_head rc tgt p HPB HP8 spk gp tp s10 s11 f Q INVX LOOPOK HLOOP KEXIT RHEAP rpresS lbl_relS sched_rep sched_fp
      rauxv_okS RATPS prelro0S rclientS bmapS str_out gz_defrep gz_infrep LB lo B GZERROR_STACK_S GZ_RPRES_CLIENT
      GZ_RCLIENT_ABOVE BMAP_IN GZ_BMAP_LOOKUP HGERR HX_err HX_post_err HX_junk HX_junkw HX_mw HX_lit HX_aout HX_junk0
      ZI_TICKS HX_infl HX_ain HX_errc HX_ag HX_avail HX_tab HX_lit4.
