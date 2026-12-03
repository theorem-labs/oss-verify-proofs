(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzZrC0 ZliftSeqDP AddrPS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcC GzDcZ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiStmtHkP ZiStmtZcE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation IR := ((InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header)%type.

Section GzDcI.
  Context {rc : runConstT}.

   
  Definition infl_gpost (X' : Z -> Prop) (d : DS) (LB LBL : list block) (m : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo B : Z)
      (P : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header ->
           mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
      : IR * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
      exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
             (nb : list (N * (bptr * Z))) (NL : list block),
        ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (ZIface.zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                      s7 s8 s9 s10 s11 t3' t4' t5' t6')
                 FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
        /\ GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
             GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
             sp tp LB LBL X' lo m st' d' m' (NL ++ LBL) fc' B
        /\ GzCallP.gz_lkeep GzCallConcP.gzc_bmap d d' LBL (NL ++ LBL)
        /\ DState.d_blocks d' = nb ++ DState.d_blocks d
        /\ DState.d_sched32 d' = DState.d_sched32 d /\ DState.d_cfg d' = DState.d_cfg d
        /\ DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)
        /\ (DslZlibS.zt_errno (DState.d_t d') = DslZlibS.zt_errno (DState.d_t d)
            \/ DslZlibS.zt_errno (DState.d_t d') = DslZlibS.ENOMEM)
        /\ DState.d_alloc_n d <= DState.d_alloc_n d' <= DState.d_alloc_n d + ZiStmt2DP.ZI2_TICKS
        /\ (forall b, In b (map fst nb) -> DState.d_alloc_n d <= Z.of_N b < DState.d_alloc_n d')
        /\ List.NoDup (map fst nb) /\ LibBlkMap.lbl_rel nb NL
        /\ P ist' zr hd' m' (LibBlkMap.bmap (DState.d_blocks d') (NL ++ LBL)) nb [].

   
  Lemma infl_step : GzDcC.INFLRUN_stmt ->
    forall (D T : Z) (X' : Z -> Prop) (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32) (lo B : Z)
           (X : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header -> Z -> Prop)
           (P : InflateState.inflate_state -> ZIface.ZRet -> GzHeader.gz_header ->
                mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
           (ist : InflateState.inflate_state) (inb : list Z) (left : Z) (z : ZIface.zstrm)
           (C : Type) (K : IR -> GH -> ZIface.SM ZHooksS.zgS C) (Q : C * DS -> PState -> machine_state -> Prop)
           (ms0 : machine_state) (a : IR) (t1 : Z) (sy1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
           (a2 : C) (t2 : Z) (sy2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev),
      GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
      (forall i zr h x, X i zr h x -> X' x) ->
      (forall i zr h x, TrampSysStmt.PLAN_TAB AddrPS.d_fabsent <= x < TrampSysStmt.SYS_END AddrPS.d_fabsent ->
         ~ X i zr h x) ->
      (forall i zr h m' L' nb fr, P i zr h m' L' nb fr -> fr = []) ->
      implM psegsS (ZHooksS.zliftZC raw_malloc raw_free (ZiStmtHkP.hi_req ZiStmtHkP.HI_ZC) ZHooksD.G0
                      (fun hk => InflateHead.inflate_hm InflateState.ivar_16 hk ist (ZIface.mkZCall inb left z)
                                   ZIface.Z_NO_FLUSH GzHeader.gz_header_zero) d) st
        (fun r st' ms' => let '(res, d') := r in let '(ir, hd') := res in let '(ist', zr) := ir in
           ZiStmtZcE.zi_hook_postE (X ist' zr hd') d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B
             (ZIface.zr_rc zr) d' st' (P ist' zr hd') ms') ms0 ->
      InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) ist
        (ZIface.mkZCall inb left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero (ZHooksS.gs0 d)
        = Prog.MRet (a, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l1) ->
      (forall l, K a (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) sy1 e1 l)
                 = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) sy2 e2 (l2 ++ l))) ->
      (forall d1 st1 ms1,
         infl_gpost X' d LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B P (a, d1) st1 ms1 ->
         DState.d_alloc_n d1 = t1 -> DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
         DState.d_t d1 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (DState.d_t d) sy1) e1 ->
         map fst (DState.d_blocks d1) = ZliftSeqDP.ids_replay (rev l1) (map fst (DState.d_blocks d)) ->
         implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K a) d1) st1 Q ms1) ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                      (fun hk => ZIface.sbind (InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist
                                                 (ZIface.mkZCall inb left z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
                                              (fun r => K r hk)) d) st Q ms0.
  Proof.
    intros IR0 D T X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B X P ist inb left z C K Q
      ms0 a t1 sy1 e1 l1 a2 t2 sy2 e2 l2 PRE HXX HXS HFR HC RUN KRUN HK.
     
    pose proof (GzDcZ.gz_infl_post_map D T X' d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc lo B
                  X P _ ms0 PRE HXX HXS HFR HC) as HG.
     
    pose proof (GzDcC.infl_zliftS_of_zc IR0 psegsS ZHooksD.G0 d ist inb left z a _ st
                  (infl_gpost X' d LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B P) ms0 RUN HG) as HS.
    exact (ZliftSeqDP.zliftS_seq_d raw_malloc raw_free psegsS _ _ ZHooksD.G0
             (fun hk => InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z hk) ist (ZIface.mkZCall inb left z)
                          ZIface.Z_NO_FLUSH GzHeader.gz_header_zero)
             K d a t1 sy1 e1 l1 a2 t2 sy2 e2 l2 st _ Q ms0 RUN KRUN HS HK).
  Qed.
End GzDcI.
