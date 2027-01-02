(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzWriteResS GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCloseS GzCallConcP GzRepsC GzZrC0b GzZrC0d GzZrTopC
  RMalloc_iface TrampSysStmtS GzErrNullAtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require ZdEndWalk1ZP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCompAt5P GzFreeCalleeP GzDEndP GzcwTailP_d1 GzCloseWWalkP_d4
  GzCloseRInstP_d1 GzCloseDispP_d1.
Import ListNotations.
Open Scope Z_scope.

Section GzCloseWInst.
  Context {rc : runConstT}.
  Hypothesis HCLOSE : TrampSysStmtS.tramp_sys_close_stmtS.
  Variables (Dc Tc Dcb Tcb Di Ti Dz Tz : Z).
  Hypothesis HCOMP : GzZrC0b.zcomp_at5 Dc Tc.
  Hypothesis HCOMPB : GzCompAt5P.zcomp_at5_bufs Dcb Tcb.
  Hypothesis HINIT : GzZrC0b.zinit_at5 Di Ti.
  Hypothesis F2G8 : GzZrC0d.F2G8_stmt.
  Hypothesis WANT8 : forall g, GzWrite_m.gz_wok g -> 8 <= gz_want g.
   
  Hypothesis HBZ : 48 <= Dz /\ 0 <= Dc /\ Dc + 48 <= Dz /\ 0 <= Di /\ Di + 48 <= Dz /\ 0 <= Tc /\ 0 <= Ti /\ Ti <= Tz
                   /\ 7 + Tc <= Tz.
  Hypothesis HBz : 0 <= Dz /\ Dz + 32 <= GzCloseS.GZCLOSE_STACK_S /\ 0 <= Tz /\ Tz <= GzCloseM.GZCLOSE_TICKS_S.
  Hypothesis HBc : 0 <= Dc /\ Dc + 32 <= GzCloseS.GZCLOSE_STACK_S /\ 0 <= Dcb /\ Dcb + 32 <= GzCloseS.GZCLOSE_STACK_S
                   /\ 0 <= Tc /\ 0 <= Tcb /\ 7 + Tc <= GzCloseM.GZCLOSE_TICKS_S /\ 8 + Tcb <= GzCloseM.GZCLOSE_TICKS_S.

   
  Lemma gzw_tail_inst : GzcwTailStmtP_d4.gzw_tail_stmt 0.
  Proof.
    exact (@GzcwTailP_d1.gzw_tail rc RMalloc_iface.RFREE_STACK (48 + RMalloc_iface.RFREE_STACK) 0
             ltac:(unfold GzCloseS.GZCLOSE_STACK_S, RMalloc_iface.RFREE_STACK; lia)
             ltac:(unfold GzCloseS.GZCLOSE_STACK_S, RMalloc_iface.RFREE_STACK; lia)
             GzFreeCalleeP.free_spec_zSP
             (GzErrNullAtP.gz_error_null_spec_zSP_at0 (48 + RMalloc_iface.RFREE_STACK) (Z.le_refl _))
             HCLOSE 16384 ltac:(unfold GzCloseS.GZCLOSE_STACK_S; lia)
             (GzDEndP.dend_gz_spec_zSP 16384 ltac:(unfold ZdEndWalk1ZP.DE_STACK_P; lia))).
  Qed.

  Theorem gzclose_w_inst_d1 :
    @GzCloseS.gzclose_w_spec_s_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B AddrPS.f_gzclose_w
      GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
      GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_bmap GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof.
    eapply GzCloseWWalkP_d4.gzclose_w_walk_d4 with (Tg := 0) (Dc := Dc) (Tc := Tc) (Dcb := Dcb) (Tcb := Tcb) (Dz := Dz)
      (Tz := Tz).
    all: first
      [ exact gzw_tail_inst
      | exact (GzZrTopC.gz_zero_at_c Dz Tz Dc Tc Di Ti HCOMP HINIT F2G8 WANT8 HBZ)
      | exact HCOMP | exact HCOMPB
      | exact GzWriteResS.gz_zero_m_res | exact GzWriteResS.gz_comp_m_res
      | exact HBz | exact HBc
      | (unfold GzCloseM.GZCLOSE_TICKS_S; lia) ].
  Qed.

   
  Theorem gzclose_top_d2 :
    @GzCloseS.gzclose_spec_s_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B AddrPS.f_gzclose GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof.
    exact (GzCloseDispP_d1.gzclose_disp_d1 (GzCloseRInstP_d1.gzclose_r_inst_d1 HCLOSE) gzclose_w_inst_d1).
  Qed.
End GzCloseWInst.
