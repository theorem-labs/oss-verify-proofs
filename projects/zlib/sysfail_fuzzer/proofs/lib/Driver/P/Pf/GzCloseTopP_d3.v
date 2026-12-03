(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzCloseS GzCallConcP GzRepsC GzZrC0b GzZrC0d F_tramp_sys_close.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCompAt5P GzCloseWInstP_d1.
Import ListNotations.
Open Scope Z_scope.

Section GzCloseTop3.
  Context {rc : runConstT}.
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

  Theorem gzclose_top_d3 :
    @GzCloseS.gzclose_spec_s_stmt rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B AddrPS.f_gzclose GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_bmap
      GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC.
  Proof.
    exact (@GzCloseWInstP_d1.gzclose_top_d2 rc F_tramp_sys_close.tramp_sys_close_spec Dc Tc Dcb Tcb Di Ti Dz Tz
             HCOMP HCOMPB HINIT F2G8 WANT8 HBZ HBz HBc).
  Qed.
End GzCloseTop3.
