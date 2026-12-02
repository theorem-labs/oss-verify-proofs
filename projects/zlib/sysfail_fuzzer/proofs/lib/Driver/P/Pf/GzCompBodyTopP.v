(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzWrite_m GzDloopFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg GzCallP GzRepsC GzCallConcP GzZrC0 GzCompAtCP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCompWalkP gz_comp_proofP gz_comp_bodyP GzCompDirAtP
  GzCompInstP.
Import ListNotations.
Open Scope Z_scope.

Module G := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_proofP.
Module GB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.gz_comp_bodyP.
Module DA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompDirAtP.
Module CI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompInstP.
Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallConcP.
Module GRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.
Module CW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzCompWalkP.
Module DF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzDloopFuel.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzCompBodyTopP.
  Context {rc : runConstT}.
  Variables D T : Z.
  Hypothesis HD : 16576 <= D.
  Hypothesis HT : 1 <= T.

  Theorem zcomp_body_at5_c_ok : @GzCompAtCP.zcomp_body_at5_c rc D T.
  Proof.
    assert (CDG : 16480 <= D - 96) by lia.
     
    pose proof (@DA.comp_body_dirAtOK rc CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap CC.gzc_sched_rep
                  CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient GRC.gz_defrepC GRC.gz_infrepC
                  CI.inst_rheap_below CI.inst_rheap_frame CI.inst_rauxv_frame CI.inst_sched_frame CI.inst_sched_below
                  CI.inst_rpres_stk CI.inst_rpres_weaken CI.inst_bmap_in CI.inst_prelro_frame CI.inst_tls_below
                  CI.inst_rpres_trans CI.inst_rpres_list CI.inst_rpres_client CI.inst_rclient_above CI.inst_prelro_rpres
                  CI.inst_tls_client CI.inst_rpres_blk CI.inst_heap_apart_xsys CI.inst_rheap_tls CI.inst_rheap_tsys
                  CI.inst_rauxv_tsys CI.inst_rpres_x CI.inst_sched_apart_tsys CI.inst_sched_dstate CI.inst_tsys_below
                  CI.inst_h_write (D - 96) T CDG HT CI.inst_rclient_img) as DOK.
    pose proof (@DA.comp_body_dirAtErr rc CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap CC.gzc_sched_rep
                  CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient GRC.gz_defrepC GRC.gz_infrepC
                  CI.inst_rheap_below CI.inst_rheap_frame CI.inst_rauxv_frame CI.inst_sched_frame CI.inst_sched_below
                  CI.inst_rpres_stk CI.inst_rpres_weaken CI.inst_prelro_frame CI.inst_tls_below
                  CI.inst_rpres_trans CI.inst_rpres_list CI.inst_rpres_client CI.inst_rclient_above CI.inst_prelro_rpres
                  CI.inst_tls_client CI.inst_rpres_blk CI.inst_heap_apart_xsys CI.inst_rheap_disj CI.inst_rheap_tls
                  CI.inst_rheap_tsys CI.inst_rauxv_tsys CI.inst_rpres_x CI.inst_sched_apart_tsys CI.inst_sched_dstate
                  CI.inst_tsys_below CI.inst_h_write CI.inst_h_strerr (D - 96) T CDG HT
                  (fun _ _ => True) 8240 (CI.inst_gzerr_depth (D - 96) CDG) (fun a n _ _ => I) CI.inst_rheap_not_ro
                  CI.inst_bmap_keep CI.inst_bmap_lookup CI.inst_rheap_nodup
                  (CI.inst_h_err (fun _ _ => True) 8240 (Z.le_refl 8240)) CI.inst_rclient_img) as DERR.
     
    assert (FUEL : GB.comp_fuel).
    { intros fl g' ext' H1 H2 H3 H4 H5 H6 H7 H8. exact (DF.comp_fl_endsx_okx fl g' ext' H1 H2 H3 H4 H5 H6 H7 H8). }
     
    pose proof (@GB.comp_body_disp rc CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_rpres CC.gzc_lbl_rel CC.gzc_bmap CC.gzc_sched_rep
                  CC.gzc_sched_fp CC.gzc_rauxv_ok CC.gzc_RATP CC.gzc_prelro0 CC.gzc_rclient GRC.gz_defrepC GRC.gz_infrepC
                  CI.inst_rheap_below CI.inst_fdh CI.inst_fih CI.inst_rheap_frame CI.inst_rauxv_frame CI.inst_sched_frame
                  CI.inst_sched_below CI.inst_rpres_stk CI.inst_rpres_weaken CI.inst_bmap_in CI.inst_prelro_frame
                  CI.inst_tls_below CI.inst_rpres_trans CI.inst_rpres_list CI.inst_rpres_client CI.inst_rclient_above
                  CI.inst_prelro_rpres CI.inst_tls_client CI.inst_rpres_blk CI.inst_heap_apart_xsys CI.inst_rheap_disj
                  CI.inst_rheap_tls CI.inst_rheap_tsys CI.inst_rauxv_tsys CI.inst_rpres_x CI.inst_sched_apart_tsys
                  CI.inst_sched_dstate CI.inst_tsys_below CI.inst_rheap_pos CI.inst_h_write CI.inst_h_strerr
                  (D - 96) T CDG HT (fun _ _ => True) 8240 (CI.inst_gzerr_depth (D - 96) CDG) (fun a n _ _ => I)
                  CI.inst_rheap_not_ro CI.inst_bmap_keep CI.inst_bmap_lookup CI.inst_rheap_nodup
                  (CI.inst_h_err (fun _ _ => True) 8240 (Z.le_refl 8240)) CI.inst_rclient_img
                  CI.inst_h_defl CI.inst_br_dcall_pre CI.inst_br_dupd CI.inst_br_dwin CI.inst_br_stk CI.inst_br_outp
                  CI.inst_h_drst CI.inst_br_drst CI.inst_rheap_gap CI.inst_rheap_img CI.inst_prelro_is CI.inst_rheap_img_s0
                  CI.inst_gz_rclient_mono DOK DERR FUEL) as DISP.
     
    unfold GzCompAtCP.zcomp_body_at5_c.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 f1 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
           t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B HF1 FLR WH SZ INB NS EX0 PRE MU1 WM1 MI1 ST1 FR1.
    assert (F1 : f1 = wz flush) by exact (G.comp_wz_flush f1 flush HF1 (proj1 FLR)).
    subst f1.
    pose proof PRE as ((_ & _ & _ & _ & _ & (_ & _ & LOD & _) & _) & _).
    assert (ROOM : lo <= bv_unsigned sp - 96 - (D - 96)) by lia.
    pose proof (@GB.cpre_shallower rc CC.gzc_SYS_B CC.gzc_RHEAP CC.gzc_lbl_rel CC.gzc_sched_rep CC.gzc_rauxv_ok
                  CC.gzc_RATP CC.gzc_prelro0 (D - 96) T 96 m st d LB LBL ra sp tp fc lo B) as PRE'.
    replace (D - 96 + 96) with D in PRE' by lia.
    specialize (PRE' PRE ltac:(lia)).
    change (Z_to_bv 64 (AddrPS.f_gz_comp + 80)) with (wz CW.COMP_50).
    exact (DISP ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 rx t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r2 r3 r4 r5 r6 r7 r8 r9
             t3 t4 t5 t6 F fc m m1 j st d LB LBL p g flush ext lo B FLR WH SZ INB NS EX0 PRE' ROOM MU1 WM1 MI1 ST1 FR1).
  Qed.
End GzCompBodyTopP.
