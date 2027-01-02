(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM GzReadFuelSPf GzipReadFileModel GzipReadFileEofModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzRepsCA GzWriteSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLiftA GzipReadFileHandleA GzipReadFilePostA
  GzipReadFileReturnA GzipReadFileRequestA GzipReadFileFrameA GzipGetcReadTraceA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
Import ListNotations. Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtFileA GzipReadFileSelectedA GzipReadFileErrorLiftA
  GzipReadFileFailureEntryA GzipReadFileErrorContextA GzipReadFileReportA GzipReadFileFailureA GzipReadFrameA GzipReadFileEntryA GzipReadFileReportedReturnA.
Module Model := GzipReadFileErrorModel.
Module C := GzCallInstSA.
Module Request := GzipReadFileRequestA.
Module File := GzipReadFileModel.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.

Theorem reported {rc:runConstT} resv D g n : 33040<=D -> 0<n<=32768 -> GzipReadAtFileA.direct g n ->
  Request.on_pinned resv D g n (GzipReadFileSelectedA.reported_state g n).
Proof.
  intros depth width (skip & have & again & eof & how & large) p addr count extent f sf fuel sfuel L R d selected
    st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 fr fc lo B runtime (file & -> & ->) pre rep owned (rh & wq & ui & _ & wb & copy & _ & bnd & _)
    (f2 & wf & erange) (([junk dst] & _) & _ & _ & _ & _) away client.
  unfold GzipReadFileSelectedA.reported_state,Request.result in selected.
  destruct (GzLoadKitP.load_run (S (Z.to_nat n)) (gz_fd g) n [] (DslZlibS.zt_sys (DState.d_t d)) 0)
    as [[[r bytes] sy] err] eqn:trace. destruct selected as (negative & reports).
  assert (direct:File.direct g n) by (unfold File.direct;tauto).
  destruct f as [|f].
  { exfalso. assert (0<Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia). lia. }
  set (flag:=Model.flagged g err).
  assert (mode:gz_mode g=GZ_READ) by exact (proj1 rh).
  assert (flagmode:gz_mode flag=GZ_READ) by (unfold flag,Model.flagged;destruct (err=?SysState.EAGAIN);exact mode).
  eapply (GzipReadFileErrorLiftA.read resv R _ _ f sf (S f) n g r bytes sy err d st);try eassumption.
  pose proof pre as [(heap & relation & _ & _ & upper & sys & _ & _ & floor & _) (thread & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  subst tp. set (thread:=wz C.gzc_RATPA).
  set (top:=bv_unsigned sp).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. fold top in upper,room,cap.
  pose proof (GzipReadAtFileA.entry_handle m d lb lib p g (conj (conj rep rh) (conj wq (conj ui copy))) owned wb) as hand.
  eapply evtF_mono.
  { eapply (GzipReadFileFailureEntryA.read resv D ticks L R m st d lb lib fk lo B p g n
      ra sp gp thread t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk
      r bytes sy err);first [eassumption|lia]. }
  intros ms (i0 & i1 & i2 & y1 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & j0 & -> & ready & pin & cell
     & prefix & (suffix & tail) & sys' & errno' & writes & mono & erange' & above & short).
  set (got:=Z.of_nat (length bytes)) in *.
  assert (decision:GzipReadFileFailureA.reports err got=true).
  { unfold GzipReadFileFailureA.reports. destruct reports as [no_again|empty].
    - change (err<>11) in no_again. rewrite (proj2 (Z.eqb_neq err 11) no_again);reflexivity.
    - unfold got. rewrite empty,Z.eqb_refl,Bool.orb_true_r;reflexivity. }
  rewrite decision. set (site:=wz (AddrAS.f_gz_read+1572)).
  pose proof (GzipReadFileErrorContextA.prepare resv D L R m mf st d lb lib fk ra sp thread fc lo B p g n sy err
    (GzipReadFileEntryA.grd_spill3A j0 p (C.gzc_errno_addrA thread) ++ GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) site
     ltac:(lia) width mode again eq_refl eq_refl pre runtime hand ready cell sys' errno' writes mono)
    as (first_post & parent & nested & pin' & flagged_handle).
  fold flag in flagged_handle. fold top in ready,short.
  assert (p_range:0<p<2^64).
  { assert (ar:0<=bv_unsigned a0<2^64) by exact (bv_unsigned_in_range 64 a0). assert (0<AddrAS.img_hi) by (apply Z.ltb_lt;reflexivity). lia. }
  pose proof (@ATOP_lo rc) as atop. change (ATOP_MIN<=ATOP) in atop.
  assert (stack_range:272<=top<2^64) by (assert (sr:0<=bv_unsigned sp<2^64) by exact (bv_unsigned_in_range 64 sp);unfold top in *;unfold ATOP_MIN in atop;lia).
  eapply (GzipReadFileReportA.run_return resv D L R mf st (GzipReadFileFrameA.state d sy err) lb lib fk top gp
    (wz n) (wz io) (wz n) (wz n) (wz 0) (wz got) i0 i1 i2 y1 _ _ y4 y5 y6 y7 i3 i4 i5 i6 fr fc lo B p g);
    try first [exact nested|exact pin'|exact flagged_handle|exact flagmode|exact p_range|exact stack_range|change (GzStackDepthsSA.GZERROR_STACK_SA<=D-272);unfold GzStackDepthsSA.GZERROR_STACK_SA;lia|change (-2^31<=err<2^31);lia|lia].

  intros h dx sx Rx fx fc' mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 out fresh shape.
  destruct out as (fx' & fc_out & _ & k0 & k1 & k2 & z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & k3 & k4 & k5 & k6
    & final & lib' & same & post & blocks & listed & rep' & owned'' & _).
  pose proof (f_equal ms_mem same) as mem_eq. pose proof (f_equal ms_fcsr same) as fc_eq.
  change (mx=final) in mem_eq. change (fc'=fc_out) in fc_eq. subst final fc_out.
  eapply (GzipReadFileReportedReturnA.run resv D L R m st d lb lib fk p g n lo B ra sp gp thread
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc sy err mf j0 bytes sx dx Rx mx lib' h fx fc'
    u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6);first [eassumption|eexists;exact tail|unfold GzStackDepthsSA.GZERROR_STACK_SA;lia].
Qed.
