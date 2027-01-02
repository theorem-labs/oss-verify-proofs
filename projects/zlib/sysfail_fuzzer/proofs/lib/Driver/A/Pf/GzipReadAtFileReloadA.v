(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuelSPf GzipReadFileModel
  GzipReadFileRetryModel GzipReadFileReloadModel GzipReadFileEofModel SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLiftA GzipReadAtFileA GzipReadFileRequestA GzipReadFileFrameA
  GzipReadFilePartialEntryA GzipReadFileRetryReturnA GzipReadFileReloadPostA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadFileReloadModel.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ticks := GzReadPW2.GZREAD_TICKS_W.

Theorem reloaded {rc:runConstT} resv D g n : 4416<=D -> 0<n<=32768 -> GzipReadAtFileA.direct g n ->
  GzipReadFileRequestA.on_pinned resv D g n (Model.selected g n).
Proof.
  intros depth width (skip & empty & again & eof & how & large) p addr count extent f sf fuel sfuel L R d selected
    st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    runtime (file & -> & ->) pre rep owned (rh & wq & ui & _ & wb & copy & _ & bnd & _) (_ & wf & _)
    (([junk dst] & _) & _ & _ & _ & _) away client.
  destruct (Model.load g n (DslZlibS.zt_sys (DState.d_t d))) as [[[r1 prior] sy1] e1] eqn:first.
  set (offset:=Z.of_nat (length prior)). set (len:=n-offset).
  destruct (Model.load g len sy1) as [[[r2 bytes] sy2] err] eqn:second.
  destruct (proj1 (Model.selected_runs g n d r1 prior sy1 e1 r2 bytes sy2 err first second) selected)
    as (failed & -> & nonempty & direct2 & nonnegative & avail).
  set (g1:=GzipReadFileRetryModel.resumed g prior).
  set (d1:=GzipReadFileFrameA.state d sy1 SysState.EAGAIN).
  assert (direct:GzipReadFileModel.direct g n) by (unfold GzipReadFileModel.direct;tauto).
  pose proof (proj1 rh) as mode.
  pose proof (GzipReadAtFileA.entry_handle m d lb lib p g (conj (conj rep rh) (conj wq (conj ui copy))) owned wb) as hand.
  eapply GzipReadFileLiftA.lift with (value:=(prior++bytes,Model.returned g1 r2 bytes))(sy:=sy2)(err:=err).
  { apply (Model.read _ _ _ _ _ f sf f n g _ _ _ _ _ _ r1 prior sy1 r2 bytes sy2 err);
      first [assumption|assert (2<=Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia);lia]. }
  eapply evtF_cut;[exact (GzipReadFilePartialEntryA.run resv D L R m st d lb lib fk lo B p g n
    ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk r1 prior sy1
    depth width large mode how skip empty again eof bnd file pre runtime hand dst wf first failed nonempty)|].
  intros ms (k0 & k1 & k2 & b1 & b2 & b4 & b5 & b6 & b7 & k3 & k4 & k5 & k6 & j0 & j8 & j56 & r9 & mx & suffix & -> &
    pre1 & pin1 & hand1 & frame & prefix & tail & post1 & progress).
  fold offset len g1 d1 in pre1,hand1,prefix,tail,post1,progress |- *.
  eapply evtF_mono.
  - exact (GzipReadFileRetryReturnA.run resv D ticks L R mx st d1 lb lib fk lo B p g1 n prior suffix j0 j8 j56
      ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz n) (wz n) r9 (wz (AddrAS.f_gz_read+1308)) gp tp k0 k1 k2
      (wz 0) b1 b2 (wz (shadow_of (GzCallInstSA.gzc_errno_addrA tp))) b4 b5 b6 b7 k3 k4 k5 k6 fr fc r2 bytes sy2 err
      depth ltac:(lia) (proj2 width) direct2 mode how empty eof pre1 pin1 hand1 frame prefix tail second nonnegative avail).
  - intros ms (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & mid & mf & -> &
      data & whole & pos & flags & sys & errno & inv & stack & parent & runtime' & cleared & post2 & writes1 & wm1 & writes2 & wm2).
    pose proof pre1 as [(_ & _ & _ & _ & _ & sys_pre & _) _].
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ sys_pre) as (sys1 & _).
    assert (wf1:SysState.sys_wf sy1) by exact (SysCellsP.sys_cells_wf _ _ _ _ sys1).
    assert (fits:offset+Z.of_nat (length bytes)<=n).
    { destruct (Z.eq_dec r2 0) as [->|positive].
      - pose proof (GzipReadFileEofModel.short_length _ _ len [] _ _ _ _ _ ltac:(cbn;unfold len;lia) wf1 second).
        unfold len in *;lia.
      - pose proof (GzipReadFileModel.full_length (S (Z.to_nat len)) (gz_fd g) len [] sy1 0 r2 bytes sy2 err ltac:(cbn;unfold len;lia) wf1 ltac:(lia) second).
        unfold len in *;lia. }
    destruct (GzipReadFileReloadPostA.finish resv D L R m mx mid mf st d lb lib fk ra sp tp fc lo B p g n prior bytes sy1 r2 sy2 err
      depth fits (proj2 width) bnd mode hand post1 post2 parent runtime' cleared writes2 wm2 inv stack sys errno pos flags)
      as (post & listed & owned' & kept & hpost & map).
    exists u0,u1,u2,y1,y2,y3,y4,y5,y6,y7,u3,u4,u5,u6,fr,fc,mf,lib. split;[reflexivity|].
    split;[exact post|]. split;[exact listed|]. split;[exact owned'|]. split;[exact kept|].
    split;[exact hpost|]. split;[exact data|]. split;[exact map|]. split;[exact whole|].
    cbn [fst]. rewrite length_app,Nat2Z.inj_add. fold offset. lia.
Qed.
