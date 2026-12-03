(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells Frame FP ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzWriteSAU GzRepsCAU GzReadSAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsRefillWalkAU GzipGetsBufferedReturnAU
  GzipGetsFetchedScanAU GzipGetcCallerAU
  GzipGetsBufferedEntryAU GzipReadFrameAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Ret := GzipGetsBufferedReturnAU.
Module G := GzipBufferedGets.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAUS.f_gzgets+off)).
Local Notation io := AddrAUS.d_sc_io.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).

Theorem run_with {rc:runConstT} code observed resv D T L R m st d lb lib fk p g len prior lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (known:GzipGetsFetchedScanAU.cursor_at observed m p) :
  let top:=bv_unsigned sp in let off:=count prior in let left:=len-off-1 in let bytes:=G.line (G.chunk g left) in
  4368<=D -> GzipGetcCallerAU.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<gz_have g -> off+1<len<=32768 ->
  (left<=gz_have g \/ In 10 (G.chunk g left)) ->
  GzReadSAU.buf_bytesA io prior m -> rw_cells psegsAUS m io [CB 32769 old] ->
  rw_cells psegsAUS m (top-144) (GzipGetsBufferedEntryAU.slots junk p len 3++
    GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  evtF psegsAUS R (Ret.returned_at m d lib p g prior bytes old lo top ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (GzipGetsFetchedScanAU.start_with code observed p top g left (io+off) gp tp r6 r7 r8 r10
      t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top off left bytes deep orig hand mode skip have width stops before array saved.
  assert (positive:0<=off) by (unfold off;lia).
  pose proof orig as [(_ & _ & _ & _ & _ & sys & _ & _ & floor & _) _].
  destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & space). fold top in space.
  change (ATOP+4096<=lo) in floor. pose proof (@ATOP_lo rc).
  assert (image:io+32769<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  eapply evtF_cut.
  - exact (GzipGetsFetchedScanAU.run_with code observed resv D T L R m st d lb lib fk p g (len-off) (io+off) lo B ra sp gp tp
      r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc known deep orig hand mode have ltac:(lia)).
  - intros ms (cursor & mx & u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 &
      -> & cursor_lo & cursor_hi & ptr' & pre & hx & scanned & wm & good & free).
    assert (array':rw_cells psegsAUS mx io [CB 32769 old]).
    { eapply rw_cells_transport;[exact array|exact scanned|exact wm|].
      change (disjoint_from [(top-2352,top-144)] io 32769). cbn [disjoint_from];lia || intuition lia. }
    assert (prior':GzReadSAU.buf_bytesA io prior mx).
    { unfold GzReadSAU.buf_bytesA in *. eapply rw_cells_transport;[exact before|exact scanned|exact wm|].
      cbn [cells_size csize];rewrite Nat.add_0_r;fold off;cbn [disjoint_from];intuition lia. }
    assert (frame':rw_cells psegsAUS mx (top-144) (GzipGetsBufferedEntryAU.slots junk p len 3++
      GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
    { eapply rw_cells_transport;[exact saved|exact scanned|exact wm|]. cbn [disjoint_from];intuition lia. }
    unfold GzipGetsBufferedEntryAU.slots in frame'.
    eapply evtF_mono.
    + exact (Ret.from_call resv D T L R mx st d lb lib fk p g len cursor prior lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        junk old (pc 476) r6 r7 u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 fr fc deep pre hx mode have width stops
        cursor_lo cursor_hi ptr' prior' array' frame').
    + intros ms (v0 & v1 & v2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & v3 & v4 & v5 & v6 & final &
          state & hf & output & whole & copied & wm' & inv' & restored).
      exists v0,v1,v2,y1,y2,y3,y4,y5,y6,y7,v3,v4,v5,v6,final. do 4 (split;[assumption|]). split.
      * eapply munch_trans;[eapply munch_weaken;[|exact scanned]|exact copied].
        intros a out;cbn [outside] in *;intuition lia.
      * exact (conj (wmono_trans _ _ _ _ wm wm') (conj inv' restored)).
Qed.

Definition run_from {rc:runConstT} := @run_with rc (wz 0).

Definition run_at {rc:runConstT} resv D T L R m st d lb lib fk p g len prior lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  @run_from rc None resv D T L R m st d lb lib fk p g len prior lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc I.
