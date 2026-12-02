(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Cells Walk Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzRepsCAU GzWriteSAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipReadLoopHeadAU GzipReadBufferedTransferAU
  GzipReadBufferLoopEndAU GzipReadBufferLoopFrameAU GzipGetcCallerAU GzipBulkReadFrameAU GzRdOpsNrLeafPfAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipBulkReadFrameAU. Module W:=GzipReadBufferedTransferAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation pc n:=(wz (AddrAUS.f_gz_read+n)).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation regs:=F.registers.
Definition result g:=if gz_eof g=?0 then g else gz_set_past 1 g.

Lemma return_from {rc:runConstT} resv D T L R m st d lb lib fk ra sp gp tp fc lo B p g got remain temp dest link
  t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr :
  let top:=bv_unsigned sp in let q:=top-240 in
  let saved:=GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  4368<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g -> gz_mode g=GZ_READ ->
  gz_blkA m p -> gz_fpA R p -> GzRdOpsNrLeafPfAU.nrl_geoA 240 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 240 top ->
  F.locals q p m -> rw_cells img m (q+136) saved -> mem_inv img m -> stk img m lo q ->
  evtF img R (fun ms=>exists b1 mf,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz got) b1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (ret_pc ra) fc None mf (seg_rom img) /\ hand mf d lib p (result g) /\
      munch [(p+92,p+96)] m mf /\ wmono img m mf /\ mem_inv img mf /\ stk img mf lo top)
    (MS (regs link (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp dest t3 t4 t5 t6)
      fr (pc 1064) fc None m (seg_rom img)).
Proof.
  intros top q saved deep parent held mode block hfp geo cover locals framed valid stack.
  destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g deep parent held)
    as (low & extent & floor & top_lo & _).
  destruct (GzipReadBufferLoopEndAU.fields m _ p g (proj1 (proj1 held)) mode) as (_ & eof & past & _ & _ & _ & signed & _).
  eapply evtF_cut.
  - exact (GzipReadLoopHeadAU.past p got remain (gz_eof g) (gz_past g) top lo R m link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
      temp dest t3 t4 t5 t6 fr fc signed ltac:(lia) block hfp locals geo cover valid stack eof past).
  - intros ms (b0 & b1 & mf & -> & field & changed & mono & final & lower).
    assert (saved1:rw_cells img mf (q+136) saved).
    { eapply rw_cells_transport;[exact framed|exact changed|exact mono|]. cbn [disjoint_from];split;[right|exact I]. unfold q,top in *;lia. }
    pose proof (GzipReadBufferLoopEndAU.restore_past (gz_eof g=?0) resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g
      deep parent held mode changed mono field) as represented.
    assert (whole:stk img mf lo top).
    { pose proof parent as [(_ & _ & _ & _ & _ & sys & _) _].
      destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & original & _).
      eapply stk_transport_disjoint;[exact original|exact changed|exact mono|]. cbn [disjoint_from];split;[right;lia|exact I]. }
    eapply evtF_mono.
    + exact (W.restore p got remain temp dest top lo R mf link ra gp tp t0 t1 t2 b0 b1 a2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 fr fc geo cover saved1).
    + intros last ->. unfold top;rewrite Z_to_bv_bv_unsigned. exists b1,mf;repeat first [solve [assumption|reflexivity]|split].
Qed.
