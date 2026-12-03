(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuel StrError GzErrorS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadInputsA GzipReadAvailableA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA AddrAS GzReadSA GzRepsCA GzStateA GzWriteSA GzCallA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA ShadowKitA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSourceA GzipReadTransferA GzipReadFrameA GzRdOpsNrPfA
  GzipGetcRangeA GzipGetcBufferA.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module P := GzStateP.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation image := psegsAS.
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation heap := (H.AHEAP AI).
Local Notation buffer := (GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).

Section Model.
Context {rc:runConstT}.
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSA.atraces_okA
    (fun l => H.aresv_ok l resv) depth ticks).

Definition returned st d (R:footprint) m lib p g dest len lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc :=
  fun (result:(list Z*gzst)*DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (st':ModelA.PStateA) (R':footprint) (ms:machine_state)=>let '(res,d'):=result in
      res=(GzipBufferedRead.bytes g len,GzipBufferedRead.consumed g len) /\ d'=d /\ st'=st /\ R'=R /\
      exists i0 i1 i2 x1 x2 x3 x4 x5 x6 x7 i3 i4 i5 i6 mf,
      ms=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz len) x1 x2 x3 x4 x5 x6 x7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6) fr (ret_pc ra) fc None mf (seg_rom image) /\
      handle mf d' lib p (snd res) /\ GzReadSA.buf_bytesA dest (fst res) mf /\
      munch [(dest,dest+len);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+4);(p+8,p+24)] m mf /\
      wmono image m mf /\ mem_inv image mf /\ stk image mf lo (bv_unsigned sp).

Lemma native L R m st d lb lib fk lo B p g dest n
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let len:=Z.of_nat n in
  4368<=depth -> pre L R m st d lb lib fk ra sp tp fc lo B -> bv_unsigned a0=p ->
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<len<=gz_have g ->
  buffer p g dest len m (bmapA (DState.d_blocks d) lib) tp ->
  (forall x,dest<=x<dest+len -> x<bv_unsigned sp-depth \/ bv_unsigned sp<=x) ->
  rng R dest len -> Callee6a.asan_win m dest len -> CalleeF6a.win_shad_rng R dest len ->
  evtF image R
    (returned st d R m lib p g dest len lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc
       ((GzipBufferedRead.bytes g len,GzipBufferedRead.consumed g len),d) st R)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz dest) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom image)).
Proof.
  unfold returned. cbv zeta. intros deep orig file hand read_mode skip take dst frame rdst win wrng.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read_mode)) as rh.
  destruct (GzipReadInputsA.prepare resv depth ticks L R m st d lb lib fk ra sp tp fc lo B a0 p g dest n
      deep orig file hand read_mode skip take dst frame rdst win wrng) as
    (cursor & junk & entry & copy & separated & source_below & have & pointer & position & err & err_bound & bounded).
  eapply evtF_mono.
  - eapply GzipReadAvailableA.read with (lo:=lo) (p:=p) (cursor:=cursor) (err:=gz_err g) (pos:=gz_pos g)
       (have:=gz_have g) (bytes:=P.zbytes (GzipBufferedRead.bytes g (Z.of_nat n))) (junk:=junk);
       first [eassumption|left;exact source_below|lia].
  - intros ms (i0 & i1 & i2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & i3 & i4 & i5 & i6 & mf & -> &
                data & remaining & advanced & offset & changed & writable & valid & stack).
    do 4 (split;[reflexivity|]). exists i0,i1,i2,x1,x2,x3,x4,x5,x6,x7,i3,i4,i5,i6,mf.
    split;[reflexivity|]. split.
    + eapply GzipGetcRangeA.pending_at with (addr:=cursor);try eassumption.
      eapply GzipReadInputsA.unchanged with (n:=Z.of_nat n) (dest:=dest);[exact deep|exact orig|exact hand|lia|exact dst|exact changed].
    + split;[|exact (conj changed (conj writable (conj valid stack)))].
      unfold GzReadSA.buf_bytesA. cbn [fst]. replace (length (GzipBufferedRead.bytes g (Z.of_nat n))) with n.
      * exact data.
      * pose proof (GzipBufferedRead.bytes_length _ _ rh take). lia.
Qed.

Theorem read L R m st d lb lib fk lo B p g dest n fuel skip_fuel fetch_fuel inflate_fuel
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let len:=Z.of_nat n in
  4368<=depth -> pre L R m st d lb lib fk ra sp tp fc lo B -> bv_unsigned a0=p ->
  handle m d lib p g -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<len<=gz_have g ->
  buffer p g dest len m (bmapA (DState.d_blocks d) lib) tp ->
  (forall x,dest<=x<dest+len -> x<bv_unsigned sp-depth \/ bv_unsigned sp<=x) ->
  rng R dest len -> Callee6a.asan_win m dest len -> CalleeF6a.win_shad_rng R dest len ->
  ImplA.implMDA R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (fun hk=>GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
        (@GzReadFuel.rd_decomp StrError.strerror_m inflate_fuel) hk (S fuel) skip_fuel fetch_fuel len g) d) st
    (returned st d R m lib p g dest len lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz dest) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom image)).
Proof.
  cbv zeta. intros deep orig file hand read_mode skip take dst frame rdst win wrng.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) read_mode)) as rh.
  pose proof rh as (_ & _ & _ & _ & size & _ & _ & _ & _ & _ & _ & _ & _ & _ & maxsz & _).
  specialize (size ltac:(lia)).
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _
      (GzipBufferedRead.bytes g (Z.of_nat n),GzipBufferedRead.consumed g (Z.of_nat n)) d st).
  { eapply GzipBufferedRead.read;[exact rh|exact skip|exact take|lia]. }
  eapply native; eassumption.
Qed.
End Model.
