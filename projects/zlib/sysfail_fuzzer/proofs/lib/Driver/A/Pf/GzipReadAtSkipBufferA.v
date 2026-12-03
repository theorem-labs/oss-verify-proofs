(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead GzipReadAtSkipBufferModel GzReadM GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallA GzCallInstSA GzRepsCA GzWriteSA GzStateA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadStaticCallA GzipReadAtEofA GzipGetcReadTraceA
  BufferSourceA GzHeapWriteA GzipReadBufferPostA
  GzipReadAtSkipBufferFrameA GzipReadAtSkipBufferCopyA GzipReadSkipFileEntryA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Module M := GzipReadAtSkipBufferModel.
Module Frame := GzipReadAtSkipBufferFrameA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation tick := GzReadPW2.GZREAD_TICKS_W.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Theorem at_handle {rc:runConstT} resv D g n :
  4368<=D -> 0<n<=32768 -> 0<gz_skip g -> gz_skip g+n<=gz_have g -> GzipReadStaticCallA.at_handle resv D g n.
Proof.
  intros depth width pending enough p address word size f sf fuel skips L R d st lb lib fk m ra sp gp tp
    t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    (file & -> & ->) pre rep owned (rh & wq & ui & msg & wb & copy & _) state (buffer & _) frame client.
  assert (positive:(0<GzReadM.GZ_RD_FUEL)%nat) by (assert (0<Z.of_nat GzReadM.GZ_RD_FUEL) by (rewrite GzReadFuelSPf.GZ_RD_FUEL_Z;lia);lia).
  pose proof (GzipReadAtEofA.skip_fuel_positive g) as sfpos.
  destruct f as [|f];[lia|]. destruct sf as [|sf];[lia|].
  set (shift:=M.skipped g). set (out:=GzipBufferedRead.bytes shift n). set (result:=GzipBufferedRead.consumed shift n).
  apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (out,result) d st).
  { cbn [fst snd]. apply M.read;first [exact rh|lia]. }
  set (lm:=bmapA (DState.d_blocks d) lib) in *.
  assert (owned':gz_in_heapA lm g lib).
  { destruct owned as (uniq & listed & ids). split;[exact uniq|]. split;[|exact ids].
    intros id inside;destruct (listed id inside) as (k & hit & _);exists k;split;[exact hit|eapply bmapA_In;exact hit]. }
  assert (hand:handle m d lib p g).
  { eapply (GzipGetcReadTraceA.returned_handle d lib m p [] g);[exact (conj (conj rep rh) (conj wq (conj ui copy)))|exact owned'|exact wb]. }
  pose proof (proj1 rh) as mode.
  destruct buffer as ((junk & original_data) & original_shadow & separate).
  eapply (GzipReadSkipFileEntryA.enter resv D tick L R m st d lb lib fk lo B p g n ra sp gp tp t0 t1 t2 s0 s1 a0
    a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc junk);
    first [exact depth|exact width|exact mode|exact file|exact pre|exact hand|exact original_data|solve [lia]|idtac].
  intros r2 r4 r9 b0 b1 b2 b3 b4 b5 j0 j8 j56 mid midpre newhand ready dstcell firstpost.
  assert (take:0<n<=gz_have shift) by (change (0<n<=gz_have g-gz_skip g);lia).
  pose proof midpre as [(hp & map & ids & aux & cap & sys & errno & sched & floor' & mi & runtime & glob & stack_shade & wr & fp & ef)
                     (thread & _ & _ & frm & B47 & _ & _ & _ & _ & _ & all_ids & _)].
  pose proof fp as (_ & _ & img & ash). destruct (BufferSourceA.image_geometry false R mid n ltac:(change (0<n<=32769);lia)
    img ash glob) as (clean & _). change (shz psegsAS mid io n) in clean.
  assert (dst':GzReadSA.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA p shift io n mid lm tp).
  { split;[now exists junk|]. split;[intros pos;split;[exact clean|exact (proj2 (original_shadow pos))]|exact separate]. }
  pose proof (GzipReadAtSkipBufferCopyA.from_loop resv D tick L R mid st d lb lib fk lo B p shift (Z.to_nat n)
    ra sp gp tp t0 t1 t2 s0 s1 a0 b0 b1 b2 b3 b4 b5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    fr fc r2 r4 r9 j0 j8 j56) as run.
  cbv zeta in run;rewrite Z2Nat.id in run by lia.
  specialize (run depth midpre file newhand mode eq_refl take ltac:(lia) dst' (fun x hit=>proj1 (frame x hit)) ready).
  eapply evtF_mono;[exact run|].
  intros ms (_ & _ & _ & _ & i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & -> &
    updated & data & writes & mono & final_ok & final_stack).
  pose proof (M.invariant g rh ltac:(lia)) as rh'. pose proof (GzipBufferedRead.bytes_length shift n rh' take) as length_out.
  exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc,mf,lib. split;[cbn [fst];unfold out;rewrite length_out;reflexivity|]. split.
  - eapply Frame.compose;[exact firstpost|]. subst tp.
    eapply (GzipReadBufferPostA.for_call D L R mid mf st d lb lib fk sp fc lo B p shift n 4368);try solve [assumption|lia].
    + unfold GzHeapWriteA.call_pre. repeat first [assumption|exact (proj1 runtime)|split].
    + destruct runtime as [_ [_ [ptr _]]];exact ptr.
  - split;[intros bid e b _ _ hit;eapply bmapA_In;exact hit|]. split;[exact (proj2 updated)|].
    split;[intros bid e hit;left;exact hit|]. pose proof (proj1 (proj2 (proj1 updated)) mode) as (rh2 & wq2 & ui2 & wb2 & cp2).
    split;[exact (conj (conj (proj1 (proj1 updated)) rh2) (conj wq2 (conj ui2 cp2)))|].
    split;[exact data|]. split;[intros bid _ _;reflexivity|]. split;[|cbn [fst];unfold out;lia].
    exists (List.map (Z_to_bv 8) out). unfold GzReadSA.buf_bytesA in data. unfold out.
    replace (Z.to_nat n) with (length (GzipBufferedRead.bytes shift n)) by lia;exact data.
Qed.
