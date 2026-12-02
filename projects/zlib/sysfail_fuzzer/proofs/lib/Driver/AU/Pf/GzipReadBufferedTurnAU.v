(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Walk Arr Frame Tac RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzRepsCAU GzReadSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcCallerAU GzipGetcRangeAU GzipBulkReadFrameAU GzipReadBufferedTransferAU GzipReadBufferedCopyAU GzipReadBufferedFinishAU GzipReadBufferedInputsAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module W:=GzipReadBufferedTransferAU. Module F:=GzipBulkReadFrameAU. Module Copy:=GzipReadBufferedCopyAU.
Module Fin:=GzipReadBufferedFinishAU. Module Inp:=GzipReadBufferedInputsAU. Module Buf:=GzipBufferedRead.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation pc off:=(wz (AddrAUS.f_gz_read+off)).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation buffer := (GzReadSAU.buf_preA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).
Definition writes p top dest n:list (Z*Z):=[(dest,dest+n);(top-4336,top-240);(p,p+4);(p+8,p+24)].

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk ra sp gp tp fc lo B p g dest got remain n
  link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr :
  let top:=bv_unsigned sp in let q:=top-240 in let k:=Z.of_nat n in let bytes:=Buf.bytes g k in
  4336<=D -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> 0<p ->
  handle m d lib p g -> gz_mode g=GZ_READ -> 0<k<=gz_have g -> k<=remain<=32768 ->
  -2^63<=gz_pos g -> gz_pos g+k<2^63 -> 0<dest ->
  buffer p g dest k m (bmapA (DState.d_blocks d) lib) tp -> (forall x,dest<=x<dest+k -> x<top-D \/ top<=x) ->
  rng R dest k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m dest k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng R dest k ->
  rw_cells image m (q+132) [C4 (wz k)] -> stk image m lo q ->
  evtF image R (fun ms=>exists i0 i1 i2 b3 b4 b5 b6 b7 i3 i4 i5 i6 mf,
    ms=MS (F.registers W.link (wz q) gp tp i0 i1 i2 p (got+k) (remain-k) (wz (W.status (gz_err g))) (wz (dest+k)) (wz k)
      b3 b4 b5 b6 b7 (wz (shadow_of (p+8))) (wz (W.destination dest remain k)) i3 i4 i5 i6)
      fr (pc (W.next remain k (gz_err g))) fc None mf (seg_rom image) /\
    handle mf d lib p (Buf.consumed g k) /\ GzReadSAU.buf_bytesA dest bytes mf /\
    munch (writes p top dest k) m mf /\ wmono image m mf /\ mem_inv image mf /\ stk image mf lo q)
    (MS (F.registers link (wz q) gp tp t0 t1 t2 p got remain a0 a1 a2 a3 a4 a5 a6 a7 temp (wz dest)
      t3 t4 t5 t6) fr (pc 420) fc None m (seg_rom image)).
Proof.
  intros top q k bytes depth pre0 pp hand mode amount width minimum maximum dst buf apart rng win sh old stack.
  destruct (Inp.prepare resv D T L R m st d lb lib fk ra sp tp fc lo B p g dest n depth pre0 pp hand mode amount buf apart rng win sh)
    as (cursor & junk & copy & sep & block & fp & floor & geo & cover & hv & ptr & pos & er & signed & have32).
  fold top q k bytes in copy,sep,pos,geo,cover,ptr. eapply evtF_cut.
  - exact (W.start p dest cursor got remain k top lo R m link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc
      ltac:(lia) block fp ptr old geo cover).
  - intros ms ->. eapply evtF_cut.
    + apply (Copy.copied R m p got remain dest cursor top lo n (GzStateP.zbytes bytes) junk gp tp t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc);
        first [exact geo|exact cover|exact block|exact stack|exact copy|exact sep|lia|idtac].
      destruct (proj1 pre0) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & valid & _);exact valid.
    + intros ms (i0 & i1 & i2 & u1 & u2 & u3 & u4 & u5 & u6 & u7 & i3 & i4 & i5 & i6 & mid & -> & data & stored & wm1 & mi & st1 & block1 & kept).
      pose proof sep as (app & cur & cap & disjoint & hs & ds & csafe & hsafe & high).
      assert (dc:dest+k<2^64) by (unfold amem_rng,HIGHMEM_LO,SHB in app;lia).
      eapply evtF_mono.
      * eapply (Fin.finish p dest cursor (gz_have g) (gz_pos g) (gz_err g) got remain k top lo R mid W.link gp tp i0 i1 i2
          (wz dest) u1 u2 u3 u4 u5 u6 u7 i3 i4 i5 i6 fr fc);try eassumption.
        all: eapply kept;[cbn [cells_size csize];fold q;unfold q;lia|eassumption].
      * intros ms (v3 & v4 & v5 & v6 & mf & -> & hv1 & cur1 & ps1 & changed & wm2 & valid & free).
        exists i0,i1,i2,v3,v4,v5,v6,u7,i3,i4,i5,i6,mf. split;[reflexivity|].
        assert (whole:munch (writes p top dest k) m mf).
        { eapply munch_trans; eapply munch_weaken;[|exact stored| |exact changed];intros x out;
            unfold writes,Copy.writes,Fin.writes in *;cbn [outside fst snd] in *;unfold q,top in *;intuition lia. }
        pose proof (wmono_trans _ _ _ _ wm1 wm2) as wm.
        split.
        -- eapply (GzipGetcRangeAU.pending_at m d lib p g cursor k mf);[exact hand|exact mode|exact amount|exact ptr|exact wm| |exact hv1|exact cur1|exact ps1].
           eapply (Inp.unchanged resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g dest k depth pre0 hand ltac:(lia) buf).
           eapply munch_weaken;[|exact whole]. intros x out;unfold writes;cbn [outside fst snd] in *;unfold top in *;intuition lia.
        -- split;[|exact (conj whole (conj wm (conj valid free)))].
           pose proof (Buf.bytes_length g k (proj1 ((proj1 (proj2 (proj1 hand))) mode)) amount) as length_ok.
           unfold GzReadSAU.buf_bytesA. replace (length bytes) with n by (unfold bytes,k in *;lia).
           eapply rw_cells_transport;[exact data|exact changed|exact wm2|].
           unfold Fin.writes;cbn [disjoint_from fst snd cells_size csize];rewrite Nat.add_0_r;fold k;intuition lia.
Qed.

Lemma saved p top dest k m mf a cs :
  munch (writes p top dest k) m mf -> wmono image m mf -> p+248<=top-240 ->
  (dest+k<=top-240 \/ top<=dest) -> top-240<=a -> a+Z.of_nat (cells_size cs)<=top ->
  rw_cells image m a cs -> rw_cells image mf a cs.
Proof.
  intros changes mono handle dst low high local. eapply rw_cells_transport;[exact local|exact changes|exact mono|].
  unfold writes;cbn [disjoint_from fst snd];intuition lia.
Qed.
