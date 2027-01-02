(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzGetsM GzipBufferedGets GzipReadSmallCopyModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzReadSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFrameAU GzipGetsBufferedEntryAU GzipGetsRefillWalkAU
  GzipFetchCallerFrameAU GzipGetcCallerAU
  GzipGetsFetchedLineAU GzipGetsFileEofAU GzipGetsContinueAU GzipGetsBufferedReturnAU
  GzipGetcIdleAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module W := GzipGetsRefillWalkAU.
Module Line := GzipBufferedGets.
Module FC := GzipFetchCallerFrameAU.

Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation back := (wz (AddrAUS.f_gzgets+404)).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (GzipGetsBufferedEntryAU.slots junk p n 3++GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Definition returned_empty {rc:runConstT} (failed:bool) D L R m st d lb lib fk p g n prior old lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms :=
  let top:=bv_unsigned sp in
  let value:=match prior with []=>0 | _=>io end in
  let output:=match prior with []=>[] | _=>[(io+count prior,io+count prior+1)] end in
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 final,
    ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz value) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    handle final d lib p (if failed then g else gz_set_past 1 g) /\ rw_cells psegsAUS final (p+92) [C4 (wz (if failed then gz_past g else 1))] /\
    (match prior with []=>rw_cells psegsAUS final io [CB 32769 old]
     | _=>GzReadSAU.buf_bytesA io (prior++[0]) final /\
        rw_cells psegsAUS final io [CB 32769 (GzStateP.zbytes (prior++[0])++skipn (S (length prior)) old)] end) /\
    munch ((p+92,p+96)::output) m final /\ wmono psegsAUS m final /\ mem_inv psegsAUS final /\ stk psegsAUS final lo top /\
    GzipGetcIdleAU.native_post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a)
      lo m st d final lib fc B R.

Definition eof_return {rc:runConstT} := @returned_empty rc false.

Definition after_refill {rc:runConstT} failed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms :=
  let left:=n-count prior-1 in let chunk:=Line.chunk g left in
  if gz_have g=?0 then returned_empty failed D L R m st d lb lib fk p g n prior old lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms
  else let finish:=GzipGetsBufferedReturnAU.returned_at m d lib p g prior (Line.line chunk) old lo (bv_unsigned sp) ra gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms in
  if left<=?gz_have g then finish else
  match GzGetsM.eol_index chunk 0 with Some _=>finish | None=>exists cursor,
    GzipGetsContinueAU.at_next resv D T L R m st d lb lib fk lo B p g n prior old cursor
      (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ra sp gp tp fr fc ms end.

Definition outcome {rc:runConstT} := Eval cbv beta delta [after_refill] in (@after_refill rc false).

Local Lemma newline_at bytes pos i : GzGetsM.eol_index bytes pos=Some i -> In 10 bytes.
Proof.
  revert pos. induction bytes as [|b rest IH];intros pos found;cbn [GzGetsM.eol_index] in found;[discriminate|].
  destruct (Z.eqb_spec b 10) as [->|different];[now left|right;exact (IH (pos+1) found)].
Qed.

Theorem present {rc:runConstT} (failed:bool) code observed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (known:GzipGetsFetchedScanAU.cursor_at observed m p) :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  4528<=D -> off+1<n<=32768 -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<gz_have g ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  handle m d lib p g -> FC.saved FC.gzgets p m R top lo (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  GzReadSAU.buf_bytesA io prior m -> rw_cells psegsAUS m io [CB 32769 old] ->
  evtF psegsAUS R (after_refill failed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (GzipGetsFetchedScanAU.start_with code observed p top g left (io+off) gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top off left deep width mode skip positive parent pinned hand saved prefix array.
  unfold after_refill;fold off left. rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
  assert (finish: (left<=gz_have g \/ In 10 (Line.chunk g left)) ->
        evtF psegsAUS R (GzipGetsBufferedReturnAU.returned_at m d lib p g prior (Line.line (Line.chunk g left)) old lo (bv_unsigned sp) ra gp tp
          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
          (GzipGetsFetchedScanAU.start_with code observed p top g left (io+off) gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)).
    { intros stop. exact (GzipGetsFetchedLineAU.run_with code observed resv D T L R m st d lb lib fk p g n prior lo B ra sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc known
        ltac:(lia) parent hand mode skip ltac:(lia) width stop prefix array (proj1 (proj1 (proj2 saved)))). }
    destruct (Z.leb_spec left (gz_have g)) as [full|short];[exact (finish (or_introl full))|].
    destruct (GzGetsM.eol_index (Line.chunk g left) 0) as [i|] eqn:index;[apply finish;right;exact (newline_at _ _ _ index)|].
    exact (GzipGetsContinueAU.after_result code observed resv D T L R m st d lb lib fk lo B p g n prior old _ ra sp gp tp
      r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc known deep ltac:(lia) ltac:(lia) index
      mode skip parent pinned hand saved eq_refl prefix array).
Qed.

Theorem after_result {rc:runConstT} (failed:bool) resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  4528<=D -> off+1<n<=32768 -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<=gz_have g ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  handle m d lib p g -> FC.saved FC.gzgets p m R top lo (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  GzReadSAU.buf_bytesA io prior m -> rw_cells psegsAUS m io [CB 32769 old] ->
  evtF psegsAUS R (after_refill failed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (MS (W.loop_regs p top back gp tp t0 t1 t2 (wz (if failed then -1 else 0)) a1 a2 a3 a4 a5 a6 a7 (wz (io+off)) r6 r7 r8
      (wz 0) left t3 t4 t5 t6) fr back fc None m (seg_rom psegsAUS)).
Proof.
  intros top off left deep width mode skip nonnegative parent pinned hand saved prefix array.
  destruct (Z.eqb_spec (gz_have g) 0) as [empty|positive].
  - unfold after_refill;fold off left;rewrite empty,Z.eqb_refl. destruct prior as [|b prior].
    + assert (unused:off=0) by reflexivity. replace left with (n-1) by (unfold left;lia).
      eapply evtF_mono;[exact (GzipGetsFileEofAU.empty_result failed resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
        t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 r6 r7 r8 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc
        ltac:(lia) ltac:(lia) mode empty parent hand saved)|].
      intros ms (final & eqn & hf & flag & writes & monotone & valid & stack & keep & post).
      unfold returned_empty. exists t0,t1,t2,(wz 1),(wz n),a3,a4,a5,a6,a7,t3,t4,t5,t6,final.
      rewrite Z_to_bv_bv_unsigned in eqn. exact (conj eqn (conj hf (conj flag (conj (keep old array)
        (conj writes (conj monotone (conj valid (conj stack post)))))))).
    + assert (used:0<off) by (unfold off;cbn [length];lia).
      eapply evtF_mono;[exact (GzipGetsFileEofAU.prefix_result failed resv D T L R m st d lb lib fk lo B p g n (b::prior) old junk ra sp gp tp
        t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 r6 r7 r8 (wz 0) t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc
        ltac:(lia) ltac:(lia) ltac:(lia) mode empty parent hand saved prefix array)|].
      intros ms (v1 & v2 & final & eqn & hf & flag & exact_prefix & exact_array & writes & monotone & valid & stack & post).
      unfold returned_empty. exists t0,t1,t2,v1,v2,a3,a4,a5,a6,a7,t3,t4,t5,t6,final.
      rewrite Z_to_bv_bv_unsigned in eqn. exact (conj eqn (conj hf (conj flag (conj (conj exact_prefix exact_array)
        (conj writes (conj monotone (conj valid (conj stack post)))))))).
  - exact (present failed (wz (if failed then -1 else 0)) None resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 (wz 0) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc I deep width mode skip ltac:(lia) parent pinned hand saved prefix array).
Qed.
