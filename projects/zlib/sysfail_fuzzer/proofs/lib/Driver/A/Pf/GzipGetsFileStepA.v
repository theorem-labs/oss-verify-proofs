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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipGetsBufferedEntryA GzipGetsRefillWalkA
  GzipGetsFetchFileA GzipFetchFileCallerA GzipFetchCallerFrameA GzipReadFileStartFrameA GzipReadFileFrameA
  GzipReadFileHandleA GzipGetsFetchedLineA GzipGetsFileEofA GzipGetsContinueA GzipGetsBufferedReturnA
  GzipGetcIdleA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module W := GzipGetsRefillWalkA.
Module Line := GzipBufferedGets.
Module FC := GzipFetchCallerFrameA.
Module Call := GzipFetchFileCallerA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation back := (wz (AddrAS.f_gzgets+884)).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :=
  (GzipGetsBufferedEntryA.slots junk p n 3++GzipReadFrameA.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Definition returned_empty {rc:runConstT} (failed:bool) D L R m st d lb lib fk p g n prior old lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms :=
  let top:=bv_unsigned sp in
  let value:=match prior with []=>0 | _=>io end in
  let output:=match prior with []=>[] | _=>[(io+count prior,io+count prior+1)] end in
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 final,
    ms=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz value) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      u3 u4 u5 u6) fr (ret_pc ra) fc None final (seg_rom psegsAS) /\
    handle final d lib p (if failed then g else gz_set_past 1 g) /\ rw_cells psegsAS final (p+92) [C4 (wz (if failed then gz_past g else 1))] /\
    (match prior with []=>rw_cells psegsAS final io [CB 32769 old]
     | _=>GzReadSA.buf_bytesA io (prior++[0]) final /\
        rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes (prior++[0])++skipn (S (length prior)) old)] end) /\
    munch ((p+92,p+96)::output) m final /\ wmono psegsAS m final /\ mem_inv psegsAS final /\ stk psegsAS final lo top /\
    GzipGetcIdleA.native_post D sp tp L R lb lib fk (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a)
      lo m st d final lib fc B R.

Definition eof_return {rc:runConstT} := @returned_empty rc false.

Definition after_refill {rc:runConstT} failed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms :=
  let left:=n-count prior-1 in let chunk:=Line.chunk g left in
  if gz_have g=?0 then returned_empty failed D L R m st d lb lib fk p g n prior old lo B ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms
  else let finish:=GzipGetsBufferedReturnA.returned_at m d lib p g prior (Line.line chunk) old lo ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms in
  if left<=?gz_have g then finish else
  match GzGetsM.eol_index chunk 0 with Some _=>finish | None=>exists cursor,
    GzipGetsContinueA.at_next resv D T L R m st d lb lib fk lo B p g n prior old cursor
      (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ra sp gp tp fr fc ms end.

Definition outcome {rc:runConstT} := Eval cbv beta delta [after_refill] in (@after_refill rc false).

Local Lemma newline_at bytes pos i : GzGetsM.eol_index bytes pos=Some i -> In 10 bytes.
Proof.
  revert pos. induction bytes as [|b rest IH];intros pos found;cbn [GzGetsM.eol_index] in found;[discriminate|].
  destruct (Z.eqb_spec b 10) as [->|different];[now left|right;exact (IH (pos+1) found)].
Qed.

Theorem present {rc:runConstT} (failed:bool) code observed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (known:GzipGetsFetchedScanA.cursor_at observed m p) :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  4528<=D -> off+1<n<=32768 -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<gz_have g ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  handle m d lib p g -> FC.saved FC.gzgets p m R top lo (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m io [CB 32769 old] ->
  evtF psegsAS R (after_refill failed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (GzipGetsFetchedScanA.start_with code observed p top g left (io+off) gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top off left deep width mode skip positive parent pinned hand saved prefix array.
  unfold after_refill;fold off left. rewrite (proj2 (Z.eqb_neq (gz_have g) 0) ltac:(lia)).
  assert (finish: (left<=gz_have g \/ In 10 (Line.chunk g left)) ->
        evtF psegsAS R (GzipGetsBufferedReturnA.returned_at m d lib p g prior (Line.line (Line.chunk g left)) old lo ra sp gp tp
          s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
          (GzipGetsFetchedScanA.start_with code observed p top g left (io+off) gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m)).
    { intros stop. exact (GzipGetsFetchedLineA.run_with code observed resv D T L R m st d lb lib fk p g n prior lo B ra sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 junk old r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc known
        ltac:(lia) parent hand mode skip ltac:(lia) width stop prefix array (proj1 (proj1 (proj2 saved)))). }
    destruct (Z.leb_spec left (gz_have g)) as [full|short];[exact (finish (or_introl full))|].
    destruct (GzGetsM.eol_index (Line.chunk g left) 0) as [i|] eqn:index;[apply finish;right;exact (newline_at _ _ _ index)|].
    exact (GzipGetsContinueA.after_result code observed resv D T L R m st d lb lib fk lo B p g n prior old _ ra sp gp tp
      r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc known deep ltac:(lia) ltac:(lia) index
      mode skip parent pinned hand saved eq_refl prefix array).
Qed.

Theorem after_result {rc:runConstT} (failed:bool) resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  4528<=D -> off+1<n<=32768 -> gz_mode g=GZ_READ -> gz_skip g=0 -> 0<=gz_have g ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp ->
  handle m d lib p g -> FC.saved FC.gzgets p m R top lo (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m io [CB 32769 old] ->
  evtF psegsAS R (after_refill failed resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc)
    (MS (W.loop_regs p top back gp tp t0 t1 t2 (wz (if failed then -1 else 0)) a1 a2 a3 a4 a5 a6 a7 (wz (io+off)) r6 r7 r8
      (wz 0) left t3 t4 t5 t6) fr back fc None m (seg_rom psegsAS)).
Proof.
  intros top off left deep width mode skip nonnegative parent pinned hand saved prefix array.
  destruct (Z.eqb_spec (gz_have g) 0) as [empty|positive].
  - unfold after_refill;fold off left;rewrite empty,Z.eqb_refl. destruct prior as [|b prior].
    + assert (unused:off=0) by reflexivity. replace left with (n-1) by (unfold left;lia).
      eapply evtF_mono;[exact (GzipGetsFileEofA.empty_result failed resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
        t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 r6 r7 r8 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc
        ltac:(lia) ltac:(lia) mode empty parent hand saved)|].
      intros ms (final & eqn & hf & flag & writes & monotone & valid & stack & keep & post).
      unfold returned_empty. exists t0,t1,t2,(wz n),(wz io),a3,a4,a5,a6,a7,t3,t4,t5,t6,final.
      rewrite Z_to_bv_bv_unsigned in eqn. exact (conj eqn (conj hf (conj flag (conj (keep old array)
        (conj writes (conj monotone (conj valid (conj stack post)))))))).
    + assert (used:0<off) by (unfold off;cbn [length];lia).
      eapply evtF_mono;[exact (GzipGetsFileEofA.prefix_result failed resv D T L R m st d lb lib fk lo B p g n (b::prior) old junk ra sp gp tp
        t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 r6 r7 r8 (wz 0) t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc
        ltac:(lia) ltac:(lia) ltac:(lia) mode empty parent hand saved prefix array)|].
      intros ms (v1 & v2 & final & eqn & hf & flag & exact_prefix & exact_array & writes & monotone & valid & stack & post).
      unfold returned_empty. exists t0,t1,t2,v1,v2,a3,a4,a5,a6,a7,t3,t4,t5,t6,final.
      rewrite Z_to_bv_bv_unsigned in eqn. exact (conj eqn (conj hf (conj flag (conj (conj exact_prefix exact_array)
        (conj writes (conj monotone (conj valid (conj stack post)))))))).
  - exact (present failed (wz (if failed then -1 else 0)) None resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 (wz 0) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc I deep width mode skip ltac:(lia) parent pinned hand saved prefix array).
Qed.

Definition after_fetch {rc:runConstT} := @after_result rc false.

Definition result {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc bo oo r bytes next errno ms :=
  let dx:=GzipReadFileFrameA.state d next errno in let h:=GzipReadSmallCopyModel.fetched g bo oo r bytes in
  exists obj loaded original,
    Call.filled_with_eof (gz_eof g) FC.gzgets resv D T L R m st d lb lib fk lo B p g n
      (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ra sp tp fc r bytes next errno bo oo obj loaded original /\
    handle loaded dx lib p h /\ GzReadSA.buf_bytesA io prior loaded /\ rw_cells psegsAS loaded io [CB 32769 old] /\
    outcome resv D T L R loaded st dx lb lib fk lo B p h n prior old junk ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms.

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
    bo oo r bytes next errno :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in let cap:=2*gz_size g in
  4528<=D -> off+1<n<=32768 -> 0<cap -> gz_mode g=GZ_READ -> gz_skip g=0 -> gz_how g=COPY ->
  gz_have g=0 -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) -> gz_out g=Some (bo,oo) ->
  GzipReadSmallCopyModel.ordinary r errno bytes -> GzipReadFileHandleA.room g (count bytes) ->
  GzLoadKitP.load_run (S (Z.to_nat cap)) (gz_fd g) cap [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,next,errno) ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved FC.gzgets p m R top lo (outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ->
  GzReadSA.buf_bytesA io prior m -> rw_cells psegsAS m io [CB 32769 old] ->
  evtF psegsAS R (result resv D T L R m st d lb lib fk lo B p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc bo oo r bytes next errno)
    (MS (W.loop_regs p top back gp tp t0 t1 t2 (wz p) a1 a2 a3 a4 a5 a6 a7
      (wz (io+off)) r6 r7 r8 (wz 0) left t3 t4 t5 t6) fr (wz AddrAS.f_gz_fetch) fc None m (seg_rom psegsAS)).
Proof.
  intros top off left cap deep width capacity mode skip how empty guard out ordinary room trace
    parent pinned represented frame prefix array.
  assert (used:0<=off) by (unfold off;lia).
  set (saved:=outer p n junk ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) in *.
  eapply evtF_cut;[exact (GzipGetsFetchFileA.run_with_eof (gz_eof g) resv D T L R m st d lb lib fk lo B p g n saved ra sp gp tp
    (wz (shadow_of (p+16))) (wz (shadow_of (p+8))) (wz p) (wz (p+8)) (wz (p+16)) (wz (io+off)) r6 r7 r8
    (wz (shadow_of p)) (wz 0) (wz left) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc r bytes next errno
    deep ltac:(lia) capacity mode how empty eq_refl guard ordinary room trace parent pinned represented frame eq_refl)|].
  intros cut (b & data & obj & loaded & original & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 &
    -> & hrep & keep & filled). pose proof (proj1 filled) as actual;rewrite out in actual;injection actual as <- <-.
  pose proof filled as (_ & _ & _ & saved1 & parent1 & pinned1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & full & _ & _ & _ & keep_io).
  set (h:=GzipReadSmallCopyModel.fetched g bo oo r bytes) in *.
  assert (fields:gz_have h=count bytes /\ gz_mode h=GZ_READ /\ gz_skip h=0).
  { unfold h,GzipReadSmallCopyModel.fetched;destruct (r<?0),(r=?0);exact (conj eq_refl (conj mode skip)). }
  destruct fields as (have & read & zero_skip).
  assert (previous:GzReadSA.buf_bytesA io prior loaded).
  { unfold GzReadSA.buf_bytesA in *. eapply keep_io;[lia|cbn [cells_size csize];rewrite Nat.add_0_r;fold off;lia|exact prefix]. }
  specialize (keep old array).
  eapply evtF_mono;[exact (after_fetch resv D T L R loaded st (GzipReadFileFrameA.state d next errno) lb lib fk lo B p h n
    prior old junk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 r6 r7 r8
    u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr fc deep width read zero_skip ltac:(lia)
    parent1 pinned1 hrep saved1 previous keep)|].
  intros final outcome1. exists obj,loaded,original. exact (conj filled (conj hrep (conj previous (conj keep outcome1)))).
Qed.
