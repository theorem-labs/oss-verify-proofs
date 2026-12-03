(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Frame Walk SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBytesS GzBoundS GzGetsM GzReadM SysState GzRdOpsMF
  GzipBufferedGets GzipBufferedRead GzipReadSmallCopyModel GzipGetsFileLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzStateP SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP GzGetsOut43 gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzReadSA GzRepsCA GzCallInstSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsFilePostA GzipGetsFileStepA GzipReadBufferLoopFrameA
  GzipGetsLineA GzipGetsBufferedReturnA GzipReadFileFrameA GzipReadFileStartFrameA GzipReadFileHandleA GzipFreadFiledA GzipReadCallFrameA GzipGetcIdleA.
Import ListNotations.
Local Open Scope Z_scope.
Module B := GzipBufferedGets.
Module C := GzCallInstSA.
Module Step := GzipGetsFileStepA.
Module Post := GzipGetsFilePostA.
Module Loop := GzipGetsFileLoop.
Local Notation io := AddrAS.d_sc_io.
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation pre := GzipReadFileStartFrameA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation updated := GzipReadFileFrameA.state.
Local Notation fetched := GzipReadSmallCopyModel.fetched.
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation window d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Definition progress base g (prior:list Z) :=
  gz_self g=gz_self base /\ gz_blks g=gz_blks base /\ gz_mode g=gz_mode base /\
  gz_skip g=gz_skip base /\ gz_pos g=gz_pos base+count prior.

Lemma initial g : progress g g [].
Proof. unfold progress;cbn;intuition lia. Qed.

Lemma later_suffix {A} i j (current original:list A) :
  (i<=j)%nat -> skipn i current=skipn i original -> skipn j current=skipn j original.
Proof.
  intros bound same. replace j with ((j-i)+i)%nat by lia.
  now rewrite <-!skipn_skipn,same.
Qed.

Lemma written_suffix line old :
  skipn (length line) (GzStateP.zbytes line++skipn (length line) old)=skipn (length line) old.
Proof.
  unfold GzStateP.zbytes;rewrite skipn_app,length_map,Nat.sub_diag.
  rewrite skipn_all2 by (rewrite length_map;lia). reflexivity.
Qed.

Definition raw (terminal:bool) (line:list Z) :=
  if terminal then match line with []=>[] | _=>line++[0] end else line.

Definition frame {rc:runConstT} D L R start st (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) dx lb lib fk lo B p base n original sp tp fc
    terminal line gx final :=
  post D sp tp L R lb lib fk (window d lib p base n) lo start st dx final lib fc B R /\
  handle final dx lib p gx /\ progress base gx line /\ GzBoundS.gz_runU (DState.d_steps dx) gx /\
  Forall (fun x=>0<=x<256) line /\ count line<n /\
  GzReadSA.buf_bytesA io (raw terminal line) final /\
  rw_cells psegsAS final io [CB 32769 (GzStateP.zbytes (raw terminal line)++skipn (length (raw terminal line)) original)].

Lemma prepend {rc:runConstT} D L R m0 m st d0 d dx lb lib fk lo B p base n original sp tp fc
    terminal line gx final :
  DState.d_blocks d=DState.d_blocks d0 ->
  post D sp tp L R lb lib fk (window d0 lib p base n) lo m0 st d m lib fc B R ->
  frame D L R m st d dx lb lib fk lo B p base n original sp tp fc terminal line gx final ->
  frame D L R m0 st d0 dx lb lib fk lo B p base n original sp tp fc terminal line gx final.
Proof.
  intros ids first [second rest]. rewrite ids in second. split;[|exact rest].
  exact (Post.join_at D L R lb lib fk sp tp (window d0 lib p base n) lo fc B m0 m final st d dx first second).
Qed.

Lemma line_at {rc:runConstT} D L R m st d dx lb lib fk lo B p base n original sp tp fc
    line gx final :
  n<=32768 -> frame D L R m st d dx lb lib fk lo B p base n original sp tp fc true line gx final ->
  GzipGetsLineA.line final (Loop.terminated_line line).
Proof.
  intros width (_ & _ & _ & _ & bytes & fits & buffer & _).
  destruct line as [|x line];[exact I|].
  change (GzipGetsLineA.line final (Some ((x::line)++[0]))).
  split;[apply in_or_app;right;now left|]. split.
  - apply Forall_app;split;[exact bytes|constructor;[lia|constructor]].
  - split.
    + unfold zlength;rewrite length_app;cbn [length] in *;lia.
    + apply rw_cells_bytes_at in buffer;cbn [cells_bytes cbytes] in buffer;now rewrite app_nil_r in buffer.
Qed.

Lemma room {rc:runConstT} resv D T L R m st d lb lib fk lo B p g prior base ra sp tp fc r bytes next errno :
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> handle m d lib p g ->
  progress base g prior -> count prior<=32768 -> gz_mode g=GZ_READ -> gz_have g=0 -> 0<=gz_have base ->
  GzBoundS.gz_bndU base -> 0<2*gz_size g ->
  GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (DslZlibS.zt_sys (DState.d_t d)) 0=(r,bytes,next,errno) ->
  GzipReadFileHandleA.room g (count bytes).
Proof.
  intros [(_ & _ & _ & _ & _ & sys & _) _] hand (_ & _ & _ & skip & pos) width mode empty base_empty
    [_ bound] cap trace.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as [cells _].
  pose proof (GzipReadSmallCopyModel.fill_length g _ r bytes next errno ltac:(lia) (SysCellsP.sys_cells_wf _ _ _ _ cells) trace) as fill.
  pose proof (proj2 (GzReadM.gz_rhinv_want g (proj1 ((proj1 (proj2 (proj1 hand))) mode)))) as capacity.
  unfold GzipReadFileHandleA.room,GzBoundS.gz_sum,GzBoundS.GZ_BND,GZ_OFF_MAX in *;rewrite empty,skip,pos.
  destruct (0<?r);lia.
Qed.

Local Lemma advance base h prior piece k :
  progress base h prior -> k=count piece -> gz_ranges h -> 0<=k<=gz_have h ->
  progress base (GzGetsM.gz_x_consume k h) (prior++piece).
Proof.
  intros (own & ids & mode & skip & pos) size ranges fits.
  assert (range:gz_s64 (gz_pos h) /\ gz_posbound h) by (unfold gz_ranges in ranges;tauto).
  assert (exact_pos:SysState.s64 (gz_pos h+k)=gz_pos h+k)
    by (apply GzRdOpsMF.s64_id;unfold gz_s64,gz_posbound,GZ_OFF_MAX in range;lia).
  unfold progress. split;[exact own|]. split;[rewrite gzgets_siteP_runW.gzs43_blks_consume;exact ids|].
  split;[exact mode|]. split;[exact skip|]. rewrite gzgets_siteP_runW.gzs43_consume_xfer.
  change (SysState.s64 (gz_pos h+k)=gz_pos base+count (prior++piece)).
  rewrite exact_pos,length_app,Nat2Z.inj_add;lia.
Qed.

Local Lemma empty_buffer m old : rw_cells psegsAS m io [CB 32769 old] -> GzReadSA.buf_bytesA io [] m.
Proof. intro full. exact (stage_siteSA_io_proof.rw_cells_CB_prefixA m io 0 32769 old full). Qed.

Theorem step {rc:runConstT} resv D T L R m st d lb lib fk lo bound p g n prior old original base junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc bo oo r bytes next errno ms :
  let dx:=updated d next errno in let h:=fetched g bo oo r bytes in let left:=n-count prior-1 in
  let chunk:=B.chunk h left in let copied:=B.line chunk in
  let result:=fun terminal line gx=>frame D L R m st d dx lb lib fk lo bound p base n original sp tp fc
      terminal line gx (ms_mem ms) in
  4528<=D -> count prior+1<n<=32768 -> gz_mode g=GZ_READ -> 0<=gz_have base ->
  progress base g prior -> GzBoundS.gz_runU (DState.d_steps d-1) base ->
  Forall (fun x=>0<=x<256) prior -> skipn (length prior) old=skipn (length prior) original ->
  Step.result resv D T L R m st d lb lib fk lo bound p g n prior old junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc bo oo r bytes next errno ms ->
  if gz_have h=?0 then result true prior (gz_set_past 1 h)
  else if Loop.stopped left h then result true (prior++copied) (GzGetsM.gz_x_consume (count copied) h)
  else result false (prior++chunk) (GzGetsM.gz_x_consume (gz_have h) h) /\
       count chunk=gz_have h /\ gz_have (GzGetsM.gz_x_consume (gz_have h) h)=0.
Proof.
  intros dx h left chunk copied result depth width read empty progress0 initial_bound prior_bytes suffix
    (obj & loaded & spare & filled & represented & prefix & array & outcome).
  pose proof filled as (out & _ & _ & _ & entry & _ & fetch_post & _ & _ & _ & _ & _ & _ & _ & cap & _).
  fold h dx in represented,entry,fetch_post,outcome.
  destruct (Post.fetch_fields g bo oo r bytes out) as (self & ids & mode & pos & skip & have).
  fold h in self,ids,mode,pos,skip,have. pose proof progress0 as (self0 & ids0 & mode0 & skip0 & pos0).
  assert (progress_h:progress base h prior) by (unfold progress;rewrite self,ids,mode,pos,skip;exact progress0).
  destruct ((proj1 (proj2 (proj1 represented))) (eq_trans mode read)) as (rh & _).
  pose proof (proj1 (GzipReadCallFrameA.status_fields _ _ _ _ (proj1 (proj1 represented)))) as ranges.
  pose proof (proj2 (GzReadM.gz_rhinv_want h rh)) as capacity.
  assert (hsize:gz_size h=gz_size g) by (unfold h,fetched;destruct (r<?0),(r=?0);reflexivity).
  assert (bounded:GzBoundS.gz_runU (DState.d_steps dx) h).
  { change (GzBoundS.gz_runU (DState.d_steps d) h).
    unfold GzBoundS.gz_runU,GzBoundS.gz_lowU,GzBoundS.gz_sum,GzBoundS.GZ_STEP in *.
    assert (low:gz_posbound h) by (unfold gz_ranges in ranges;tauto). unfold gz_posbound in low.
    rewrite pos,pos0,skip,skip0,have in low |- *. lia. }
  assert (join:forall final, post D sp tp L R lb lib fk (window dx lib p h n) lo loaded st dx final lib fc bound R ->
    post D sp tp L R lb lib fk (window d lib p base n) lo m st dx final lib fc bound R).
  { intros final tail. unfold gzfpA in tail,fetch_post;rewrite ids,self,ids0,self0 in tail;
    rewrite ids0,self0 in fetch_post.
    exact (Post.join_at D L R lb lib fk sp tp (window d lib p base n) lo fc bound m loaded final st dx dx fetch_post tail). }
  unfold Step.outcome in outcome. fold left chunk in outcome.
  destruct (Z.eqb_spec (gz_have h) 0) as [at_end|some].
  - destruct outcome as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & final &
      -> & active & _ & buffer & _ & _ & _ & _ & tail).
    unfold result,frame. split;[exact (join final tail)|]. split;[exact active|].
    split;[exact progress_h|]. split;[exact bounded|]. split;[exact prior_bytes|]. split;[lia|].
    destruct prior as [|x prior].
    + change (old=original) in suffix;subst old;split;[exact (empty_buffer _ _ buffer)|exact buffer].
    + destruct buffer as [line all]. split;[exact line|].
      cbn [raw]. replace (length ((x::prior)++[0])) with (S (length (x::prior))) by (rewrite length_app;cbn;lia).
      rewrite <-(later_suffix (length (x::prior)) (S (length (x::prior))) old original ltac:(lia) suffix).
      exact all.
  - assert (positive:0<gz_have h) by (rewrite have in *;lia).
    pose proof (B.copy_window h left rh positive ltac:(unfold left;lia)) as (take & equal & _).
    fold chunk copied in take,equal. unfold Loop.stopped;fold chunk.
    assert (finish:GzipGetsBufferedReturnA.returned_at loaded dx lib p h prior copied old lo ra sp gp tp
        s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fr fc ms ->
        result true (prior++copied) (GzGetsM.gz_x_consume (count copied) h)).
    { intros (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & final &
        -> & active & buffer & full & writes & wm & valid & stack).
      assert (sz:count (prior++copied)=count prior+count copied) by (rewrite length_app,Nat2Z.inj_add;reflexivity).
      assert (diff:prior++copied<>[]) by (intro none;rewrite none in sz;cbn in sz;lia).
      assert (physical:raw true (prior++copied)=(prior++copied)++[0]) by (destruct (prior++copied);[contradiction|reflexivity]).
      unfold result,frame;cbn [ms_mem MS];rewrite physical.
      split.
      { apply join. eapply GzipReadBufferLoopFrameA.caller;first [exact entry|exact represented|eassumption|lia|idtac].
        eapply munch_weaken;[|exact writes]. intros a away;cbn [outside] in *;unfold left in take;intuition lia. }
      split;[exact active|]. split;[eapply advance;[exact progress_h|reflexivity|exact ranges|lia]|].
      split;[rewrite gzgets_siteP_runW.gzs43_consume_xfer;apply GzipFreadFiledA.bounded;[exact ranges|lia|exact bounded]|].
      split;[apply Forall_app;split;[exact prior_bytes|rewrite <-equal;apply GzipFreadFiledA.byte_range;exact ranges]|].
      split;[unfold left in take;lia|]. split;[exact buffer|].
      replace (length ((prior++copied)++[0])) with (S (length (prior++copied))) by (rewrite (length_app (prior++copied) [0]);cbn [length];lia).
      rewrite <-(later_suffix (length prior) (S (length (prior++copied))) old original ltac:(rewrite length_app;lia) suffix);exact full. }
    destruct (Z.leb_spec left (gz_have h)) as [full|short];[exact (finish outcome)|].
    destruct (GzGetsM.eol_index chunk 0) as [i|] eqn:index;[exact (finish outcome)|].
    destruct outcome as (cursor & u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & final &
      -> & active & next_empty & buffer & full & _ & _ & _ & tail & _).
    assert (size_chunk:count chunk=gz_have h) by (unfold chunk;rewrite B.chunk_length,Z.min_l by (first [exact rh|unfold left in *;lia]);reflexivity).
    split;[|exact (conj size_chunk next_empty)]. unfold result,frame;cbn [ms_mem MS raw].
    split;[exact (join final tail)|]. split;[exact active|].
    split;[eapply advance;[exact progress_h|symmetry;exact size_chunk|exact ranges|lia]|].
    split;[rewrite gzgets_siteP_runW.gzs43_consume_xfer;apply GzipFreadFiledA.bounded;[exact ranges|lia|exact bounded]|].
    split;[apply Forall_app;split;[exact prior_bytes|apply GzGetsOut43.Forall_firstn43,GzGetsOut43.ub_avail43,GzBytesS.gz_ranges_bytes;exact ranges]|].
    split;[rewrite length_app,Nat2Z.inj_add,size_chunk;unfold left in short;lia|].
    split;[exact buffer|]. rewrite <-(later_suffix (length prior) (length (prior++chunk)) old original ltac:(rewrite length_app;lia) suffix);exact full.
Qed.
