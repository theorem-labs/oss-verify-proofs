(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzipReadSmallCopyModel GzipReadFileRetryModel GzipBufferedRead GzipReadSmallCopyError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallInstSA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadSmallCopyStepA GzipReadFileLoopRunA
  GzipReadBufferLoopFrameA GzipReadBufferLoopEndA GzipReadFileHandleA GzipReadPrefixOutputA
  GzipReadBufferLoopCopyA GzipReadStaticA GzipReadPrefixUpdateA GzipGetcRangeA GzipReadFileReportedReturnA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module Run := GzipReadFileLoopRunA.
Module Small := GzipReadSmallCopyModel.
Module Step := GzipReadSmallCopyStepA.
Module Frame := GzipReadBufferLoopFrameA.
Module Tail := GzipReadBufferLoopEndA.
Module Buf := GzipBufferedRead.
Module Retry := GzipReadFileRetryModel.
Local Notation io := AddrAS.d_sc_io.
Local Notation wz := (Z_to_bv 64).
Local Notation count xs := (Z.of_nat (length xs)).
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.

Local Lemma fetched g bo oo r bytes :
  let h:=Small.fetched g bo oo r bytes in
  gz_have h=count bytes /\ gz_mode h=gz_mode g /\ gz_how h=gz_how g /\ gz_skip h=gz_skip g /\
  gz_avail_in h=gz_avail_in g /\ gz_err h=gz_err g /\ gz_eof h=(if r=?0 then 1 else gz_eof g).
Proof.
  intro h;unfold h,Small.fetched. destruct (Z.ltb_spec r 0).
  - rewrite (proj2 (Z.eqb_neq r 0) ltac:(lia));repeat split;reflexivity.
  - destruct (r=?0);repeat split;reflexivity.
Qed.

Local Lemma remainder g n k :
  gz_ranges g -> GzipReadFileHandleA.room g n -> 0<k<=gz_have g ->
  GzipReadFileHandleA.room (Buf.consumed g k) (n-k).
Proof.
  intros ranges room take. pose proof (GzipGetcRangeA.position g k ranges take) as pos.
  unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in *.
  change (gz_pos (Buf.consumed g k)+gz_skip g+(gz_have g-k)+(n-k)<=GZ_OFF_MAX). lia.
Qed.

Lemma positive {rc:runConstT} resv D T n L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d h prior bytes ms :
  let len:=n-count prior in let got:=count bytes in let k:=Step.amount len bytes in
  4368<=D -> 0<=count prior<n -> n<=32768 -> 0<got -> gz_have h=got ->
  gz_mode h=GZ_READ -> gz_how h=COPY -> gz_skip h=0 -> gz_avail_in h=0 ->
  Buf.bytes h k=firstn (Z.to_nat k) bytes -> GzipReadFileHandleA.room h len ->
  (gz_err h=0 -> T=tc) ->
  Run.frame_at resv D T (AddrAS.f_gz_read+848) L R st lb lib fk lo B p n ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d h prior ms ->
  evtF psegsAS R (Step.outcome resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d h d (Step.joined len prior bytes) (Buf.consumed h k)
    ((len<=?got) || negb (gz_eof h=?0) || negb (gz_err h=?0))%bool) ms.
Proof.
  intros len got k depth progress width nonempty have modeh howh skiph availh bytes_eq room resume ready.
  set (offset:=count prior) in *.
  destruct ready as (suffix & j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
       t3 & t4 & t5 & t6 & fr & fc & -> & pre & pinned & hand & spill & prefix & window).
  fold offset len in pre,hand,spill,prefix,window |- *.
  assert (requested:len+offset=n) by (unfold len,offset;ring).
  assert (remaining:0<len<=32768) by lia.
  set (chunk:=firstn (Z.to_nat k) bytes) in *. set (joined:=prior++chunk). set (moved:=Buf.consumed h k).
  unfold Step.amount in k;fold got in k.
  assert (take:0<k<=gz_have h /\ k<=len) by (unfold k;lia).
  assert (chunk_len:count chunk=k) by (unfold chunk;rewrite length_firstn,Nat2Z.inj_min,Z2Nat.id by lia;unfold got in *;lia).
  assert (total:count joined=offset+k) by (unfold joined,offset;rewrite length_app,Nat2Z.inj_add;lia).
  unfold Step.joined,Step.amount. fold got k chunk joined moved.
  destruct (Frame.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p h depth pre hand)
    as (above & bound & floor & stack & owned).
  pose proof (GzipReadStaticA.arguments_at resv D T L R m st d lb lib fk ra sp tp fc lo B p h offset (Z.to_nat k) (Z.to_nat len) suffix) as args.
  cbv zeta in args;rewrite Z2Nat.id in args by lia.
  destruct (args pre hand window ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as (buffer & separate & range & win & area).
  pose proof (GzipReadBufferLoopCopyA.copy resv D T L R m st d lb lib fk lo B p h (io+offset) offset len k
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56 r2 r4 r9 link
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc depth ltac:(lia)
    ltac:(unfold k;rewrite have,Z.min_comm;reflexivity) ltac:(lia) modeh skiph pre hand spill buffer separate range win area) as native.
  eapply evtF_cut;[exact native|].
  intros ms (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & mf & handle' & data & writes & wm & next_pc).
  fold moved in handle'. rewrite bytes_eq in data.
  assert (writes_all:munch [(io,io+n);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+248)] m mf).
  { eapply munch_weaken;[|exact writes]. intros a away;cbn [outside] in *;clear -requested progress take away;intuition lia. }
  pose proof (GzipReadPrefixOutputA.append_at m mf n p (bv_unsigned sp) prior chunk suffix) as append.
  cbv zeta in append;fold offset in append;rewrite chunk_len in append.
  assert (image:io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity).
  destruct (append ltac:(lia) ltac:(lia) ltac:(lia) writes wm prefix window data) as (output & tail).
  fold joined in output,tail.
  rewrite have in next_pc. destruct (Z.leb_spec len got) as [full|short].
  + assert (complete:count joined=n) by (unfold k in *;lia).
    destruct next_pc as (-> & valid & restored). eapply evtF_done.
    cbn [orb Step.outcome]. assert (returned:Retry.returned n joined moved=(joined,moved)).
    { unfold Retry.returned. rewrite complete,Z.sub_diag,Z.eqb_refl;reflexivity. }
    rewrite returned. unfold Run.result;cbn [fst snd].
    rewrite Z_to_bv_bv_unsigned. replace (offset+k) with (count joined) by lia.
    eapply Frame.pack;first [exact handle'|exact output|exact modeh|lia|idtac].
    * eapply Frame.caller;first [exact pre|eassumption|lia].
    * exact (GzipReadPrefixOutputA.joined_whole mf n joined _ ltac:(lia) output tail).
  + destruct next_pc as (r9' & -> & after_spill).
    assert (more:0<=count joined<n) by (unfold k in *;lia).
    assert (left_len:len-k=n-count joined) by (lia).
    assert (empty':gz_have moved=0) by (change (gz_have h-k=0);unfold k;lia).
    destruct (Frame.whole_stack p mf R (bv_unsigned sp) lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) eq_refl after_spill) as (valid & restored).
    pose proof (Frame.caller resv D T L R m mf st d lb lib fk ra sp tp fc lo B p h n depth ltac:(lia) pre hand writes_all wm valid restored) as post.
    destruct (Frame.reenter resv D T L R m mf st d lb lib fk ra sp tp fc lo B p h n ltac:(lia) ltac:(lia) pre pinned hand post)
      as (pre' & pin').
    replace (io+offset+k) with (io+count joined) by lia. rewrite left_len. replace (offset+k) with (count joined) by lia.
    cbn [orb]. destruct (negb (gz_eof h=?0) || negb (gz_err h=?0))%bool eqn:stopped.
    * cbn [orb Step.outcome Run.result fst snd].
      eapply evtF_mono.
      -- eapply (Tail.finish resv D L R mf st d lb lib fk lo B p n moved joined _ false);first [eassumption|idtac].
         apply Bool.orb_true_iff in stopped as [ends|error].
         ++ apply Bool.negb_true_iff,Z.eqb_neq in ends. now left.
         ++ apply Bool.negb_true_iff,Z.eqb_neq in error. now right.
      -- intros final result. eapply GzipReadFileReportedReturnA.prefix;first [exact post|exact result|reflexivity].
    * apply Bool.orb_false_iff in stopped as [end_false ok]. apply Bool.negb_false_iff,Z.eqb_eq in end_false. apply Bool.negb_false_iff,Z.eqb_eq in ok.
      cbn [orb Step.outcome]. eapply evtF_done. exists mf,fc. split;[|exact post].
      specialize (resume ok);subst T.
      unfold GzipReadPrefixUpdateA.target;rewrite ok,Z.eqb_refl.
      split;[exact more|]. split;[exact modeh|]. split;[exact howh|]. split;[exact empty'|].
      split;[exact end_false|].
      split;[exact skiph|]. split.
      -- rewrite <-left_len. apply remainder;[|exact room|exact (proj1 take)].
         destruct (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
           _ & _ & _ & _ & _ & _ & ranges & _);exact ranges.
      -- unfold Run.frame. exists (skipn (length chunk) suffix),j0,j8,j56,(wz len),(wz k),r9',(wz (AddrAS.f_gz_read+936)),
           i0,i1,i2,(wz (GzipReadPrefixUpdateA.status 0)),y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc.
         exact (conj eq_refl (conj pre' (conj pin' (conj handle' (conj after_spill (conj output tail)))))).
Qed.

Lemma occupied {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g ms :
  let k:=gz_have g in let out:=Buf.bytes g k in
  4368<=D -> 0<k<n -> n<=32768 -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_skip g=0 -> gz_avail_in g=0 ->
  count out=k -> GzipReadFileHandleA.room g n ->
  Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] ms ->
  evtF psegsAS R (Step.outcome resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g d out (Buf.consumed g k) (negb (gz_eof g=?0) || negb (gz_err g=?0))%bool) ms.
Proof.
  intros k out depth short width mode how skip avail measured room ready.
  assert (amount:Step.amount n out=k) by (unfold Step.amount;rewrite measured,Z.min_r by lia;reflexivity).
  assert (taken:firstn (Z.to_nat k) out=out) by (rewrite <-measured,Nat2Z.id;apply firstn_all).
  pose proof (positive resv D tc n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] out) as native.
  cbv zeta in native. cbn [length Z.of_nat] in native;rewrite Z.sub_0_r,amount,measured in native.
  specialize (native ms depth ltac:(lia) width ltac:(lia) eq_refl mode how skip avail ltac:(now rewrite taken) room
    ltac:(intros;reflexivity) ready).
  unfold Step.joined in native;rewrite amount,taken,(proj2 (Z.leb_gt n k) ltac:(lia)) in native.
  exact native.
Qed.

Theorem copied {rc:runConstT} resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :
  4368<=D -> Step.copied resv D n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11.
Proof.
  intros depth m d g prior ms bo oo r bytes er len h progress width small mode how skip empty eof avail out capacity fits ordinary filled room ready.
  set (offset:=count prior) in *. set (got:=count bytes) in *.
  pose proof (fetched g bo oo r bytes) as (have & modeh & howh & skiph & availh & errh & eofh).
  fold h got in have,modeh,howh,skiph,availh,errh,eofh.
  rewrite mode in modeh;rewrite how in howh;rewrite skip in skiph;rewrite avail in availh;rewrite eof in eofh.
  assert (requested:len+offset=n) by (unfold len,offset;ring).
  assert (remaining:0<len<=32768) by (lia).
  assert (amount:0<=got) by (unfold got;lia).
  destruct (Z.eq_dec got 0) as [none|nonempty].
  - assert (code:r=0).
    { destruct ordinary as [ok|[retry data]]. destruct (Z.eq_dec r 0);[assumption|specialize (filled ltac:(lia));fold got in filled;lia].
      destruct bytes;[contradiction|unfold got in none;cbn [length] in none;lia]. }
    destruct ready as (suffix & j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
       t3 & t4 & t5 & t6 & fr & fc & -> & pre & pinned & hand & spill & prefix & window).
    fold offset len h in pre,hand,spill,prefix,window |- *.
    rewrite code in eofh. change (gz_eof h=1) in eofh. rewrite none in have.
    unfold Step.joined,Step.moved,Step.amount,Small.stops. fold got h. rewrite none,Z.min_r by lia.
    cbn [Z.to_nat firstn]. rewrite app_nil_r,code,Z.eqb_refl. rewrite (proj2 (Z.leb_gt len 0) ltac:(lia)).
    cbn [orb Step.outcome Run.result fst snd].
    eapply (Tail.finish resv D L R m st d lb lib fk lo B p n h prior suffix true);first [eassumption|lia].
  - unfold Step.moved. fold h. assert (take:0<Step.amount len bytes<=got) by (unfold Step.amount;fold got;lia).
    rewrite (proj2 (Z.eqb_neq (Step.amount len bytes) 0) ltac:(lia)).
    unfold Small.stops. fold got. rewrite <-errh.
    replace (r=?0) with (negb (gz_eof h=?0)) by (rewrite eofh;destruct (r=?0);reflexivity).
    eapply positive with (T:=tc);first [eassumption|reflexivity|lia|idtac].
    exact (Small.fetched_bytes g bo oo r bytes (Step.amount len bytes) ltac:(fold got;lia) ltac:(unfold got in fits;lia)).
Qed.



Theorem drain {rc:runConstT} resv D T n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d h prior bytes ms :
  let len:=n-count prior in let got:=count bytes in let k:=Step.amount len bytes in
  4368<=D -> 0<=count prior<n -> n<=32768 -> gz_have h=got -> gz_mode h=GZ_READ -> gz_how h=COPY ->
  gz_skip h=0 -> gz_avail_in h=0 -> gz_eof h=0 -> gz_err h<>0 -> Buf.bytes h k=firstn (Z.to_nat k) bytes ->
  GzipReadFileHandleA.room h len ->
  Run.frame_at resv D T (if got=?0 then AddrAS.f_gz_read+1876 else AddrAS.f_gz_read+848)
    L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d h prior ms ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p h n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (GzipReadSmallCopyError.drain len prior bytes h,d) st R) ms.
Proof.
  intros len got k depth progress width have mode how skip avail eof error contents room ready.
  assert (remaining:0<len<=32768) by (unfold len;lia).
  unfold GzipReadSmallCopyError.drain. fold got.
  destruct (Z.eqb_spec got 0) as [none|some] in ready |- *.
  - rewrite none,Z.min_r by lia. cbn [Z.to_nat firstn]. rewrite app_nil_r,Z.eqb_refl.
    destruct ready as (suffix & j0 & j8 & j56 & r2 & r4 & r9 & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
         t3 & t4 & t5 & t6 & fr & fc & -> & pre & pinned & hand & spill & prefix & window).
    assert (returned:Retry.returned n prior h=(prior,h)) by (unfold Retry.returned;rewrite eof,Z.eqb_refl;now destruct (n-count prior=?0)).
    unfold Run.result;cbn [fst snd]. replace h with (snd (Retry.returned n prior h)) at 2 by (rewrite returned;reflexivity).
    replace (AddrAS.f_gz_read+1876) with (GzipReadPrefixUpdateA.target (gz_err h))
      by (unfold GzipReadPrefixUpdateA.target;rewrite (proj2 (Z.eqb_neq _ _) error);reflexivity).
    eapply (Tail.finish (T:=T) resv D L R m st d lb lib fk lo B p n h prior suffix false);
      first [eassumption|lia|now right].
  - assert (take:0<k<=got) by (unfold k,Step.amount,got in *;lia).
    replace (Z.min len got) with k by reflexivity. rewrite (proj2 (Z.eqb_neq k 0) ltac:(lia)).
    pose proof (positive resv D T n L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      m d h prior bytes ms) as copy. cbv zeta in copy;fold len got k in copy.
    specialize (copy depth progress width ltac:(lia) have mode how skip avail contents room ltac:(contradiction) ready).
    assert (returned:Retry.returned n (Step.joined len prior bytes) (Buf.consumed h k)=
        (Step.joined len prior bytes,Buf.consumed h k)).
    { unfold Retry.returned. change (gz_eof (Buf.consumed h k)) with (gz_eof h). rewrite eof,Z.eqb_refl.
      destruct (n-count (Step.joined len prior bytes)=?0);reflexivity. }
    rewrite eof,Z.eqb_refl,(proj2 (Z.eqb_neq _ _) error) in copy.
    destruct (len<=?got);cbn [orb negb] in copy;unfold Step.outcome in copy;rewrite returned in copy;exact copy.
Qed.
