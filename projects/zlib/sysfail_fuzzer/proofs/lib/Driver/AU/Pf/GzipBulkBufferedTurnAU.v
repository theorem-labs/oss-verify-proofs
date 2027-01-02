(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBulkBufferedModel GzipBufferedRead GzipReadTicks GzipReadTurnProgress GzBoundS GzStateBlkA ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAU GzReadSAUW2 GzWriteSAU GzRepsCAU ZliftSKitA ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadComposeAU GzipBulkReadDestinationAU
 GzipBulkBufferedNativeAU GzipBulkBufferedCopyAU GzipBulkBufferedOutputAU GzipGetcCallerAU GzipReadBufferLoopFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Dst:=GzipBulkReadDestinationAU. Module Comp:=GzipBulkReadComposeAU.
Module M:=GzipBulkBufferedModel. Module Buf:=GzipBufferedRead. Module Move:=GzipBulkBufferedNativeAU. Module Output:=GzipBulkBufferedOutputAU.
Module W:=GzReadSAUW2. Module C:=GzCallAU.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation img:=psegsAUS.
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (tab d lib) p g).
Local Notation win base n d lib p g:=(fun a=>fp d lib p g a \/ GzReadP.in_buf base n a).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre:=GzipGetcCallerAU.pre.
Theorem run {rc:runConstT} resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 st0 fc0 :
  4368<=D -> 0<n<=32768 -> Dst.placed entry fk B base n ->
  pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.turn resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) GzReadLoopInvP.C_HAVE.
Proof.
  intros depth size placed0 original held0 fuel ih R m st d lib fc g acc ms width progress ready ticks have.
  set (got:=len acc) in *. set (left:=n-got) in *. set (dst:=base+got).
  destruct ready as (head & parent & pinned & held & file & conditions & mode & skip & low & sum & prefix & [junk tail] &
    previous & live & kept & blocks & time & cursor & self & ids & fresh).
  fold got left dst in head,tail.
  pose proof (proj1 ((proj1 (proj2 (proj1 held))) mode)) as rh.
  assert (positive:0<gz_have g) by (destruct rh as (_ & _ & _ & hv & _);unfold GzReadLoopInvP.C_HAVE in have;lia).
  set (k:=M.count left g). set (bytes:=Buf.bytes g k). set (h:=Buf.consumed g k). set (joined:=acc++bytes).
  pose proof (M.select left g width positive) as take;fold k in take.
  destruct (M.position g k rh low sum (proj1 take)) as (minimum & maximum).
  destruct (M.shift g k minimum maximum (proj1 take)) as (position & total & next_low);fold h in position,total,next_low.
  assert (length_ok:len bytes=k) by (apply Buf.bytes_length;[exact rh|exact (proj1 take)]).
  assert (measured:len joined=got+k) by (unfold joined,got;rewrite length_app,Nat2Z.inj_add,length_ok;reflexivity).
  pose proof (Dst.transport resv D GzReadPW2.GZREAD_TICKS_W L orig R entry m st0 st d0 d lb lib0 lib fk ra sp tp fc0 fc lo B p g0 base n
     placed0 ltac:(lia) original held0 previous) as placed.
  destruct (Dst.geometry resv D _ L R m st d lb lib fk ra sp tp fc lo B p g base n placed size depth parent held) as (_ & apart & stack_floor & _).
  destruct (Dst.geometry resv D _ L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0 base n placed0 size depth original held0) as (_ & _ & _ & disjoint).
  pose proof (GzipBulkBufferedCopyAU.run resv D _ L R m st d lb lib fk ra sp gp tp fc lo B p g base n got k junk s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ms
    depth ltac:(unfold got,left in *;lia) (proj2 size) eq_refl positive mode skip minimum maximum placed parent pinned held tail head) as native.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_mono;[exact native|].
  intros last (mf & data & changes & wm & valid & stack & route).
  fold left dst k bytes h in data,changes,route.
  pose proof (Output.append_at base m mf n p (bv_unsigned sp) acc bytes junk) as append.
  cbv zeta in append;fold got in append;rewrite length_ok in append.
  destruct (append ltac:(unfold left in *;lia) apart (or_introl stack_floor) changes wm prefix tail data) as (full & suffix). fold joined in full,suffix.
  assert (whole:munch [(base,base+n);(bv_unsigned sp-4368,bv_unsigned sp);(p,p+248)] m mf).
  { eapply munch_weaken;[|exact changes]. intros x out;cbn [outside fst snd] in *;unfold got,left,dst in *;intuition lia. }
  pose proof (Dst.caller resv D _ L R m mf st d lb lib fk ra sp tp fc lo B p g base n placed size depth parent held whole wm valid stack) as effect.
  destruct (Comp.through_handle resv (GzReadP.in_buf base n) (win base n d lib p g) (fp d lib p g) D GzReadPW2.GZREAD_TICKS_W L orig R R entry st0 d0 lb lib0 fk
     ra sp tp fc0 lo B p g0 st d m lib fc g st d mf lib fc ltac:(lia) disjoint original previous kept live self ids
     (fun _ member=>member) (fun _ member=>member) effect ltac:(intros id e hit;now left)
     ltac:(intros id e block _ _ hit;eapply bmapA_In;exact hit) ltac:(intros;assumption)) as (posted & bkeep & lkeep).
  assert (rem:n-len joined=left-k) by (unfold left;lia).
  destruct (M.done left k g) eqn:done.
  - destruct route as [represented abi]. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD R _ ZHooksD.G0 _ (joined,h) d st).
    + unfold Loop.model;rewrite M.turn by assumption. fold k h bytes joined. now rewrite done.
    + apply evtF_done. destruct abi as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fr & ->).
      exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fr,fc,mf,lib. split;[now rewrite measured|]. split;[exact posted|].
      split;[exact lkeep|]. unfold Loop.finish;rewrite rem. split;[exact represented|]. split;[exact bkeep|]. split;[exact full|].
      split;[unfold Move.result in *;destruct (negb (left-k=?0) && negb (gz_eof h=?0));exact blocks|].
      split;[eapply Output.joined_whole;[|exact full|exact suffix]|];unfold got,left in *;lia.
  - destruct route as [represented reached].
    assert (short:k<left) by (unfold M.done in done;apply Bool.orb_false_iff in done as [x _];apply Z.eqb_neq in x;lia).
    assert (static:base=AddrAUS.d_sc_io).
    { destruct placed as [same|(fb & rest & addr & single & _)];[exact same|]. unfold left,got in *;lia. }
    subst base.
    destruct (GzipReadBufferLoopFrameAU.reenter resv D _ L R m mf st d lb lib fk ra sp tp fc lo B p g n
      ltac:(lia) ltac:(lia) parent pinned held effect) as (next_pre & next_pin).
    assert (eqrun:forall hk gh,Loop.model (S fuel) f left acc g hk gh=Loop.model fuel f (n-len joined) joined h hk gh).
    { intros hk gh;unfold Loop.model;rewrite (M.turn _ _ _ _ hk fuel f left acc g width positive). fold k h bytes joined. now rewrite done,rem. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftTblA.zliftS_eqrunA with (m1:=Loop.model fuel f (n-len joined) joined h);[symmetry;apply eqrun|].
    apply (ih R mf st d lib fc h joined last).
    + rewrite rem;lia.
    + rewrite rem. exact (GzipReadTurnProgress.consumed _ _ _ _ _ progress (proj1 take) short).
    + unfold Loop.ready,Loop.contents;cbv zeta. rewrite rem. split.
      * rewrite measured. replace (AddrAUS.d_sc_io+(got+k)) with (dst+k) by (unfold dst;ring);exact reached.
      * do 9 (split;[first [exact next_pre|exact next_pin|exact represented|exact file|exact conditions|exact mode|exact skip|exact (next_low low)|now rewrite total]|]).
        split;[exact full|]. split;[rewrite <-rem;now exists (skipn (length bytes) junk)|].
        split;[exact posted|]. split;[exact lkeep|]. split;[exact bkeep|]. split;[exact blocks|]. split;[exact time|].
        split;[rewrite position,measured;change (gz_pos g+k+gz_skip g<=GzBoundS.GZ_BND+(got+k));lia|].
        exact (conj self (conj ids fresh)).
    + unfold Loop.ticks in *. eapply GzipReadTicks.ext;[apply eqrun|exact ticks].
Qed.
