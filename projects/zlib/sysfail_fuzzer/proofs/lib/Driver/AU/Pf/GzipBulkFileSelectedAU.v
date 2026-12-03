(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadTurnProgress GzBoundS DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzDpostSeqAU GzWriteSAU GzReadSAUW2 GzReadSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkProgressCallAU GzipBulkProgressAU GzipBulkReadLoopAU GzipReadPrefixOutputAU
  GzipAvailFrameAU GzipReadBufferLoopFrameAU GzipGetcInvokeAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFuelSPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileBindAU GzipBulkFileServiceAU GzipBulkFileTraceAU GzipBulkFileReturnedAU
 GzipBulkFileResumeAU GzipBulkReadSelectAU GzipBulkReadSpillAU GzipReadFrameAU GzipBulkReadHistoryAU GzipReadRetryFactsAU GzipBulkProgressResultAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module Loop:=GzipBulkReadLoopAU. Module Select:=GzipBulkReadSelectAU.
Module Progress:=GzipBulkProgressResultAU. Module P:=GzipBulkProgressAU. Module Fr:=GzipReadFrameAU.
Module Service:=GzipBulkFileServiceAU. Module Trace:=GzipBulkFileTraceAU. Module Bind:=GzipBulkFileBindAU.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation wz:=(Z_to_bv 64). Local Notation io:=AddrAUS.d_sc_io.
Local Notation img:=psegsAUS. Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Local Notation window d lib p g n:=(fun a=>fp d lib p g a \/ GzReadP.in_buf io n a).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl:=AU.D6A.ImplA.implMDA.
Section Turn.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (f:nat) (L:AU.AsanW.ABase.alayout) (orig:footprint)
  (entry:word->option byte) (d0:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) (lb lib0:list (AsanCtrl.aptr*Z*Z)) (fk:list AU.AsanW.ABase.ablock)
  (lo B p base n:Z) (g0:gzst) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation exit_:=(Loop.exit D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Theorem turn st0 fc0 :
  33136<=D -> n<=32768 -> (base=io \/ n=1) ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> hand entry d0 lib0 p g0 ->
  Loop.turn resv D f L orig entry d0 lb lib0 fk lo B p base n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 exit_ GzReadLoopInvP.C_COPYD.
Proof.
  intros depth size placed original held0 fuel ih R m st d lib fc g acc ms width oldfuel ready ticks case_.
  set (got:=len acc) in *. set (left:=n-got) in *. set (T:=Loop.budget d0 d).
  pose proof (proj2 ready) as contents.
  destruct ready as (head & pre & pinned & held & file & flags & read & skip & low & sum & prefix & [old tail] &
     prior & lists0 & blocks0 & maps0 & clocks0 & upper0 & self0 & owners0 & fresh0).
  fold T in pre. fold got left in head,tail,upper0.
  pose proof (proj1 (proj2 (Select.choices g left width)) case_) as choice.
  destruct case_ as (empty & alive & nonlook & enough & copy). rewrite Z.min_l in enough by lia.
  assert (live:gz_eof g=0 \/ gz_avail_in g<>0) by (destruct (Z.eq_dec (gz_eof g) 0),(Z.eq_dec (gz_avail_in g) 0);tauto).
  pose proof (GzReadFuelSPf.size_bound g (proj1 ((proj1 (proj2 (proj1 held))) read))) as size_g.
  assert (positive:0<gz_size g).
  { destruct (Z.eq_dec (gz_size g) 0) as [zero|nz];[destruct (proj2 flags zero);tauto|lia]. }
  assert (address:base=io) by (destruct placed;[assumption|unfold left,got in *;lia]).
  subst base.
  assert (image_hi:io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (physical_io:0<io /\ io+32768<2^64) by (split;apply Z.ltb_lt;reflexivity).
  assert (disjoint:GzipBulkReadComposeAU.disjoint lib0 (GzReadP.in_buf io n)) by
    (eapply GzipBulkReadComposeAU.static;[exact (proj1 (proj1 original))|lia]).
  pose proof pre as [(_ & _ & unique & _ & _ & _ & _ & _ & _ & _) (_ & _ & _ & _ & _ & _ & _ & nonnegative & budget & _ & ids & _)].
  assert (ticks_left:GzOpenS.GZERROR_TICKS<=T /\ 1<=T).
  { unfold T,Loop.budget,GzOpenS.GZERROR_TICKS,GzReadP.GZREAD_TICKS_S,GzReadPW2.GZREAD_TICKS_W in *;lia. }
  assert (raw_room:d_alloc_n d+1<2^31) by lia.
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) pre held)
    as (above & within & floor & room & _).
  set (regs:=Fr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
  apply AU.Sp.A_zallocA.implMDA_prefix. eapply evtF_mono.
  - apply (Select.run resv D T L R m st d lb lib fk ra sp gp tp lo B p g (io+got) got left
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ltac:(lia) width pre pinned held read head).
  - intros at_file (mf & pad & link & t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & temp & t3 & t4 & t5 & t6 & fr &
      machine & _ & direct & stage & framed & parent & pin1 & hand1 & spill & mono).
    specialize (direct (or_introl choice));subst a2;rewrite choice in machine. subst at_file.
    destruct (GzipBulkReadSpillAU.keep resv D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp tp R m mf st d lib fc g acc
      ltac:(unfold got,left in *;lia) ltac:(lia) contents (framed (fun _=>False)) parent pin1 hand1 spill mono)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & prefix1 & [rest tail1] & staged_post & _).
    fold got left in tail1. pose proof (proj1 (proj1 (proj1 tail1))) as wordsize. change (length rest=Z.to_nat left) in wordsize.
    assert (bytes_left:len rest=left) by (rewrite wordsize,Z2Nat.id;lia).
    eapply (Bind.run resv R mf d lib p g f fuel left acc st);[exact hand1|exact read|exact empty|exact file|exact width|exact live|exact copy|exact enough|].
    pose proof (Service.call resv D T L R mf st d lb lib fk lo B p g got rest got left ra sp link gp tp t0 t1 t2 (wz left) a1 a3 a4 a5 a6 a7 temp t3 t4 t5 t6 fr fc
      depth (proj1 ticks_left) ltac:(unfold got;lia) ltac:(lia) ltac:(unfold left in *;lia) read parent pin1 hand1 ltac:(rewrite wordsize;exact tail1)) as native.
    rewrite bytes_left in native. eapply AU.D6A.ImplAKit.implMDA_mono.
    + eapply (Trace.run resv R mf d lib p g left st _ _ ltac:(lia) hand1 read file nonnegative raw_room unique);exact native.
    + intros [[[code bytes] h] dx] sx Rx last [body observation].
      change (Trace.observed d g left (code,bytes,h) dx) in observation.
      destruct (GzipBulkFileReturnedAU.prepare resv D T L R mf st d lb lib fk lo B p g n acc ra sp gp tp temp fr fc pad regs code bytes h dx sx Rx last
        ltac:(lia) (proj1 width) size empty read eq_refl parent pin1 hand1 (proj1 stage) prefix1 body observation)
        as (libx & fcx & fx & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & state &
            prex & pinx & handx & postx & lists & blocks & framex & output & tailx & codes & mode1 & sum1 & used & ordinary).
      fold left got in state,framex,used,ordinary. set (mx:=ms_mem last) in *.
      replace (T+d_alloc_n d-d_alloc_n dx) with (Loop.budget d0 dx) in prex by (unfold T,Loop.budget;ring).
      pose proof observation as (fresh & sched & cfg & clock & owners & self & ghost).
      assert (map1:GzReadSAUW2.blk_mkeepA g h (tab d lib) (tab dx libx)).
      { eapply (GzipReadRetryFactsAU.map L Rx sx mx d dx lb lib libx fk g h);first
        [exact (proj1 (proj1 prex))|exact (proj1 (proj2 (proj1 parent)))|exact (proj1 (proj2 (proj1 prex)))|exact ids|
         exact (proj2 hand1)|exact (proj2 handx)|exact lists|exact fresh]. }
      destruct (GzipBulkReadHistoryAU.join resv D GzReadPW2.GZREAD_TICKS_W L orig R Rx entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0
        mf st d lib fc g mx sx dx libx fcx h (GzReadP.in_buf io n) (window d lib p g n) (fp d lib p g)
        ltac:(lia) disjoint original (proj2 held0) staged_post blocks0 lists0 maps0 self0 owners0 fresh0 (proj1 clocks0)
        (fun _ hit=>hit) (fun _ hit=>hit) postx blocks lists map1 self owners fresh)
        as (fullpost & fullblocks & fulllists & fullmap & fullself & fullowners & fullfresh).
      assert (space:GzipReadFileHandleA.room h (len bytes)).
      { unfold GzipReadFileHandleA.room;rewrite sum1;unfold GzBoundS.GZ_BND,GzBoundS.GZ_STEP,GZ_OFF_MAX in *;lia. }
      eapply (Progress.run resv D f L orig entry d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        fuel Rx mx sx dx libx fcx h acc bytes code last);
        [lia|exact width|exact used|exact size|exact ih|exact prex|exact handx|exact fullpost|exact fulllists|exact fullblocks|exact fullmap|
         exact output|exact tailx| |].
      * intros more. unfold P.stopped in more;apply Bool.orb_false_iff in more;destruct more as [short ok];apply Z.eqb_neq in short,ok.
        assert (code0:code=0) by tauto. destruct (ordinary code0) as (r & sy & er & trace & normal & same & unchanged).
        pose proof (proj1 (proj1 handx)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
          _ & _ & _ & _ & _ & _ & ranges & _).
        subst h dx. eapply (GzipBulkFileResumeAU.resume f d0 n g0 fuel acc g d r bytes sy er);first [eassumption|lia].
      * rewrite state. apply (P.run resv D (Loop.budget d0 dx) L Rx mx sx dx lb libx fk lo B p h (io+got) got left (len bytes) code pad
          ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 GzipBulkFileEntryAU.link u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 temp u3 u4 u5 u6 fx fcx);
          first [assumption|unfold left,got in *;lia].
Qed.
End Turn.
