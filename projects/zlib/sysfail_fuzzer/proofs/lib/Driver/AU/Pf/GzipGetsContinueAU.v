(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Cells Walk Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzGetsM GzipBufferedGets.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzReadSAU GzWriteSAU GzRepsCAU stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchCallerFrameAU GzipGetsBufferedCopyAU GzipGetsBufferedInputsAU
  GzipGetsLineCopyAU GzipGetsRefillWalkAU GzipGetcRangeAU GzipGetcIdleAU GzipGetcCallerAU
  GzipReadBufferLoopFrameAU GzipReadPrefixOutputAU GzipRuntimePinAU GzipGetsFetchedScanAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetsLineCopyA.
Import ListNotations. Local Open Scope Z_scope.
Module Copy := GzipGetsBufferedCopyAU.
Module Line := GzipBufferedGets.
Module W := GzipGetsRefillWalkAU.
Module FC := GzipFetchCallerFrameAU.
Module Op := stage_siteSA_io_proof.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation pc offset := (wz (AddrAUS.f_gzgets+offset)).
Local Notation count bs := (Z.of_nat (length bs)).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation pin := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation window d lib p g n := (fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a).

Definition at_next {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n prior old cursor outer ra sp gp tp fr fc ms :=
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in let k:=gz_have g in
  let bytes:=Line.chunk g left in let combined:=prior++bytes in let h:=GzGetsM.gz_x_consume k g in
  exists v0 v1 v2 b1 b2 b3 b4 b5 b6 b7 v3 v4 v5 v6 final,
    ms=MS (W.loop_regs p top (pc 404) gp tp v0 v1 v2 (wz p) b1 b2 b3 b4 b5 b6 b7
      (wz (io+off+k)) (wz 0) (wz k) (wz cursor) (wz 0) (left-k) v3 v4 v5 v6)
      fr (wz AddrAUS.f_gz_fetch) fc None final (seg_rom psegsAUS) /\
    handle final d lib p h /\ gz_have h=0 /\
    GzReadSAU.buf_bytesA io combined final /\ rw_cells psegsAUS final io [CB 32769 (GzStateP.zbytes combined++skipn (length combined) old)] /\
    FC.saved FC.gzgets p final R top lo outer /\ pre resv D T L R final st d lb lib fk ra sp tp fc lo B /\ pin final tp /\
    post D sp tp L R lb lib fk (window d lib p g n) lo m st d final lib fc B R /\
    munch [(io+off,io+off+k);(top-4240,top-144);(p,p+4);(p+8,p+24)] m final /\ wmono psegsAUS m final.

Theorem run {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n prior old cursor outer
    ra sp gp tp r6 r7 link t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in let k:=gz_have g in
  let bytes:=Line.chunk g left in let combined:=prior++bytes in let h:=GzGetsM.gz_x_consume k g in
  4528<=D -> n<=32768 -> 0<k<left -> GzGetsM.eol_index bytes 0=None -> gz_mode g=GZ_READ -> gz_skip g=0 ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  FC.saved FC.gzgets p m R top lo outer -> Z.of_nat (cells_size outer)=144 ->
  AddrAUS.img_hi<=cursor -> cursor+k<=lo -> rw_cells psegsAUS m (p+8) [C8 (wz cursor)] ->
  GzReadSAU.buf_bytesA io prior m -> rw_cells psegsAUS m io [CB 32769 old] ->
  evtF psegsAUS R (at_next resv D T L R m st d lb lib fk lo B p g n prior old cursor outer ra sp gp tp fr fc)
    (Copy.entry_at (io+off) top p cursor k left 0 r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top off left k bytes combined h depth width short miss mode skip parent pinned hand
    (block & (saved & free & valid & geo & fp) & apart & hfp) size low high ptr prior_data entire.
  change (rw_cells psegsAUS m (top-144) outer) in saved.
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  pose proof (Line.scan bytes 0) as scanned;rewrite miss in scanned;destruct scanned as (whole & _).
  pose proof (Line.chunk_length g left rh (proj1 short) ltac:(lia)) as amount;rewrite Z.min_l in amount by lia;fold bytes k in amount.
  pose proof (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) parent hand)
    as (above & upper & floor & room & _). fold top in room.
  pose proof geo as (_ & _ & ceiling & _ & _).
  assert (image:0<io /\ io+32769<=AddrAUS.img_hi /\ AddrAUS.img_hi<SHB /\ SHB<HIGHMEM_LO)
    by (repeat split;apply Z.leb_le || apply Z.ltb_lt;reflexivity).
  assert (offpos:0<=off) by (unfold off;lia).
  destruct (GzipGetsBufferedInputsAU.refill resv D T L R m st d lb lib fk ra sp tp fc lo B p g (n-off) cursor off old
    ltac:(lia) parent hand mode (proj1 short) ltac:(unfold left in *;lia) offpos ltac:(lia) ltac:(lia) ptr entire)
    as (raw & ready & length_ok & hwidth & ranges & _ & _ & _ & _ & lohigh & _ & have & pos & keep).
  assert (poslo:-2^63<=gz_pos g) by (pose proof (proj1 (proj2 ranges));unfold gz_s64 in *;lia).
  assert (poshi:gz_pos g+k<2^63) by (assert (bounds:gz_posbound g) by (unfold gz_ranges in ranges;tauto);unfold gz_posbound,GZ_OFF_MAX in bounds;lia).
  fold left bytes in ready;rewrite whole in ready.
  pose proof (Copy.transfer_at R (io+off) top p cursor lo (n-off) g r6 r7 link gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7
    t3 t4 t5 t6 fr fc m raw) as move.
  cbv zeta in move;fold left bytes k in move. rewrite miss,whole,amount,Z.min_l in move by lia.
  cbn [GzipGetsLineCopyA.found_at] in move. unfold GzipGetsLineCopyAU.next_offset,GzipGetsLineCopyAU.remaining in move.
  rewrite Z.eqb_refl,(proj2 (Z.eqb_neq (left-k) 0) ltac:(lia)) in move;cbn [negb andb] in move.
  eapply evtF_cut;[eapply move;first [eassumption|exact (proj1 fp)|unfold left in *;lia]|].
  intros ms (u0 & u1 & u2 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & u3 & u4 & u5 & u6 & final &
      -> & copied & empty & next & position & changes & wm & valid' & free'). rewrite Z.sub_diag in empty.
  assert (represented:handle final d lib p h).
  { unfold h. rewrite gzgets_siteP_runW.gzs43_consume_xfer. eapply GzipGetcRangeAU.pending_at with (m:=m)(addr:=cursor);
      [exact hand|exact mode|unfold k in *;lia|exact ptr|exact wm| |rewrite Z.sub_diag;exact empty|exact next|exact position].
    fold left bytes in keep;rewrite whole,amount in keep. apply keep.
    eapply munch_weaken;[|exact changes]. intros a away;clear -away;cbn [outside] in *;intuition lia. }
  assert (shadow:gz_blkA final p).
  { pose proof block as (_ & _ & bounds). unfold amem_rng in bounds.
    eapply gz_blkA_munch;[lia| |exact block|exact changes]. intros x band;cbn [outside].
    unfold HIGHMEM_LO,SHB,left in *;intuition lia. }
  assert (saved':rw_cells psegsAUS final (top-144) outer).
  { eapply rw_cells_transport;[exact saved|exact changes|exact wm|]. rewrite size;cbn [disjoint_from];unfold left in *;intuition lia. }
  assert (frame:FC.saved FC.gzgets p final R top lo outer)
    by exact (conj shadow (conj (conj saved' (conj free' (conj valid' (conj geo fp)))) (conj apart hfp))).
  assert (stack:stk psegsAUS final lo top).
  { pose proof (stk_release psegsAUS final lo (top-144) outer free' saved' ltac:(lia)) as restored.
    rewrite size in restored. replace (top-144+144) with top in restored by ring. exact restored. }
  assert (after:post D sp tp L R lb lib fk (window d lib p g n) lo m st d final lib fc B R).
  { eapply GzipReadBufferLoopFrameAU.caller;first [exact parent|eassumption|unfold left in *;lia|idtac].
    eapply munch_weaken;[|exact changes]. intros a away;fold top in away;cbn [outside] in *;unfold left in *;intuition lia. }
  destruct (GzipReadBufferLoopFrameAU.reenter resv D T L R m final st d lb lib fk ra sp tp fc lo B p g n
    ltac:(lia) ltac:(unfold left in *;lia) parent pinned hand after) as (pre' & pin').
  assert (suffix:rw_cells psegsAUS m (io+off) [CB (Z.to_nat (32769-off)) (skipn (length prior) old)]).
  { eapply Op.rw_cells_CB_suffixA. replace (length prior+Z.to_nat (32769-off))%nat with 32769%nat
      by (apply Nat2Z.inj;rewrite Nat2Z.inj_add,Z2Nat.id by (unfold left in short;lia);fold off;change (Z.of_nat 32769) with 32769;ring). exact entire. }
  assert (append_writes:munch [(io+off,io+off+count bytes);(top-4368,top);(p,p+248)] m final).
  { rewrite amount. eapply munch_weaken;[|exact changes]. intros a away;cbn [outside] in *;intuition lia. }
  pose proof (GzipReadPrefixOutputAU.append_at m final 32769 p top prior bytes (skipn (length prior) old)
    ltac:(fold off;rewrite amount;unfold left in *;lia) ltac:(lia) ltac:(lia) append_writes wm prior_data suffix copied)
    as (prefix & tail). fold combined in prefix,tail.
  assert (combined_size:count combined=off+k) by (unfold combined;rewrite length_app,Nat2Z.inj_add,amount;reflexivity).
  assert (full:rw_cells psegsAUS final io [CB 32769 (GzStateP.zbytes combined++skipn (length combined) old)]).
  { replace 32769%nat with (length combined+Z.to_nat (32769-count combined))%nat by (apply Nat2Z.inj;rewrite Nat2Z.inj_add,Z2Nat.id by (unfold left in short;lia);change (Z.of_nat 32769) with 32769;ring).
    apply Op.rw_cells_CB_appA;[exact prefix|]. rewrite skipn_skipn in tail.
    replace (length bytes+length prior)%nat with (length combined) in tail by (unfold combined;rewrite length_app;lia). exact tail. }
  eapply evtF_mono;[eapply W.call_empty;[exact shadow|exact hfp|exact (proj1 fp)|exact empty]|].
  intros called ->. exists u0,u1,u2,z1,z2,z3,z4,z5,z6,z7,u3,u4,u5,u6,final.
  split;[reflexivity|]. split;[exact represented|]. split;[change (gz_have g-k=0);unfold k;lia|].
  exact (conj prefix (conj full (conj frame (conj pre' (conj pin' (conj after (conj changes wm))))))).
Qed.

Theorem after_result {rc:runConstT} code observed resv D T L R m st d lb lib fk lo B p g n prior old outer
    ra sp gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc (known:GzipGetsFetchedScanAU.cursor_at observed m p) :
  let top:=bv_unsigned sp in let off:=count prior in let left:=n-off-1 in
  4528<=D -> n<=32768 -> 0<gz_have g<left -> GzGetsM.eol_index (Line.chunk g left) 0=None ->
  gz_mode g=GZ_READ -> gz_skip g=0 -> pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  pin m tp -> handle m d lib p g -> FC.saved FC.gzgets p m R top lo outer -> Z.of_nat (cells_size outer)=144 ->
  GzReadSAU.buf_bytesA io prior m -> rw_cells psegsAUS m io [CB 32769 old] ->
  evtF psegsAUS R (fun ms=>exists cursor,at_next resv D T L R m st d lb lib fk lo B p g n prior old cursor outer ra sp gp tp fr fc ms)
    (GzipGetsFetchedScanAU.start_with code observed p top g left (io+off) gp tp r6 r7 r8 r10 t0 t1 t2
      a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m).
Proof.
  intros top off left deep width short miss mode skip parent pinned hand saved size previous entire.
  assert (positive:0<=off) by (unfold off;lia).
  destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g ltac:(lia) parent hand)
    as (above & below & floor & space & _). fold top in space.
  assert (image:0<AddrAUS.img_hi /\ io+32769<=AddrAUS.img_hi) by (split;apply Z.ltb_lt || apply Z.leb_le;reflexivity).
  eapply evtF_cut.
  - exact (GzipGetsFetchedScanAU.run_with code observed resv D T L R m st d lb lib fk p g (n-off) (io+off) lo B ra sp gp tp
      r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc known ltac:(lia) parent hand mode (proj1 short) ltac:(unfold left in *;lia)).
  - intros ms (cursor & mx & u0 & u1 & u2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & u3 & u4 & u5 & u6 &
      -> & low & high & ptr & child & hx & scanned & monotone & good & free).
    fold left in high |- *. fold top in scanned,free |- *. rewrite Z.min_l by lia. rewrite Z.min_l in high by lia. rewrite miss.
    pose proof child as [(_ & _ & _ & _ & _ & sys & _) _].
    destruct (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & _).
    assert (stack_post:post D sp tp L R lb lib fk (window d lib p g n) lo m st d mx lib fc B R).
    { eapply GzipReadBufferLoopFrameAU.caller;[lia|unfold left in *;lia|exact parent|exact hand| |exact monotone|exact good|exact stack].
      eapply munch_weaken;[|exact scanned]. intros a away;cbn [outside] in *;intuition lia. }
    pose proof (proj2 (GzipReadBufferLoopFrameAU.reenter resv D T L R m mx st d lb lib fk ra sp tp fc lo B p g n
      ltac:(lia) ltac:(unfold left in *;lia) parent pinned hand stack_post)) as pinx.
    assert (stored:FC.saved FC.gzgets p mx R top lo outer).
    { destruct saved as (blk & (slots & _ & _ & geo & fp) & apart & hfp).
      split;[|split;[|exact (conj apart hfp)]].
      - eapply gz_blkA_munch;[lia| |exact blk|exact scanned].
        intros a band. pose proof (@ATOP_lo rc) as lower. unfold ATOP_MIN,HIGHMEM_LO in *.
        cbn [outside];split;[lia|exact I].
      - split;[|exact (conj free (conj good (conj geo fp)))].
        eapply rw_cells_transport;[exact slots|exact scanned|exact monotone|].
        change (disjoint_from [(top-2352,top-144)] (top-144) (Z.of_nat (cells_size outer))).
        rewrite size;cbn [disjoint_from];intuition lia. }
    assert (prefix:GzReadSAU.buf_bytesA io prior mx).
    { unfold GzReadSAU.buf_bytesA in *. eapply rw_cells_transport;[exact previous|exact scanned|exact monotone|].
      cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r;fold off;unfold left in *;intuition lia. }
    assert (array:rw_cells psegsAUS mx io [CB 32769 old]).
    { eapply rw_cells_transport;[exact entire|exact scanned|exact monotone|].
      change (disjoint_from [(top-2352,top-144)] io 32769);cbn [disjoint_from];intuition lia. }
    eapply evtF_mono.
    + exact (run resv D T L R mx st d lb lib fk lo B p g n prior old cursor outer ra sp gp tp r6 r7 (pc 476)
        u0 u1 u2 x1 x2 x3 x4 x5 x6 x7 u3 u4 u5 u6 fr fc deep width short miss mode skip child pinx hx stored size low high ptr prefix array).
    + intros ms (v0 & v1 & v2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & v3 & v4 & v5 & v6 & final &
        state & updated & empty & data & full & frame & pre' & pin' & post' & copied & mono).
      exists cursor,v0,v1,v2,b1,b2,b3,b4,b5,b6,b7,v3,v4,v5,v6,final.
      do 8 (split;[assumption|]).
      assert (changed:munch [(io+off,io+off+gz_have g);(top-4240,top-144);(p,p+4);(p+8,p+24)] m final).
      { eapply munch_trans;[eapply munch_weaken;[|exact scanned]|exact copied];intros a away;cbn [outside] in *;intuition lia. }
      assert (wm:=wmono_trans _ _ _ _ monotone mono). split;[|exact (conj changed wm)].
      destruct frame as (_ & (slots & free' & valid & _) & _).
      pose proof (stk_release psegsAUS final lo (top-144) outer free' slots ltac:(lia)) as released.
      rewrite size in released;replace (top-144+144) with top in released by ring.
      eapply GzipReadBufferLoopFrameAU.caller;[lia|unfold left in *;lia|exact parent|exact hand| |exact wm|exact valid|exact released].
      eapply munch_weaken;[|exact changed];intros a away;cbn [outside] in *;unfold left in *;intuition lia.
Qed.

Definition after_scan {rc:runConstT} := @after_result rc (wz 0).

Definition after_fetch {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n prior old outer
    ra sp gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  @after_scan rc None resv D T L R m st d lb lib fk lo B p g n prior old outer
    ra sp gp tp r6 r7 r8 r10 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc I.
