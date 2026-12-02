(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Mem Cells Step Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzGrowS_proof GzipBulkDecompResume
  GzipBulkDecompTicks GzipBulkDecompProgress GzipReadTurnProgress GzipReadFileModel ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkProgressJoinAU GzipBulkReadHistoryAU GzipBulkDecompBufferAU
  GzipBulkDecompOutputAU GzipBulkDecompFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileHandleA.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Join:=GzipBulkProgressJoinAU. Module F:=GzipAvailFrameAU.
Module G:=GzCallAU. Module W:=GzReadSAUW2. Module U:=GzipDecompUserAU.
Module Buffer:=GzipBulkDecompBufferAU. Module Comp:=GzipBulkReadComposeAU.
Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io. Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Local Notation win d lib p g dst n:=(fun a=>fp d lib p g a \/ GzReadP.in_buf dst n a).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.

Theorem run {rc:runConstT} resv D T0 f L orig entry st0 d0 lb lib0 fk lo B p n g0 ra sp gp tp
  s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 R m st d lib fc g acc fuel code bytes h Rx mx sx dx libx fcx ms :
  let got:=len acc in let dst:=io+got in let remain:=n-got in let k:=len bytes in let clear:=gz_set_have 0 h in
  let Q:=Loop.exit D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 in
  4368<=D -> 0<remain<=32768 -> n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  F.pre resv D T0 L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> gz_in_heapA (tab d0 lib0) g0 lib0 ->
  Loop.holds resv D f L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Q fuel ->
  Loop.contents resv D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp tp R m st d lib fc g acc ->
  GzipReadTurnProgress.state (S fuel) remain g d -> Loop.ticks f d0 n (S fuel) acc g d ->
  gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=GZIP -> 2*gz_size g<=remain ->
  GzipBulkDecompProgress.observed f remain d g (code,bytes,h) dx -> W.rd_f2sA h dx ->
  U.Run.returned mx (tab dx libx) p dst remain bytes h -> (code= -1 \/ code=0) ->
  G.gz_bkeepA d dx lib (win d lib p g dst remain) -> G.gz_lkeepA d dx lib libx ->
  W.blk_mkeepA g h (tab d lib) (tab dx libx) -> (forall id e,ZHooksD.blk_lookup id (d_blocks dx)=Some e ->
      ZHooksD.blk_lookup id (d_blocks d)=Some e \/ d_alloc_n d<=Z.of_N id) ->
  F.post D sp tp L R lb lib fk (win d lib p g dst remain) lo m sx dx mx libx fcx B Rx ->
  (k<=remain -> GzipReadFileHandleA.room clear k -> exists writes,
    (forall a width,io<=a -> a+width<=io+n -> disjoint_from writes a width) /\
    evtF img Rx (Join.outcome resv D (Loop.budget d0 dx) L Rx mx sx dx lb libx fk lo B p clear dst got remain k code
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fcx writes) ms) ->
  impl Rx (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0
    (GzipBulkDecompTicks.progress f fuel remain acc (code,bytes,h)) dx) sx Q ms.
Proof.
  intros got dst remain k clear Q depth width size enough original owned ih resources measure ticks empty active how large
    observed file1 physical codes blocks lists maps fresh1 effect native.
  pose proof resources as (parent & pinned & held & file & [ea sz] & mode & skip & low & sum & prefix & suffix & past &
    lists0 & blocks0 & maps0 & clock & position & self & ids & fresh).
  pose proof physical as (_ & _ & _ & _ & have & out & _).
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & nonneg & capacity & _)].
  assert (room_ticks:d_alloc_n d+2<2^31) by (clear -capacity clock;unfold Loop.budget,GzReadPW2.GZREAD_TICKS_W,GzReadP.GZREAD_TICKS_S in *;lia).
  destruct (GzipBulkDecompResume.result f fuel remain acc (d_alloc_n d0+GzReadP.GZREAD_TICKS_S) d dx g code bytes h
     width enough empty active how large ea sz measure ticks observed have ltac:(tauto) nonneg room_ticks)
    as (count & used & pos1 & skip1 & mode1 & ea1 & sz1 & self1 & ids1 & follows).
  assert (high:io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  pose proof (Comp.static lib0 L orig _ lb fk entry io n (proj1 (proj1 original)) ltac:(clear -high size;lia)) as apart.
  pose proof (Comp.static lib L R _ lb fk m dst remain (proj1 (proj1 parent)) ltac:(clear -high size;unfold dst,remain;lia)) as apart1.
  destruct (GzipBulkReadHistoryAU.join resv D T0 L orig R Rx entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0
    m st d lib fc g mx sx dx libx fcx h (GzReadP.in_buf io n) (win d lib p g dst remain) (fp d lib p g)
    ltac:(clear -depth;lia) apart original owned past blocks0 lists0 maps0 self ids fresh (proj1 clock)
    ltac:(intros a [hit|buf];[now left|right;clear -buf;unfold GzReadP.in_buf,dst,remain,got in *;lia]) (fun _ v=>v) effect
    (Buffer.blocks d dx lib _ _ apart1 blocks) lists maps self1 ids1 fresh1)
    as (posted & bkeep & lkeep & mapping & identity & members & newest).
  destruct (Buffer.append resv D _ L R m st d lb lib fk ra sp tp fc lo B p g n acc bytes Rx sx dx mx libx fcx
    (proj1 width) size count parent held prefix effect out) as (data & tail).
  assert (room:GzipReadFileHandleA.room clear k).
  { change (gz_pos h+gz_skip h+0+k<=GZ_OFF_MAX). clear -pos1 skip1 position count size width;unfold GZ_OFF_MAX,GzBoundS.GZ_BND in *.
    unfold remain,got,k in *;lia. }
  assert (signed:SysState.s64 (gz_pos h+k)=gz_pos h+k).
  { apply GzGrowS_proof.s64_id. clear -low pos1 position empty skip skip1 count size width. destruct low as [_ lower]. unfold GzBoundS.GZ_BND in position. unfold got,remain,k in *;lia. }
  destruct (native count room) as (writes & away & route).
  unfold GzipBulkDecompTicks.progress;cbv beta iota zeta. rewrite have. fold k clear.
  eapply (Join.run resv D f L orig entry d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fuel Rx mx sx dx libx fcx clear acc bytes code ms writes);try eassumption.
  intros more. destruct (follows more) as [next next_ticks].
  assert (length_out:len (acc++bytes)=got+k) by (unfold got,k;rewrite length_app,Nat2Z.inj_add;reflexivity).
  unfold Join.continuing;cbv zeta. split.
  - rewrite length_out;replace (n-(got+k)) with (remain-k) by (unfold remain;ring);exact next.
  - split.
    + unfold Loop.ticks;rewrite length_out;replace (n-(got+k)) with (remain-k) by (unfold remain;ring);exact next_ticks.
    + split;[exact file1|]. split;[exact (conj ea1 sz1)|]. split;[exact mode1|]. split;[change (gz_skip h=0);lia|].
      split;[destruct low as [nn lo0];change (0<=gz_skip h /\ 0<=SysState.s64 (gz_pos h+k)+0);rewrite signed;lia|].
      split;[change (SysState.s64 (gz_pos h+k)+gz_skip h+0<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP);rewrite signed;clear -position count width size pos1 skip1;unfold GzBoundS.GZ_STEP,remain in *;lia|].
      split;[lia|]. split;[change (SysState.s64 (gz_pos h+k)+gz_skip h<=GzBoundS.GZ_BND+len (acc++bytes));rewrite signed,length_out;lia|].
      exact (conj identity (conj members newest)).
Qed.
