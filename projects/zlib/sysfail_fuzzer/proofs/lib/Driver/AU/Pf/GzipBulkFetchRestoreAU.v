(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Frame Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadFuelSPf GzBoundS GzReadRun GzReadRunL GzRunS GzRunFacts ZHooksS
  GzipReadTicks GzipReadTurnProgress GzipBulkFetchResume.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnFetchP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2 GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFetchStepAU GzipBulkReadLoopAU
  GzipBulkReadHistoryAU GzipBulkFetchBufferAU GzipGetsFetchFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipBulkFetchStepAU. Module Loop:=GzipBulkReadLoopAU. Module F:=GzipAvailFrameAU.
Module Frame:=GzipBulkReadComposeAU. Module Buffer:=GzipBulkFetchBufferAU.
Local Notation len xs:=(Z.of_nat (length xs)). Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation fp d lib p g:=(gzfpA (tab d lib) p g).
Theorem run {rc:runConstT} resv D T0 f L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p base n g0
   R m st d lib fc g acc fuel saved code h dx sx Rx mx libx fcx :
  let remain:=n-len acc in
  let contents:=Loop.contents resv D L orig entry d0 lb lib0 fk lo B p base n g0 ra sp tp in
  let limit:=d_alloc_n d0+GzReadP.GZREAD_TICKS_S in
  0<D -> 0<remain -> n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  F.pre resv D T0 L orig entry st0 d0 lb lib0 fk ra sp tp fc0 lo B -> gz_in_heapA (tab d0 lib0) g0 lib0 ->
  Buffer.destination base n fk -> Frame.disjoint lib0 (GzReadP.in_buf base n) ->
  contents R m st d lib fc g acc -> GzipReadTurnProgress.state (S fuel) remain g d -> Loop.ticks f d0 n (S fuel) acc g d ->
  gz_have g=0 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> (gz_how g=LOOK \/ remain<2*gz_size g) ->
  S.returned resv D (Loop.budget d0 d) L R m d lb lib fk ra sp tp lo B p g f saved (code,h) dx sx Rx mx libx fcx ->
  contents Rx mx sx dx libx fcx h acc /\
  GzipReadTicks.bounded limit (GzReadTurnFetchP.rtf_K f fuel remain acc (code,h)) (ZHooksS.gs0 dx) /\
  (~(code= -1 /\ gz_have h=0) -> GzipReadTurnProgress.state fuel remain h dx).
Proof.
  intros remain contents limit depth active total enough original owned output separate resources measure tickbound empty live how.
  intros (gh & es & ran & facts & events & log & cost & count & schedule & cfg & fresh & kept & code_ok & skip & pos & file1 &
    held1 & lists & maps & effect & slots & current & pin1 & same & system & errno & synced).
  cbn [fst snd] in skip,pos.
  destruct resources as (parent & pinned & held & file & [again size] & mode & clear & low & space & prefix & suffix & past &
    klist & kblk & kmap & clock & position & self & members & old).
  pose proof (proj1 (proj2 (proj1 held)) mode) as (rh & _).
  pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & nonneg & capacity & _)].
  assert (budget_equal:Loop.budget d0 dx=Loop.budget d0 d-Z.of_nat (GzRunS.gz_ntick es)) by (unfold Loop.budget;lia).
  rewrite <-budget_equal in current.
  assert (width:0<remain<=32768) by (unfold remain;lia).
  assert (fit:0<=d_alloc_n dx<2^31).
  { unfold Loop.budget in capacity. pose proof current as [_ (_ & _ & _ & _ & _ & _ & _ & nonneg1 & room & _)].
    pose proof (GzReadSkipW.psiL_range g);pose proof (GzReadSkipW.psiL_range h).
    unfold GzReadRunL.gz_fetch_nL,GzReadRun.gz_chg in cost;cbn [snd] in cost.
    unfold GzReadP.GZREAD_TICKS_S,GzReadPW2.GZREAD_TICKS_W in *.
    destruct (GzReadRun.gz_exitR (code,h));[lia|].
    match type of cost with context [if ?test then _ else _]=>destruct test;lia end. }
  destruct (GzipBulkFetchResume.fields f d dx g code h gh es rh again size ran facts events count nonneg (proj2 fit))
    as (rh1 & again1 & size1 & self1 & members1).
  destruct (GzipBulkFetchResume.ticks limit f fuel remain acc d dx g code h gh es tickbound width empty live how ran synced facts
    (proj1 (proj2 file1)) fit) as (upper & tail).
  pose proof effect as [(_ & _ & _ & _ & heap1 & rel1 & _) _].
  pose proof (GzipGetsFetchFrameAU.kept D (Loop.budget d0 d) R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h
      parent held rel1 (proj2 held1) self1 fresh kept) as blocks.
  destruct (GzipBulkReadHistoryAU.join resv D T0 L orig R Rx entry st0 d0 lb lib0 fk ra sp tp fc0 lo B p g0
    m st d lib fc g mx sx dx libx fcx h (GzReadP.in_buf base n) (fp d lib p g) (fp d lib p g)
    depth separate original owned past kblk klist kmap self members old (proj1 clock) (fun a hit=>or_introl hit) (fun a hit=>hit)
    effect blocks lists maps self1 members1 fresh) as (past1 & kblk1 & klist1 & kmap1 & base1 & ids1 & fresh1).
  destruct (Buffer.preserve base n acc m mx L Rx _ lb libx fk output active total (conj prefix suffix) same heap1) as (prefix1 & suffix1).
  assert (have:0<=gz_have h<=131072).
  { pose proof (GzReadFuelSPf.size_bound h rh1) as sz;unfold GzReadM.GZ_RD_BUF_MAX in sz.
    pose proof rh1 as (_ & _ & _ & hv & window & _).
    destruct (Z_lt_dec 0 (gz_have h)) as [nonempty|zero];[specialize (window nonempty)|];lia. }
  assert (low1:GzBoundS.gz_lowU h) by (unfold GzBoundS.gz_lowU in *;rewrite skip,pos;destruct low;lia).
  assert (space1:GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP)
    by (unfold GzBoundS.gz_sum,GzBoundS.GZ_STEP;rewrite skip,pos;unfold remain in active;lia).
  assert (clock1:d_alloc_n d0<=d_alloc_n dx<=limit) by lia.
  split.
  - unfold contents,Loop.contents;cbv zeta. repeat first [solve [assumption|exact (proj1 rh1)|lia]|split].
  - split;[exact tail|]. intros continues.
    exact (proj1 (GzipReadTurnProgress.fetch f fuel remain g d dx code h gh es measure again empty live enough ran system cost count continues)).
Qed.
