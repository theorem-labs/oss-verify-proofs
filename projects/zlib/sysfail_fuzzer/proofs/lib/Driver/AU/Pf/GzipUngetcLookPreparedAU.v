(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookPush GzipUngetcTail GzStateBlkA LibBlkMapA GzBoundS GzRunFacts GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcLookCallAU GzipRuntimePinAU GzipReadRetryReportAU
  GzipGetcIdleAU GzipGetcCallerAU GzipGetsFetchFrameAU.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation thread := (wz RATP_A).
Local Notation pre := GzipGetcCallerAU.pre.
Local Notation post := GzipGetcIdleAU.native_post.
Local Notation hand := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (d_blocks d) lib) p g).
Theorem restore {rc:runConstT} resv D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g v h :
  bv_unsigned ra mod 2=0 -> 0<D -> 0<=d_alloc_n d -> d_alloc_n d+4<2^31 -> d_alloc_n d+4+Tnew<2^31 ->
  d_steps d<=65536 -> GzBoundS.gz_runU (d_steps d-1) g -> gz_have g=0 -> gz_mode g=GZ_READ ->
  GzipUngetcTail.space h -> GzipUngetcLookCallAU.observed d g (v,h) dx ->
  pre resv D T L R m st d lb lib fk ra sp thread fc lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread ->
  hand m d lib p g -> post D sp thread L R lb lib fk (fp d lib p g) lo m sx dx now libx fcx B Rx -> hand now dx libx p h ->
  pre resv D Tnew L Rx now sx dx lb libx fk ra sp thread fcx lo B /\ GzBoundS.gz_bndU h /\ GzCallAU.gz_bkeepA d dx lib (fp d lib p g) /\
  gz_self h=gz_self g /\ (forall b,List.In b (gz_blks h) -> List.In b (gz_blks g) \/ d_alloc_n d<=Z.of_N b) /\ d_alloc_n d<=d_alloc_n dx.
Proof.
  intros even deep nonnegative headroom budget steps bounds empty mode room observed parent pin prior outer current.
  destruct observed as (gh & es & model & log & relation & events & tick & cost & sch & cfg & count & fresh & survivors).
  destruct relation as (((rh & msg) & order & self) & wide). cbn [snd] in rh,self,order.
  assert (range:d_alloc_n d<=d_alloc_n dx<=d_alloc_n d+4).
  { rewrite count,tick;unfold GzRunFacts.gz_tick_end;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq;lia. }
  assert (with_io:post D sp thread L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a) lo m sx dx now libx fcx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply GzCallInstSAU.gzc_apres_monoA|exact outer|intros;now left]. }
  split;[eapply (proj1 (GzipReadRetryReportAU.next_budget resv D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g 0 ra
    even deep ltac:(lia) parent pin prior with_io sch cfg (proj1 range) ltac:(lia)))|].
  split;[eapply (GzipUngetcLookPush.bounded (d_steps d) g h v _ _ _ steps bounds empty (proj1 (proj1 (proj2 (proj1 prior)) mode)) rh room model)|].
  pose proof (proj1 outer) as (_ & _ & _ & _ & _ & tables & _).
  split;[exact (GzipGetsFetchFrameAU.kept D T R L m st d lb lib fk ra sp thread fc lo B resv p g dx libx h parent prior tables (proj2 current) self fresh survivors)|].
  split;[exact self|]. split;[|exact (proj1 range)].
  intros b member;pose proof (Permutation_in b order member) as survived.
  destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b survived) as [old|allocated];[now left|right].
  eapply GzLiftSeqP.gzl_granted_ge;[exact events|exact nonnegative|lia|exact allocated].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcLookRoom GzipUngetcLookStatus GzEAKeepLoad GzRdSFuel GzReadSzPf SysState DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcChainAU GzipGetcInvokeAU.
Theorem active {rc:runConstT} resv D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g v h ch :
  bv_unsigned ra mod 2=0 -> 0<D -> 0<=d_alloc_n d -> d_alloc_n d+4<2^31 -> d_alloc_n d+4+Tnew<2^31 ->
  d_steps d<=65536 -> GzBoundS.gz_runU (d_steps d-1) g -> gz_have g=0 -> gz_how g=LOOK -> gz_mode g=GZ_READ ->
  GzipGetcInvokeAU.conditions g -> SysState.sys_wf (DslZlibS.zt_sys (d_t d)) -> ~GzipUngetcLookStatus.stopped ch h ->
  GzipUngetcLookCallAU.observed d g (v,h) dx ->
  pre resv D T L R m st d lb lib fk ra sp thread fc lo B -> GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m thread ->
  hand m d lib p g -> post D sp thread L R lb lib fk (fp d lib p g) lo m sx dx now libx fcx B Rx -> hand now dx libx p h -> GzCallAU.gz_lkeepA d dx lib libx ->
  GzipGetsFetchFrameAU.tracked D L lb fk lo B p 0 sp thread R m d lib g Rx now sx dx libx h /\ pre resv D Tnew L Rx now sx dx lb libx fk ra sp thread fcx lo B /\
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU now thread /\ GzBoundS.gz_bndU h /\
  GzipUngetcTail.space h /\ GzipGetcInvokeAU.conditions h /\ gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\ GzRdSFuel.GZ_RD_SFUEL h=GzRdSFuel.GZ_RD_SFUEL g /\ d_alloc_n dx<=d_alloc_n d+4.
Proof.
  intros even depth initial budget future steps bound empty how mode cond wf running observed parent pinned old outer updated maps.
  pose proof observed as (gh & es & model & log & relation & events & tick & cost & sch & cfg & count & fresh & kept).
  pose proof (proj1 (proj2 (proj1 old)) mode) as (read & _).
  pose proof (GzipGetcInvokeAU.msgok m d lib p g old) as msg.
  destruct (GzipUngetcLookRoom.active ch g (ZHooksS.gs0 d) v h gh (conj read msg) (proj2 cond) (proj1 cond) wf how empty model (proj1 (proj1 (proj1 relation))) running)
    as (space & eof & cold & pos & skip & fuel).
  destruct (restore resv D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g v h even depth initial budget future
    steps bound empty mode space observed parent pinned old outer updated) as (_ & bounded & own & self & members & growth).
  assert (spent:d_alloc_n dx<=d_alloc_n d+4) by (rewrite count,tick;unfold GzRunFacts.gz_tick_end;rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq;lia).
  destruct (GzipUngetcChainAU.current resv D T Tnew L R Rx m now st sx d dx lb lib libx fk ra sp fc fcx lo B p g h depth even parent pinned old outer own maps self members sch cfg growth ltac:(lia))
    as (history & ready & pin).
  exact (conj history (conj ready (conj pin (conj bounded (conj space (conj (conj eof cold) (conj pos (conj skip (conj fuel spent))))))))).
Qed.
