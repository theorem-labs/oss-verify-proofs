(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzBoundS GzReadRun GzReadM GzReadFuelSPf
  GzRunFacts GzReadRunPd GzReadDecompBPf ZHooksS GzStateBlkA GzipReadTurnProgress GzipReadTicks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2 GzReadReadW GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzReadSAU GzReadSAUW2 GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadHeadAU GzipGetcInvokeAU
  GzipGetcReadTraceAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module F:=GzipAvailFrameAU. Module W:=GzReadSAUW2.
Module Head:=GzipBulkReadHeadAU. Module Read:=GzipGetcReadTraceAU.
Local Notation img:=psegsAUS.
Local Notation table d lib:=(bmapA (d_blocks d) lib).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).

Lemma handle d lb lib m p g :
  W.rd_hpostW2A GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA snd p (([]:list Z),g) m (table d lib) ->
  GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib) -> GzReadRun.gz_rdWB g -> hand m d lib p g.
Proof.
  intros represented (unique & listed & ids) wb.
  apply (Read.returned_handle d lib m p [] g represented);[|exact wb].
  split;[exact unique|]. split;[|exact ids].
  intros id hit;destruct (listed id hit) as (k & known & _);exists k;split;[exact known|eapply bmapA_In;exact known].
Qed.

Lemma read_inputs d lib m p g : hand m d lib p g -> gz_mode g=GZ_READ ->
  GzReadRun.gz_rhinvE g /\ GzReadRun.gz_rdW g.
Proof.
  intros held mode. destruct (proj1 (proj2 (proj1 held)) mode) as (rh & wq & ui & wb & _).
  exact (conj (conj rh (GzipGetcInvokeAU.msgok m d lib p g held)) (conj wb (conj wq ui))).
Qed.

Lemma progress f n d lib m p g : 0<n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  hand m d lib p g -> gz_mode g=GZ_READ -> W.rd_f2sA g d -> GzipReadTurnProgress.state f n g d.
Proof.
  intros width fuel held mode (file & wf & errno). destruct (read_inputs d lib m p g held mode) as [inv reader].
  apply GzipReadTurnProgress.start;[|lia|exact fuel]. eapply GzReadFuelSPf.fj_intro;
    first [exact inv|exact reader|exact wf|exact (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 (proj1 held)) mode)))))|exact file].
Qed.

Lemma ticks f n d lib m p g : 0<n -> hand m d lib p g -> gz_mode g=GZ_READ -> W.rd_f2sA g d ->
  0<=d_alloc_n d -> d_alloc_n d+8<2^31 -> Loop.ticks f d n f [] g d.
Proof.
  intros positive held mode (_ & wf & _) low room. destruct (read_inputs d lib m p g held mode) as [inv reader].
  unfold Loop.ticks. cbn [length Z.of_nat]. rewrite Z.sub_0_r.
  pose proof (GzReadReadW.gz_read_loop_runW GzReadRunPd.gz_fetch_runPdL GzReadRunPd.gz_fetch_runPdS
    GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B f f n [] g positive (conj inv reader)) as runs.
  pose proof (GzReadReadW.rdl_Lr_le7 g) as bound.
  apply (GzipReadTicks.start _ _ _ _ _ (ZHooksS.gs0 d) _ runs wf low);cbn [ZHooksS.gs0 ZHooksS.gs_tick];unfold GzReadP.GZREAD_TICKS_S;lia.
Qed.

Lemma ready {rc:runConstT} resv D L R entry d st lb lib fk lo B p base n g
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m ms junk :
  0<n<=32768 -> gz_mode g=GZ_READ -> gz_skip g=0 -> GzBoundS.gz_bndU g -> GzipGetcInvokeAU.conditions g -> W.rd_f2sA g d ->
  Head.at_head R m lo p base 0 n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  rw_cells img m base [CB (Z.to_nat n) junk] ->
  F.post D sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf base n a) lo entry st d m lib fc B R ->
  Loop.ready resv D L R entry d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m st d lib fc g [] ms.
Proof.
  intros width mode clear [low bounded] cond dpre head pre pinned held dst first.
  unfold Loop.ready,Loop.contents,Loop.budget. cbn [length Z.of_nat]. rewrite Z.add_0_r,Z.sub_0_r.
  replace (d_alloc_n d+GzReadPW2.GZREAD_TICKS_W-d_alloc_n d) with GzReadPW2.GZREAD_TICKS_W by ring.
  do 9 (split;[assumption|]). split;[unfold GzBoundS.GZ_STEP;lia|].
  pose proof (rw_cells_bound img m base _ dst) as extent.
  change (0<=base /\ base+Z.of_nat (Z.to_nat n+0)<=2^64) in extent. rewrite Nat.add_0_r,Z2Nat.id in extent by lia.
  split;[unfold GzReadSAU.buf_bytesA;split;[split;[cbn;tauto|apply bytes_at_nil;lia]|];unfold wr_at;split;[lia|];split;[cbn;lia|intros j within;cbn in within;lia]|].
  split;[now exists junk|]. split;[exact first|]. split;[intros id e k _ _ mapped;eapply bmapA_In;exact mapped|].
  split;[intros id e lookup;left;exact lookup|]. split;[unfold W.blk_mkeepA;intros;reflexivity|]. split;[unfold GzReadP.GZREAD_TICKS_S;lia|].
  assert (have:0<=gz_have g) by (apply (GzReadSkipW.INVW_have_nonneg g);exact (read_inputs d lib m p g held mode)).
  split;[unfold GzBoundS.gz_sum in bounded;lia|]. split;[reflexivity|]. split;intros;now left.
Qed.
