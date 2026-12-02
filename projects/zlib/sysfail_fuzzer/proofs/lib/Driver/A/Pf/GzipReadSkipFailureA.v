(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells FP Walk Tac Mem Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadSkipLoopA GzipReadSkipFetchA
  GzipReadEntryA GzipReadBufferLoopFrameA GzipReadBufferLoopEndA GzipReadFileLoopRunA GzipReadFileLoopEntryA
  GzipReadAtSkipBufferFrameA GzipReadFileStartA GzipOpenSystemA GzipUngetcCallA GzipFetchSeriousA GzRdOpsNrLeafPfA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module S := GzipReadSkipLoopA.
Module Run := GzipReadFileLoopRunA.
Module Frame := GzipReadBufferLoopFrameA.
Module N := GzRdOpsNrLeafPfA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation back := (wz (AddrAS.f_gz_read+436)).

Theorem empty {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let SP:=bv_unsigned sp in
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_have g=0 ->
  S.saved resv D T L R st lb lib fk lo B p n ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc j ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (([],g),d) st R)
    (F.grd_ms1A (AddrAS.f_gz_read+436) p (wz io) (wz n) back gp tp t0 t1 t2
      (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros SP deep width mode empty (pre & pin & hand & frame & dst).
  destruct (GzipReadBufferLoopEndA.fields m _ p g (proj1 (proj1 hand)) mode) as (have & _).
  rewrite empty in have. pose proof frame as (block & (spill & free & valid & geometry & foot) & _ & fp).
  destruct (F.grd_spill1_mergeA _ _ _ _ _ spill) as (bytes & merged).
  eapply evtF_cut;[eapply GzipReadSkipFetchA.gz_read_skip_fetch_ret_none_walkA with (a0:=wz 0);eassumption|].
  intros ms ->. unfold F.grd_ms0A. eapply evtF_mono;[eapply GzipReadEntryA.gz_read_exit_walkA;
    exact (conj merged (conj free (conj valid (conj geometry foot))))|].
  intros ms (-> & whole). unfold SP;rewrite Z_to_bv_bv_unsigned.
  unfold Run.result;cbn [fst snd]. eapply Frame.pack.
  - eapply Frame.caller;first [exact pre|exact hand|exact (munch_refl _ _)|exact (wmono_refl _ _)|eassumption|lia].
  - exact hand.
  - exact mode.
  - unfold GzReadSA.buf_bytesA. split;[split;[cbn;tauto|apply bytes_at_nil;split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]]|].
    unfold wr_at;split;[apply Z.leb_le;reflexivity|]. split;[cbn;apply Z.leb_le;reflexivity|intros off range;cbn in range;lia].
  - now exists junk.
  - cbn;lia.
Qed.

Theorem guarded_read {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms :
  let SP:=bv_unsigned sp in let top:=SP + -272 in
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=0 ->
  0<gz_skip g -> gz_err g<>0 -> gz_err g<> -5 -> gz_again g=0 ->
  S.call resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (([],g),d) st R) ms.
Proof.
  intros SP top deep width mode zero eof pending err err5 no_retry
    (j & t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & pre & pin & hand & caller & dst).
  destruct (Frame.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g deep pre hand) as (above & bound & floor & room & owned).
  destruct (GzipReadBufferLoopEndA.fields m _ p g (proj1 (proj1 hand)) mode) as (_ & _ & _ & _ & error & _ & _ & _ & signed).
  pose proof (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _).
  pose proof (GzipUngetcCallA.field m p _ 76%nat _ cells eq_refl) as retry.
  change (rw_cells psegsAS m (p+76) [C4 (wz (gz_again g))]) in retry.
  rewrite no_retry in retry. pose proof caller as (block & (saved & free & valid & geo & foot) & apart & fp).
  pose proof geo as (_ & _ & ceiling & high & image_lo).
  assert (innergeo:N.nrl_geoA 208 top lo).
  { unfold N.nrl_geoA,top. fold SP in room. pose proof geo as (_ & alg & _). unfold HIGHMEM_LO in *.
    pose proof (@ATOP_lo rc);unfold ATOP_MIN in *;repeat split;try lia;Z.div_mod_to_equations;lia. }
  destruct (GzipOpenSystemA.interceptor resv D T L R st d lb lib fk lo B ra sp tp fc m ltac:(lia) pre) as (_ & image & stack & _).
  assert (innerfp:N.nrl_fpA R 208 top) by (split;[exact image|eapply rng_sub;[exact stack|unfold top,SP;lia|unfold top,SP;lia]]).
  assert (low:0<=p) by (assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia).
  assert (addr:bv_unsigned (wz p)=p) by (apply wa_unsigned;pose proof (@RunDraw.atop_range rc);lia).
  destruct (GzipReadFileLoopEntryA.setup_stack resv D T L R m st d lb lib fk lo B p g n ra sp tp (wz p) fc junk
    ltac:(lia) width ltac:(lia) addr pre pin hand dst) as (entry & recover).
  pose proof entry as (_ & _ & _ & _ & _ & _ & _ & _ & _ & base & _).
  unfold F.grd_ms1A,F.grd_ms0A. eapply evtF_cut.
  - eapply GzipFetchSeriousA.read with (lo:=lo)(err:=gz_err g);first [eassumption|left;unfold top,SP in *;lia].
  - intros ms (mf & -> & changes & wm & valid' & short). fold top SP in changes,short.
    rewrite ret_pc_even by (first [split;apply Z.leb_le || apply Z.ltb_lt;reflexivity|reflexivity]).
    assert (block':gz_blkA mf p).
    { eapply gz_blkA_munch;[exact low| |exact block|exact changes]. intros a inside.
      pose proof innergeo as (_ & _ & _ & base0 & _). pose proof block as (_ & _ & region).
      cbn [outside];unfold amem_rng,HIGHMEM_LO in *;intuition lia. }
    assert (saved':rw_cells psegsAS mf top _) by
      (eapply rw_cells_transport;[exact saved|exact changes|exact wm|cbn [disjoint_from];intuition lia]).
    pose proof (conj block' (conj (conj saved' (conj short (conj valid' (conj geo foot)))) (conj apart fp))) as spill.
    assert (stack_only:munch [(lo,SP)] m mf) by (eapply munch_weaken;[|exact changes];intros a off;cbn [outside] in *;unfold top,SP in *;intuition lia).
    destruct (recover mf (F.grd_spill1A j p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) eq_refl stack_only wm spill) as (parent & runtime & rep & dst' & first).
    eapply evtF_mono;[eapply (empty resv D T L R mf st d lb lib fk lo B p g n junk ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j);
      first [eassumption|exact (conj parent (conj runtime (conj rep (conj spill dst'))))]|].
    intros cut last. unfold Run.result in *. eapply GzipReadFileReportedReturnA.prefix;first [exact first|exact last|reflexivity].
Qed.

Theorem guarded {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc ms :
  let SP:=bv_unsigned sp in let top:=SP + -272 in
  4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_eof g=0 ->
  0<gz_skip g -> gz_err g<>0 -> gz_err g<> -5 -> gz_again g=0 ->
  S.call resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  evtF psegsAS R (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (([],g),d) st R) ms.
Proof.
  intros SP top depth width mode _ empty eof pending ne0 ne5 no_retry call.
  eapply guarded_read;first [eassumption].
Qed.



Theorem buffered {rc:runConstT} resv D T L R m st d lb lib fk lo B p g n junk ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  gz_mode g=GZ_READ -> 0<gz_have g<2^31 -> 0<gz_skip g ->
  S.saved resv D T L R st lb lib fk lo B p n ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc j ->
  evtF psegsAS R (S.frame resv D T L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc)
    (F.grd_ms1A (AddrAS.f_gz_read+436) p (wz io) (wz n) back gp tp t0 t1 t2
      (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m (bv_unsigned sp)).
Proof.
  intros mode bound pending context. pose proof context as (_ & _ & hand & (blk & (_ & _ & _ & _ & foot) & _ & fp) & _).
  pose proof (proj1 (proj1 hand)) as represented.
  destruct (GzipReadBufferLoopEndA.fields m _ p g represented mode) as (have & _).
  destruct represented as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & cells & _ & _ & _ & _ & ranges & _).
  pose proof (GzipUngetcCallA.field m p _ 112%nat _ cells eq_refl) as sk.
  change (rw_cells psegsAS m (p+112) [C8 (wz (gz_skip g))]) in sk.
  assert (signed:gz_s64 (gz_skip g)) by (unfold gz_ranges in ranges;tauto).
  eapply evtF_mono;[eapply GzipReadSkipFetchA.gz_read_skip_fetch_ret_have_walkA with (a0:=wz 0)(sk:=gz_skip g);
    first [eassumption|unfold gz_s64 in signed;lia]|].
  intros cut ->. exists j,back,t0,t1,t2,(wz (gz_skip g)),(wz (-1)),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr.
  exact (conj eq_refl context).
Qed.
