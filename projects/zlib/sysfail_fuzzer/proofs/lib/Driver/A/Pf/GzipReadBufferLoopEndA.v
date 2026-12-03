(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileRetryModel GzGrowS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallInstSA GzStateA GzWriteSA GzRepsCA GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAtEofHandleA GzipReadAtEofWalkA GzipReadFrameA
  GzipReadBufferLoopFrameA GzipReadFileStartFrameA GzipReadFileReportedReturnA GzipReadPrefixOutputA GzipReadPrefixFinishA
  GzipReadPrefixUpdateA GzipUngetcCallA GzipGetcInvokeA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module F := GzipReadFrameA.
Module Frame := GzipReadBufferLoopFrameA.
Module Finish := GzipReadPrefixFinishA.
Module Update := GzipReadPrefixUpdateA.
Module Retry := GzipReadFileRetryModel.
Local Notation io := AddrAS.d_sc_io.
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation wz := (Z_to_bv 64).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation count xs := (Z.of_nat (length xs)).

Lemma fields m map p g :
  rep m map p g -> gz_mode g=GZ_READ ->
  rw_cells psegsAS m p [C4 (wz (gz_have g))] /\
  rw_cells psegsAS m (p+88) [C4 (wz (gz_eof g))] /\ rw_cells psegsAS m (p+92) [C4 (wz (gz_past g))] /\
  rw_cells psegsAS m (p+72) [C4 (wz (gz_how g))] /\ rw_cells psegsAS m (p+120) [C4 (wz (gz_err g))] /\
  rw_cells psegsAS m (p+144) [C4 (wz (gz_avail_in g))] /\ gz_s32 (gz_eof g) /\ gz_s32 (gz_how g) /\ gz_s32 (gz_err g).
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad & pad2 & zr1 & zr2 &
    self & cells & _ & _ & _ & _ & ranges & _) mode.
  assert (read:GzStateP.gz_rd g=true) by (unfold GzStateP.gz_rd;rewrite mode,Z.eqb_refl;reflexivity).
  split.
  - replace p with (p+Z.of_nat 0) at 1 by lia. exact (GzipUngetcCallA.field m p _ 0%nat _ cells eq_refl).
  - pose proof (GzipUngetcCallA.field m p _ 88%nat _ cells eq_refl) as eof.
    change (rw_cells psegsAS m (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_eof g) ef))]) in eof;rewrite read in eof.
    pose proof (GzipUngetcCallA.field m p _ 72%nat _ cells eq_refl) as how.
    change (rw_cells psegsAS m (p+72) [C4 (wz (GzStateP.pick (GzStateP.gz_rd g) (gz_how g) hw))]) in how;rewrite read in how.
    split;[exact eof|]. split;[exact (GzipUngetcCallA.field m p _ 92%nat _ cells eq_refl)|].
    split;[exact how|]. split;[exact (GzipUngetcCallA.field m p _ 120%nat _ cells eq_refl)|].
    split;[exact (GzipUngetcCallA.field m p _ 144%nat _ cells eq_refl)|].
    destruct ranges as (_ & _ & _ & _ & _ & _ & _ & _ & how' & _ & _ & eof' & _ & _ & _ & _ & _ & _ & err' & _).
    exact (conj eof' (conj how' err')).
Qed.

Lemma restore_past {rc:runConstT} (keep:bool) resv D T L R m final st d lb lib fk ra sp tp fc lo B p g :
  4368<=D -> GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> gz_mode g=GZ_READ -> munch [(p+92,p+96)] m final -> wmono psegsAS m final ->
  rw_cells psegsAS final (p+92) [C4 (wz (if keep then gz_past g else 1))] ->
  handle final d lib p (if keep then g else gz_set_past 1 g).
Proof.
  intros depth parent hand mode changed wm field.
  destruct (Frame.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth parent hand)
    as (above & upper & floor & stack & owned).
  set (past:=if keep then gz_past g else 1) in *.
  assert (result:(if keep then g else gz_set_past 1 g)=gz_set_past past g)
    by (unfold past;destruct (keep);[destruct g|];reflexivity). rewrite result.
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & laws).
  pose proof rh as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bit & _).
  assert (flag:past=0 \/ past=1) by (unfold past;destruct (keep);[exact bit|now right]).
  split;[|exact (proj2 hand)]. split;[|split].
  - eapply GzipReadAtEofHandleA.represented_past with (sp:=bv_unsigned sp)(lo:=lo)(m:=m);
      first [eassumption|exact (proj1 (proj1 hand))|unfold gz_s32;lia|idtac].
    all: try solve [assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia].
    eapply munch_weaken;[|exact changed]. intros a away;cbn [outside] in *;tauto.
  - intros _. split;[|exact laws]. eapply (proj1 (GzGrowS_proof.rhinvE_past _ _ (conj rh (GzipGetcInvokeA.msgok m d lib p g hand)) flag)).
  - intros write. change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate.
Qed.

Lemma restored {rc:runConstT} resv D T L R m final st d lb lib fk ra sp tp fc lo B p g :
  4368<=D -> GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g -> gz_mode g=GZ_READ -> munch [(p+92,p+96)] m final -> wmono psegsAS m final ->
  rw_cells psegsAS final (p+92) [C4 (wz (if gz_eof g=?0 then gz_past g else 1))] ->
  handle final d lib p (if gz_eof g=?0 then g else gz_set_past 1 g).
Proof. apply (restore_past (gz_eof g=?0)). Qed.

Theorem finish {rc:runConstT} {T:Z} resv D L R m st d lb lib fk lo B p n g (out:list Z) suffix (header:bool)
    ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0 j8 j56 v2 dest v4 v9 link
    t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :
  let len:=n-count out in let top:=bv_unsigned sp in
  4368<=D -> 0<=count out<n -> n<=32768 -> gz_mode g=GZ_READ -> gz_how g=COPY -> gz_have g=0 -> gz_avail_in g=0 ->
  (if header then gz_eof g<>0 else gz_eof g<>0 \/ gz_err g<>0) ->
  GzipReadFileStartFrameA.pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  handle m d lib p g ->
  F.grd_st_preA p m R top lo (F.grd_spill2A j0 j8 j56 p++F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
  GzReadSA.buf_bytesA io out m -> rw_cells psegsAS m (io+count out) [CB (Z.to_nat len) suffix] ->
  evtF psegsAS R (GzipReadFileReportedReturnA.result D L R m d lb lib fk p g n lo B ra sp gp tp
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 out (snd (Retry.returned n out g)) d st R)
    (F.grd_ms2A (if header then AddrAS.f_gz_read+848 else Update.target (gz_err g))
      p v2 dest v4 (wz len) (wz (count out)) v9 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros len top depth progress width mode how empty avail stop pre hand spill prefix window.
  destruct (fields m _ p g (proj1 (proj1 hand)) mode) as (have & eof & past & howf & err & availf & eof32 & how32 & err32).
  rewrite empty in have. assert (ordinary:gz_how g<>2) by (rewrite how;discriminate).
  eapply evtF_mono with (P:=Finish.finished p lo (gz_eof g) (gz_past g)
    sp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp t0 t1 t2 a6 a7 t3 t4 t5 t6 fr fc m (wz (count out))).
  - destruct header.
    + rewrite avail in availf. eapply evtF_mono.
      * eapply GzipReadAtEofWalkA.finish with (hw:=gz_how g)(ef:=gz_eof g)(er:=gz_err g)(pa:=gz_past g);first [eassumption|unfold len;lia|now left].
      * intros ms (y2 & y3 & y4 & y5 & mf & -> & flag & changes & wm & valid & stack).
        unfold Finish.finished. rewrite (proj2 (Z.eqb_neq _ _) stop). exists (wz 1),y2,y3,y4,y5,mf.
        exact (conj eq_refl (conj flag (conj changes (conj wm (conj valid stack))))).
    + eapply Finish.stop with (how:=gz_how g)(avail:=gz_avail_in g);first [eassumption|unfold len;lia|tauto].
  - intros ms (y1 & y2 & y3 & y4 & y5 & mf & -> & flag & changes & wm & valid & stack).
    assert (away:io+n<=p).
    { pose proof (proj1 (Frame.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth pre hand)) as above.
      assert (io+32768<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity). lia. }
    assert (keep:forall a cs, a+Z.of_nat (cells_size cs)<=io+n -> rw_cells psegsAS m a cs -> rw_cells psegsAS mf a cs).
    { intros a cs above cells. eapply rw_cells_transport;[exact cells|exact changes|exact wm|]. cbn [disjoint_from];intuition lia. }
    assert (output:GzReadSA.buf_bytesA io out mf) by (apply keep;[cbn [cells_size csize];rewrite Nat.add_0_r;lia|exact prefix]).
    assert (tail:rw_cells psegsAS mf (io+count out) [CB (Z.to_nat len) suffix]).
    { apply keep;[cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id;unfold len;lia|exact window]. }
    eapply Frame.pack.
    + eapply Frame.caller with (resv:=resv)(T:=T)(ra:=ra);first [eassumption|lia|idtac].
      eapply munch_weaken;[|exact changes]. intros a away';cbn [outside] in *;intuition lia.
    + unfold Retry.returned. cbn [snd]. rewrite (proj2 (Z.eqb_neq (n-count out) 0) ltac:(lia));cbn [negb andb].
      replace (if negb (gz_eof g=?0) then gz_set_past 1 g else g) with (if gz_eof g=?0 then g else gz_set_past 1 g)
        by (destruct (gz_eof g=?0);reflexivity).
      eapply restored;first [exact pre|eassumption].
    + unfold Retry.returned. cbn [snd]. destruct (_ && _)%bool;exact mode.
    + exact output.
    + exact (GzipReadPrefixOutputA.joined_whole mf n out suffix ltac:(lia) output tail).
    + lia.
Qed.
