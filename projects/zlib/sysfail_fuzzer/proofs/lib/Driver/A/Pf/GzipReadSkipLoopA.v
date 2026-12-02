(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Mem FP Cells Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadAtSkipBufferModel GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzWriteSA GzRepsCA GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadEntryA GzipReadBufferedA
  GzipReadAtSkipBufferWalkA GzipReadAtSkipBufferHandleA GzipReadAtSkipBufferFrameA GzipReadBufferLoopFrameA
  GzipReadSourceA GzipReadSkipFetchA GzipReadBufferLoopEndA GzipReadFileLoopRunA GzipReadFileLoopEntryA GzipRuntimePinA.
Import ListNotations. Local Open Scope Z_scope.
Module F := GzipReadFrameA.
Module W := GzipReadAtSkipBufferWalkA.
Module Frame := GzipReadAtSkipBufferFrameA.
Module Caller := GzipReadBufferLoopFrameA.
Module Run := GzipReadFileLoopRunA.
Module M := GzipReadAtSkipBufferModel.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation ablk := (AsanCtrl.aptr*Z*Z)%type.

Section Seek.
Context {rc:runConstT} (resv:list (Z*Z)) (D T:Z) (L:ABase.alayout) (R:footprint) (st:ModelA.PStateA)
  (lb lib:list ablk) (fk:list ABase.ablock) (lo B p n:Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation top := (bv_unsigned sp).
Local Notation regsave := (F.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Local Notation post m d g mid fc := (Frame.post D sp tp L R lb lib fk (Frame.window d lib p g n) lo m st d mid lib fc B R).

Definition saved m d g junk fc j :=
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B /\ pin m tp /\ handle m d lib p g /\
  F.grd_st_preA p m R top lo (F.grd_spill1A j p++regsave) /\ rw_cells psegsAS m io [CB (Z.to_nat n) junk].

Definition frame_at pc m d g junk fc ms :=
  exists j link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=F.grd_ms1A pc p (wz io) (wz n) link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\
    saved m d g junk fc j.

Definition frame := frame_at (AddrAS.f_gz_read+260).

Definition call m d g junk fc ms :=
  exists j t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr,
    ms=F.grd_ms1A AddrAS.f_gz_fetch p (wz io) (wz n) (wz (AddrAS.f_gz_read+436)) gp tp
      t0 t1 t2 (wz p) (wz 0) a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top /\ saved m d g junk fc j.

Theorem start m d g junk fc a0 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  272<=D -> 0<n<=32768 -> 0<gz_skip g -> bv_unsigned a0=p ->
  Frame.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> handle m d lib p g ->
  rw_cells psegsAS m io [CB (Z.to_nat n) junk] ->
  evtF psegsAS R (fun ms=>exists mid, frame mid d g junk fc ms /\ post m d g mid fc)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz io) (wz n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6) fr (wz AddrAS.f_gz_read) fc None m (seg_rom psegsAS)).
Proof.
  intros deep width pending addr pre pinned hand dst.
  destruct (GzipReadFileLoopEntryA.setup resv D T L R m st d lb lib fk lo B p g n ra sp tp a0 fc junk deep width
    ltac:(lia) addr pre pinned hand dst) as (entry & recover).
  pose proof entry as (_ & _ & _ & block & _ & _ & geo & fp & apart & _ & hfp).
  pose proof (F.word_rangeL a0 p addr) as range.
  eapply evtF_mono;[eapply GzipReadEntryA.gz_read_entry_skip_walkA;[exact entry|lia|exact pending]|].
  intros ms (b0 & b1 & b2 & j & mid & -> & changes & spill & valid & stack & wm).
  pose proof (GzipReadBufferedA.stack_keeps_block p top lo m mid (proj1 range) geo block changes) as block'.
  assert (ready:F.grd_st_preA p mid R top lo (F.grd_spill1A j p++regsave))
    by exact (conj block' (conj (conj spill (conj stack (conj valid (conj geo fp)))) (conj apart hfp))).
  destruct (recover mid (F.grd_spill1A j p++regsave) eq_refl changes wm ready) as (parent & pinned' & handle' & dst' & after).
  exists mid. split;[|exact after]. unfold frame,frame_at. exists j,ra,t0,t1,t2,b0,b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr.
  exact (conj eq_refl (conj parent (conj pinned' (conj handle' (conj ready dst'))))).
Qed.

Lemma turn m d g junk fc ms : 4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> 0<gz_skip g -> 0<gz_have g ->
  frame m d g junk fc ms ->
  evtF psegsAS R (fun cut=>exists mid,
    frame_at (W.after (gz_have g) (gz_skip g)) mid d (GzReadM.gz_skip_have_m g) junk fc cut /\ post m d g mid fc) ms.
Proof.
  intros depth width mode seek have (j & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->
    & pre & pinned & hand & spill & dst).
  destruct (Caller.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth pre hand) as (above & bound & floor & space & owned).
  assert (image:0<=io /\ io+32768<=AddrAS.img_hi) by (split;apply Z.leb_le;reflexivity).
  destruct (GzipReadSourceA.output L R _ lb lib fk m d p g (gz_have g) (proj1 (proj1 pre)) hand mode ltac:(lia)) as
    (fits & _ & block & count & pos & skip & _ & cursor & id & k & _ & _ & _ & _ & ptr & _).
  pose proof (proj1 (proj1 hand)) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    _ & _ & _ & _ & _ & _ & ranges & _).
  assert (fit:gz_s64 (gz_skip g)) by (unfold gz_ranges in ranges;tauto). unfold gz_s64 in fit.
  eapply evtF_mono;[eapply W.turn with (have:=gz_have g)(sk:=gz_skip g)(cursor:=cursor)(pos:=gz_pos g);first [eassumption|lia]|].
  intros cut (b0 & b1 & b2 & b3 & b4 & mid & -> & have' & ptr' & pos' & skip' & changes & ready & wm).
  assert (changed:munch (W.writes top p) m mid).
  { eapply munch_weaken;[|exact changes]. intros a away;unfold W.writes,W.fields in *;cbn [outside] in *;intuition lia. }
  assert (newhand:handle mid d lib p (GzReadM.gz_skip_have_m g)).
  { eapply GzipReadAtSkipBufferHandleA.consumed with (sp:=top)(cursor:=cursor);first [eassumption|lia]. }
  destruct (Caller.whole_stack p mid R top lo (F.grd_spill1A j p++regsave) eq_refl ready) as (valid & full_stack).
  pose proof (Frame.recover resv D T L R m mid st d lb lib fk ra sp tp fc lo B p g n pre hand ltac:(lia)
    changed wm valid full_stack) as (parent & after).
  pose proof (Caller.reenter resv D T L R m mid st d lb lib fk ra sp tp fc lo B p g n ltac:(lia) ltac:(lia)
    pre pinned hand after) as (_ & pinned').
  exists mid. split;[|exact after]. unfold frame_at. exists j,link,t0,t1,t2,b0,b1,b2,b3,b4,a5,a6,a7,t3,t4,t5,t6,fr.
  split;[reflexivity|]. unfold saved. do 4 (split;[assumption|]).
  eapply rw_cells_transport;[exact dst|exact changes|exact wm|].
  unfold W.fields;cbn [disjoint_from cells_size csize];rewrite Nat.add_0_r,Z2Nat.id by lia;intuition lia.
Qed.

Theorem partial m d g junk fc ms : 4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> 0<gz_have g<gz_skip g ->
  frame m d g junk fc ms ->
  evtF psegsAS R (fun cut=>exists mid,frame mid d (GzReadM.gz_skip_have_m g) junk fc cut /\ post m d g mid fc) ms.
Proof.
  intros depth width mode short ready. pose proof (turn m d g junk fc ms depth width mode ltac:(lia) ltac:(lia) ready) as native.
  unfold W.after in native. rewrite (proj2 (Z.leb_gt (gz_skip g) (gz_have g)) ltac:(lia)) in native;exact native.
Qed.

Theorem done m d g junk fc ms : 4368<=D -> 0<n<=32768 -> gz_mode g=GZ_READ -> 0<gz_skip g<=gz_have g ->
  frame m d g junk fc ms ->
  evtF psegsAS R (fun cut=>exists mid,
    Run.frame_at resv D T (AddrAS.f_gz_read+848) L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       mid d (M.skipped g) [] cut /\ post m d g mid fc) ms.
Proof.
  intros depth width mode covered ready. pose proof (turn m d g junk fc ms depth width mode ltac:(lia) ltac:(lia) ready) as native.
  unfold W.after in native. rewrite (proj2 (Z.leb_le (gz_skip g) (gz_have g)) ltac:(lia)),M.skip_have in native by lia.
  eapply evtF_cut;[exact native|]. intros cut (mid & ready' & first).
  destruct ready' as (j & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & ->
    & pre & pinned & hand & spill & dst).
  destruct (Caller.bounds resv D T L R mid st d lb lib fk ra sp tp fc lo B p (M.skipped g) depth pre hand) as (above & bound & _).
  assert (low:0<=p) by (assert (0<=AddrAS.img_hi) by (apply Z.leb_le;reflexivity);lia).
  assert (addr:bv_unsigned (wz p)=p) by (apply wa_unsigned;pose proof (@RunDraw.atop_range rc);lia).
  destruct (GzipReadFileLoopEntryA.setup resv D T L R mid st d lb lib fk lo B p (M.skipped g) n ra sp tp (wz p) fc junk
    ltac:(lia) width (Z.le_refl 0) addr pre pinned hand dst) as (_ & recover).
  eapply evtF_mono;[eapply W.main;[exact low|exact spill]|].
  intros cut (b0 & b1 & b2 & b3 & b4 & b5 & j0 & j8 & j56 & last & -> & changes & spill' & wm).
  destruct (recover last (F.grd_spill2A j0 j8 j56 p++regsave) eq_refl changes wm spill') as (parent & pinned' & hand' & dst' & second).
  exists last. split;[|eapply Frame.compose;[exact first|exact second]].
  unfold Run.frame_at. cbn [length Z.of_nat];rewrite Z.sub_0_r,Z.add_0_r.
  exists junk,j0,j8,j56,(wz (shadow_of p)),(wz (shadow_of p+14)),(wz (shadow_of p+11)),link,t0,t1,t2,b0,b1,b2,b3,b4,b5,a6,a7,t3,t4,t5,t6,fr,fc.
  split;[reflexivity|]. do 4 (split;[assumption|]). split;[|exact dst'].
  unfold GzReadSA.buf_bytesA. split;[split;[cbn;tauto|apply bytes_at_nil;split;first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity]]|].
  unfold wr_at;split;[apply Z.leb_le;reflexivity|]. split;[cbn;apply Z.leb_le;reflexivity|intros off range;cbn in range;lia].
Qed.

Theorem fetch m d g junk fc ms : gz_mode g=GZ_READ -> gz_have g=0 -> gz_eof g=0 ->
  frame m d g junk fc ms -> evtF psegsAS R (call m d g junk fc) ms.
Proof.
  intros mode empty readable (j & link & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & -> & context').
  pose proof context' as (_ & _ & hand & spill & _).
  destruct (GzipReadBufferLoopEndA.fields m _ p g (proj1 (proj1 hand)) mode) as (count & eof & _).
  rewrite empty in count. rewrite readable in eof.
  eapply evtF_mono;[eapply GzipReadSkipFetchA.gz_read_skip_fetch_noeof_walkA;[exact spill|exact count|exact eof]|].
  intros cut ->. unfold call. exists j,t0,t1,t2,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,fr. exact (conj eq_refl context').
Qed.
End Seek.
