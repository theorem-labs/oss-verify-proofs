(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells Frame Walk Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadFacts StrError GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzDpostMonoA GzDpostSeqA
  GzOpenSA GzStateA GzStateKeepA GzRepsCA GzWriteSA stage_siteSA_io_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface AFpZone ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CharNativeRepresentationA GzipReadRetryInputA
  GzipReadFrameA GzipUngetcCallA PublicWriteFrameA GzRdOpsNrLeafPfA GzipErrorSavedRegionA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation thread := (wz C.gzc_RATPA).
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rep := (GzStateA.gzrepA gd gi).
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Local Notation reported g err alloc := (gz_error_m g (-1) (Some (StrError.strerror_m err)) alloc).

Lemma model g err alloc :
  let h:=reported (GzipReadFileErrorModel.flagged g err) err alloc in
  gz_mode h=gz_mode g /\ gz_eof h=gz_eof g /\ gz_pos h=gz_pos g /\ gz_have h=gz_have g /\ gz_skip h=gz_skip g /\
  (GzBoundS.gz_bndU g -> GzBoundS.gz_bndU h).
Proof.
  unfold GzipReadFileErrorModel.flagged. destruct (err =? SysState.EAGAIN),alloc;do 5 (split;[reflexivity|]);exact (fun bound=>bound).
Qed.

Lemma returned_handle m d lib p g mx dx libx err alloc h :
  handle m d lib p g -> gz_mode g=GZ_READ -> h=reported g err alloc ->
  rep mx (lm dx libx) p h -> gz_in_heapA (lm dx libx) h libx -> handle mx dx libx p h.
Proof.
  intros hand mode -> represented owned.
  destruct ((proj1 (proj2 (proj1 hand))) mode) as (rh & wq & ui & wb & copy).
  split;[|exact owned]. split;[exact represented|]. split.
  - intros _. split;[apply GzReadFacts.rhinv_error_m;[exact rh|right;right;left;reflexivity]|].
    destruct alloc;exact (conj wq (conj ui (conj wb copy))).
  - intros write;destruct alloc;change (gz_mode g=GZ_WRITE) in write;rewrite mode in write;discriminate.
Qed.

Lemma fields m map p h : rep m map p h -> gz_mode h=GZ_READ ->
  gz_blkA m p /\ rw_cells psegsAS m (p+16) [C8 (wz (gz_pos h))] /\ rw_cells psegsAS m (p+88) [C4 (wz (gz_eof h))].
Proof.
  intros (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    _ & cells & _ & _ & _ & _ & _ & _ & _ & _ & _ & block) mode.
  split;[exact block|]. split;[exact (GzipUngetcCallA.field m p _ 16%nat _ cells eq_refl)|].
  pose proof (GzipUngetcCallA.field m p _ 88%nat _ cells eq_refl) as eof.
  change (rw_cells psegsAS m (p+88) [C4 (wz (GzStateP.pick (GzStateP.gz_rd h) (gz_eof h) ef))]) in eof.
  unfold GzStateP.gz_rd in eof;rewrite mode,Z.eqb_refl in eof;exact eof.
Qed.

Section Frame.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation changes d lib p g := (GzOpenSA.gz_error_xA (lm d lib) p g).

Lemma destination D L R m st d lb lib fk p g sp lo sx dx mx libx fc B Rx :
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  forall off cells, 0<=off -> off+Z.of_nat (cells_size cells)<=32769 ->
    rw_cells psegsAS m (io+off) cells -> rw_cells psegsAS mx (io+off) cells.
Proof.
  intros hp old after off cells low high before.
  assert (wider:post D sp thread L R lb lib fk (gzfpA (lm d lib) p g) lo m sx dx mx libx fc B Rx).
  { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact after|].
    intros a changed;eapply PublicWriteFrameA.w0_errx_fpA;[exact (proj1 (proj2 old))|exact changed]. }
  pose proof (GzipReadRetryInputA.scratch_kept D L R m st d lb lib fk p g sp thread lo sx dx mx libx fc B Rx hp old eq_refl wider) as same.
  eapply GzStateKeepA.rw_cells_agree_wkA;[exact before| |];intros a inside;
    assert (static:GzipReadRetryInputA.scratch a) by (left;lia).
  - exact (proj2 (same a static)).
  - exact (proj1 (same a static)).
Qed.

Lemma output D L R m st d lb lib fk p g sp lo sx dx mx libx fc B Rx n bytes suffix :
  let got:=Z.of_nat (length bytes) in let prefix:=map (Z_to_bv 8) bytes in
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  got<=n<=32768 -> rw_cells psegsAS m io [CB (length bytes) prefix] ->
  rw_cells psegsAS m (io+got) [CB (Z.to_nat (n-got)) suffix] ->
  rw_cells psegsAS mx io [CB (length bytes) prefix] /\ rw_cells psegsAS mx (io+got) [CB (Z.to_nat (n-got)) suffix] /\
  rw_cells psegsAS mx io [CB (Z.to_nat n) (prefix++suffix)].
Proof.
  intros got prefix hp hand after size initial tail.
  pose proof (destination D L R m st d lb lib fk p g sp lo sx dx mx libx fc B Rx hp hand after) as keep.
  assert (first:rw_cells psegsAS mx io [CB (length bytes) prefix]).
  { specialize (keep 0 [CB (length bytes) prefix]);rewrite Z.add_0_r in keep.
    apply keep;[lia|cbn [cells_size csize];rewrite Nat.add_0_r;unfold got in size;lia|exact initial]. }
  assert (last:rw_cells psegsAS mx (io+got) [CB (Z.to_nat (n-got)) suffix]).
  { apply keep;[unfold got;lia|cbn [cells_size csize];rewrite Nat.add_0_r,Z2Nat.id;lia|exact tail]. }
  split;[exact first|]. split;[exact last|].
  replace (Z.to_nat n) with (length bytes + Z.to_nat (n-got))%nat by (unfold got in *;lia).
  eapply stage_siteSA_io_proof.rw_cells_CB_appA;[exact first|exact last].
Qed.

Lemma saved_region D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0 n :
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  bv_unsigned child<=at0 -> ATOP<=at0 -> at0+n<=2^47 ->
  LazyCallRegion.agrees psegsAS (fun a=>at0<=a<at0+n) m mx.
Proof. exact (GzipErrorSavedRegionA.saved D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0 n). Qed.

Lemma saved_cells D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0 cs :
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  bv_unsigned child<=at0 -> ATOP<=at0 -> at0+Z.of_nat (cells_size cs)<=2^47 ->
  rw_cells psegsAS m at0 cs -> rw_cells psegsAS mx at0 cs.
Proof.
  intros hp old after lower heap ceiling stored.
  pose proof (saved_region D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0
    (Z.of_nat (cells_size cs)) hp old after lower heap ceiling) as same.
  eapply GzStateKeepA.rw_cells_agree_wkA;[exact stored| |];intros a band;
    first [exact (proj2 (same a band))|exact (proj1 (same a band))].
Qed.

Lemma frame_at D L R m st d lb lib fk p g top child lo sx dx mx libx fc B Rx h saved :
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  GzipReadFrameA.grd_st_preA p m R top lo saved -> ATOP<=top-272 -> cells_size saved=272%nat ->
  bv_unsigned child<=top-272 -> stk psegsAS mx lo (top + -272) ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  handle mx dx libx p h -> gz_mode h=GZ_READ -> GzipReadFrameA.grd_st_preA p mx Rx top lo saved.
Proof.
  intros hp old (_ & (stored & _ & _ & geo & (image & area)) & apart & _) floor size below free after hand mode.
  pose proof geo as (_ & _ & cap & high & _).
  pose proof after as [(pk & inv & stack & _ & hpx & _) _].
  assert (saved':rw_cells psegsAS mx (top + -272) saved).
  { eapply saved_cells;[exact hp|exact old|exact after|lia|lia|rewrite size;cbn;lia|exact stored]. }
  assert (fp:GzRdOpsNrLeafPfA.nrl_fpA Rx 272 top).
  { split.
    - eapply AFpZone.rng_fpk;[exact pk|exact image|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
    - eapply AFpZone.rng_fpk;[exact pk|exact area|apply AFpZone.zapart_atop;exact floor]. }
  exact (conj (proj1 (fields mx _ p h (proj1 (proj1 hand)) mode))
     (conj (conj saved' (conj free (conj inv (conj geo fp))))
       (conj apart (CharNativeRepresentationA.footprint L Rx _ mx dx lb libx fk p h hand hpx)))).
Qed.

Lemma frame D L R m st d lb lib fk p g top lo sx dx mx libx fc B Rx h saved :
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  GzipReadFrameA.grd_st_preA p m R top lo saved -> ATOP<=top-272 -> cells_size saved=272%nat ->
  post D (wz (top + -272)) thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  handle mx dx libx p h -> gz_mode h=GZ_READ -> GzipReadFrameA.grd_st_preA p mx Rx top lo saved.
Proof.
  intros heap old ready floor size report hand mode.
  pose proof ready as (_ & (_ & _ & _ & (_ & _ & high & low & _) & _) & _).
  assert (spv:bv_unsigned (wz (top + -272))=top-272) by (apply wa_unsigned;unfold HIGHMEM_LO in low;lia).
  pose proof report as [(_ & _ & stack & _) _]. rewrite spv in stack.
  eapply frame_at;[exact heap|exact old|exact ready|exact floor|exact size|rewrite spv;lia|exact stack|exact report|exact hand|exact mode].
Qed.
End Frame.
