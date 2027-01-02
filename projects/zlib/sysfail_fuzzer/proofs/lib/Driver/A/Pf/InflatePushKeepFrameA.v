(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require InflateCopyBodyA InflatePushCursorLayoutA
  InflatePushCursorSetupA InflatePushCursorFrameA InflatePushReportWalkA SA_A16_sites.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
Import ListNotations. Local Open Scope Z_scope.
Module C := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflateCopyBodyA.
Module Layout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorLayoutA.
Module Frame := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorFrameA.
Module Setup := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.InflatePushCursorSetupA.
Module Blocks := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module Cells := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABytes.
Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_nsiteS.

Definition links FB (mid:list BvBase.byte) (sv:list word) := C8 (wz FB)::C8 (wz FB)::CB 16 mid::map C8 sv.
Definition saved F FB sv m :=
  exists mid,rw_cells psegsAS m (ac_s1 F+88) (links FB mid sv).
Definition early F pv m :=
  let slot off v:=rw_cells psegsAS m (ac_s1 F+off) [C8 (wz v)] in slot 56 (shadow_of pv) /\ slot 40 (shadow_of (pv+24)) /\ slot 80 (pv+8) /\ slot 64 (pv+24).

Definition complete F pv m :=
  let slot off v:=rw_cells psegsAS m (ac_s1 F+off) [C8 (wz v)] in slot 56 (shadow_of pv) /\ slot 48 (shadow_of (pv+8)) /\ slot 40 (shadow_of (pv+24)) /\ slot 32 (shadow_of (pv+32)) /\ slot 80 (pv+8) /\ slot 64 (pv+24).
Definition above F m mx := forall a cs,ac_s1 F<=a -> a+Z.of_nat (cells_size cs)<=ac_sp F ->
  rw_cells psegsAS m a cs -> rw_cells psegsAS mx a cs.
Local Lemma links_size FB mid sv : length sv=13%nat -> Z.of_nat (cells_size (links FB mid sv))=224-88.
Proof. intro length. do 13 (destruct sv as [|? sv];[discriminate length|]);destruct sv;[reflexivity|discriminate length]. Qed.

Lemma split_frame F FB lo mid sv m :
  dframeA F FB lo mid sv m -> saved F FB sv m.
Proof.
  intro real. exists mid. exact (proj2 (proj1 (Cells.rw_cells_app _ _ _ [CB 88 lo] (links FB mid sv)) real)).
Qed.
Lemma join_frame F FB sv m :
  stk psegsAS m (ac_s1 F) (ac_sp F) -> ac_s1 F+88<=ac_sp F -> saved F FB sv m ->
  exists lo mid,dframeA F FB lo mid sv m.
Proof.
  intros stack upper [mid suffix].
  destruct (FreeFrameBand.stack_bytes psegsAS m (ac_s1 F) (ac_sp F) (ac_s1 F) 88 stack ltac:(lia) upper)
    as [lo prefix]. exists lo,mid. apply (proj2 (Cells.rw_cells_app _ _ _ [CB 88 lo] (links FB mid sv))).
  exact (conj prefix suffix).
Qed.

Section Geometry.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word).
Let sp:=ac_s1 F. Let G:=arm_ctxA F FB.
Lemma above_note a n :
  C.ctx23 resv F FB sv -> sp<=a -> a+n<=ac_sp F -> disjoint_from (Note.noteWA G sp) a n.
Proof.
  intros (ctx & top & _) low high. pose proof ctx as (_ & floor & depth & height & limit & _ & _ & _ & fake & _).
  pose proof (Blocks.ablk_lin _ _ fake) as (bot & pos & ceiling & fit).
  pose proof (SA_A16_sites.v_below16 F (actx_okA_site F ctx)) as vm.
  pose proof (@ATOP_lo rc). unfold ATOP_MIN,ARM_STACK_A,SA_V_SIZE,SA_DS_FRAME in *.
  unfold Note.noteWA,G,sp,shadow_of,SHB;cbn [disjoint_from]. change (ac_lo (arm_ctxA F FB)) with (ac_lo F).
  change (ac_L (arm_ctxA F FB)) with (ac_L F). change (V_A (arm_ctxA F FB)) with (V_A F).
  unfold sp in low. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.FAKESZ in *.
  repeat split;first [exact I|right;lia|left;lia|right;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia].
Qed.
Lemma keep_above m mx : C.ctx23 resv F FB sv -> munch (Note.noteWA G sp) m mx -> wmono psegsAS m mx -> above F m mx.
Proof.
  intros ctx changes writable a cs low high cells. eapply rw_cells_transport;[exact cells|exact changes|exact writable|].
  eapply above_note;eassumption.
Qed.
End Geometry.

Section Stores.
Context {rc:runConstT} (resv:list (Z*Z)) (F:actxA) (FB:Z) (sv:list word) (R:footprint)
  (d:DS) (s:PStateA) (m:mem) (c:vmc) (slot:N) (hn:Z) (z:zstrm) (ist:inflate_state) (pv inp outp:Z)
  (hw:word) (bytes:list Z) (cap:N).
Let sp:=ac_s1 F. Let fs:=Layout.writes F pv inp outp bytes cap. Let dst:=Frame.write_fields fs m.
Theorem at_call :
  C.ctx23 resv F FB sv -> C.st23c LR HP AI F FB R d s m c sv hw -> C.src23 d c slot hn z ist pv hw ->
  saved F FB sv dst /\ early F pv dst.
Proof.
  intros ctx (_ & opened & ((lo & mid & real) & _) & _) src.
  pose proof (proj1 (proj2 ctx)) as top;unfold SA_DS_FRAME in top.
  destruct (Setup.writable_from_driver resv F FB sv R d s m c slot hn z ist pv inp outp hw bytes (Z.of_N cap)
    (sp+88) fs ctx opened src ltac:(unfold sp;lia) (Layout.fits _ _ _ _ _ _) (Layout.layout _ _ _ _ _ _))
    as (below & writable & good).
  pose proof (proj1 (Frame.execute fs m writable good)) as trace;fold dst in trace.
  split.
  - exists mid. pose proof (proj2 (proj1 (Cells.rw_cells_app _ _ _ [CB 88 lo] (links FB mid sv)) real)) as old.
    destruct (Frame.effects _ _ _ trace) as [changed mono].
    eapply rw_cells_transport;[exact old|exact changed|exact mono|].
    unfold fs,Layout.writes;cbn [map disjoint_from Frame.window snd fst csize]. unfold sp in *.
    repeat split;first [exact I|right;lia].
  - unfold early;cbv zeta. fold sp. unfold fs in trace. unfold dst,fs.
    repeat match goal with |- _ /\ _=>split end; lazymatch goal with |- rw_cells _ _ ?a [?v] =>
      apply (Frame.stored _ _ _ (a,v) trace);
      [left;cbn [Layout.writes In];tauto
      |intros f member;cbn [Layout.writes In] in member;
       repeat match type of member with _ \/ _=>destruct member as [<-|member]|False=>contradiction end;
       first [now left|right;cbn [Frame.window fst snd csize];lia]] end.
Qed.
End Stores.


Section FirstReport.
Context (F:actxA) (FB:Z) (sv:list word) (pv:Z).
Let sp:=ac_s1 F.
Theorem prepared m mr mx :
  ac_sp F=sp+SA_DS_FRAME -> length sv=13%nat -> saved F FB sv m -> early F pv m -> above F m mr ->
  munch (InflatePushReportWalkA.writes sp) mr mx -> wmono psegsAS mr mx ->
  rw_cells psegsAS mx (sp+32) [C8 (wz (shadow_of (pv+32)))] -> rw_cells psegsAS mx (sp+48) [C8 (wz (shadow_of (pv+8)))] ->
  saved F FB sv mx /\ complete F pv mx.
Proof.
  intros top length [mid suffix] old native changed mono out_shadow in_shadow.
  unfold SA_DS_FRAME in top.
  assert (keep:forall a cs,sp<=a -> a+Z.of_nat (cells_size cs)<=ac_sp F ->
    disjoint_from (InflatePushReportWalkA.writes sp) a (Z.of_nat (cells_size cs)) ->
    rw_cells psegsAS m a cs -> rw_cells psegsAS mx a cs).
  { intros a cs lower upper apart word. eapply rw_cells_transport;[eapply native;eassumption|exact changed|exact mono|exact apart]. }
  split.
  - exists mid. fold sp in suffix|-*. apply keep;[lia|rewrite links_size by exact length;lia| |exact suffix].
    unfold InflatePushReportWalkA.writes;cbn [disjoint_from];intuition lia.
  - unfold early in old;cbv zeta in old. unfold complete;cbv zeta. fold sp in old|-*.
    destruct old as (v0 & v24 & p8 & p24).
    repeat match goal with |- _ /\ _=>split end;
      first [assumption|eapply keep;[lia|cbn [cells_size csize];lia|unfold InflatePushReportWalkA.writes;cbn [disjoint_from cells_size csize];intuition lia|eassumption]].
Qed.

Theorem transport m mx :
  ac_sp F=sp+SA_DS_FRAME -> length sv=13%nat -> above F m mx ->
  saved F FB sv m -> complete F pv m -> saved F FB sv mx /\ complete F pv mx.
Proof.
  intros top length move [mid suffix] slots. unfold SA_DS_FRAME in top.
  split.
  - exists mid. eapply move;[lia|rewrite links_size by exact length;unfold sp in *;lia|exact suffix].
  - unfold complete in *;cbv zeta in slots|-*. destruct slots as (a & b & c & d & e & f).
    repeat match goal with |- _ /\ _=>split end.
    all: eapply move;
      [lia|cbn [cells_size csize];unfold sp in *;lia|eassumption].
Qed.
End FirstReport.
