(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                  md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(*                          Import ZG.ZTaintI, not Z.ZTaintI (pc-inflate's        finding, option 1): A's W5AD/AI/Z_zriA reads ZG ([N6a]), so zr_iA's IREL is ZG's ICALL at B too, and the a6 top's post rep fits it *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (1) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZApiInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG.ZTaintI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Notation bsegs := RtImageB.rtb_psegs.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Definition bkmax (m : Z) : Z :=
  if m =? LENEXT then 510 else if m =? DIST then 525 else if m =? DISTEXT then 1035 else 1050.
Definition bk_ok (s : inflate_state) : Prop := -1 <= is_back s <= bkmax (is_mode s).
Lemma bkmax_range : forall m, 510 <= bkmax m <= 1050.
Proof. intros m. unfold bkmax. destruct (m =? LENEXT); [lia|]. destruct (m =? DIST); [lia|]. destruct (m =? DISTEXT); lia. Qed.
Lemma bkmax_le : forall m, bkmax m <= 1050.
Proof. intros m. pose proof (bkmax_range m). lia. Qed.

(* [N4a]         P4             W5N Z_irep.PATIq (PATIq0 \/ PATIqh: every window 8..15, the header window 0 and a
   gzip header; was W5P's wrap 5 / wbits 15 conjuncts) plus the both lineage's bk_ok *)
Definition PATIq (s : inflate_state) : Prop := Z_irep.PATIq s /\ bk_ok s.

Lemma PATIq_P : forall s, PATIq s -> Z_irep.PATIq s.
Proof. intros s (H & _). exact H. Qed.
Lemma PATIq_intro : forall s, Z_irep.PATIq s -> bk_ok s -> PATIq s.
Proof. intros s H HB. exact (conj H HB). Qed.

Definition zr_iA (m : mem) (S : Z) (ch : list (Z * Z)) (x : istream) : Prop :=
  exists (L : ilay) (sa : inflate_state),
    ch = ichunks L sa /\ il_S L = S /\ IREPq haII bsegs m L sa (iz_z x) /\ IREL sa x /\ ATY sa /\ PATIq sa.

Lemma zr_iA_intro : forall m L sa x, IREPq haII bsegs m L sa (iz_z x) -> IREL sa x -> ATY sa -> PATIq sa ->
  zr_iA m (il_S L) (ichunks L sa) x.
Proof.
  intros m L sa x H1 H2 H3 H4. exists L, sa. split; [reflexivity|]. split; [reflexivity|]. split; [exact H1|]. split; [exact H2|].
  split; [exact H3| exact H4].
Qed.

Lemma zr_iA_frame : forall m m' S ch x, zr_iA m S ch x ->
  agree_on (fun a => S + ZS_PUB <= a < S + ZS_SIZEOF \/ in_live ch a) m m' -> zr_iA m' S ch x.
Proof.
  intros m m' S ch x (L & sa & -> & <- & IQ & IR & TY & PT) AG. exists L, sa.
  split; [reflexivity|]. split; [reflexivity|]. split; [| split; [exact IR| split; [exact TY| exact PT]]].
  pose proof (ist_lay _ _ _ _ _ (proj2 IQ)) as LAY. pose proof (ilayA_ranges haII L sa LAY) as (Rs & RS & Rw).
  apply (IREPq_agree haII bsegs m m' L sa (iz_z x) IQ).
  - apply (iag_blocks_of_pw haII _ m m' L sa LAY AG). intros a Ha. right. exact (in_ichunks L sa a Ha).
  - apply (agree_iv_of_pw _ m m' _ _ AG); [lia| lia|]. intros a Ha. left. unfold ZS_PUB, ZS_SIZEOF. lia.
Qed.

Lemma zr_iA_stream : forall m S ch x, zr_iA m S ch x -> exists j : list byte, rw_cells bsegs m (S + ZS_PUB) [CB 64 j].
Proof.
  intros m S ch x (L & sa & _ & <- & ((dt & p3 & resv & ZQ) & _) & _).
  destruct (rw_cells_forget bsegs m _ _ ZQ) as (j & H). exists j. unfold ZS_PUB. exact H.
Qed.

Local Transparent the_zapi.
Lemma ichunks_eq_inv : forall L sa (w : option Z) As, ichunks L sa = i_chunks w As ->
  As = il_As L /\ match w with Some Aw => is_window_blk sa <> None /\ Aw = il_Aw L | None => is_window_blk sa = None end.
Proof.
  intros L sa w As E. unfold ichunks, i_chunks in E. cbv [z_wsize z_isize the_zapi zinst] in E.
  destruct (is_window_blk sa) eqn:EW; destruct w as [Aw|]; cbn [app] in E.
  - injection E as E1 EWZ E2. split; [symmetry; exact E2| split; [congruence| symmetry; exact E1]].   (* [N4a] the window size eq EWZ *)
  - discriminate E.
  - discriminate E.
  - injection E as E2. split; [symmetry; exact E2| reflexivity].
Qed.
