(*                           (          s3, the M0J class: the five G rels with no 1.4 text): rt14 REPLACE of live's
   text; the 1.4 deflate_state is 5968 bytes (1.3.1: 5952), the one change, as in           RtM0DRep. *)
(* unit-d            (          s1: the output-total premise is false at every size): on               's W3 rebase (M0J/DRebaseStmt.dm0w, DRebaseDone.dm0w_call: one call with NO output-total premise) and unit-d's M0J/DRebaseFaces (                  ). *)
(** * ZL2W.RtM0DRepG — the deflate stream's private part at EVERY deflateInit2 geometry (mmap-port DRAFT,           ;
                 the one "G switch" package, coordinated by mmap-port; for               , whose ZL2W/RtM0DRep it
      generalizes, to review by line, adopt or replace).

    [dsrG] is RtM0DRep.dsr with W5R's rep at the state's own sizes: [DREPqG] for [DREPq], [dlay_ceilG] for
    [dlay_ceil], and one new conjunct, [dszG sa (gWS t) (gHS t) (gLB t)]: the W5R state's sizes are the ones the RT
    state's geometry records (d_cfg's w_size / hash_size / lit_bufsize).  [dsownG] lists zlib's five blocks at those
    sizes.  The four facts the G switch's three arms read:
    - [dsownG_some] (the block list, by definition);
    - [dsrG_intro] / [dsrG_elim] (in and out, as dsr_intro / dsr_elim; the elim also gives Dinv6G.dinvq6G by
      DM0Pure.dm0_inv);
    - [dsrG_init]: deflateInit2_'s W5R post at G (Zr_dinitAnyG.dinit_postUG's DREPqG + dlay_ceilG) gives [dsrG]
      against RT's reset, at wrap 0..2, level 0..9, strategy 0..4, windowBits 9..15, memLevel 1..9.  Its one premise is
      DJunk6G.DFG_DD_ALL (M0J/DM0G.dm0G_init's), which          's dfg_dd_all discharges after the widening.
    At 15 / 8 every name is RtM0DRep's up to the two size conversions.  Pure Gallina, no axiom.  NEW (draft). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require Import DMatchDefs DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch Require MEntryG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Zr_dmodelSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Zr_dinit_tailSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Zr_dinitAnyG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseTz OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.
Import ListNotations.
Local Open Scope Z_scope.

Module ZD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.
Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.
Module M0P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0Pure.
Module M0W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.
Module M0Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseTz.
Module M0F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.
Module M0G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DM0G.
Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.
Module DI6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6G.
Module DSt5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.
Module RDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.
Module RCk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.
Module MEGg := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Bridge.DMatch.MEntryG.

Local Notation mem := (word -> option byte).

(** the RT state's geometry sizes *)
Definition gWS (t : RDf.DSt) : Z := RCk.dg_w_size (RDf.d_cfg t).
Definition gHS (t : RDf.DSt) : Z := RCk.dg_hash_size (RDf.d_cfg t).
Definition gLB (t : RDf.DSt) : Z := RCk.dg_lit_bufsize (RDf.d_cfg t).

(** at RT's reset they are deflateInit2_'s *)
Lemma gsizes_reset : forall w lv wb ml st,
  gWS (RDf.deflate_reset (cf_geom_g w lv wb ml st) w) = Z.shiftl 1 wb
  /\ gHS (RDf.deflate_reset (cf_geom_g w lv wb ml st) w) = Z.shiftl 1 (ml + 7)
  /\ gLB (RDf.deflate_reset (cf_geom_g w lv wb ml st) w) = Z.shiftl 1 (ml + 6).
Proof. intros. split; [reflexivity| split; reflexivity]. Qed.

Section M0DG.
Context {CE__ : Ceiling}.
Variable gptr : Type.
Variable gaddr : gptr -> Z.

(** the private part of a deflate stream at [S], between calls, at the RT state's geometry *)
Definition dsrG (ds : option (RDR.dblk5 gptr) * RDf.DSt) (m : mem) (S : Z) : Prop :=
  exists b L sa,
    fst ds = Some b /\ RDR.dblk_at gptr gaddr b L /\ ZD.dl_S L = S
    /\ DREPqG m L sa (DSt5.zstrm_of_cs (DSt5.ds_strm sa))
    /\ dlay_ceilG L (gWS (snd ds)) (gHS (snd ds)) (gLB (snd ds))
    /\ dszG sa (gWS (snd ds)) (gHS (snd ds)) (gLB (snd ds))
    /\ M0W.dm0w sa (snd ds).

(** zlib's blocks of a deflate stream, in allocation order, at the RT state's geometry *)
Definition dsownG (ds : option (RDR.dblk5 gptr) * RDf.DSt) : list (gptr * Z) :=
  match fst ds with
  | Some (b0, b1, b2, b3, b4) =>
      [(b0, 5968); (b1, gWS (snd ds) * 2); (b2, gWS (snd ds) * 2); (b3, gHS (snd ds) * 2); (b4, gLB (snd ds) * 4)]
  | None => []
  end.

Lemma dsownG_some : forall b0 b1 b2 b3 b4 t,
  dsownG (Some (b0, b1, b2, b3, b4), t)
  = [(b0, 5968); (b1, gWS t * 2); (b2, gWS t * 2); (b3, gHS t * 2); (b4, gLB t * 4)].
Proof. reflexivity. Qed.

Lemma dsownG_none : forall t, dsownG (None, t) = [].
Proof. reflexivity. Qed.

(** at 15 / 8 the list is RtM0DRep.dsown's *)
Lemma dsownG_dsown : forall b t, gWS t = 32768 -> gHS t = 32768 -> gLB t = 16384 ->
  dsownG (Some b, t) = RDR.dsown gptr (Some b, t).
Proof.
  intros [[[[b0 b1] b2] b3] b4] t E1 E2 E3. rewrite dsownG_some, E1, E2, E3. reflexivity.
Qed.

Lemma dsrG_some : forall ob t m S, dsrG (ob, t) m S -> exists b, ob = Some b.
Proof. intros ob t m S (b & _ & _ & E & _). exists b. exact E. Qed.

Lemma dsrG_intro : forall b L sa t m,
  RDR.dblk_at gptr gaddr b L -> DREPqG m L sa (DSt5.zstrm_of_cs (DSt5.ds_strm sa)) ->
  dlay_ceilG L (gWS t) (gHS t) (gLB t) -> dszG sa (gWS t) (gHS t) (gLB t) -> M0W.dm0w sa t ->
  dsrG (Some b, t) m (ZD.dl_S L).
Proof.
  intros b L sa t m Hb Hr Hc Hz Hd. exists b, L, sa.
  split; [reflexivity|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hr|].
  split; [exact Hc|]. split; [exact Hz | exact Hd].
Qed.

Lemma dsrG_elim : forall ob t m S, dsrG (ob, t) m S ->
  exists b L sa, ob = Some b /\ RDR.dblk_at gptr gaddr b L /\ ZD.dl_S L = S
    /\ DREPqG m L sa (DSt5.zstrm_of_cs (DSt5.ds_strm sa))
    /\ dlay_ceilG L (gWS t) (gHS t) (gLB t) /\ dszG sa (gWS t) (gHS t) (gLB t)
    /\ M0W.dm0w sa t /\ DI6G.dinvq6G sa.
Proof.
  intros ob t m S (b & L & sa & E & Hb & HS & Hr & Hc & Hz & Hd). exists b, L, sa.
  split; [exact E|]. split; [exact Hb|]. split; [exact HS|]. split; [exact Hr|]. split; [exact Hc|].
  split; [exact Hz|]. split; [exact Hd | exact (M0F.dm0w_inv sa t Hd)].
Qed.

(** ** deflateInit2_ at every accepted geometry: W5R's post (Zr_dinitAnyG.dinit_postUG) to [dsrG] *)

(** W5R's G init state is MEntryG's (the empty init stream is MEntryGz's, by conversion; RtM0DRep.dinitGS_eq at G) *)
Lemma dinitGSG_eq : forall G w wb ml lv st, dinitGSG_of G w wb ml lv st = MEGg.dinitG G w wb ml lv st.
Proof. intros. reflexivity. Qed.

(** W5R's post names the stream scalars [zsGwG w]: they are the state's own (RtM0DRep.zsG_eq at G) *)
Lemma zsGwG_eq : forall G w wb ml lv st, 0 <= w <= 2 ->
  zsGwG w = DSt5.zstrm_of_cs (DSt5.ds_strm (dinitGSG_of G w wb ml lv st)).
Proof.
  intros G w wb ml lv st Hw.
  assert (E : w = 0 \/ w = 1 \/ w = 2) by lia. destruct E as [->|[->| ->]]; reflexivity.
Qed.

Theorem dsrG_init : DJ6G.DFG_DD_ALL ->
  forall (w : Z) (G : N -> Z -> Z) (lv st wb ml : Z) (b : RDR.dblk5 gptr) S As Aw Ap Ah Ab (m : mem),
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  RDR.dblk_at gptr gaddr b (ZD.mkDL S As Aw Ap Ah Ab 0 0) ->
  DREPqG m (ZD.mkDL S As Aw Ap Ah Ab 0 0) (dinitGSG_of G w wb ml lv st) (zsGwG w) ->
  dlay_ceilG (ZD.mkDL S As Aw Ap Ah Ab 0 0) (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)) ->
  dsrG (Some b, RDf.deflate_reset (cf_geom_g w lv wb ml st) w) m S.
Proof.
  intros HDD w G lv st wb ml b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hm Hbl Hr Hc.
  rewrite (zsGwG_eq G w wb ml lv st Hw) in Hr.
  apply (dsrG_intro b (ZD.mkDL S As Aw Ap Ah Ab 0 0) (dinitGSG_of G w wb ml lv st)); [exact Hbl | exact Hr | exact Hc | |].
  - split; [reflexivity| split; reflexivity].
  - rewrite (dinitGSG_eq G w wb ml lv st). apply M0Z.dm0_dm0w_proved. unfold M0P.dm0.
    exact (M0G.dm0G_init HDD G w wb ml lv st Hw Hb Hm Hl Hs).
Qed.

End M0DG.
