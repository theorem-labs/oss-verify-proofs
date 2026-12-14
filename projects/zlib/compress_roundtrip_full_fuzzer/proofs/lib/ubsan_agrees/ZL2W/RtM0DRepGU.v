(** * W5U.U.RtM0DRepGU - the U twin (UBSan round-trip image RtImageU) of plain live                  (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* unit-d            (          s1: the output-total premise is false at every size): on               's W3 rebase (M0J/DRebaseStmt.dm0w, DRebaseDone.dm0w_call: one call with NO output-total premise) and unit-d's M0J/DRebaseFaces (                  ). *)
(** * ZL2W.RtM0DRepG — the deflate stream's private part at EVERY deflateInit2 geometry (mmap-port DRAFT,           ;
                 the one "G switch" package, coordinated by mmap-port; for               , whose ZL2W/RtM0DRep it
      generalizes, to review by line, adopt or replace).

    [dsrG] is RtM0DRepU.dsr with W5R's rep at the state's own sizes: [DREPqG] for [DREPq], [dlay_ceilG] for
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch Require Import DMatchDefs DMatchDefsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch Require MEntryG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dmodelSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinit_tailSG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zr_dinitAnyG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseTz.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DJunk6G.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module ZD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep expanded *)
(* kitfix4 alias stage: Module RDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU expanded *)
(* kitfix4 alias stage: Module M0P := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure expanded *)
(* kitfix4 alias stage: Module M0W := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt expanded *)
(* kitfix4 alias stage: Module M0Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseTz expanded *)
(* kitfix4 alias stage: Module M0F := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces expanded *)
(* kitfix4 alias stage: Module M0G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0G expanded *)
(* kitfix4 alias stage: Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DJunk6G expanded *)
(* kitfix4 alias stage: Module DI6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G expanded *)
(* kitfix4 alias stage: Module DSt5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState expanded *)
(* kitfix4 alias stage: Module RDf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Deflate expanded *)
(* kitfix4 alias stage: Module RCk := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.PngModel.Chunk expanded *)
(* kitfix4 alias stage: Module MEGg := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch.MEntryG expanded *)

Local Notation mem := (word -> option byte).

(** the RT state's geometry sizes *)
Definition gWS (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.dg_w_size (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_cfg t).
Definition gHS (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.dg_hash_size (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_cfg t).
Definition gLB (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Chunk.dg_lit_bufsize (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.d_cfg t).

(** at RT's reset they are deflateInit2_'s *)
Lemma gsizes_reset : forall w lv wb ml st,
  gWS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.deflate_reset (cf_geom_g w lv wb ml st) w) = Z.shiftl 1 wb
  /\ gHS (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.deflate_reset (cf_geom_g w lv wb ml st) w) = Z.shiftl 1 (ml + 7)
  /\ gLB (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.deflate_reset (cf_geom_g w lv wb ml st) w) = Z.shiftl 1 (ml + 6).
Proof. intros. split; [reflexivity| split; reflexivity]. Qed.

Section M0DG.
Context {CE__ : Ceiling}.
Variable gptr : Type.
Variable gaddr : gptr -> Z.

(** the private part of a deflate stream at [S], between calls, at the RT state's geometry *)
Definition dsrG (ds : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk5 gptr) * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) (m : mem) (S : Z) : Prop :=
  exists b L sa,
    fst ds = Some b /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at gptr gaddr b L /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.dl_S L = S
    /\ DREPqG m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa))
    /\ dlay_ceilG L (gWS (snd ds)) (gHS (snd ds)) (gLB (snd ds))
    /\ dszG sa (gWS (snd ds)) (gHS (snd ds)) (gLB (snd ds))
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w sa (snd ds).

(** zlib's blocks of a deflate stream, in allocation order, at the RT state's geometry *)
Definition dsownG (ds : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk5 gptr) * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) : list (gptr * Z) :=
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

(** at 15 / 8 the list is RtM0DRepU.dsown's *)
Lemma dsownG_dsown : forall b t, gWS t = 32768 -> gHS t = 32768 -> gLB t = 16384 ->
  dsownG (Some b, t) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dsown gptr (Some b, t).
Proof.
  intros [[[[b0 b1] b2] b3] b4] t E1 E2 E3. rewrite dsownG_some, E1, E2, E3. reflexivity.
Qed.

Lemma dsrG_some : forall ob t m S, dsrG (ob, t) m S -> exists b, ob = Some b.
Proof. intros ob t m S (b & _ & _ & E & _). exists b. exact E. Qed.

Lemma dsrG_intro : forall b L sa t m,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at gptr gaddr b L -> DREPqG m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa)) ->
  dlay_ceilG L (gWS t) (gHS t) (gLB t) -> dszG sa (gWS t) (gHS t) (gLB t) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w sa t ->
  dsrG (Some b, t) m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.dl_S L).
Proof.
  intros b L sa t m Hb Hr Hc Hz Hd. exists b, L, sa.
  split; [reflexivity|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hr|].
  split; [exact Hc|]. split; [exact Hz | exact Hd].
Qed.

Lemma dsrG_elim : forall ob t m S, dsrG (ob, t) m S ->
  exists b L sa, ob = Some b /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at gptr gaddr b L /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.dl_S L = S
    /\ DREPqG m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm sa))
    /\ dlay_ceilG L (gWS t) (gHS t) (gLB t) /\ dszG sa (gWS t) (gHS t) (gLB t)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseStmt.dm0w sa t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Dinv6G.dinvq6G sa.
Proof.
  intros ob t m S (b & L & sa & E & Hb & HS & Hr & Hc & Hz & Hd). exists b, L, sa.
  split; [exact E|]. split; [exact Hb|]. split; [exact HS|]. split; [exact Hr|]. split; [exact Hc|].
  split; [exact Hz|]. split; [exact Hd | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseFaces.dm0w_inv sa t Hd)].
Qed.

(** ** deflateInit2_ at every accepted geometry: W5R's post (Zr_dinitAnyG.dinit_postUG) to [dsrG] *)

(** W5R's G init state is MEntryG's (the empty init stream is MEntryGz's, by conversion; RtM0DRepU.dinitGS_eq at G) *)
Lemma dinitGSG_eq : forall G w wb ml lv st, dinitGSG_of G w wb ml lv st = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Bridge.DMatch.MEntryG.dinitG G w wb ml lv st.
Proof. intros. reflexivity. Qed.

(** W5R's post names the stream scalars [zsGwG w]: they are the state's own (RtM0DRepU.zsG_eq at G) *)
Lemma zsGwG_eq : forall G w wb ml lv st, 0 <= w <= 2 ->
  zsGwG w = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.zstrm_of_cs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z.DeflateState.ds_strm (dinitGSG_of G w wb ml lv st)).
Proof.
  intros G w wb ml lv st Hw.
  assert (E : w = 0 \/ w = 1 \/ w = 2) by lia. destruct E as [->|[->| ->]]; reflexivity.
Qed.

Theorem dsrG_init : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DJunk6G.DFG_DD_ALL ->
  forall (w : Z) (G : N -> Z -> Z) (lv st wb ml : Z) (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk5 gptr) S As Aw Ap Ah Ab (m : mem),
  0 <= w <= 2 -> 0 <= lv <= 9 -> 0 <= st <= 4 -> 9 <= wb <= 15 -> 1 <= ml <= 9 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtM0DRepU.dblk_at gptr gaddr b (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) ->
  DREPqG m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) (dinitGSG_of G w wb ml lv st) (zsGwG w) ->
  dlay_ceilG (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) (Z.shiftl 1 wb) (Z.shiftl 1 (ml + 7)) (Z.shiftl 1 (ml + 6)) ->
  dsrG (Some b, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.deflate_reset (cf_geom_g w lv wb ml st) w) m S.
Proof.
  intros HDD w G lv st wb ml b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hm Hbl Hr Hc.
  rewrite (zsGwG_eq G w wb ml lv st Hw) in Hr.
  apply (dsrG_intro b (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.mkDL S As Aw Ap Ah Ab 0 0) (dinitGSG_of G w wb ml lv st)); [exact Hbl | exact Hr | exact Hc | |].
  - split; [reflexivity| split; reflexivity].
  - rewrite (dinitGSG_eq G w wb ml lv st). apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DRebaseTz.dm0_dm0w_proved. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0Pure.dm0.
    exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.DM0G.dm0G_init HDD G w wb ml lv st Hw Hb Hm Hl Hs).
Qed.

End M0DG.
