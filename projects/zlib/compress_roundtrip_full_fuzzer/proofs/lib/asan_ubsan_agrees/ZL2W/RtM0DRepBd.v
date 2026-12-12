(*                           (          s2): 5 Module aliases removed, uses qualified (                   ) *)
(* W5BD clone (                         ,                       ): ZL2W/RtM0DRepB.v md5                                  re-imaged at zlib default allocator words at B (haI; ZA_ZCALLOC / ZA_ZCFREE of W5B/A/Z_dimgA for the harness rt_zalloc / rt_zfree) *)
(*               (          ): ZL2W/RtM0DRepB.v from ZL2W/RtM0DRepA.v, stage md5                                  *)
(** * ZL2W.RtM0DRepB — the deflate stream's private part at AX, ONE relation for deflateInit2's post, deflate's pre and
      post and deflateEnd's pre (              ,           ;           s2; g-residue       , the fit; mmap-port
            , the rep's home).  NEW.  DRAFT r1, over mmap-port's mover view v10 (its W5AR texts are not laid).
    r1 (g-residue       ): the private cells' stream [z] is EXISTENTIAL (at gzip, deflateInit2 writes adler 0, the
    crc's start, while the model state carries 1), tied to the machine state by [zrelA]: msg and data_type equal, and
    adler equal unless the state is at GZIP_STATE, whose first deflate() writes adler before it reads it.  No DREL
    (g-residue         DREL pins 15 / 8 and the dend face reads only the status).

    [dsrA ds m S], for the K-level stream [ds] of RtMSpecA.rzc_specA (its five blocks, the RT model state):
    - the blocks are there ([fst ds = Some b]) and sit where an ASan layout [L] (P.Z_drep's) says ([dblk_atA]);
    - [L]'s stream is at [S];
    - the memory holds mmap-port's sized rep [DREPqAGs] at the round trip's image constants [haI] (rt_zalloc /
      rt_zfree), at the geometry the RT state records (RtM0DRepG's [gWS] / [gHS] / [gLB]), for a machine state [sa]
      and private stream cells [z] with [zrelA sa z];
    - [sa] relates to the RT state by M0J's [dm0w] (RtM0DRep.dsr's relation, modulo the output total).
    [dsownA ds]: the five blocks in [dchunksAG]'s order (pending, head, prev, window, state) at those sizes, so that
    their addresses are [dchunksAG L ..] ([dsownA_chunks]), the list deflateInit2's post conses onto rt_live and
    deflateEnd's contract takes.  The 112 public bytes are the K contract's own (zpub), as for the plain dsr. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Deflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5R_P_Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Import ListNotations.
Local Open Scope Z_scope.


Local Notation mem := (word -> option byte).
Local Notation asegs := RtImageB.rtb_psegs.

Section M0DA.
Context {CE__ : Ceiling}.
Variable gptr : Type.
Variable gaddr : gptr -> Z.

(** the blocks sit where the ASan layout [L] says *)
Definition dblk_atA (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.dblk5 gptr) (L : dlay) : Prop :=
  let '(b0, b1, b2, b3, b4) := b in
  gaddr b0 = dl_As L /\ gaddr b1 = dl_Aw L /\ gaddr b2 = dl_Ap L /\ gaddr b3 = dl_Ah L /\ gaddr b4 = dl_Ab L.

(** the private cells' stream against the machine state (r1) *)
Definition zrelA (sa : deflate_state) (z : zstrm) : Prop :=
  zs_msg z = cs_msg (ds_strm sa) /\ zs_data_type z = cs_data_type (ds_strm sa)
  /\ (zs_adler z = cs_adler (ds_strm sa) \/ ds_status sa = GZIP_STATE).

Lemma zrelA_self : forall sa, zrelA sa (zstrm_of_cs (ds_strm sa)).
Proof. intros sa. unfold zrelA, zstrm_of_cs. cbn. split; [reflexivity|]. split; [reflexivity|]. left; reflexivity. Qed.

(** the private part of a deflate stream at [S], between calls, at AX *)
Definition dsrA (ds : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.dblk5 gptr) * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) (m : mem) (S : Z) : Prop :=
  exists b L sa z,
    fst ds = Some b /\ dblk_atA b L /\ dl_S L = S
    /\ DREPqAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.haI asegs m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS (snd ds)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS (snd ds)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB (snd ds)) z /\ zrelA sa z
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w sa (snd ds).

(** zlib's blocks of a deflate stream at AX, in dchunksAG's order, at the RT state's geometry *)
Definition dsownA (ds : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.dblk5 gptr) * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.DSt) : list (gptr * Z) :=
  match fst ds with
  | Some (b0, b1, b2, b3, b4) =>
      [(b4, 4 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB (snd ds)); (b3, 2 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS (snd ds)); (b2, 2 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS (snd ds)); (b1, 2 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS (snd ds));
       (b0, 5968)]
  | None => []
  end.

Lemma dsownA_some : forall b0 b1 b2 b3 b4 t,
  dsownA (Some (b0, b1, b2, b3, b4), t)
  = [(b4, 4 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t); (b3, 2 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t); (b2, 2 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t); (b1, 2 * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t); (b0, 5968)].
Proof. reflexivity. Qed.

Lemma dsownA_none : forall t, dsownA (None, t) = [].
Proof. reflexivity. Qed.

(** the blocks' addresses are dchunksAG's chunks *)
Lemma dsownA_chunks : forall b L t, dblk_atA b L ->
  map (fun pn => (gaddr (fst pn), snd pn)) (dsownA (Some b, t)) = dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t).
Proof.
  intros [[[[b0 b1] b2] b3] b4] L t (E0 & E1 & E2 & E3 & E4). cbn [dsownA fst snd map].
  unfold dchunksAG. rewrite E0, E1, E2, E3, E4. reflexivity.
Qed.

Lemma dsrA_some : forall ob t m S, dsrA (ob, t) m S -> exists b, ob = Some b.
Proof. intros ob t m S (b & _ & _ & _ & E & _). exists b. exact E. Qed.

(** in and out of the existential *)
Lemma dsrA_intro : forall b L sa z t m,
  dblk_atA b L -> DREPqAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.haI asegs m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) z -> zrelA sa z ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w sa t -> dsrA (Some b, t) m (dl_S L).
Proof.
  intros b L sa z t m Hb Hr Hz Hd. exists b, L, sa, z.
  split; [reflexivity|]. split; [exact Hb|]. split; [reflexivity|]. split; [exact Hr|]. split; [exact Hz | exact Hd].
Qed.

(** the machine state's own stream is always a fit (the deflate post's form) *)
Lemma dsrA_intro_self : forall b L sa t m,
  dblk_atA b L -> DREPqAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.haI asegs m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) (zstrm_of_cs (ds_strm sa)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w sa t -> dsrA (Some b, t) m (dl_S L).
Proof. intros b L sa t m Hb Hr Hd. exact (dsrA_intro b L sa _ t m Hb Hr (zrelA_self sa) Hd). Qed.

Lemma dsrA_elim : forall ob t m S, dsrA (ob, t) m S ->
  exists b L sa z, ob = Some b /\ dblk_atA b L /\ dl_S L = S
    /\ DREPqAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.haI asegs m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) z /\ zrelA sa z
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w sa t.
Proof. intros ob t m S (b & L & sa & z & E & Hb & HS & Hr & Hz & Hd). exists b, L, sa, z. cbn [fst snd] in *. tauto. Qed.

End M0DA.
