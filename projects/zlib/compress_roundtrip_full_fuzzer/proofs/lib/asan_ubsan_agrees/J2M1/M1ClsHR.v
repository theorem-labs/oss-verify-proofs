(** * J2M1.M1ClsHR — M1's session classes for Z_HUFFMAN_ONLY and Z_RLE at levels 1-9 (       ,           ,
                item 2), and the split of M1Session's [M1_face_rest] into huff / rle / level 0.

    One definition over a class kit, instantiated twice:
    - [DI]: the walk's invariant, DsInv up to what the walk leaves stale (            's S2 [DsInvH]: ins_h; S3's
      [DsInvR]: ins_h and match_start);
    - [X]: the strategy;
    - the side facts are the fast walk's ([m1_side_x]: BsFloor, DfSide, DfSnap) at every level, since deflate_huff /
      deflate_rle run them at the slow levels 4-9 too.
    [m1_init_k] carries plain DsInv (it holds at the reset state); [m1_open_k] carries [DI].  The FINISH_STATE
    states ([m1_closing] / [m1_fin] / [m1_dead]) and [m1_ended] are M1Session's, so [M1_end] serves every class.
    At a block boundary (lookahead 0) [DI] gives plain DsInv ([dsinv_of_dsinvh_short] / [dsinv_of_dsinvr_short]),
    so each class's open state implies             's class-agnostic boundary form (       item 3). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel
  Require Import Base Checksum Chunk ZBitsOut BwStream Trees Deflate DeflateParams.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DhPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DrPre OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Start.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The class kit's statements *)

(** the class's configurations: a compressing level, the strategy [X], memLevel 8's symbol buffer, window 15 *)
Definition m1_cfg_x (X : Z) (g : DeflGeom) : Prop :=
  GeomOk2 g (dg_w_bits g) (dg_hash_bits g) /\ 1 <= dg_level g <= 9 /\ dg_strategy g = X
  (* D3 (a) (mmap-port): memory level 9's symbol buffer (was 49149, memory level 8) *)
  /\ dg_sym_end g <= 98301.

(** the fast walk's side facts, which deflate_huff / deflate_rle read and keep *)
Definition m1_side_x (g : DeflGeom) (t : DSt) : Prop := BsFloor g t /\ DfSide (d_ls t) /\ DfSnap (d_ts t).

(** D3 (a) (mmap-port): huff's walk invariant with the literals-only queue: a huff block's stored span is its token
    count (SwLit.SpanOk, g-residue's DhHuff.spanok_of_lit), which the window alone does not bound at memory level 9 *)
Definition DIH (g : DeflGeom) (wrap slid : Z) (Ins : Z -> Prop) (toks : list Tok) (s : DSt) : Prop :=
  DsInvH g wrap slid Ins toks s /\ Forall LitTok toks.

Section K.
Variable DI : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.

Definition m1_init_k (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  d_status t = (if 15 <? wbits then GZIP_STATE else INIT_STATE)
  /\ d_wrap t = m1_wrap wbits
  /\ fed = [] /\ zs_in (d_strm t) = [] /\ zs_done (d_strm t) = [] /\ zs_out (d_strm t) = []
  /\ ts_bw (d_ts t) = mkBW [] 0 0
  /\ DsInv (d_cfg t) (m1_wrap wbits) 0 (fun _ => False) [] t
  /\ m1_cfg_x X (d_cfg t)
  /\ dg_w_bits (d_cfg t) = m1_w wbits /\ m1_side_x (d_cfg t) t.

Definition m1_open_k (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr evs slid Ins toks,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) evs
    /\ Forall (fun ev => fe_last ev = 0) evs
    /\ EvChainS evs (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ EvTile evs 0 (slid + ls_blockstart (d_ls t))
    /\ DI (d_cfg t) (m1_wrap wbits) slid Ins toks t
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg_x X (d_cfg t) /\ m1_side_x (d_cfg t) t
    (* D1b (mmap-port): the pending tokens are within the window (D2) *)
    /\ Forall (WinOkTok (dg_max_dist (d_cfg t))) toks.

Definition m1_inv_k (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_wb_ok wbits
  /\ (m1_init_k wbits t fed \/ m1_open_k wbits t fed \/ m1_closing wbits t fed \/ m1_fin wbits t fed
      \/ m1_dead wbits t fed).

Definition m1_x_b (level strategy : Z) : bool := (1 <=? zdefl_level level) && (strategy =? X).

Definition M1_start_k : Prop := sess_start_cls m1_inv_k m1_x_b true.
Definition M1_keep_k : Prop := sess_keep m1_op m1_inv_k m1_ended.
Definition M1_face_k : Prop := rt_sess_face_cls m1_x_b true m1_op.

Theorem m1_face_k_of : M1_start_k -> M1_keep_k -> M1_end -> M1_face_k.
Proof. exact (sess_face_cls m1_op m1_inv_k m1_ended m1_x_b true). Qed.
End K.

(** ** 2. The two instances *)

Definition m1_inv_h : Z -> DSt -> list Z -> Prop := m1_inv_k DIH Z_HUFFMAN_ONLY.
Definition m1_inv_r : Z -> DSt -> list Z -> Prop := m1_inv_k DsInvR Z_RLE.

Definition M1_face_H : Prop := M1_face_k Z_HUFFMAN_ONLY.
Definition M1_face_R : Prop := M1_face_k Z_RLE.

(** ** 3. Level 0 (deflate_stored at every strategy), its own seat's face *)

Definition m1_l0_b (level strategy : Z) : bool := zdefl_level level =? 0.
Definition M1_face_L0 : Prop := rt_sess_face_cls m1_l0_b true m1_op.

(** ** 4. The rest of M1's face is these three: deflateInit2 takes levels 0-9 and strategies 0-4, and class SF0 has
    levels 1-9 at strategies 0 / Z_FILTERED / Z_FIXED. *)
Theorem m1_face_rest_of : M1_face_H -> M1_face_R -> M1_face_L0 -> M1_face_rest.
Proof.
  intros HH HR HL level wbits strategy t0 ops codes t Hc Hw Hnew Hok Hrun Hlast Hcap Hout.
  assert (Hargs : 0 <= zdefl_level level <= 9 /\ 0 <= strategy <= 4).
  { pose proof Hnew as Hn. unfold defl_new in Hn.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hn].
    destruct (m1_init2 level wbits strategy g Hw Eg) as (_ & A & B). split; assumption. }
  destruct Hargs as [Hlv Hst].
  destruct (Z.eqb_spec (zdefl_level level) 0) as [E0|E0].
  - apply (HL level wbits strategy t0 ops codes t); try assumption.
    unfold m1_l0_b. rewrite E0. reflexivity.
  - assert (Hl1 : (1 <=? zdefl_level level) = true) by (apply Z.leb_le; lia).
    unfold m1_sf0_b in Hc. rewrite Hl1 in Hc. cbn [andb] in Hc.
    destruct (Z.eqb_spec strategy Z_HUFFMAN_ONLY) as [E2|E2].
    + apply (HH level wbits strategy t0 ops codes t); try assumption.
      unfold m1_x_b. rewrite Hl1, E2, Z.eqb_refl. reflexivity.
    + destruct (Z.eqb_spec strategy Z_RLE) as [E3|E3].
      * apply (HR level wbits strategy t0 ops codes t); try assumption.
        unfold m1_x_b. rewrite Hl1, E3, Z.eqb_refl. reflexivity.
      * exfalso. revert Hc. unfold Z_FILTERED, Z_FIXED in *. unfold Z_HUFFMAN_ONLY, Z_RLE in *.
        destruct (Z.eqb_spec strategy 0); destruct (Z.eqb_spec strategy 1); destruct (Z.eqb_spec strategy 4);
          cbn [orb]; intros Hc; first [discriminate Hc | lia].
Qed.

(** ** 5. Every class's face gives M1's whole face *)
Theorem m1_face_all : M1_face_SF0 -> M1_face_H -> M1_face_R -> M1_face_L0 -> M1_face.
Proof.
  intros HS HH HR HL. apply (m1_face_split HS). exact (m1_face_rest_of HH HR HL).
Qed.
