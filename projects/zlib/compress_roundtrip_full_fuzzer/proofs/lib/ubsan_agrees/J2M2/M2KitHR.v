(** * J2M2.M2KitHR — M2's session states at the huff and rle classes (       ,           ;            J2-M2 at
      huff / rle)

    One definition over a class kit, instantiated twice (the M2 form of M1ClsHR):
    - [CSt]: the class's state between calls, with the inserts parked as zlib leaves them: M2HRWalkH's [HSt] (DsInvH
      at SwPend's [ins_view], [pend_ok], [ins_small], the fast side facts, room, and parked inserts only at lookahead
      0) or M2HRWalkR's [RSt] (DsInvR there, the same facts);
    - [X]: the strategy.
    [m2_open_x] is             's [m2_open] (M2Inv r3: the item chain, ItTile, no final event) with [CSt] in place of
    [DsInvP] / [m1_cfg_ok] / [m1_side] / room / [ins_small], and the trees'          ([DfSnap]) the fold reads.
    The init state is M1ClsHR's [m1_init_k]; the FINISH_STATE states are M2Inv's [m2_closing] and M1Session's
    [m1_fin] / [m1_dead]; the ended predicate is M1Session's.  So [M1_end] serves every class, and M2's whole face
    is the four class faces ([m2_face_all]).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwTally plain_halts.SwInv plain_halts.SwEv plain_halts.SwStep plain_halts.SwPend plain_halts.ZRTreeState plain_halts.DfArm plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1Start plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Ledger plain_halts.J2M2.M2Inv plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkR.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. The kit's states and face *)

Section K.
Variable CSt : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.

Definition m2_open_x (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  exists hdr its slid Ins toks,
    m1_hdr_ok wbits hdr
    /\ d_status t = BUSY_STATE /\ d_wrap t = m1_wrap wbits
    /\ m1_evs_ok wbits (d_cfg t) (zs_done (d_strm t)) (item_evs its)
    /\ Forall (fun ev => fe_last ev = 0) (item_evs its)
    /\ EvChainI its (mkBW hdr 0 0) [] (ts_bw (d_ts t)) (zs_out (d_strm t))
    /\ ItTile (zs_done (d_strm t)) its 0 (slid + ls_blockstart (d_ls t))
    /\ CSt (d_cfg t) (m1_wrap wbits) slid Ins toks t
    /\ zs_done (d_strm t) ++ zs_in (d_strm t) = fed
    /\ m1_cfg_x X (d_cfg t) /\ DfSnap (d_ts t).

Definition m2_inv_x (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  m1_wb_ok wbits
  /\ (m1_init_k X wbits t fed \/ m2_open_x wbits t fed \/ m2_closing wbits t fed \/ m1_fin wbits t fed
      \/ m1_dead wbits t fed).

Definition M2_start_x : Prop := sess_start_cls m2_inv_x (m1_x_b X) true.
Definition M2_keep_x : Prop := sess_keep m2_op m2_inv_x m1_ended.
Definition M2_face_x : Prop := rt_sess_face_cls (m1_x_b X) true m2_op.

Theorem m2_face_x_of : M2_start_x -> M2_keep_x -> M1_end -> M2_face_x.
Proof. exact (sess_face_cls m2_op m2_inv_x m1_ended (m1_x_b X) true). Qed.
End K.

(** ** 2. The two instances *)

Definition m2_open_h : Z -> DSt -> list Z -> Prop := m2_open_x HSt Z_HUFFMAN_ONLY.
Definition m2_open_r : Z -> DSt -> list Z -> Prop := m2_open_x RSt Z_RLE.
Definition m2_inv_h : Z -> DSt -> list Z -> Prop := m2_inv_x HSt Z_HUFFMAN_ONLY.
Definition m2_inv_r : Z -> DSt -> list Z -> Prop := m2_inv_x RSt Z_RLE.

Definition M2_face_H : Prop := M2_face_x Z_HUFFMAN_ONLY.
Definition M2_face_R : Prop := M2_face_x Z_RLE.

(** ** 3. M2's whole face from its four class faces *)

Definition M2_face_L0 : Prop := rt_sess_face_cls m1_l0_b true m2_op.
Definition M2_face_rest : Prop := rt_sess_face_cls m1_sf0_b false m2_op.

Theorem m2_face_rest_of : M2_face_H -> M2_face_R -> M2_face_L0 -> M2_face_rest.
Proof.
  intros HH HR HL level wbits strategy t0 ops codes t Hc Hw Hnew Hok Hrun Hlast Hcap Hout.
  assert (Hargs : 0 <= zdefl_level level <= 9 /\ 0 <= strategy <= 4).
  { pose proof Hnew as Hn. unfold defl_new in Hn.
    destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|] eqn:Eg; [|discriminate Hn].
    destruct (M1Start.m1_init2 level wbits strategy g Hw Eg) as (_ & A & B). split; assumption. }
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

Theorem m2_face_all : M2_face_SF0 -> M2_face_H -> M2_face_R -> M2_face_L0 -> M2_face.
Proof.
  intros HS HH HR HL. unfold M2_face.
  apply (rt_sess_face_split m1_sf0_b m2_op HS). exact (m2_face_rest_of HH HR HL).
Qed.
