(*         (the RDI API posts,           item 2;             's RDI text ZdRdiDefU r1         ): the model state each
   API call leaves satisfies [ZdRdiDefU.dsk_rdi]. Model-level, image free; U and P share these (srep_def's model facts
   are the same on both sides). This file: deflateInit2_'s post (rdi_init: the state DeflInitLib.sLM and the
   returned stream). Statement shape: the post's state and stream as the existing deflateInit2_ proofs name them. *)
From Stdlib Require Import ZArith Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface DeflateState Deflate DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateRel DeflateInv DeflInvInit DeflInitLib
  DeflateDeqLz AdlerModel DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU ZdDeflInvGU ZdDeflInvG12U.
Local Open Scope Z_scope.

Section Init.
  Variables (g0 gw gp gh gb : Z -> Z).
  Variables (b0 bw bp bh bb : blk) (cs : cstrm) (wrp wb9 meml lv strat method : Z).
  #[local] Abbreviation sLM := (DeflInitLib.sLM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method).

  (** deflateInit2_'s state with any stream whose adler is the one the call returns *)
  Theorem rdi_init : forall z : zstrm,
    9 <= wb9 <= 15 -> 1 <= meml <= 9 -> 0 <= lv <= 9 -> 0 <= strat <= 4 -> method = 8 -> 0 <= wrp <= 2 ->
    zs_adler z = DeflInitLib.rk_adler' wrp ->
    ZdRdiDefU.dsk_rdi sLM z.
  Proof.
    intros z Hwb Hml Hlv Hst Hm Hwr AD.
    pose proof (DeflInitLib.scalars_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method)
      as (S1 & S2 & S3 & S4 & S5 & _ & _ & _ & S9 & S10 & S11 & _ & _ & _ & _ & _ & _ & S18 & _).
    pose proof (DeflInitLib.sizes_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method) as SZ.
    assert (GZ : ds_gzhead sLM = 0) by tauto.
    assert (WR : ds_wrap sLM = wrp) by tauto.
    unfold ZdRdiDefU.dsk_rdi.
    split; [intros _; exact (DeflInitLib.dwf_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method
                               Hwb Hml Hlv Hst Hm Hwr)|].
    split; [intros _; exact (DeflInvInit.DI_LM g0 gw gp gh gb b0 bw bp bh bb cs wrp wb9 meml lv strat method
                               Hwb Hml Hlv Hst Hm Hwr)|].
    split; [intros NZ; exfalso; exact (NZ GZ)|].
    split.
    { unfold DeflateDeqLz.HWI. rewrite S1, S2, S5. split; [lia|]. intros _ H.
      unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in H. lia. }
    split.
    { unfold ZdRdiDefU.r_dadler2. rewrite AD, WR. unfold DeflInitLib.rk_adler'.
      destruct (Z.eqb_spec wrp 2) as [E|E].
      - split; [lia|]. intros E1. lia.
      - split; [lia|]. intros _. exact AdlerModel.adler_canon_1. }
    unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz. rewrite S11, S9, S10, S2. unfold MIN_MATCH.
    repeat split; try lia; intros; lia.
  Qed.
End Init.

(* ===================================================================== *)
(** ** deflateSetHeader: RDI_SETHDR *)
(* ===================================================================== *)

(** the record id does not enter the header normalization: DIG reads the state with its gzhead overwritten *)
Lemma r_DIG_gzhead : forall ds hid, ZdDeflInvGU.DIG ds -> ZdRdiDefU.r_DIG (set_gzhead ds hid).
Proof. intros ds hid D. destruct ds. exact D. Qed.

Theorem rdi_sethdr : ZdRdiStmtU.RDI_SETHDR.
Proof.
  intros ds z hid R4 RD Hid.
  unfold deflateSetHeader_m.
  destruct (Deflate.deflateStateCheck ds || negb (ds_wrap ds =? 2)) eqn:E; [exact RD|].
  cbn [fst]. apply Bool.orb_false_iff in E as [CK W2]. apply Bool.negb_false_iff, Z.eqb_eq in W2.
  destruct RD as (DW & D0 & DG & HW & AD & LF).
  destruct R4 as (_ & (_ & _ & _ & _ & HB) & _).
  assert (DGs : ZdDeflInvGU.DIG ds).
  { destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0|G1].
    - apply (ZdDeflInvG12U.DI_DIG ds G0 (D0 G0)). intros GZ. apply HB. right; left; exact GZ.
    - exact (proj1 (DG G1)). }
  assert (GH : ds_gzhead (set_gzhead ds hid) = hid) by (destruct ds; reflexivity).
  unfold ZdRdiDefU.dsk_rdi. rewrite GH.
  split; [intros X; lia|].
  split; [intros X; lia|].
  split; [intros _; split; [exact (r_DIG_gzhead ds hid DGs)
                            | split; [intros _; destruct ds; exact W2 | left; destruct ds; exact W2]]|].
  destruct ds. split; [exact HW|]. split; [exact AD | exact LF].
Qed.

(* ===================================================================== *)
(** ** deflateReset: the state lm_init leaves keeps DI *)
(* ===================================================================== *)

(** clear_hash's head: every bucket NIL *)
Lemma clear_get : forall (a : arr) hs i, arr_len a = hs -> 0 < hs -> 0 <= i < hs ->
  arr_get (arr_fill (arr_set a (hs - 1) 0) 0 (hs - 1) 0) i = 0.
Proof.
  intros a hs i L Hh Hi. rewrite arr_get_fill.
  assert (L' : arr_len (arr_set a (hs - 1) 0) = hs) by (rewrite arr_len_set; exact L).
  unfold arr_inb. rewrite L'.
  destruct (Z.eq_dec i (hs - 1)) as [->|Hne].
  - replace ((0 <=? hs - 1) && (hs - 1 <? 0 + Z.max 0 (hs - 1)) && ((0 <=? hs - 1) && (hs - 1 <? hs))) with false by
      (symmetry; apply Bool.andb_false_iff; left; apply Bool.andb_false_iff; right; apply Z.ltb_ge; lia).
    apply arr_get_set_same. lia.
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (hs - 1)) && ((0 <=? i) && (i <? hs))) with true by
      (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
    reflexivity.
Qed.

(** init_block's frequency arrays: zero below n *)
Lemma fill0_get : forall (a : arr) n i, 0 <= i < n -> n <= arr_len a -> arr_get (arr_fill a 0 n 0) i = 0.
Proof.
  intros a n i Hi Hn. rewrite arr_get_fill. unfold arr_inb.
  replace ((0 <=? i) && (i <? 0 + Z.max 0 n) && ((0 <=? i) && (i <? arr_len a))) with true by
    (symmetry; rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
  reflexivity.
Qed.

