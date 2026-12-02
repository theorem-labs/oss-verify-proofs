(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 12: FG's state premise DIG
   (ZdDeflInvGU) at the call's entry and exit: DIG of the model state gives the in-call DIGc of the call's run state
   (DeflInvCore.dcore_entry on hn), and the result's DIGc gives the result's DIG, so a reachable-state invariant can
   carry DIG across deflate() (DIG_deflate_gm). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz RefDeflateRel DeflInvStep DeflInvFbo DeflInvCore DeflInvMain.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG3U ZdDeflInvG7U ZdDeflInvG11U.
Import ListNotations.
Local Open Scope Z_scope.

Lemma hn_set_strm : forall s st, hn (set_strm s st) = set_strm (hn s) st.
Proof.
  intros s st. apply (hn_op (fun t => set_strm t st)); [intros; apply sg_strm | intros; apply zb_strm | ..];
    destruct s; reflexivity.
Qed.

(** the call's run state *)
Lemma DIG_entry : forall s0 zc, DIG s0 -> zcall_ok zc -> DADLER2 (ds_wrap s0) (zs_adler (zc_strm zc)) ->
  DIGc (ds_w_size s0) (ds_hash_size s0) (ds_lit_bufsize s0 * 4) (zlength (zc_input zc)) (zc_avail_out zc)
       (zs_total_out (zc_strm zc)) (set_strm s0 (cstrm_of_call zc)).
Proof.
  intros s0 zc (D & B & BB & HH & GZ) ZC AD.
  pose proof (hn_fields s0) as (_ & _ & _ & _ & Fw & _).
  assert (E : ds_w_size (hn s0) = ds_w_size s0 /\ ds_hash_size (hn s0) = ds_hash_size s0
              /\ ds_lit_bufsize (hn s0) = ds_lit_bufsize s0)
    by (unfold hn, ZdDeflInvGU.hs; destruct (hz s0); unfold zb, sg; destruct s0; repeat split).
  destruct E as (Ew & Eh & El).
  split.
  - rewrite hn_set_strm. rewrite <- Ew, <- Eh, <- El.
    apply dcore_entry; [exact D | exact ZC | rewrite Fw; exact AD | reflexivity ..].
  - destruct s0; cbn in *. split; [exact B|]. split; [exact BB|]. split; [exact HH | exact GZ].
Qed.

(** the result's DIG from its in-call DIGc *)
Lemma DIG_exit : forall ws hs PBL ILEN OCAP tot0 t, DIGc ws hs PBL ILEN OCAP tot0 t -> DIG t.
Proof.
  intros ws hs PBL ILEN OCAP tot0 t (D & B & BB & HH & GZ).
  split; [exact (DI_of _ (co_cfg _ _ _ _ _ _ _ D) (co_inv _ _ _ _ _ _ _ D))|].
  split; [exact B|]. split; [exact BB|]. split; [exact HH | exact GZ].
Qed.

(** clearing the bits keeps DI *)
Lemma DI_zb : forall s, DI s -> DI (zb s).
Proof.
  intros s (C & I). split.
  - destruct C; constructor; destruct s; assumption.
  - (*      speed (         ): of the 41 field goals, `assumption` closes 35; the bit-field bounds left need only di_pop / di_bv,
       so lia runs in a cleared context (in the full one, 6 lia calls cost 18 s); what it does not close falls to the handlers below *)
    destruct I; destruct s; cbn in *.
    constructor; cbn; try assumption; try (clear - di_pop di_bv; lia).
    all: first [ match goal with H : cty _ |- cty _ => destruct H; constructor; assumption end
               | match goal with H : exists _, _ |- exists _, _ =>
                   destruct H as (sy & Dy & Cv); exists sy; split; [destruct Dy; constructor; assumption | exact Cv] end
               | intros; lia ].
Qed.

(** with no header record, DI and IBV give DIG *)
Lemma DI_DIG : forall s, ds_gzhead s = 0 -> DI s -> (ds_status s = GZIP_STATE -> ds_bi_valid s < 8) -> DIG s.
Proof.
  intros s G H IBV. pose proof H as (C & I).
  pose proof (di_live _ _ _ _ I) as (L1 & L2 & L3 & L4).
  pose proof (di_bv _ _ _ _ I) as Bv. pose proof (di_bb _ _ _ _ I) as Bb.
  replace (ds_status (zin s)) with (ds_status s) in L1, L2, L3, L4 by (destruct s; reflexivity).
  replace (ds_bi_valid (zin s)) with (ds_bi_valid s) in Bv by (destruct s; reflexivity).
  replace (ds_bi_buf (zin s)) with (ds_bi_buf s) in Bb by (destruct s; reflexivity).
  assert (H4 : hdr4 (ds_status s) = false).
  { unfold hdr4, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE. rewrite (proj2 (Z.eqb_neq _ _) L1), (proj2 (Z.eqb_neq _ _) L2), (proj2 (Z.eqb_neq _ _) L3),
      (proj2 (Z.eqb_neq _ _) L4). reflexivity. }
  assert (Hs : ZdDeflInvGU.hs s = s).
  { unfold ZdDeflInvGU.hs. rewrite (hst_other_of_hdr4 _ H4). unfold sg. destruct s; cbn in *; subst; reflexivity. }
  split; [| split; [exact Bv | split; [exact Bb | split; [rewrite H4; intros X; discriminate | exact IBV]]]].
  unfold hn. rewrite Hs. destruct (hz s); [apply DI_zb|]; exact H.
Qed.

(** DIG across one deflate() call with a header record *)
Theorem DIG_deflate_gm : forall gzh s0 zc f, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
  DIG s0 -> ds_gzhead s0 <> 0 -> (ds_status s0 <> FINISH_STATE -> ds_wrap s0 = 2) ->
  512 <= ds_lit_bufsize s0 * 4 -> zcall_ok zc -> DADLER2 (ds_wrap s0) (zs_adler (zc_strm zc)) ->
  DIG (fst (deflate_gm gzh s0 zc f)).
Proof.
  intros gzh s0 zc f BY H G W HP ZC AD.
  pose proof (DIG_entry s0 zc H ZC AD) as Hc.
  pose proof (DIGc_core_g _ _ _ _ _ _ tfb_safe_holds tfb_room_holds HP f gzh (set_strm s0 (cstrm_of_call zc)) BY Hc
                ltac:(destruct s0; exact G) ltac:(destruct s0; exact W)) as (R & _).
  unfold deflate_gm. cbv zeta. destruct (deflate_core_g gzh (set_strm s0 (cstrm_of_call zc)) f) as [t rc]. cbn [fst] in *.
  exact (DIG_exit _ _ _ _ _ _ t R).
Qed.
