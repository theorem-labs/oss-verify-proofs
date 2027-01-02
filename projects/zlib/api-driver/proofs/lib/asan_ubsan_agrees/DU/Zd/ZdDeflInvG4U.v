(*         (Part D, FG,           ): deflate_core_g's state invariant at gzhead <> 0, LAYER 4: the EXTRA / NAME /
   COMMENT states keep ZdDeflInvG3U's HI (a return leaves avail_out 0). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep DeflateInv
  DeflateGz DeflInvCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeflInvGU ZdDeflInvG2U ZdDeflInvG3U.
Import ListNotations.
Local Open Scope Z_scope.

Section G4.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis HPBL : 512 <= PBL.
  Local Notation HI := (HI ws hs PBL ILEN OCAP tot0).

  (** the last EXTRA copy, with room *)
  Lemma copy_HI : forall gzh s n, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    HI s -> ds_pending_out s = 0 -> 0 <= n -> ds_pending s + n <= ds_pending_buf_size s ->
    let t := set_pending (copy_extra gzh s n) (ds_pending s + n) in
    HI t /\ ds_pending_out t = 0 /\ ds_status t = ds_status s.
  Proof.
    intros gzh s n BY Hs P0 N R. cbv zeta. pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & _).
    pose proof Hs as (H & D & SN & B & W & HB).
    split; [| destruct s; cbn in *; split; [exact P0 | reflexivity]].
    split; [destruct s; exact H|].
    split; [apply G_copy; [exact HPBL | exact H | exact D | exact SN | exact P0 | exact N | lia | apply buf_take_bytes; exact BY]|].
    destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** set_gzindex keeps HI *)
  Lemma gz_HI : forall s v, HI s -> HI (set_gzindex s v) /\ ds_pending_out (set_gzindex s v) = ds_pending_out s
    /\ ds_status (set_gzindex s v) = ds_status s.
  Proof.
    intros s v (H & D & SN & B & W & HB). split; [| destruct s; split; reflexivity].
    split; [destruct s; exact H|]. split; [rewrite hn_gzindex; apply dcore_gzi; exact D|]. destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** a header status written over another keeps HI *)
  Lemma st_HI : forall s v, HI s -> hdr4 v = true -> HI (set_status s v) /\ ds_pending_out (set_status s v) = ds_pending_out s.
  Proof.
    intros s v (H & D & SN & B & W & HB) V. split; [| destruct s; reflexivity].
    split; [destruct s; exact V|]. split; [rewrite hn_status_hdr by assumption; exact D|].
    destruct s; cbn in *. repeat split; try assumption; lia.
  Qed.

  (** what a header state returns, in HI's terms *)
  Definition HR (st : Z) (r : deflate_state * option Z) : Prop :=
    match r with
    | (t, None) => HI t /\ ds_pending_out t = 0 /\ ds_status t = st
    | (t, Some rc) => HI t /\ rc = Z_OK /\ cs_avail_out (ds_strm t) = 0
    end.

  Lemma extra_state_HI : forall gzh s, bytes (match gzh_extra gzh with Some l => l | None => [] end) ->
    HI s -> ds_status s = EXTRA_STATE -> ds_pending_out s = 0 -> HR NAME_STATE (deflate_extra_state gzh s).
  Proof.
    intros gzh s BY Hs St P0. unfold deflate_extra_state. rewrite St, Z.eqb_refl. cbn [negb].
    destruct (gzh_extra gzh) as [ex|] eqn:EX.
    - set (lft := wrap32 (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)).
      pose proof (wrap32_range (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)) as LR. fold lft in LR.
      pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & Pp & Po & Pop).
      pose proof (extra_loop_HI ws hs PBL ILEN OCAP tot0 HPBL (S (S (Z.to_nat lft))) gzh s (ds_pending s) lft
                    ltac:(rewrite EX; exact BY) Hs P0 Pp LR ltac:(rewrite Nat2Z.inj_succ, Nat2Z.inj_succ, Z2Nat.id by lia; nia))
        as R.
      destruct (extra_loop _ gzh s (ds_pending s) lft) as [[[s1 b1] l1] | s1].
      + destruct R as (H1 & P1 & B1 & L1 & Q1 & S1).
        destruct (copy_HI gzh s1 l1 ltac:(rewrite EX; exact BY) H1 P1 L1 Q1) as (H2 & P2 & S2). cbv zeta in H2, P2, S2.
        destruct (hcrc_HI ws hs PBL ILEN OCAP tot0 HPBL gzh _ b1 H2 B1) as (H3 & _ & P3 & S3 & _).
        destruct (gz_HI _ 0 H3) as (H4 & P4 & S4).
        destruct (st_HI _ NAME_STATE H4 eq_refl) as (H5 & P5).
        cbn [HR]. split; [exact H5|].
        split; [etransitivity; [exact P5|]; etransitivity; [exact P4|]; etransitivity; [exact P3 | exact P2]
               | destruct s1; reflexivity].
      + destruct R as (H1 & A1 & _). cbn [HR]. split; [exact H1|]. split; [reflexivity | exact A1].
    - cbn [HR]. destruct (st_HI s NAME_STATE Hs eq_refl) as (H1 & P1).
      split; [exact H1|]. split; [congruence | destruct s; reflexivity].
  Qed.

  Lemma name_state_HI : forall gzh s, HI s -> ds_status s = NAME_STATE -> ds_pending_out s = 0 ->
    HR COMMENT_STATE (deflate_name_state gzh s).
  Proof.
    intros gzh s Hs St P0. unfold deflate_name_state. rewrite St, Z.eqb_refl. cbn [negb].
    destruct (gzh_name gzh) as [nm|].
    - pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & Pp & Po & Pop).
      pose proof (str_loop_HI ws hs PBL ILEN OCAP tot0 HPBL (S (length (gz_str (Some nm)))) gzh (gz_str (Some nm)) s
                    (ds_pending s) Hs P0 Pp) as R.
      destruct (str_loop _ gzh _ s (ds_pending s)) as [[s1 b1] | s1].
      + destruct R as (H1 & P1 & B1 & S1).
        destruct (hcrc_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s1 b1 H1 B1) as (H3 & _ & P3 & S3 & _).
        destruct (gz_HI _ 0 H3) as (H4 & P4 & S4).
        destruct (st_HI _ COMMENT_STATE H4 eq_refl) as (H5 & P5).
        cbn [HR]. split; [exact H5|]. split; [congruence | destruct s1; reflexivity].
      + destruct R as (H1 & A1 & _). cbn [HR]. split; [exact H1|]. split; [reflexivity | exact A1].
    - cbn [HR]. destruct (st_HI s COMMENT_STATE Hs eq_refl) as (H1 & P1).
      split; [exact H1|]. split; [congruence | destruct s; reflexivity].
  Qed.

  Lemma comment_state_HI : forall gzh s, HI s -> ds_status s = COMMENT_STATE -> ds_pending_out s = 0 ->
    HR HCRC_STATE (deflate_comment_state gzh s).
  Proof.
    intros gzh s Hs St P0. unfold deflate_comment_state. rewrite St, Z.eqb_refl. cbn [negb].
    destruct (gzh_comment gzh) as [cm|].
    - pose proof (HI_pbs ws hs PBL ILEN OCAP tot0 HPBL s Hs) as (Pb & Pp & Po & Pop).
      pose proof (str_loop_HI ws hs PBL ILEN OCAP tot0 HPBL (S (length (gz_str (Some cm)))) gzh (gz_str (Some cm)) s
                    (ds_pending s) Hs P0 Pp) as R.
      destruct (str_loop _ gzh _ s (ds_pending s)) as [[s1 b1] | s1].
      + destruct R as (H1 & P1 & B1 & S1).
        destruct (hcrc_HI ws hs PBL ILEN OCAP tot0 HPBL gzh s1 b1 H1 B1) as (H3 & _ & P3 & S3 & _).
        destruct (st_HI _ HCRC_STATE H3 eq_refl) as (H5 & P5).
        cbn [HR]. split; [exact H5|]. split; [congruence | destruct s1; reflexivity].
      + destruct R as (H1 & A1 & _). cbn [HR]. split; [exact H1|]. split; [reflexivity | exact A1].
    - cbn [HR]. destruct (st_HI s HCRC_STATE Hs eq_refl) as (H1 & P1).
      split; [exact H1|]. split; [congruence | destruct s; reflexivity].
  Qed.
End G4.
