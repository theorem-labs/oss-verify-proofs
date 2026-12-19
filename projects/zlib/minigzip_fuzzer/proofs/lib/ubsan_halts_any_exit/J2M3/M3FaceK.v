(** * J2M3.M3FaceK — J2's faces from the JUNK entry, at M3 and so M2 / M1 (            , 2026-11-03; gap G2 of
                                    , TL 09:36Z item 2; r2:        's M1Junk names, no premise left)

    S5's relation lands RT on [RtGzK.setD_junkk k s0] with [s0] defl_new's state (Bridge.DMatch.MEntryGz.rt_gz_t0):
    the window, prev, prev_match, match_start and the tree scratch hold S5's malloc junk.         's J2M1.M1Junk
    states the junk start [sess_start_junk inv cls b] and the junk face [rt_sess_face_junk_cls cls b ok], with the
    generic composition [sess_face_junk].  Here, at M3 (M3All's four-class invariant [m3_all]):
    - [side_junk]: M3's class-free facts [m3_side] survive the junk (they read no junk field);
    - the class starts at M2's invariants, from        's M1 ones ([m1_start_junk], [m1_start_junk_k]) and level 0's
      ([M1L0Junk.m2_start0_junk]);
    - [all_start_junk] and [m3_face_junk_all]: M3_face from the junk entry, from any four class pieces and starts;
    - [m3_face_junk_closed : M3_face_junk], [m2_face_junk_closed], [m1_face_junk_closed]: no premise.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import ZRepro RtSession J2M1.M1Session J2M1.M1ClsHR J2M1.M1Kit
  J2M1.M1L0Session J2M1.M1End J2M1.M1Junk J2M1.M1L0Junk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Inv M2HRWalkH M2HRWalkR M2KitHR M2L0Session M2L0Keep
  M2L0Mark.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Bnd M3All M3Inst M3InstL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsBs RtParamsMl RtParamsIns RtParamsSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require RtGzK.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ========================================================================== *)
(** ** 1. The faces from the junk entry                                         *)
(* ========================================================================== *)

Definition M2_face_junk : Prop := rt_sess_face_junk_cls (fun _ _ => true) true m2_op.
Definition M3_face_junk : Prop := rt_sess_face_junk_cls (fun _ _ => true) true m3_op.

Lemma face_junk_mono : forall (ok1 ok2 : rt_op -> Prop) cls b, (forall o, ok2 o -> ok1 o) ->
  rt_sess_face_junk_cls cls b ok1 -> rt_sess_face_junk_cls cls b ok2.
Proof.
  intros ok1 ok2 cls b Hi H level wbits strategy s0 k ops codes t Hc Hw Hnew Hok Hrun Hlast Hcap Hout.
  apply (H level wbits strategy s0 k ops codes t Hc Hw Hnew); try assumption.
  eapply Forall_impl; [|exact Hok]. exact Hi.
Qed.

(* ========================================================================== *)
(** ** 2. M3's class-free facts survive the junk                                *)
(* ========================================================================== *)

Lemma junk_cfg : forall k s, d_cfg (RtGzK.setD_junkk k s) = d_cfg s. Proof. reflexivity. Qed.
Lemma junk_status : forall k s, d_status (RtGzK.setD_junkk k s) = d_status s. Proof. reflexivity. Qed.
Lemma junk_lastflush : forall k s, d_lastflush (RtGzK.setD_junkk k s) = d_lastflush s. Proof. reflexivity. Qed.
Lemma junk_strm : forall k s, d_strm (RtGzK.setD_junkk k s) = d_strm s. Proof. reflexivity. Qed.
Lemma junk_matches : forall k s, ts_matches (d_ts (RtGzK.setD_junkk k s)) = 0. Proof. reflexivity. Qed.
Lemma junk_symnext : forall k s, ts_symnext (d_ts (RtGzK.setD_junkk k s)) = 0. Proof. reflexivity. Qed.

(** The scalar fields the class-free facts read are left as they were. *)
Lemma junk_ls : forall k s,
  let l := d_ls (RtGzK.setD_junkk k s) in
  ls_strstart l = ls_strstart (d_ls s) /\ ls_lookahead l = ls_lookahead (d_ls s)
  /\ ls_blockstart l = ls_blockstart (d_ls s) /\ ls_insert l = ls_insert (d_ls s)
  /\ ls_matchlen l = ls_matchlen (d_ls s) /\ ls_prevlen l = ls_prevlen (d_ls s)
  /\ ls_matchavail l = ls_matchavail (d_ls s).
Proof. intros k s l. repeat split; reflexivity. Qed.

Theorem side_junk : forall k s, m3_side s -> ts_symnext (d_ts s) = 0 -> m3_side (RtGzK.setD_junkk k s).
Proof.
  intros k s ((M0 & Pl & Ml & Lf & Bs & Ins) & Lff & Cf & Ist) Sn.
  destruct (junk_ls k s) as (Ess & Ela & Ebs & Ein & Eml & Epl & Ema).
  unfold m3_side, m3_rt, rt_m0, rt_pl, SPl, ml_ok, MLl, lf_ok, bs_inv, bs_core, rt_ins, lf_fin, rt_cfg, rt_ist
    in *.
  rewrite junk_cfg, junk_status, junk_lastflush, junk_strm, junk_matches, junk_symnext.
  rewrite Ess, Ela, Ebs, Ein, Eml, Epl, Ema.
  rewrite Sn in Bs.
  refine (conj (conj _ (conj Pl (conj Ml (conj Lf (conj Bs Ins))))) (conj Lff (conj Cf Ist))).
  intros _. reflexivity.
Qed.

(** defl_new's state has no symbol queued. *)
Lemma new_symnext : forall level wbits strategy s0,
  defl_new level Z_DEFLATED wbits 8 strategy = Some s0 -> ts_symnext (d_ts s0) = 0.
Proof.
  intros level wbits strategy s0 Hnew. unfold defl_new in Hnew.
  destruct (defl_init2 level Z_DEFLATED wbits 8 strategy) as [g|]; [|discriminate Hnew].
  injection Hnew as <-. reflexivity.
Qed.

(* ========================================================================== *)
(** ** 3. The class starts at M2's invariants                                   *)
(* ========================================================================== *)

Theorem m2_start_junk_sf0 : sess_start_junk m2_inv m1_sf0_b true.
Proof.
  intros level wbits strategy s0 k Hc Hw Hnew.
  apply (m2_inv_of_m1 _ _ _ (m1_start_junk level wbits strategy s0 k Hc Hw Hnew)).
  rewrite junk_strm, (defl_new_avail _ _ _ _ _ _ Hnew). lia.
Qed.

Theorem m2_start_junk_x : forall CSt X, sess_start_junk (m2_inv_x CSt X) (m1_x_b X) true.
Proof.
  intros CSt X level wbits strategy s0 k Hc Hw Hnew.
  destruct (m1_start_junk_k (fun _ _ _ _ _ _ => False) X level wbits strategy s0 k Hc Hw Hnew)
    as (Hw' & [Hi | [Ho | [Hcl | [Hf | Hd]]]]).
  - split; [exact Hw' | left; exact Hi].
  - destruct Ho as (hdr & evs & slid & Ins & toks & _ & _ & _ & _ & _ & _ & _ & HF & _). destruct HF.
  - split; [exact Hw' | right; right; left; exact (m2_closing_of_m1 _ _ _ Hcl)].
  - split; [exact Hw' | right; right; right; left; exact Hf].
  - split; [exact Hw' | right; right; right; right; exact Hd].
Qed.

(* ========================================================================== *)
(** ** 4. M3_face from the junk entry                                           *)
(* ========================================================================== *)

Section AllJunk.
Variables invS invH invR invL : Z -> DSt -> list Z -> Prop.
Hypothesis PS : ClassPieces invS cfg_S m1_sf0_b.
Hypothesis PH : ClassPieces invH cfg_H (m1_x_b Z_HUFFMAN_ONLY).
Hypothesis PR : ClassPieces invR cfg_R (m1_x_b Z_RLE).
Hypothesis PL : ClassPieces invL cfg_L m1_l0_b.
Hypothesis JS : sess_start_junk invS m1_sf0_b true.
Hypothesis JH : sess_start_junk invH (m1_x_b Z_HUFFMAN_ONLY) true.
Hypothesis JR : sess_start_junk invR (m1_x_b Z_RLE) true.
Hypothesis JL : sess_start_junk invL m1_l0_b true.

Lemma all_start_junk : sess_start_junk (m3_all invS invH invR invL) (fun _ _ => true) true.
Proof.
  intros level wbits strategy s0 k _ Hw Hnew.
  split; [exact Hw|].
  split; [exact (side_junk k s0 (side_start level wbits strategy s0 Hw Hnew)
                   (new_symnext level wbits strategy s0 Hnew))|].
  destruct (start_cover level wbits strategy s0 Hw Hnew) as [B | [B | [B | B]]].
  - left. exact (JS level wbits strategy s0 k B Hw Hnew).
  - right; left. exact (JH level wbits strategy s0 k B Hw Hnew).
  - right; right; left. exact (JR level wbits strategy s0 k B Hw Hnew).
  - right; right; right. exact (JL level wbits strategy s0 k B Hw Hnew).
Qed.

Theorem m3_face_junk_all : M1_end -> M3_face_junk.
Proof.
  intros He.
  exact (sess_face_junk m3_op (m3_all invS invH invR invL) m1_ended (fun _ _ => true) true all_start_junk
           (m3_keep_of (m3_all invS invH invR invL) m1_ended (all_keep invS invH invR invL PS PH PR PL)
              (all_block invS invH invR invL PS PH PR PL) (all_pk invS invH invR invL PS PH PR PL))
           He).
Qed.

End AllJunk.

(** At the four class invariants of m3_face_closed: no premise left. *)
Theorem m3_face_junk_closed : M3_face_junk.
Proof.
  exact (m3_face_junk_all m2_inv (m2_inv_x HSt Z_HUFFMAN_ONLY) (m2_inv_x RSt Z_RLE) m2_inv0
           pieces_S pieces_H pieces_R (pieces_L m2_start0 (m2_keep0 m2_l0_marker))
           m2_start_junk_sf0 (m2_start_junk_x HSt Z_HUFFMAN_ONLY) (m2_start_junk_x RSt Z_RLE) m2_start0_junk
           m1_end).
Qed.

Theorem m2_face_junk_closed : M2_face_junk.
Proof.
  apply (face_junk_mono m3_op m2_op (fun _ _ => true) true); [|exact m3_face_junk_closed].
  intros o H. left. exact H.
Qed.

(**        's [M1_face_junk], at every configuration with no premise. *)
Theorem m1_face_junk_closed : M1_face_junk.
Proof.
  apply (face_junk_mono m2_op m1_op (fun _ _ => true) true); [|exact m2_face_junk_closed].
  intros [extra ao flush | lv sg] H; [|destruct H].
  destruct H as (B & A & F). split; [exact B|]. split; [exact A|].
  unfold m2_flush. destruct F as [F | F]; [left; exact F | right; right; right; right; left; exact F].
Qed.
