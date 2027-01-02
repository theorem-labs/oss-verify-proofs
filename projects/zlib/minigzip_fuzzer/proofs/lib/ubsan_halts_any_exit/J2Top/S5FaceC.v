(** * J2Top.S5FaceC — J2-M1's junk face with a stronger end, for the R2L amendment (            , 2026-11-03;
      TL 23:01Z item 1)

           's face machinery (M1Junk.sess_face_junk, M3FaceK.face_junk_mono / m3_face_junk_all / the closed chain)
    concludes zr_inflate's answer.  Here the same machinery, word for word, for any end property [P]
    ([sess_endP]), and the closed chain at P := [Pc]: at wbits 31, RT's call on the session's output answers
    Z_STREAM_END with ALL of it consumed and the bytes fed, and the output starts 31 139 8 0.
    - [m1_end_c]: [Pc] at M1Session's [m1_ended] (M1End.m1_end's gzip half through S5EndC's pump and transfer);
    - [sess_face_junkP], [face_junk_monoP], [m3_face_junk_allP] (Section AllJunkC = M3FaceK's AllJunk);
    - [m3_face_junk_closedP] / [m1_face_junk_closedP]: M3FaceK's closed chain at any P.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel
  Require Import Base Chunk ZBitsOut Trees Deflate DeflateParams.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import ZRepro RtSession J2M1.M1Session J2M1.M1ClsHR J2M1.M1Kit
  J2M1.M1L0Session J2M1.M1End J2M1.M1Junk J2M1.M1L0Junk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M2 Require Import M2Inv M2HRWalkH M2HRWalkR M2KitHR M2L0Session M2L0Keep
  M2L0Mark.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require Import M3Gen M3Sf0 M3Bnd M3All M3Inst M3InstL0 M3FaceK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import RtParamsFacts RtParamsBs RtParamsMl RtParamsIns RtParamsSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require RtGzK RtGzFace.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require Import S5EndC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Inflate.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. The stronger end, at wbits 31 *)

Definition sess_endP (ended P : Z -> DSt -> list Z -> Prop) : Prop :=
  forall wbits t fed, ended wbits t fed -> zlen fed < ZR_MAX_INPUT ->
    zlen (zs_out (d_strm t)) <= 4294967290 -> P wbits t fed.

Definition Pc (wbits : Z) (t : DSt) (fed : list Z) : Prop :=
  wbits = 31 ->
  (exists s' z', zr_infc Z_NO_FLUSH 31 (zlen fed) (zs_out (d_strm t))
                   = Some (Z_STREAM_END, zlen (zs_out (d_strm t)), s', z', fed))
  /\ firstn 4 (zs_out (d_strm t)) = [31; 139; 8; 0].

Lemma zr_infc_transfer : forall f wb cap enc u s z y, f <> Z_BLOCK -> f <> Inflate.Z_TREES ->
  zr_infc Z_FINISH wb cap enc = Some (Z_STREAM_END, u, s, z, y) ->
  exists s' z', zr_infc f wb cap enc = Some (Z_STREAM_END, u, s', z', y).
Proof.
  intros f wb cap enc u s z y HB HT H. unfold zr_infc in H |- *.
  destruct (Inflate.inflateInit2 _ _ wb) as [[z0 s0]|]; [|discriminate H].
  exact (zr_inf_call_transfer_c f s0 z0 enc cap Z_STREAM_END u s z y HB HT H eq_refl).
Qed.

Theorem m1_end_c : sess_endP m1_ended Pc.
Proof.
  intros wbits t fed [Hfin Hbw] Hcap Hout E31.
  destruct Hfin as (Hfr & HbyF & HbyO & _).
  rewrite Hbw in Hfr. rewrite Hbw in HbyO.
  rewrite app_nil_r in Hfr. rewrite app_nil_r in HbyO.
  revert Hfr HbyO Hout.
  match goal with |- _ -> _ -> _ -> (exists _ _, zr_infc _ _ _ ?e = _) /\ _ => generalize e end.
  intros enc Hfr HbyO Hout.
  assert (HX : ZR_Input fed) by (split; [exact HbyF | exact Hcap]).
  assert (Hc32 : zlen fed <= 4294967295) by (unfold ZR_MAX_INPUT in Hcap; lia).
  destruct Hfr as [(E15 & _) | (E31' & xfl & body & Hxfl & Heq & Hst)]; [rewrite E31 in E15; discriminate E15|].
  pose proof Hst as (remb & EDS & Hpadb).
  destruct (m1_xfl_lv xfl Hxfl) as [lv Hlv]. rewrite Hlv in Heq.
  destruct (m1_gz_pump_c lv fed body (zlen fed) remb enc HX EDS Hpadb Heq HbyO Hout (Z.le_refl _) Hc32)
    as (s4 & z4 & y4 & P4).
  destruct (zr_infc_transfer Z_NO_FLUSH 31 (zlen fed) enc (zlen enc) s4 z4 y4
              ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia) ltac:(unfold Z_NO_FLUSH, Inflate.Z_TREES; lia) P4) as (s1 & z1 & P1).
  pose proof (zr_inflate_of_infc _ _ _ _ _ _ _ _ P1) as FY.
  pose proof (RtGzFace.rtgz_face_final lv fed enc Z_NO_FLUSH (zlen fed) HX
                (ex_intro _ body (conj Heq (m1_body_strict_decl body fed Hst)))
                (or_introl eq_refl) (Z.le_refl _) Hc32 Hout HbyO (ex_intro _ y4 FY)) as FF.
  rewrite FF in FY. injection FY as EY. subst y4.
  split; [exists s1, z1; exact P1|].
  rewrite Heq. reflexivity.
Qed.

(** ** 2. The face machinery at any end property *)

Definition rt_sess_face_junk_clsP (P : Z -> DSt -> list Z -> Prop) (cls : Z -> Z -> bool) (b : bool)
    (ok : rt_op -> Prop) : Prop :=
  forall (level wbits strategy : Z) (s0 : DSt) (k : RtGzK.Junk) (ops : list rt_op) (codes : list Z) (t : DSt),
    cls level strategy = b ->
    (wbits = 15 \/ wbits = 31) ->
    defl_new level Z_DEFLATED wbits 8 strategy = Some s0 ->
    Forall ok ops ->
    rt_run ops (RtGzK.setD_junkk k s0) = Some (codes, t) ->
    last codes Z_OK = Z_STREAM_END ->
    zlen (rt_fed ops) < ZR_MAX_INPUT ->
    zlen (zs_out (d_strm t)) <= 4294967290 ->
    P wbits t (rt_fed ops).

Theorem sess_face_junkP : forall ok inv ended cls b P, sess_start_junk inv cls b -> sess_keep ok inv ended ->
  sess_endP ended P -> rt_sess_face_junk_clsP P cls b ok.
Proof.
  intros ok inv ended cls b P Hs Hk He level wbits strategy s0 k ops codes t Hc Hw Hnew Hok Hrun Hlast Hcap Hout.
  pose proof (Hs level wbits strategy s0 k Hc Hw Hnew) as I0.
  destruct (sess_run ok inv ended Hk wbits ops (RtGzK.setD_junkk k s0) [] codes t Hok I0 Hrun) as (_ & Hend).
  exact (He wbits t (rt_fed ops) (Hend Hlast) Hcap Hout).
Qed.

Lemma face_junk_monoP : forall (ok1 ok2 : rt_op -> Prop) cls b P, (forall o, ok2 o -> ok1 o) ->
  rt_sess_face_junk_clsP P cls b ok1 -> rt_sess_face_junk_clsP P cls b ok2.
Proof.
  intros ok1 ok2 cls b P Hi H level wbits strategy s0 k ops codes t Hc Hw Hnew Hok Hrun Hlast Hcap Hout.
  apply (H level wbits strategy s0 k ops codes t Hc Hw Hnew); try assumption.
  eapply Forall_impl; [|exact Hok]. exact Hi.
Qed.

Section AllJunkC.
Variables invS invH invR invL : Z -> DSt -> list Z -> Prop.
Hypothesis PS : ClassPieces invS cfg_S m1_sf0_b.
Hypothesis PH : ClassPieces invH cfg_H (m1_x_b Z_HUFFMAN_ONLY).
Hypothesis PR : ClassPieces invR cfg_R (m1_x_b Z_RLE).
Hypothesis PL : ClassPieces invL cfg_L m1_l0_b.
Hypothesis JS : sess_start_junk invS m1_sf0_b true.
Hypothesis JH : sess_start_junk invH (m1_x_b Z_HUFFMAN_ONLY) true.
Hypothesis JR : sess_start_junk invR (m1_x_b Z_RLE) true.
Hypothesis JL : sess_start_junk invL m1_l0_b true.

Theorem m3_face_junk_allP : forall P, sess_endP m1_ended P -> rt_sess_face_junk_clsP P (fun _ _ => true) true m3_op.
Proof.
  intros P He.
  exact (sess_face_junkP m3_op (m3_all invS invH invR invL) m1_ended (fun _ _ => true) true P
           (all_start_junk invS invH invR invL JS JH JR JL)
           (m3_keep_of (m3_all invS invH invR invL) m1_ended (all_keep invS invH invR invL PS PH PR PL)
              (all_block invS invH invR invL PS PH PR PL) (all_pk invS invH invR invL PS PH PR PL))
           He).
Qed.

End AllJunkC.

Theorem m3_face_junk_closedP : forall P, sess_endP m1_ended P -> rt_sess_face_junk_clsP P (fun _ _ => true) true m3_op.
Proof.
  intros P He.
  exact (m3_face_junk_allP m2_inv (m2_inv_x HSt Z_HUFFMAN_ONLY) (m2_inv_x RSt Z_RLE) m2_inv0
           pieces_S pieces_H pieces_R (pieces_L m2_start0 (m2_keep0 m2_l0_marker))
           m2_start_junk_sf0 (m2_start_junk_x HSt Z_HUFFMAN_ONLY) (m2_start_junk_x RSt Z_RLE) m2_start0_junk
           P He).
Qed.

Theorem m1_face_junk_closedP : forall P, sess_endP m1_ended P -> rt_sess_face_junk_clsP P (fun _ _ => true) true m1_op.
Proof.
  intros P He.
  apply (face_junk_monoP m2_op m1_op (fun _ _ => true) true P).
  - intros [extra ao flush | lv sg] H; [|destruct H].
    destruct H as (B & A & F). split; [exact B|]. split; [exact A|].
    unfold m2_flush. destruct F as [F | F]; [left; exact F | right; right; right; right; left; exact F].
  - apply (face_junk_monoP m3_op m2_op (fun _ _ => true) true P); [intros o H; left; exact H|].
    exact (m3_face_junk_closedP P He).
Qed.
