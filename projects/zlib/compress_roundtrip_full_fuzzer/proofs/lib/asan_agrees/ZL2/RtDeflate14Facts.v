(** * ZL2.RtDeflate14Facts — g-residue             the RT facts the 1.4 bridge re-point reads about the 10 functions
      ZL2.RtDeflate14 changes, restated at RtDeflate14's twin functions (mmap-port's                         , 29
      facts from 14 modules outside Bridge / J2Top;               's re-point,          ).

    Each fact has the source fact's NAME and shape, with RT's changed function replaced by RtDeflate14's; everything
    else is RT's own (RtDeflate14 abbreviates it).  The proofs transfer RT's fact through D4d14Twin's arm lemmas: off
    the arm the twin's value IS RT's; on it (a Z_FINISH call whose last block has no room left, nothing pending and
    no wrapper) only the answer differs (FinishDone for FinishStarted; Z_STREAM_END with lastflush set for Z_OK), and
    the state is RT's.

    r2 (              ): over RtDeflate14 r2, whose 10 are RT's own texts; each proof first rewrites with
    RtDeflate14's [x_tw] (x = its D4d14Twin text), so the statements are r1's and the proofs r1's after it
    (                      ).

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.DeflateParams.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.RtParamsFacts plain_halts.RtParamsBs plain_halts.RtParamsBsD plain_halts.RtParamsIns plain_halts.RtParamsInsD plain_halts.RtParamsPl
  plain_halts.RtParamsLf plain_halts.SwArmPre.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require asan_agrees.ZL2.D4d14 asan_agrees.ZL2.D4d14Twin asan_agrees.ZL2.RtDeflate14 plain_halts.ZL2.D4dRank asan_agrees.ZL2.D4dCall plain_halts.ZL2.D4dTot asan_agrees.ZL2.D4dTot3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J Require Import DShiftStmt DShiftA DShiftB DShiftC DShiftD.
Import ListNotations.
Unset Lia Cache.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RD14 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14 expanded *)
(* kitfix4 alias stage: Module TW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin expanded *)

(* ========================================================================== *)
(** ** 0. Transfer kit                                                         *)
(* ========================================================================== *)

(** at RT's dispatcher the parameterised texts are RT's *)
Lemma run_rt : forall f s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_run_p dispatch f s = deflate_run f s.
Proof. intros f s. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_run_p, deflate_run. reflexivity. Qed.

Lemma body_rt : forall f s, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_body_p dispatch f s = deflate_body f s.
Proof. intros f s. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_body_p, deflate_body, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_run_p, deflate_run. reflexivity. Qed.

(** on the call-level arm the twin's state is RT's with lastflush set *)
Lemma arm_state : forall a b f c s', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.RunArm a b f -> a = DfRet c s' ->
  exists t1 lf, b = DfRet Z_OK t1 /\ s' = setD_lastflush lf t1 /\ c = Z_STREAM_END.
Proof.
  intros a b f c s' (_ & t1 & lf & Eb & Ea & _) E. rewrite Ea in E. injection E as Ec Es.
  exists t1, lf. split; [exact Eb|]. split; [symmetry; exact Es| symmetry; exact Ec].
Qed.

(** on the block-level arm the twin's state is RT's *)
Lemma ds_tail_snd : forall f e i s, snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail f e i s) = snd (ds_tail f e i s).
Proof.
  intros f e i s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.ds_tail14_tw f e i s) as [E | (_ & s' & E1 & E2 & _)]; [rewrite E; reflexivity|].
  rewrite E1, E2. reflexivity.
Qed.

Lemma dispatch_snd : forall f s, snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch f s) = snd (dispatch f s).
Proof.
  intros f s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch_tw.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.dispatch14_tw f s) as [E | (_ & s' & E1 & E2 & _)]; [rewrite E; reflexivity|].
  rewrite E1, E2. reflexivity.
Qed.

(* ========================================================================== *)
(** ** 1. RtParamsFacts: deflate never changes the configuration, and F1        *)
(* ========================================================================== *)

Lemma cf_fb : forall last s o s', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block last s = (o, s') -> d_cfg s' = d_cfg s.
Proof.
  intros last s o s' E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block_tw in E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14 in E. cbv zeta in E.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0);
    [destruct (Z.eqb last 0); [| destruct (_ || _)]|]; injection E as _ <-; apply RtParamsFacts.cf_fbo.
Qed.

Lemma cf_ds_tail : forall flush e si s, d_cfg (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail flush e si s)) = d_cfg s.
Proof. intros flush e si s. rewrite ds_tail_snd. apply RtParamsFacts.cf_ds_tail. Qed.

Lemma cf_slow : forall flush s, d_cfg (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_slow flush s)) = d_cfg s.
Proof.
  intros flush s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_slow_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_slow14.
  pose proof (RtParamsFacts.cf_ds_loop (ds_fuel s) flush s) as H.
  destruct (ds_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [| rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw;
    rewrite cf_ds_tail]; exact H.
Qed.
Lemma cf_fast : forall flush s, d_cfg (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_fast flush s)) = d_cfg s.
Proof.
  intros flush s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_fast_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_fast14.
  pose proof (RtParamsFacts.cf_df_loop (ds_fuel s) flush s) as H.
  destruct (df_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [| rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw;
    rewrite cf_ds_tail]; exact H.
Qed.
Lemma cf_rle : forall flush s, d_cfg (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_rle flush s)) = d_cfg s.
Proof.
  intros flush s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_rle_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_rle14.
  pose proof (RtParamsFacts.cf_dr_loop (ds_fuel s) flush s) as H.
  destruct (dr_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [| rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw;
    rewrite cf_ds_tail]; exact H.
Qed.
Lemma cf_huff : forall flush s, d_cfg (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_huff flush s)) = d_cfg s.
Proof.
  intros flush s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_huff_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_huff14.
  pose proof (RtParamsFacts.cf_dh_loop (ds_fuel s) flush s) as H.
  destruct (dh_loop (ds_fuel s) flush s) as [[bs|] s']; cbn [snd] in H |- *; [| rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw;
    rewrite cf_ds_tail]; exact H.
Qed.

Lemma cf_dispatch : forall flush s, d_cfg (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch flush s)) = d_cfg s.
Proof. intros flush s. rewrite dispatch_snd. apply RtParamsFacts.cf_dispatch. Qed.

Lemma cf_run : forall flush s c s', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_run flush s = DfRet c s' -> d_cfg s' = d_cfg s.
Proof.
  intros flush s c s' E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_run_tw in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.run_tw flush s) as [Eq | A].
  - rewrite Eq, run_rt in E. exact (RtParamsFacts.cf_run _ _ _ _ E).
  - destruct (arm_state _ _ _ c s' A E) as (t1 & lf & Eb & -> & _). rewrite run_rt in Eb.
    exact (RtParamsFacts.cf_run _ _ _ _ Eb).
Qed.

Lemma cf_body : forall flush s c s', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_body flush s = DfRet c s' -> d_cfg s' = d_cfg s.
Proof.
  intros flush s c s' E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_body_tw in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.body_tw flush s) as [Eq | A].
  - rewrite Eq, body_rt in E. exact (RtParamsFacts.cf_body _ _ _ _ E).
  - destruct (arm_state _ _ _ c s' A E) as (t1 & lf & Eb & -> & _). rewrite body_rt in Eb.
    exact (RtParamsFacts.cf_body _ _ _ _ Eb).
Qed.

Theorem deflate_cfg : forall flush t c t1, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate flush t = DfRet c t1 -> d_cfg t1 = d_cfg t.
Proof.
  intros flush t c t1 E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_tw in E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_tw flush t) as [Eq | A].
  - rewrite Eq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in E. exact (RtParamsFacts.deflate_cfg _ _ _ _ E).
  - destruct (arm_state _ _ _ c t1 A E) as (t2 & lf & Eb & -> & _). rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in Eb.
    exact (RtParamsFacts.deflate_cfg _ _ _ _ Eb).
Qed.

Theorem deflate_m0 : forall flush t c t1, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate flush t = DfRet c t1 -> RtParamsFacts.rt_m0 t ->
  RtParamsFacts.rt_m0 t1.
Proof.
  intros flush t c t1 E Hm. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_tw in E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_tw flush t) as [Eq | A].
  - rewrite Eq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in E. exact (RtParamsFacts.deflate_m0 _ _ _ _ E Hm).
  - destruct (arm_state _ _ _ c t1 A E) as (t2 & lf & Eb & -> & _). rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in Eb.
    exact (RtParamsFacts.deflate_m0 _ _ _ _ Eb Hm).
Qed.

(* ========================================================================== *)
(** ** 2. RtParamsBsD / InsD / Pl: the state invariants (none reads lastflush)  *)
(* ========================================================================== *)

Lemma bs_dispatch : forall flush s, RtParamsBs.bs_inv s ->
  RtParamsBs.bs_inv (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch flush s))
  /\ (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch flush s) = BlockDone -> Trees.ts_symnext (d_ts (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch flush s))) = 0
                                              /\ ls_matchavail (d_ls (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch flush s))) = 0).
Proof.
  intros flush s Hs. destruct (RtParamsBsD.bs_dispatch flush s Hs) as [H1 H2].
  rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch_tw.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.dispatch14_tw flush s) as [E | (_ & s' & E1 & E2 & _)].
  - rewrite E. exact (conj H1 H2).
  - rewrite E1 in H1. rewrite E2. cbn [fst snd] in *. split; [exact H1| intros H; discriminate H].
Qed.

(** the call-level transfer for a state invariant that ignores lastflush *)
Ltac df_transfer RTF :=
  let flush := fresh "flush" in let t := fresh "t" in let c := fresh "c" in let t1 := fresh "t1" in
  let E := fresh "E" in let Eq := fresh "Eq" in let A := fresh "A" in
  let t2 := fresh "t2" in let lf := fresh "lf" in let Eb := fresh "Eb" in
  intros flush t c t1 E; rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_tw in E; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c in E;
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_tw flush t) as [Eq | A];
  [ rewrite Eq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in E; exact (RTF _ _ _ _ E)
  | destruct (arm_state _ _ _ c t1 A E) as (t2 & lf & Eb & -> & _); rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in Eb;
    exact (RTF _ _ _ _ Eb) ].

Theorem deflate_bs : forall flush t c t1, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate flush t = DfRet c t1 ->
  RtParamsBs.bs_inv t -> RtParamsBs.bs_inv t1.
Proof. df_transfer RtParamsBsD.deflate_bs. Qed.

Theorem deflate_pl : forall flush t c t1, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate flush t = DfRet c t1 ->
  RtParamsFacts.rt_pl t -> RtParamsFacts.rt_pl t1.
Proof. df_transfer RtParamsPl.deflate_pl. Qed.

Theorem deflate_ins : forall flush t c t1, 2 <= dg_w_size (d_cfg t) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate flush t = DfRet c t1 -> RtParamsIns.rt_ins t -> RtParamsIns.rt_ins t1.
Proof.
  intros flush t c t1 W E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_tw in E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_tw flush t) as [Eq | A].
  - rewrite Eq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in E. exact (RtParamsInsD.deflate_ins _ _ _ _ W E).
  - destruct (arm_state _ _ _ c t1 A E) as (t2 & lf & Eb & -> & _). rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in Eb.
    exact (RtParamsInsD.deflate_ins _ _ _ _ W Eb).
Qed.

(* ========================================================================== *)
(** ** 3.                shifting total_out commutes with the twin's functions  *)
(* ========================================================================== *)

Local Set Keyed Unification.

(** the twin's FLUSH_BLOCK reads availout, pending and wrap, none of which the shift touches *)
Lemma flush_block_sh : forall d last s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block last (DShiftStmt.shift_out d s)
  = (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block last s), DShiftStmt.shift_out d (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block last s))).
Proof.
  intros d last s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14. cbv zeta. rewrite DShiftA.flush_block_only_sh.
  autorewrite with shdb.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only last s))) 0);
    [destruct (Z.eqb last 0); [| destruct (_ || _)]|]; reflexivity.
Qed.

Ltac rw_base14 d :=
  first
    [ match goal with |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14 ?l ?x] =>
        rwH (flush_block_sh d l x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14 l (DShiftStmt.shift_out d x)
                                    = (fst (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14 l x), DShiftStmt.shift_out d (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14 l x))));
        let o := fresh "o" in let s4 := fresh "s4" in destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14 l x) as [o s4]; recnorm end
    | rw_base d ].

Lemma ds_tail_sh : forall d fl e i s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail fl e i (DShiftStmt.shift_out d s) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail fl e i s).
Proof. intros d fl e i s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw. cbv delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.ds_tail14]. recnorm. walk rw_base14 d. all: finish. Qed.

Lemma deflate_slow_sh : forall d fl s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_slow fl (DShiftStmt.shift_out d s) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_slow fl s).
Proof.
  intros d fl s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_slow_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_slow14.
  change (ds_fuel (DShiftStmt.shift_out d s)) with (ds_fuel s). rewrite DShiftB.ds_loop_sh.
  destruct (ds_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [DShiftB.pmap fst snd]; [reflexivity | rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw; apply ds_tail_sh].
Qed.
Lemma deflate_fast_sh : forall d fl s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_fast fl (DShiftStmt.shift_out d s) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_fast fl s).
Proof.
  intros d fl s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_fast_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_fast14.
  change (ds_fuel (DShiftStmt.shift_out d s)) with (ds_fuel s). rewrite DShiftC.df_loop_sh.
  destruct (df_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [DShiftB.pmap fst snd]; [reflexivity | rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw; apply ds_tail_sh].
Qed.
Lemma deflate_rle_sh : forall d fl s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_rle fl (DShiftStmt.shift_out d s) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_rle fl s).
Proof.
  intros d fl s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_rle_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_rle14.
  change (ds_fuel (DShiftStmt.shift_out d s)) with (ds_fuel s). rewrite DShiftC.dr_loop_sh.
  destruct (dr_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [DShiftB.pmap fst snd]; [reflexivity | rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw; apply ds_tail_sh].
Qed.
Lemma deflate_huff_sh : forall d fl s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_huff fl (DShiftStmt.shift_out d s) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_huff fl s).
Proof.
  intros d fl s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_huff_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_huff14.
  change (ds_fuel (DShiftStmt.shift_out d s)) with (ds_fuel s). rewrite DShiftC.dh_loop_sh.
  destruct (dh_loop (ds_fuel s) fl s) as [[bs|] s']; cbv [DShiftB.pmap fst snd]; [reflexivity | rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.ds_tail_tw; apply ds_tail_sh].
Qed.

(** r2: the four at the twin's texts, by rewriting (a cast would make the unifier compare RD14's RT-shaped bodies
    with the twin's, ds_tail's RT [flush_block 0] included: minutes, against a rewrite's nothing) *)
Lemma deflate_huff_sh14 : forall d f x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_huff14 f (DShiftStmt.shift_out d x) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_huff14 f x).
Proof. intros d f x. rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_huff_tw. apply deflate_huff_sh. Qed.
Lemma deflate_rle_sh14 : forall d f x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_rle14 f (DShiftStmt.shift_out d x) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_rle14 f x).
Proof. intros d f x. rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_rle_tw. apply deflate_rle_sh. Qed.
Lemma deflate_fast_sh14 : forall d f x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_fast14 f (DShiftStmt.shift_out d x) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_fast14 f x).
Proof. intros d f x. rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_fast_tw. apply deflate_fast_sh. Qed.
Lemma deflate_slow_sh14 : forall d f x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_slow14 f (DShiftStmt.shift_out d x) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_slow14 f x).
Proof. intros d f x. rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_slow_tw. apply deflate_slow_sh. Qed.

Ltac rw_dsp14 d :=
  first
    [ match goal with |- context [deflate_stored ?f ?x] => rwH (DShiftD.deflate_stored_sh d f x) end
    | match goal with |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_huff14 ?f ?x] => rwH (deflate_huff_sh14 d f x) end
    | match goal with |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_rle14 ?f ?x] => rwH (deflate_rle_sh14 d f x) end
    | match goal with |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_fast14 ?f ?x] => rwH (deflate_fast_sh14 d f x) end
    | match goal with |- context [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_slow14 ?f ?x] => rwH (deflate_slow_sh14 d f x) end ].

Lemma dispatch_sh : forall d fl s,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch fl (DShiftStmt.shift_out d s) = DShiftB.pmap (DShiftStmt.shift_out d) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch fl s).
Proof. intros d fl s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch_tw. cbv delta [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.dispatch14]. recnorm. walk2 rw_dsp14 d. all: finish2. Qed.

(* ========================================================================== *)
(** ** 4. fb_snd, the two body shapes, lastflush, and call_ot                  *)
(* ========================================================================== *)

Local Unset Keyed Unification.

(**                      =                       every arm of the twin's FLUSH_BLOCK returns flush_block_only's
    state *)
Lemma fb_snd : forall l s, snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block l s) = flush_block_only l s.
Proof.
  intros l s. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block_tw. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.flush_block14. cbv zeta.
  destruct (Z.eqb (zs_availout (d_strm (flush_block_only l s))) 0);
    [destruct (Z.eqb l 0); [| destruct (_ || _)]|]; reflexivity.
Qed.

(** DfArm.df_body_shape / SwArmPre.ds_body_shape: RT's bodies call FLUSH_BLOCK at last 0, where the twin's is RT's
    ([RD14.flush_block_last0]); the statements are cut from the sources by                      *)
(** DfArm.v's statement (source md5                                 ), RD14's FLUSH_BLOCK *)
Lemma df_body_shape : forall flush p0,
  df_body flush p0
  = (let g := d_cfg p0 in
     let ph := SwArmPre.dsb_ph g (d_ls p0) in
     let hash_head := fst ph in
     let l0 := snd ph in
     let l1 := if negb (Z.eqb hash_head NIL)
                  && (Z.leb (ls_strstart l0 - hash_head) (dg_max_dist g))
               then let r := longest_match g l0 hash_head in
                    setL_matchstart (snd r) (setL_matchlen (fst r) l0)
               else l0 in
     let s2 := setD_ls l1 p0 in
     if Z.leb MIN_MATCH (ls_matchlen l1) then
       let tt := tr_tally_dist (ls_strstart l1 - ls_matchstart l1)
                               (ls_matchlen l1 - MIN_MATCH)
                               (dg_sym_end g) (d_ts s2) in
       let l2 := setL_lookahead (ls_lookahead l1 - ls_matchlen l1) l1 in
       let l4 :=
         if (Z.leb (ls_matchlen l2) (dg_max_lazy_match g))
            && (Z.leb MIN_MATCH (ls_lookahead l2)) then
           let l3 := setL_matchlen (ls_matchlen l2 - 1) l2 in
           let l3b := df_insert (Z.to_nat (ls_matchlen l3) + 1) g
                        (ls_matchlen l3) l3 in
           setL_strstart (ls_strstart l3b + 1) (setL_matchlen 0 l3b)
         else
           let l3 := setL_matchlen 0
                       (setL_strstart (ls_strstart l2 + ls_matchlen l2) l2) in
           let h0 := ls_window l3 (ls_strstart l3) in
           setL_insh (update_hash g h0 (ls_window l3 (ls_strstart l3 + 1))) l3 in
       let s3 := setD_ls l4 (setD_ts (snd tt) s2) in
       if fst tt then
         match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block 0 s3 with
         | (Some bs, s4) => DsRet bs s4
         | (None, s4) => DsCont s4
         end
       else DsCont s3
     else
       let tt := tr_tally_lit (ls_window l1 (ls_strstart l1)) (dg_sym_end g)
                              (d_ts s2) in
       let s3 := setD_ls (setL_strstart (ls_strstart l1 + 1)
                           (setL_lookahead (ls_lookahead l1 - 1) l1))
                         (setD_ts (snd tt) s2) in
       if fst tt then
         match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block 0 s3 with
         | (Some bs, s4) => DsRet bs s4
         | (None, s4) => DsCont s4
         end
       else DsCont s3).
Proof.
  intros flush p0. cbv zeta. rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block_last0.
  unfold df_body, SwArmPre.dsb_ph. cbv zeta.
  reflexivity.
Qed.

(** SwArmPre.v's statement (source md5                                 ), RD14's FLUSH_BLOCK *)
Lemma ds_body_shape : forall flush p0,
  ds_body flush p0
  = (let g := d_cfg p0 in
     let ph := SwArmPre.dsb_ph g (d_ls p0) in
     let l2 := SwArmPre.dsb_l2 g (fst ph) (SwArmPre.dsb_l1 (snd ph)) in
     let s2 := setD_ls l2 p0 in
     if (Z.leb MIN_MATCH (ls_prevlen l2))
        && (Z.leb (ls_matchlen l2) (ls_prevlen l2)) then
       let max_insert := ls_strstart l2 + ls_lookahead l2 - MIN_MATCH in
       let tt := tr_tally_dist (ls_strstart l2 - 1 - ls_prevmatch l2)
                               (ls_prevlen l2 - MIN_MATCH)
                               (dg_sym_end g) (d_ts s2) in
       let bflush := fst tt in
       let l3 := setL_prevlen (ls_prevlen l2 - 2)
                   (setL_lookahead (ls_lookahead l2 - (ls_prevlen l2 - 1)) l2) in
       let l4 := ds_insert (Z.to_nat (ls_prevlen l3) + 1) g max_insert l3 in
       let l5 := setL_strstart (ls_strstart l4 + 1)
                   (setL_matchlen (MIN_MATCH - 1) (setL_matchavail 0 l4)) in
       let s3 := setD_ls l5 (setD_ts (snd tt) s2) in
       if bflush then
         match OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block 0 s3 with
         | (Some bs, s4) => DsRet bs s4
         | (None, s4) => DsCont s4
         end
       else DsCont s3
     else if negb (Z.eqb (ls_matchavail l2) 0) then
       let tt := tr_tally_lit (ls_window l2 (ls_strstart l2 - 1))
                              (dg_sym_end g) (d_ts s2) in
       let s3 := setD_ts (snd tt) s2 in
       let s4 := if fst tt then flush_block_only 0 s3 else s3 in
       let s5 := setD_ls (setL_lookahead (ls_lookahead (d_ls s4) - 1)
                           (setL_strstart (ls_strstart (d_ls s4) + 1) (d_ls s4))) s4 in
       if Z.eqb (zs_availout (d_strm s5)) 0 then DsRet NeedMore s5 else DsCont s5
     else
       DsCont (setD_ls (setL_lookahead (ls_lookahead l2 - 1)
                         (setL_strstart (ls_strstart l2 + 1)
                           (setL_matchavail 1 l2))) s2)).
Proof.
  intros flush p0. cbv zeta. rewrite !OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.flush_block_last0.
  unfold ds_body, SwArmPre.dsb_ph, SwArmPre.dsb_l1, SwArmPre.dsb_l2. cbv zeta.
  reflexivity.
Qed.

(** RtParamsLf: RT's proofs replayed over the twin's dispatcher.  On the block-level arm the twin's state is RT's,
    so the dispatcher keeps lastflush as RT's does; on the call-level arm (RunArm) the twin returns the dispatcher's
    state where RT sets lastflush to -1, so RunArm's lf is the run's own lastflush, and a replay sees that where
    RunArm's existential does not. *)
Lemma lf_dispatch : forall flush s, d_lastflush (snd (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch flush s)) = d_lastflush s.
Proof. intros flush s. rewrite dispatch_snd. exact (RtParamsLf.lf_dispatch flush s). Qed.

Lemma lf_run : forall flush s c s', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_run flush s = DfRet c s' ->
  d_lastflush s' = d_lastflush s \/ d_lastflush s' = -1.
Proof.
  intros flush s c s' E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_run_tw in E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_run_p in E. cbv zeta in E.
  destruct (_ || _ || _).
  - pose proof (lf_dispatch flush s) as Hd. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.dispatch_tw in Hd.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.dispatch14 flush s) as [bs sa]. cbn [snd] in Hd.
    cbn beta iota in E. revert E. destruct bs; cbn beta iota; RtParamsLf.lf_split2; intros E; cbn beta iota in E;
      first [ apply RtParamsLf.lf_trailer in E; left; RtParamsLf.lf_red; rewrite E; RtParamsLf.lf_red;
              rewrite ?RtParamsLf.lf_flush_pending; RtParamsLf.lf_red; congruence
            | injection E as _ <-; RtParamsLf.lf_red; rewrite ?RtParamsLf.lf_flush_pending; RtParamsLf.lf_red;
              first [ right; reflexivity | left; congruence ] ].
  - cbn beta iota in E.
    destruct (negb (Z.eqb flush Z_FINISH)); [injection E as _ <-; left; reflexivity|].
    destruct (Z.leb (d_wrap s) 0); [injection E as _ <-; left; reflexivity|].
    left. cbn beta iota in E. exact (RtParamsLf.lf_trailer s c s' E).
Qed.

Lemma lf_body : forall flush s c s', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_body flush s = DfRet c s' ->
  d_lastflush s' = d_lastflush s \/ d_lastflush s' = -1.
Proof.
  intros flush s c s' E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_body_tw in E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_body_p in E. cbv zeta in E.
  destruct (_ && negb _). { injection E as _ <-. left; reflexivity. }
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (L0 : d_lastflush s0 = d_lastflush s) by (unfold s0; destruct (_ && _); reflexivity).
  clearbody s0.
  destruct (Z.eqb (d_status s0) INIT_STATE); cbn beta iota in E.
  - destruct (negb _); cbn beta iota in E. { injection E as _ <-. right; reflexivity. }
    rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_run_tw in E. apply lf_run in E. rewrite RtParamsLf.lf_flush_pending in E.
    cbn [zlib_header d_lastflush setD_status setD_strm setD_ts] in E.
    rewrite L0 in E. exact E.
  - destruct (Z.eqb (d_status s0) GZIP_STATE); cbn beta iota in E.
    + destruct (negb _); cbn beta iota in E. { injection E as _ <-. right; reflexivity. }
      rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_run_tw in E. apply lf_run in E. rewrite RtParamsLf.lf_flush_pending in E.
      cbn [gzip_header d_lastflush setD_status setD_strm setD_ts] in E.
      rewrite L0 in E. exact E.
    + rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_run_tw in E. apply lf_run in E. rewrite L0 in E. exact E.
Qed.

(** RtParamsLf.DeflateLf at the twin's call *)
Theorem deflate_lf : forall flush t c t1, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate flush t = DfRet c t1 ->
  t1 = t \/ d_lastflush t1 = flush \/ d_lastflush t1 = -1.
Proof.
  intros flush t c t1 H. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_tw in H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p in H. cbv zeta in H.
  destruct ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)); cbn beta iota in H.
  { injection H as _ <-. left; reflexivity. }
  destruct ((Z.eqb (d_status t) FINISH_STATE) && negb (Z.eqb flush Z_FINISH)); cbn beta iota in H.
  { injection H as _ <-. left; reflexivity. }
  destruct (Z.eqb (zs_availout (d_strm t)) 0); cbn beta iota in H.
  { injection H as _ <-. left; reflexivity. }
  right.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (setD_lastflush flush t))))) 0)); cbn beta iota in H.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending (setD_lastflush flush t)))) 0); cbn beta iota in H.
    + injection H as _ <-. right; reflexivity.
    + rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_body_tw in H. apply lf_body in H. rewrite RtParamsLf.lf_flush_pending in H. cbn [d_lastflush setD_lastflush] in H. exact H.
  - destruct (_ && _ && _); cbn beta iota in H.
    + injection H as _ <-. left; reflexivity.
    + rewrite <- OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_body_tw in H. apply lf_body in H. cbn [d_lastflush setD_lastflush] in H. exact H.
Qed.

Theorem deflate_fresh : forall flush t c t1, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate flush t = DfRet c t1 ->
  RtParamsLf.lf_fresh t -> RtParamsLf.lf_fresh t1.
Proof.
  intros flush t c t1 H Hf Hl.
  destruct (Z_lt_le_dec flush 0) as [Hn|Hn].
  - rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_tw in H. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p in H.
    replace ((Z.ltb Z_BLOCK flush) || (Z.ltb flush 0)) with true in H
      by (symmetry; apply orb_true_iff; right; apply Z.ltb_lt; exact Hn).
    injection H as _ <-. exact (Hf Hl).
  - destruct (deflate_lf _ _ _ _ H) as [E|[E|E]].
    + subst t1. exact (Hf Hl).
    + rewrite E in Hl. lia.
    + rewrite E in Hl. lia.
Qed.

(** ZL2/D4dTot3.call_ot: OT reads only the stream, which the call-level arm leaves as RT's *)
Theorem call_ot : forall f t0 c t1, D4dRank.rkI t0 -> D4dCall.GW t0 -> 0 <= zs_availout (d_strm t0) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate f t0 = DfRet c t1 -> D4dTot.OT t0 t1.
Proof.
  intros f t0 c t1 Is G A E. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate_tw in E. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate14c in E.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_tw f t0) as [Eq | Arm].
  - rewrite Eq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in E. exact (D4dTot3.call_ot _ _ _ _ Is G A E).
  - destruct (arm_state _ _ _ c t1 Arm E) as (t2 & lf & Eb & -> & _). rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14Twin.deflate_p_rt in Eb.
    exact (D4dTot3.ot_lf _ _ lf (D4dTot3.call_ot _ _ _ _ Is G A Eb)).
Qed.
