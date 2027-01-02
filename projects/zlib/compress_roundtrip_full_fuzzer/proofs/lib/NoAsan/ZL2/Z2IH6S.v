(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2IH6S — IH6 at the Spec model's cu (       ,           ;           s5, road (A)). NEW.

    The Spec model's uncompress2 is ZHarnessC's pure loop [u2_loop] over W5's inflate model (Z/, the_zapiC). Its
    first trip on a J1 zlib frame c of X takes all of c (|c| <= 4294967290 < ZC_UMAX) and room n >= |X|:
    - [cpre_fresh]: the entry facts of unit-d's route-(A) call link (M0J/TrCall.CPRE) at W5's fresh state;
    - [first_call]: the call, moved to spec/zmodel by TrCall.tr_inflate_p at the fresh state (trIS is0 = s0W 15,
      trZS iz0 = z0W 15), is pc-inflate's one-call decode Z2IH6.dec_room (R-3's link from RT's decoder);
    - [u2_first], [u2_loop_frame], [u2_loop0_frame]: so the loop stops after one trip with Z_STREAM_END, the
      output X and all of c consumed (room |X|, and room 1 at |X| = 0, as uncompress2 does). *)

From Stdlib Require Import ZArith List Bool Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvCall Core.ZlibSpec.zmodel.InflateInvApi
  ubsan_halts.ZlibSpec.zmodel.InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateInvC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base Core.Spec.PngModel.Chunk
  Core.Spec.PngModel.ZBitsIn Core.Spec.PngModel.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3Init Core.ZL2.I3Top.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.J1Frame Core.ZL2.RtLoop
  Core.ZL2.RtGlueIface Core.ZL2.RtGlueJ1 NoAsan.ZL2.Z2Glue NoAsan.ZL2.Z2IH6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.I3bL1.RtTop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Prelim ubsan_halts.Spec.ZApiC
  ubsan_halts.Spec.ZHarnessL ubsan_halts.Spec.ZHarnessC ubsan_halts.Spec.ZInstC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.ZIface ubsan_halts.Z.InflateState
  ubsan_halts.Z.HarnessSmall ubsan_halts.Z.ZApiInst ubsan_halts.Z.ZApiInstC ubsan_halts.Z.ZApiOk
  ubsan_halts.Z.RefInflateSafeD ubsan_halts.Z.RefInflateEqS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.ZTaintI Core.W5R.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Tr Core.M0J.TrCall NoAsan.M0J.IRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.Z2Inst Core.ZL2.D5Compress2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtCuSpec.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from ubsan_halts/Spec/ZInstC.v *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

(** ** 1. CPRE at W5's fresh state *)

Lemma g0_orc : ubsan_halts.Z.HarnessSmall.g0 = W5R.P.Z_dinit_kit.orc [].
Proof.
  extensionality i. unfold ubsan_halts.Z.HarnessSmall.g0, W5R.P.Z_dinit_kit.orc. destruct (Z.to_nat i); reflexivity.
Qed.

Lemma is0_tr : Tr.trIS ubsan_halts.Z.ZApiInst.is0 = s0W 15.
Proof.
  rewrite ubsan_halts.Z.ZApiOk.is0_eq. change (Tr.trIS (ubsan_halts.ZG.ZTaintI.iinit_of_wb ubsan_halts.Z.HarnessSmall.g0
    15) = s0W 15).
  rewrite g0_orc, (NoAsan.M0J.IRep.init_state_tr_wb (ptr := unit) [] tt 15).
  exact (iWx unit tt 15).
Qed.

Lemma iz0_tr : Tr.trZS ubsan_halts.Z.ZApiInst.iz0 = z0W 15.
Proof. vm_compute. reflexivity. Qed.

(** UIc and WCL at spec/zmodel's fresh state *)
Lemma fresh_s0W : Core.ZlibSpec.zmodel.InflateInvC.UIc (s0W 15) /\ WCL (s0W 15).
Proof.
  assert (HU : UI (s0W 15)) by (exact (UIW_okb [] 15 ltac:(left; right; left; lia))).
  pose proof (s0W_facts 15) as (_ & _ & Hbits & _ & _ & Hwb & _).
  split.
  - destruct HU as (U1 & U2 & _ & U4). unfold Core.ZlibSpec.zmodel.InflateInvC.UIc.
    split; [exact U1|]. split; [exact U2|]. split; [rewrite Hbits; lia | exact U4].
  - intros Hw. rewrite Hwb in Hw. vm_compute in Hw. discriminate Hw.
Qed.

(** the state half of CPRE at the fresh state (              's RtU2Bytes.FRESH, by its text) *)
Lemma fresh_state : Core.ZlibSpec.zmodel.InflateInvC.UIc (Tr.trIS (ubsan_halts.Z.ZApiInst.iz_s
  ubsan_halts.Z.ZApiInst.zi_init)) /\ WCL (Tr.trIS (ubsan_halts.Z.ZApiInst.iz_s ubsan_halts.Z.ZApiInst.zi_init)).
Proof. change (ubsan_halts.Z.ZApiInst.iz_s ubsan_halts.Z.ZApiInst.zi_init) with ubsan_halts.Z.ZApiInst.is0. rewrite
  is0_tr. exact fresh_s0W. Qed.

Lemma cpre_fresh : forall c n, Forall (fun b => 0 <= b < 256) c -> ubsan_halts.Z.ZIface.zlength c + 4 < 2 ^ 32 -> 0 <= n
  < 2 ^ 32 ->
  TrCall.CPRE ubsan_halts.Z.ZApiInst.is0 (ubsan_halts.Z.ZIface.mkZCall c n ubsan_halts.Z.ZApiInst.iz0).
Proof.
  intros c n Hb Hc Hn.
  pose proof (ubsan_halts.Z.ZIface.zlength_nonneg c) as Hc0.
  pose proof fresh_s0W as (FU & FW).
  split; [exact ubsan_halts.Z.ZApiOk.INV_is0|].
  split; [unfold ubsan_halts.Z.RefInflateEqS.ZC; cbn [ubsan_halts.Z.ZIface.zc_avail_out ubsan_halts.Z.ZIface.zc_input];
    split; [lia | split; [lia | exact Hb]]|].
  rewrite is0_tr.
  split; [exact FU|].
  split.
  - unfold zcall_ok. change (Tr.trZC (ubsan_halts.Z.ZIface.mkZCall c n ubsan_halts.Z.ZApiInst.iz0)) with (mkZCall c n
    (Tr.trZS ubsan_halts.Z.ZApiInst.iz0)).
    rewrite iz0_tr. cbn [zc_input zc_avail_out zc_strm].
    split; [exact Hb|]. split; [change (zlength c) with (ubsan_halts.Z.ZIface.zlength c); lia|]. split; [lia|].
    vm_compute. repeat split; discriminate.
  - split; [cbn [ubsan_halts.Z.ZIface.zc_input]; exact Hc | exact FW].
Qed.

(** ** 2. The first call: W5's call at the fresh state decodes the frame *)

Definition ans1 : option (blk * (Z -> Z)) := ubsan_halts.Z.ZApiInst.wans true.

(** spec/zmodel's call at the fresh state (pc-inflate's dec_room, at the window answer W5's loop grants) *)
Lemma spec_call : forall c X n, J1Frame.J1Frame J1Frame.J1Zlib 15 c X -> zlength X <= n < 2 ^ 31 ->
  zlength c <= 4294967290 ->
  Forall (fun b => 0 <= b < 256) c
  /\ zr_consumed (snd (fst (inflate_p ivar_ref ans1 (s0W 15) (mkZCall c n (z0W 15)) Z_NO_FLUSH))) = zlength c
  /\ zr_output (snd (fst (inflate_p ivar_ref ans1 (s0W 15) (mkZCall c n (z0W 15)) Z_NO_FLUSH))) = X
  /\ zr_rc (snd (fst (inflate_p ivar_ref ans1 (s0W 15) (mkZCall c n (z0W 15)) Z_NO_FLUSH))) = Z_STREAM_END.
Proof.
  intros c X n HJ Hn Hc.
  pose proof (zlength_nonneg c) as Hc0. pose proof (zlength_nonneg X) as HX0.
  assert (Hrt : RtGlueIface.rt_iwb_ok J1Frame.J1Zlib 15 15)
    by (cbn; right; left; unfold J1Frame.j1_weff; cbn; lia).
  destruct (RtTop.rt_dist_stmt3 J1Frame.J1Zlib 15 c X 15 HJ Hrt Hc n Hn) as (s' & z' & E & _).
  pose proof (RtGlueJ1.j1_frame_bytes _ _ _ _ HJ) as Hb. unfold J1Frame.j1_bytes in Hb.
  assert (Hz : iwb_zga 15) by (left; right; left; lia).
  assert (Hans : ans1 <> None) by (unfold ans1, ubsan_halts.Z.ZApiInst.wans; discriminate).
  split; [exact Hb|].
  exact (Z2IH6.dec_room 15 c X n s' z' Hz Hb ltac:(lia) ltac:(lia) (Z2Glue.hdr_ok_of_J1 _ _ _ _ 15 HJ Hrt) E ans1 Hans).
Qed.

(** the fresh call record, translated (by its fields: never by computing the two init runs) *)
Lemma trZC_fresh : forall c n, Tr.trZC (ubsan_halts.Z.ZIface.mkZCall c n ubsan_halts.Z.ZApiInst.iz0) = mkZCall c n (z0W
  15).
Proof.
  intros c n. unfold Tr.trZC. cbn [ubsan_halts.Z.ZIface.zc_input ubsan_halts.Z.ZIface.zc_avail_out
    ubsan_halts.Z.ZIface.zc_strm].
  rewrite iz0_tr. reflexivity.
Qed.

(** unit-d's route-(A) link at the fresh state: W5's call, translated, is spec/zmodel's *)
Lemma call_link : forall c n, Forall (fun b => 0 <= b < 256) c -> ubsan_halts.Z.ZIface.zlength c + 4 < 2 ^ 32 -> 0 <= n
  < 2 ^ 32 ->
  snd (fst (inflate_p ivar_ref ans1 (s0W 15) (mkZCall c n (z0W 15)) Z_NO_FLUSH))
  = Tr.trZR (snd (fst (ubsan_halts.Z.HarnessSmall.inflate_p ans1 ubsan_halts.Z.ZApiInst.is0
    (ubsan_halts.Z.ZIface.mkZCall c n ubsan_halts.Z.ZApiInst.iz0) ubsan_halts.Z.ZIface.Z_NO_FLUSH))).
Proof.
  intros c n Hb Hc Hn.
  assert (Hans : ans1 <> None) by (unfold ans1, ubsan_halts.Z.ZApiInst.wans; discriminate).
  pose proof (TrCall.tr_inflate_p ans1 ubsan_halts.Z.ZApiInst.is0 (ubsan_halts.Z.ZIface.mkZCall c n
    ubsan_halts.Z.ZApiInst.iz0) ubsan_halts.Z.ZIface.Z_NO_FLUSH (cpre_fresh c n Hb Hc Hn)) as TT.
  pose proof (proj2 TT (or_introl Hans)) as T. clear TT.
  rewrite is0_tr, trZC_fresh in T.
  change Z_NO_FLUSH with ubsan_halts.Z.ZIface.Z_NO_FLUSH.
  rewrite T. reflexivity.
Qed.

Lemma first_call : forall c X n, J1Frame.J1Frame J1Frame.J1Zlib 15 c X -> zlength X <= n < 2 ^ 31 ->
  zlength c <= 4294967290 ->
  ubsan_halts.Z.ZIface.zr_consumed (snd (fst (ubsan_halts.Z.HarnessSmall.inflate_p ans1 ubsan_halts.Z.ZApiInst.is0
    (ubsan_halts.Z.ZIface.mkZCall c n ubsan_halts.Z.ZApiInst.iz0) ubsan_halts.Z.ZIface.Z_NO_FLUSH))) = zlength c
  /\ ubsan_halts.Z.ZIface.zr_output (snd (fst (ubsan_halts.Z.HarnessSmall.inflate_p ans1 ubsan_halts.Z.ZApiInst.is0
    (ubsan_halts.Z.ZIface.mkZCall c n ubsan_halts.Z.ZApiInst.iz0) ubsan_halts.Z.ZIface.Z_NO_FLUSH))) = X
  /\ ubsan_halts.Z.ZIface.zr_rc (snd (fst (ubsan_halts.Z.HarnessSmall.inflate_p ans1 ubsan_halts.Z.ZApiInst.is0
    (ubsan_halts.Z.ZIface.mkZCall c n ubsan_halts.Z.ZApiInst.iz0) ubsan_halts.Z.ZIface.Z_NO_FLUSH)))
     = ubsan_halts.Z.ZIface.Z_STREAM_END.
Proof.
  intros c X n HJ Hn Hc.
  destruct (spec_call c X n HJ Hn Hc) as (Hb & C0 & O0 & R0).
  pose proof (zlength_nonneg c) as Hc0. pose proof (zlength_nonneg X) as HX0.
  assert (Hc4 : ubsan_halts.Z.ZIface.zlength c + 4 < 2 ^ 32) by (change (ubsan_halts.Z.ZIface.zlength c) with (zlength
    c); lia).
  assert (Hn32 : 0 <= n < 2 ^ 32) by lia.
  rewrite (call_link c n Hb Hc4 Hn32) in C0, O0, R0.
  rewrite Tr.tr_zr_consumed in C0. rewrite Tr.tr_zr_output in O0. rewrite Tr.tr_zr_rc in R0.
  split; [exact C0 | split; [exact O0 | exact R0]].
Qed.

(** ** 3. The Spec loop's first trip, and the loop *)

Local Transparent ubsan_halts.Spec.ZInstC.the_zapiC.

Lemma u2_first : forall c X n, J1Frame.J1Frame J1Frame.J1Zlib 15 c X -> zlength X <= n <= 2 ^ 28 ->
  zlength c <= 4294967290 ->
  exists x', ubsan_halts.Spec.ZHarnessC.u2_stepP ubsan_halts.Spec.ZInstC.the_zapiC true
    (ubsan_halts.Spec.ZHarnessC.u2_x0 ubsan_halts.Spec.ZInstC.the_zapiC n c) = inr (Some (x',
    ubsan_halts.Z.ZIface.Z_STREAM_END))
    /\ rev_append (ubsan_halts.Spec.ZHarnessC.u2_orev ubsan_halts.Spec.ZInstC.the_zapiC x') [] = X /\
      ubsan_halts.Spec.ZHarnessC.u2_ain ubsan_halts.Spec.ZInstC.the_zapiC x' = 0.
Proof.
  intros c X n HJ Hn Hc.
  pose proof (zlength_nonneg c) as Hc0. pose proof (zlength_nonneg X) as HX0.
  destruct (first_call c X n HJ ltac:(lia) Hc) as (C0 & O0 & R0).
  unfold ubsan_halts.Spec.ZHarnessC.u2_stepP, ubsan_halts.Spec.ZHarnessC.u2_refill, ubsan_halts.Spec.ZHarnessC.u2_x0.
    cbn [ubsan_halts.Spec.ZHarnessC.u2_aout ubsan_halts.Spec.ZHarnessC.u2_ain ubsan_halts.Spec.ZHarnessC.u2_left
    ubsan_halts.Spec.ZHarnessC.u2_len ubsan_halts.Spec.ZHarnessC.u2_rest ubsan_halts.Spec.ZHarnessC.u2_is
    ubsan_halts.Spec.ZHarnessC.u2_orev].
  rewrite !Z.eqb_refl.
  rewrite (proj2 (Z.ltb_ge ubsan_halts.Spec.ZApiC.ZC_UMAX n)) by (unfold ubsan_halts.Spec.ZApiC.ZC_UMAX; lia).
  rewrite (proj2 (Z.ltb_ge ubsan_halts.Spec.ZApiC.ZC_UMAX (ubsan_halts.Spec.Prelim.zlength c))) by (unfold
    ubsan_halts.Spec.ZApiC.ZC_UMAX, ubsan_halts.Spec.Prelim.zlength; unfold zlength in Hc; lia).
  cbv beta iota zeta.
  assert (ET : ubsan_halts.Spec.Prelim.ztake (ubsan_halts.Spec.Prelim.zlength c) c = c) by (unfold
    ubsan_halts.Spec.Prelim.ztake, ubsan_halts.Spec.Prelim.zlength; rewrite Nat2Z.id; apply firstn_all).
  rewrite ET.
  change (ubsan_halts.Spec.ZApiC.ic_init ubsan_halts.Spec.ZInstC.the_zapiC) with (ubsan_halts.Z.ZApiInst.mkIZ
    ubsan_halts.Z.ZApiInst.is0 ubsan_halts.Z.ZApiInst.iz0).
  change (ubsan_halts.Spec.ZApiC.ic_inflate ubsan_halts.Spec.ZInstC.the_zapiC) with ubsan_halts.Z.ZApiInstC.zic_inflate.
    unfold ubsan_halts.Z.ZApiInstC.zic_inflate.
  cbn [ubsan_halts.Z.ZApiInst.iz_s ubsan_halts.Z.ZApiInst.iz_z].
  change (ubsan_halts.Z.ZApiInst.wans true) with ans1.
  destruct (ubsan_halts.Z.HarnessSmall.inflate_p ans1 ubsan_halts.Z.ZApiInst.is0 (ubsan_halts.Z.ZIface.mkZCall c n
    ubsan_halts.Z.ZApiInst.iz0) ubsan_halts.Z.ZIface.Z_NO_FLUSH) as [[s1 zr] asked] eqn:Ei.
  cbn [fst snd] in C0, O0, R0. cbv beta iota. rewrite C0, O0, R0.
  unfold ubsan_halts.Spec.ZHarnessC.u_step_ok.
  rewrite (proj2 (Z.leb_le (ubsan_halts.Spec.Prelim.zlength X) n)) by (unfold ubsan_halts.Spec.Prelim.zlength; unfold
    zlength in Hn; lia).
  cbv [ubsan_halts.Z.ZIface.Z_STREAM_END
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZApi.Z_OK]. cbn [andb orb negb Z.eqb
    Pos.eqb].
  cbv beta iota.
  eexists. split; [reflexivity|]. cbn [ubsan_halts.Spec.ZHarnessC.u2_orev ubsan_halts.Spec.ZHarnessC.u2_ain].
  split; [rewrite <- !rev_alt; apply rev_involutive | unfold ubsan_halts.Spec.Prelim.zlength, zlength; lia].
Qed.

(* [14]                     every X, the empty one included (1.4's uncompress2 runs the ordinary loop at dlen 0) *)
Theorem u2_loop_frame : forall c X, J1Frame.J1Frame J1Frame.J1Zlib 15 c X -> zlength X <= RtLoop.RT_INPUT_CAP ->
  zlength c <= 4294967290 ->
  exists x', ubsan_halts.Spec.ZHarnessC.u2_loop ubsan_halts.Spec.ZInstC.the_zapiC (ubsan_halts.Spec.Prelim.zlength X) c
    = Some (x', ubsan_halts.Z.ZIface.Z_STREAM_END)
    /\ rev_append (ubsan_halts.Spec.ZHarnessC.u2_orev ubsan_halts.Spec.ZInstC.the_zapiC x') [] = X /\
      ubsan_halts.Spec.ZHarnessC.u2_ain ubsan_halts.Spec.ZInstC.the_zapiC x' = 0.
Proof.
  intros c X HJ HX Hc.
  pose proof (zlength_nonneg X) as HX0.
  pose proof (zlength_nonneg c) as Hc0.
  destruct (u2_first c X (ubsan_halts.Spec.Prelim.zlength X) HJ ltac:(unfold RtLoop.RT_INPUT_CAP in HX; unfold
    ubsan_halts.Spec.Prelim.zlength; unfold zlength in *; lia) Hc)
    as (x' & E & O & A).
  exists x'. split; [| exact (conj O A)].
  unfold ubsan_halts.Spec.ZHarnessC.u2_loop. rewrite ubsan_halts.Spec.ZHarnessL.iterZL_nat.
  destruct (Z.to_nat (ubsan_halts.Spec.ZHarnessC.U2_FUEL (ubsan_halts.Spec.Prelim.zlength X)
    (ubsan_halts.Spec.Prelim.zlength c))) as [|k] eqn:EF.
  - exfalso. unfold ubsan_halts.Spec.ZHarnessC.U2_FUEL, ubsan_halts.Spec.Prelim.zlength in EF. unfold zlength in *. lia.
  - cbn [ubsan_halts.Spec.ZHarnessL.iterNL]. rewrite E. reflexivity.
Qed.

(** the empty data: uncompress2 into room 0 runs the loop from the 1-byte state at U2_FUEL 0 (unit-d's u2_loop0) *)
Theorem u2_loop0_frame : forall c, J1Frame.J1Frame J1Frame.J1Zlib 15 c [] -> zlength c <= 4294967290 ->
  exists x', ubsan_halts.Spec.ZHarnessL.iterZL (ubsan_halts.Spec.ZHarnessC.U2_FUEL 0 (ubsan_halts.Spec.Prelim.zlength
    c)) (ubsan_halts.Spec.ZHarnessC.u2_stepP ubsan_halts.Spec.ZInstC.the_zapiC true) (fun _ => None)
                (ubsan_halts.Spec.ZHarnessC.u2_x0 ubsan_halts.Spec.ZInstC.the_zapiC 1 c) = Some (x',
                  ubsan_halts.Z.ZIface.Z_STREAM_END)
    /\ rev_append (ubsan_halts.Spec.ZHarnessC.u2_orev ubsan_halts.Spec.ZInstC.the_zapiC x') [] = [] /\
      ubsan_halts.Spec.ZHarnessC.u2_ain ubsan_halts.Spec.ZInstC.the_zapiC x' = 0.
Proof.
  intros c HJ Hc.
  pose proof (zlength_nonneg c) as Hc0.
  assert (H1 : zlength (@nil Z) <= 1 <= 2 ^ 28) by (vm_compute; split; discriminate).
  destruct (u2_first c [] 1 HJ H1 Hc) as (x' & E & O & A).
  exists x'. split; [| exact (conj O A)].
  rewrite ubsan_halts.Spec.ZHarnessL.iterZL_nat.
  destruct (Z.to_nat (ubsan_halts.Spec.ZHarnessC.U2_FUEL 0 (ubsan_halts.Spec.Prelim.zlength c))) as [|k] eqn:EF.
  - exfalso. unfold ubsan_halts.Spec.ZHarnessC.U2_FUEL, ubsan_halts.Spec.Prelim.zlength in EF. unfold zlength in *. lia.
  - cbn [ubsan_halts.Spec.ZHarnessL.iterNL]. rewrite E. reflexivity.
Qed.

(** ** 4. IH6 at the Spec cu (              's RtCuSpec.cu_spec) *)

(** at zo2, c_bound is RT's compressBound (D5Compress2.rt_cbound): below 4294967290 on the harness's sizes *)
Lemma cbound_small : forall n, 0 <= n <= RtLoop.RT_INPUT_CAP -> D5Compress2.rt_cbound n <= 4294967290.
Proof.
  intros n Hn. unfold RtLoop.RT_INPUT_CAP in Hn. change (2 ^ 28) with 268435456 in Hn.
  unfold D5Compress2.rt_cbound, Core.ZRepro.zr_deflate_bound. change (Core.ZRepro.zr_wraplen 15) with 6.
  rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 12) with 4096. change (2 ^ 14) with 16384. change (2 ^ 25) with 33554432.
  assert (A1 : n / 4096 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (A2 : n / 16384 <= n) by (apply Z.div_le_upper_bound; lia).
  assert (A3 : n / 33554432 <= n) by (apply Z.div_le_upper_bound; lia).
  lia.
Qed.

(** IH6's text at zo2 over cu_spec, with the frame bound as a number (no RtGlueIface needed) *)
Theorem ih6_spec : forall (ptr : Type) (p : ptr) junk grant (ie : istate ptr -> Z) c X,
  J1Frame.J1Frame J1Frame.J1Zlib 15 c X -> RtLoop.rlen X <= RtLoop.RT_INPUT_CAP -> RtLoop.rlen c <= 4294967290 ->
  RtLoop.c_uncompress2 (Z2Inst.zo2 p junk grant ie RtCuSpec.cu_spec) c (RtLoop.rlen X) = (RtLoop.RZ_OK, X, RtLoop.rlen
    c).
Proof.
  intros ptr p junk grant ie c X HJ HX Hc.
  change (RtLoop.c_uncompress2 (Z2Inst.zo2 p junk grant ie RtCuSpec.cu_spec) c (RtLoop.rlen X))
    with (RtCuSpec.cu_spec c (RtLoop.rlen X)).
  assert (Hc' : zlength c <= 4294967290) by exact Hc.
  assert (Hc64 : 0 <= RtLoop.rlen c < 2 ^ 64) by (unfold RtLoop.rlen in *; lia).
  unfold RtCuSpec.cu_spec.
  (* [14] one arm at 1.4 (no destLen = 0 buffer), and 1.4's code s_u2_rcm (Z_STREAM_END is Z_OK there too) *)
  destruct (u2_loop_frame c X HJ HX Hc') as (x' & E & O & A).
  replace (ubsan_halts.Spec.ZHarnessC.u2_loop ubsan_halts.Spec.ZInstC.the_zapiC (RtLoop.rlen X) c) with (Some (x',
    ubsan_halts.Z.ZIface.Z_STREAM_END)) by (symmetry; exact E).
  unfold RtCuSpec.s_u2_rcm, RtCuSpec.s_u2_slen_out. rewrite O, A.
  cbv [ubsan_halts.Z.ZIface.Z_STREAM_END
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZApi.Z_STREAM_END]. cbn [Z.eqb Pos.eqb].
  cbv beta iota zeta.
  rewrite Zmod_0_l, Z.sub_0_r, Z.mod_small by exact Hc64. reflexivity.
Qed.

(** the same at IH6's r10 premise (          's           rlen c <= c_bound zo (rlen X)); after window JX, this is
    RtGlueIface.IH6 (Z2Inst.zo2 p junk grant ie RtCuSpec.cu_spec) by unfolding *)
Theorem ih6_spec_cb : forall (ptr : Type) (p : ptr) junk grant (ie : istate ptr -> Z) c X,
  J1Frame.J1Frame J1Frame.J1Zlib 15 c X -> RtLoop.rlen X <= RtLoop.RT_INPUT_CAP ->
  RtLoop.rlen c <= RtLoop.c_bound (Z2Inst.zo2 p junk grant ie RtCuSpec.cu_spec) (RtLoop.rlen X) ->
  RtLoop.c_uncompress2 (Z2Inst.zo2 p junk grant ie RtCuSpec.cu_spec) c (RtLoop.rlen X) = (RtLoop.RZ_OK, X, RtLoop.rlen
    c).
Proof.
  intros ptr p junk grant ie c X HJ HX HB.
  change (RtLoop.c_bound (Z2Inst.zo2 p junk grant ie RtCuSpec.cu_spec) (RtLoop.rlen X)) with (D5Compress2.rt_cbound
    (RtLoop.rlen X)) in HB.
  assert (HX0 : 0 <= RtLoop.rlen X) by (unfold RtLoop.rlen; lia).
  apply ih6_spec; [exact HJ | exact HX |].
  pose proof (cbound_small (RtLoop.rlen X) ltac:(lia)). lia.
Qed.
