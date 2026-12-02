(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(* R2W twin of               (md5                                 ), pc-inflate           , I4a; module paths only *)
(** * R2.ZLeaveUI — leave_ui_stmt: a call's exit keeps the state invariant UI and gives a well-formed return
      (       ,           ;           item 4;        's statement in InflateInvCall)

    inf_leave = RESTORE, then (when needed) updatewindow (an allocation that may fail, then the copy [uw_core]), then
    the counters / check / data_type accounting. Every field the exit writes is one of the nine [patch] fields (or
    the mode, to MEM, on a failed allocation), so UI's other clauses carry over from XPOST's. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZExitWin.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZLeaveW2.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma mall_bind : forall {A B} (P : B -> Prop) (m : M A) (f : A -> M B),
  mall (fun a => mall P (f a)) m -> mall P (mbind m f).
Proof.
  intros A B P m f. induction m as [a|bs k IH|code|k IH]; cbn [mall mbind]; auto.
Qed.

Lemma mall_all : forall {A} (P : A -> Prop) (m : M A), (forall a, P a) -> mall P m.
Proof. intros A P m H. induction m as [a|bs k IH|code|k IH]; cbn [mall]; auto. Qed.

End RtBudS.
Local Ltac ifs := repeat (match goal with |- context [if ?b then _ else _] => destruct b end).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** updatewindow's outcomes: no window (a failed allocation), or the copy step on the window in hand / just granted *)
Lemma updatewindow_post : forall St (hooks : zhooks St) s src e c st (Q : option inflate_state -> Prop),
  Q None ->
  (is_window_blk s <> None -> Q (Some (uw_core s src e c))) ->
  (forall b g, is_window_blk s = None ->
     Q (Some (uw_core (iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s)))) src e c))) ->
  mall (fun p => Q (fst p)) (updatewindow hooks s src e c st).
Proof.
  intros St hooks s src e c st Q HN HS HA. unfold updatewindow, sbind, sret.
  destruct (is_window_blk s) as [bk|] eqn:Eb.
  - specialize (HS ltac:(discriminate)). unfold uw_core in HS. cbv zeta in HS. cbn [mbind fst snd]. cbv zeta.
    ifs; cbn [mall fst]; exact HS.
  - apply mall_bind. apply mall_bind. apply mall_all. intros [r st1]. cbn [mall mbind fst snd].
    destruct r as [[b g]|]; cbn [mall mbind fst snd].
    + specialize (HA b g eq_refl). unfold uw_core in HA. cbv zeta in HA. cbv zeta. ifs; cbn [mall fst]; exact HA.
    + exact HN.
Qed.

(** the window facts UI reads, for a state [t] *)
Definition WFACTS (t : inflate_state) : Prop :=
  0 <= is_wsize t < 2 ^ 32 /\ 0 <= is_whave t < 2 ^ 32 /\ 0 <= is_wnext t < 2 ^ 32
  /\ (forall i, 0 <= i < arr_len (is_window t) -> 0 <= arr_get (is_window t) i < 256)
  /\ (is_wsize t <> 0 -> is_wnext t <= is_wsize t /\ is_whave t <= is_wsize t)
  /\ (is_wsize t <> 0 -> is_whave t < is_wsize t -> is_wnext t = is_whave t)
  /\ (is_window_blk t <> None -> arr_len (is_window t) = 2 ^ is_wbits t)
  /\ match is_window_blk t with
     | Some _ => arr_len (is_window t) = 2 ^ is_wbits t /\ (is_wsize t = 0 \/ is_wsize t = 2 ^ is_wbits t)
     | None => arr_len (is_window t) = 0 /\ is_wsize t = 0
     end
  /\ 0 <= is_whave t <= is_wsize t /\ 0 <= is_wnext t <= is_wsize t.

Lemma WFACTS_of_UI : forall s, UI s -> WFACTS s.
Proof.
  intros s ((SR & _ & SH) & SI & _ & _). unfold WFACTS.
  destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & S10 & S11 & S12 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & _ & _ & _ & _ & S32 & S33 & S34 & S35).
  destruct SI as (I1 & I2 & _).
  repeat (split; [assumption|]). exact I2.
Qed.

(** one exit step: [t] differs from [s0] only in the patch fields other than hold / bits *)
Lemma UI_step : forall s0 t, UI s0 -> PF s0 t -> is_hold t = is_hold s0 -> is_bits t = is_bits s0 ->
  0 <= is_total t < 2 ^ 64 -> 0 <= is_check t < 2 ^ 64 -> WFACTS t -> UI t.
Proof.
  intros s0 t ((SR & HB & SH) & SI & BS & CK) HPF Eho Ebi Ht Hc (W10 & W11 & W12 & W32 & W33 & W34 & W35 & WSH & WI1 & WI2).
  pose proof (PF_is_wbits s0 t HPF) as Ewb. rewrite Ewb in W35, WSH.
  assert (HB' : 0 <= is_bits t < 64 /\ 0 <= is_hold t < 2 ^ is_bits t) by (rewrite Eho, Ebi; exact HB).
  unfold SRNGq in SR.
  destruct SR as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18
    & S19 & S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27 & S28 & S29 & S30 & S31 & S32 & S33 & S34 & S35).
  assert (S13' : 0 <= is_hold t < 2 ^ 64) by (rewrite Eho; exact S13).
  assert (S14' : 0 <= is_bits t < 2 ^ 32) by (rewrite Ebi; exact S14).
  destruct SI as (I1 & I2 & IR).
  unfold PF in HPF. rewrite <- HPF.
  assert (BS' : binv_saved (patch s0 t)).
  { unfold binv_saved. change (is_bits (patch s0 t)) with (is_bits t). change (is_hold (patch s0 t)) with (is_hold t).
    rewrite Eho, Ebi. exact BS. }
  unfold UI, UR, SRNGq.
  split; [split; [|split; [exact HB' | exact WSH]] | split; [| split; [exact BS' | unfold cks; intros; exact I]]].
  - exact (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj Hc (conj Ht (conj S9 (conj W10 (conj W11
      (conj W12 (conj S13' (conj S14' (conj S15 (conj S16 (conj S17 (conj S18 (conj S19 (conj S20 (conj S21 (conj S22
      (conj S23 (conj S24 (conj S25 (conj S26 (conj S27 (conj S28 (conj S29 (conj S30 (conj S31 (conj W32 (conj W33
      (conj W34 W35)))))))))))))))))))))))))))))))))).
  - unfold sinv. cbv zeta. split; [exact WI1|]. split; [exact WI2|]. exact IR.
Qed.

Lemma mall_mono : forall {A} (P Q : A -> Prop) (m : M A), (forall a, P a -> Q a) -> mall P m -> mall Q m.
Proof. intros A P Q m H. induction m as [a|bs k IH|code|k IH]; cbn [mall]; auto. Qed.

End RtBudS.
Local Ltac uwc := unfold uw_core; cbv zeta; repeat (match goal with |- context [if ?b then _ else _] => destruct b end);
  reflexivity.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
Lemma lu_uw_hold : forall s src e c, is_hold (uw_core s src e c) = is_hold s. Proof. intros. uwc. Qed.
Lemma lu_uw_bits : forall s src e c, is_bits (uw_core s src e c) = is_bits s. Proof. intros. uwc. Qed.
Lemma lu_uw_check : forall s src e c, is_check (uw_core s src e c) = is_check s. Proof. intros. uwc. Qed.
Lemma lu_uw_total : forall s src e c, is_total (uw_core s src e c) = is_total s. Proof. intros. uwc. Qed.
Lemma lu_uw_blk : forall s src e c, is_window_blk (uw_core s src e c) = is_window_blk s. Proof. intros. uwc. Qed.

Lemma lu_shl32_1_pow : forall k, 0 <= k < 32 -> shl32 1 k = 2 ^ k.
Proof.
  intros k Hk. unfold shl32. rewrite Z.shiftl_1_l. try apply wrap32_id.
  split; [apply Z.pow_nonneg; lia | apply Z.pow_lt_mono_r; lia].
Qed.

(** a window of [S = 2 ^ wbits] bytes in WSH shape, with a block, gives UI's window facts *)
Lemma WFACTS_of_WSH : forall S t, WSH S t -> S = 2 ^ is_wbits t -> 0 < S < 2 ^ 32 -> is_window_blk t <> None ->
  WFACTS t.
Proof.
  intros S t (H1 & H2 & H3 & H4 & H5 & H6) HS HS32 Hb. unfold WFACTS.
  destruct (is_window_blk t) as [b|] eqn:Eb; [|congruence].
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros i Hi; apply H6; lia|].
  split; [intros _; lia|].
  split; [intros _ Hlt; apply H5; lia|].
  split; [intros _; lia|].
  split; [split; [lia | right; lia]|].
  split; lia.
Qed.

(** updatewindow's copy on a window [s] that differs from a UI state [s0] only in the window fields *)
Lemma UI_uw_core : forall s0 s src e c, UI s0 -> PF s0 s -> is_hold s = is_hold s0 -> is_bits s = is_bits s0 ->
  is_total s = is_total s0 -> is_check s = is_check s0 -> is_window_blk s <> None ->
  shl32 1 (is_wbits s) = 2 ^ is_wbits s -> 0 < 2 ^ is_wbits s < 2 ^ 32 ->
  arr_len (is_window s) = 2 ^ is_wbits s -> (is_wsize s = 0 \/ is_wsize s = 2 ^ is_wbits s) ->
  0 <= is_whave s <= is_wsize s -> 0 <= is_wnext s <= is_wsize s ->
  (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s) ->
  (forall i, 0 <= i < 2 ^ is_wbits s -> 0 <= arr_get (is_window s) i < 256) ->
  0 <= c <= e -> c < 2 ^ 64 -> (forall j, e - c <= j < e -> 0 <= arr_get src j < 256) ->
  UI (uw_core s src e c).
Proof.
  intros s0 s src e c U P Eh Eb Et Ec Hblk Hsh HS Hlen Hws Hwh Hwn Hcp Hby Hc Hc32 Hsrc.
  pose proof (uw_core_shape s src e c (2 ^ is_wbits s) HS Hsh Hlen Hws Hwh Hwn Hcp Hby Hc Hc32 Hsrc) as W.
  assert (RT : 0 <= is_total s0 < 2 ^ 64 /\ 0 <= is_check s0 < 2 ^ 64).
  { destruct U as ((SR & _) & _). unfold SRNGq in SR. destruct SR as (_ & _ & _ & _ & _ & _ & S7 & S8 & _).
    split; assumption. }
  destruct RT as (RT & RC).
  apply (UI_step s0 (uw_core s src e c) U (PF_trans s0 s _ P (uw_core_PF s src e c))).
  - rewrite lu_uw_hold. exact Eh.
  - rewrite lu_uw_bits. exact Eb.
  - rewrite lu_uw_total, Et. exact RT.
  - rewrite lu_uw_check, Ec. exact RC.
  - apply (WFACTS_of_WSH (2 ^ is_wbits s)); [exact W | | exact HS | rewrite lu_uw_blk; exact Hblk].
    rewrite (PF_is_wbits s (uw_core s src e c) (uw_core_PF s src e c)). reflexivity.
Qed.

(** the copy on the window already in hand *)
Lemma UI_uw_hand : forall s src e c, UI s -> is_window_blk s <> None ->
  0 <= c <= e -> c < 2 ^ 64 -> (forall j, e - c <= j < e -> 0 <= arr_get src j < 256) -> UI (uw_core s src e c).
Proof.
  intros s src e c U Hb Hc Hc32 Hsrc.
  pose proof U as U'. destruct U' as ((SR & _ & SH) & SI & _).
  unfold SRNGq in SR.
  destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & S9 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
    & _ & _ & _ & _ & _ & _ & S32 & _ & S34 & _).
  destruct SI as (I1 & I2 & _).
  assert (WB : 0 <= is_wbits s < 32) by lia.
  assert (HS : 0 < 2 ^ is_wbits s < 2 ^ 32) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
  revert SH. destruct (is_window_blk s) as [bk|] eqn:Eb; [|congruence]. intros (Hlen & Hws).
  apply (UI_uw_core s s src e c U (PF_refl s) eq_refl eq_refl eq_refl eq_refl).
  - rewrite Eb. discriminate.
  - apply lu_shl32_1_pow. lia.
  - exact HS.
  - exact Hlen.
  - exact Hws.
  - exact I1.
  - exact I2.
  - exact S34.
  - intros i Hi. apply S32. lia.
  - exact Hc.
  - exact Hc32.
  - exact Hsrc.
Qed.

(** the copy on a window just granted (none before: wsize 0, no bytes) *)
Lemma UI_uw_fresh : forall s b g src e c, UI s -> is_window_blk s = None ->
  0 <= c <= e -> c < 2 ^ 64 -> (forall j, e - c <= j < e -> 0 <= arr_get src j < 256) ->
  UI (uw_core (uw_fresh s b g) src e c).
Proof.
  intros s b g src e c U Hb Hc Hc32 Hsrc.
  pose proof U as U'. destruct U' as ((SR & _ & SH) & SI & _).
  unfold SRNGq in SR.
  destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & S9 & _).
  destruct SI as (I1 & I2 & _).
  assert (WB : 0 <= is_wbits s < 32) by lia.
  assert (HS : 0 < 2 ^ is_wbits s < 2 ^ 32) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_lt_mono_r; lia]).
  assert (Hsh : shl32 1 (is_wbits s) = 2 ^ is_wbits s) by (apply lu_shl32_1_pow; lia).
  revert SH. rewrite Hb. intros (Hlen0 & Hws0).
  apply (UI_uw_core s (uw_fresh s b g) src e c U (uw_fresh_PF s b g) eq_refl eq_refl eq_refl eq_refl).
  - unfold uw_fresh. cbn [is_window_blk iset_window iset_window_blk]. discriminate.
  - exact Hsh.
  - exact HS.
  - unfold uw_fresh. cbn [is_window iset_window]. unfold iarr_u8_of. rewrite arr_len_init. exact Hsh.
  - left. exact Hws0.
  - exact I1.
  - exact I2.
  - intros Hne. exfalso. exact (Hne Hws0).
  - intros i Hi. unfold uw_fresh. cbn [is_window iset_window]. unfold iarr_u8_of. rewrite arr_get_init. cbv beta.
    unfold init_u8. pose proof (wrap8_range (g (0 + i))) as W8. lia.
  - exact Hc.
  - exact Hc32.
  - exact Hsrc.
Qed.

End RtBudS.
Local Ltac vac := let H := fresh in intros H; cbv in H; first [discriminate H | destruct H as [H|H]; discriminate H].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** a failed window allocation: the state goes to MEM *)
Lemma UI_mem : forall s, UI s -> UI (iset_mode s MEM).
Proof.
  intros s ((SR & HB & SH) & SI & BS & CK).
  unfold SRNGq in SR.
  destruct SR as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18
    & S19 & S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27 & S28 & S29 & S30 & S31 & S32 & S33 & S34 & S35).
  destruct SI as (I1 & I2 & I3 & _).
  assert (HM : HEAD <= MEM <= SYNC) by (unfold HEAD, MEM, SYNC; lia).
  unfold UI, UR, SRNGq.
  split; [split; [|split; [exact HB | exact SH]] | split; [| split; [right; exact I | unfold cks; intros; exact I]]].
  - exact (conj HM (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj S7 (conj S8 (conj S9 (conj S10 (conj S11 (conj S12 (conj S13 (conj S14 (conj S15 (conj S16 (conj S17 (conj S18 (conj S19 (conj S20 (conj S21 (conj S22 (conj S23 (conj S24 (conj S25 (conj S26 (conj S27 (conj S28 (conj S29 (conj S30 (conj S31 (conj S32 (conj S33 (conj S34 S35)))))))))))))))))))))))))))))))))).
  - unfold sinv. cbv zeta. split; [exact I1|]. split; [exact I2|]. split; [exact I3|].
    split; [vac|]. split; [vac|]. split; [vac|]. split; [vac|]. split; [vac|]. split; [vac|]. split; [vac|].
    split; [vac|]. split; [vac|]. vac.
Qed.

(** RESTORE puts the registers' hold / bits back: XPOST gives UI of the restored state *)
Lemma UI_restore : forall NI NO WN TOT0 w, XPOST NI NO WN TOT0 w -> UI (w_s (RESTORE w)).
Proof.
  intros NI NO WN TOT0 [s c r] (L & SI & BI & _).
  unfold LRNGq in L. cbv zeta in L. cbn [w_s w_c w_r] in L, SI.
  destruct L as (SR & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17 & L18
    & L19 & L20 & L21 & L22 & L23 & L24 & L25 & L26 & L27 & L28 & L29 & L30).
  unfold binv in BI. cbv zeta in BI. cbn [w_s w_r] in BI.
  assert (H13 : 0 <= ir_hold r < 2 ^ 64).
  { split; [lia|]. apply Z.lt_le_trans with (2 ^ ir_bits r); [lia|]. apply Z.pow_le_mono_r; lia. }
  assert (H14 : 0 <= ir_bits r < 2 ^ 32) by lia.
  unfold SRNGq in SR.
  destruct SR as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & S14 & S15 & S16 & S17 & S18
    & S19 & S20 & S21 & S22 & S23 & S24 & S25 & S26 & S27 & S28 & S29 & S30 & S31 & S32 & S33 & S34 & S35).
  unfold RESTORE. cbv zeta. cbn [w_s w_c w_r].
  unfold UI, UR, SRNGq.
  split; [split; [|split] | split; [exact SI | split; [exact BI | unfold cks; intros; exact I]]].
  - exact (conj S1 (conj S2 (conj S3 (conj S4 (conj S5 (conj S6 (conj S7 (conj S8 (conj S9 (conj S10 (conj S11 (conj S12 (conj H13 (conj H14 (conj S15 (conj S16 (conj S17 (conj S18 (conj S19 (conj S20 (conj S21 (conj S22 (conj S23 (conj S24 (conj S25 (conj S26 (conj S27 (conj S28 (conj S29 (conj S30 (conj S31 (conj S32 (conj S33 (conj S34 S35)))))))))))))))))))))))))))))))))).
  - exact (conj L22 L23).
  - cbn [is_window_blk is_window is_wsize is_wbits iset_bits iset_hold].
    destruct (is_window_blk s) as [bk|] eqn:Eb.
    + assert (WN0 : WN <> 0) by (intros E; apply L5 in E; discriminate E).
      destruct L4 as [L4|L4]; [contradiction|]. split; [lia|].
      destruct L6 as [L6|L6]; [left; exact L6 | right; lia].
    + assert (WN0 : WN = 0) by (apply L5; reflexivity). split; [lia|]. destruct L6 as [L6|L6]; [exact L6 | lia].
Qed.

(** the restored call's facts the exit's window step and accounting read *)
Lemma RESTORE_facts : forall NI NO WN TOT0 w, 0 <= NO < 2 ^ 64 -> XPOST NI NO WN TOT0 w ->
  (forall i, 0 <= i < NO -> 0 <= arr_get (ic_outbuf (w_c (RESTORE w))) i < 256)
  /\ 0 <= ic_next_in (w_c (RESTORE w))
  /\ 0 <= ic_total_in (w_c (RESTORE w)) < 2 ^ 64 /\ 0 <= ic_total_out (w_c (RESTORE w)) < 2 ^ 64
  /\ 0 <= ic_adler (w_c (RESTORE w)) < 2 ^ 64 /\ - 2 ^ 31 <= ic_data_type (w_c (RESTORE w)) < 2 ^ 31
  /\ (ir_out (w_r (RESTORE w)) - ic_avail_out (w_c (RESTORE w)))
     = ir_out (w_r (RESTORE w)) - ir_left (w_r (RESTORE w))
  /\ 0 <= ir_out (w_r (RESTORE w)) - ir_left (w_r (RESTORE w)) <= ic_next_out (w_c (RESTORE w))
  /\ ic_next_out (w_c (RESTORE w)) <= NO.
Proof.
  intros NI NO WN TOT0 [s c r] HNO (L & _). unfold LRNGq in L. cbv zeta in L. cbn [w_s w_c w_r] in L.
  destruct L as (SR & L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9 & L10 & L11 & L12 & L13 & L14 & L15 & L16 & L17 & L18
    & L19 & L20 & L21 & L22 & L23 & L24 & L25 & L26 & L27 & L28 & L29 & L30).
  unfold RESTORE. cbv zeta. cbn [w_s w_c w_r ic_next_in ic_total_in ic_total_out ic_adler ic_data_type ic_avail_out
    ic_next_out ic_outbuf icset_next_out icset_avail_out icset_next_in icset_avail_in].
  rewrite ?wrap32_id by lia.
  split; [exact L25|]. split; [lia|]. split; [exact L26|]. split; [exact L27|]. split; [exact L28|].
  split; [exact L29|]. split; [reflexivity|]. split; lia.
Qed.

Lemma PF_total : forall s T, PF s (iset_total s T).
Proof. intros [] T. unfold PF. reflexivity. Qed.
Lemma PF_total_check : forall s T v, PF s (iset_check (iset_total s T) v).
Proof. intros [] T v. unfold PF. reflexivity. Qed.

(**        's statement in InflateInvCall: a call's exit keeps UI and returns a well-formed ZRet *)
Theorem leave_ui : leave_ui_stmt.
Proof.
  intros St hooks flush NI NO WN TOT0 w HNI HNO HX. unfold sall. intros st _.
  pose proof (UI_restore NI NO WN TOT0 w HX) as U1.
  destruct (RESTORE_facts NI NO WN TOT0 w HNO HX) as (FB & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold inf_leave. cbv beta zeta. unfold sbind. cbv beta.
  apply mall_bind.
  apply (mall_mono (fun p => match fst p with None => True | Some s' => UI s' end)).
  - intros [[s'|] st'] HR; cbn [fst snd] in HR |- *.
    + (* the accounting tail *)
      assert (CK0 : 0 <= is_check s' < 2 ^ 64).
      { destruct HR as ((SR & _) & _). unfold SRNGq in SR. destruct SR as (_ & _ & _ & _ & _ & _ & S7 & _). exact S7. }
      assert (HBs : 0 <= is_bits s' < 64) by (destruct HR as ((_ & HB & _) & _); exact (proj1 HB)).
      destruct (negb (Z.land (is_wrap _) 4 =? 0) && negb (_ =? 0)) eqn:Eck.
      * unfold sret. cbn [mall fst snd]. unfold UIleaf. cbn [fst snd].
        set (sl := arr_slice _ _ _).
        assert (SB : Forall (fun b => 0 <= b < 256) sl).
        { unfold sl. apply (slice_bytes _ NO); [exact FB | | |];
            cbn [ic_next_out ic_outbuf icset_total_out icset_total_in]; rewrite F6; lia. }
        set (v := UPDATE_CHECK_bytes _ _ sl).
        assert (CK : 0 <= v < 2 ^ 64) by (apply UPDATE_CHECK_range; exact SB).
        split.
        -- apply (UI_step s' _ HR (PF_total_check s' _ v) eq_refl eq_refl).
           ++ cbn [is_total iset_check iset_total]. apply wrap64_range.
           ++ exact CK.
           ++ exact (WFACTS_of_UI s' HR).
        -- unfold zret_ok, zret_of_icall, zstrm_of_icall.
           cbn [zr_consumed zr_strm zs_total_in zs_total_out zs_adler zs_data_type ic_next_in ic_total_in ic_total_out
             ic_adler ic_data_type icset_data_type icset_adler icset_total_out icset_total_in is_bits is_last is_mode
             iset_check iset_total].
           split; [exact F1|]. split; [apply wrap64_range|]. split; [apply wrap64_range|]. split; [exact CK|].
           repeat (match goal with |- context [if ?b then _ else _] => destruct b end); lia.
      * unfold sret. cbn [mall fst snd]. unfold UIleaf. cbn [fst snd].
        split.
        -- apply (UI_step s' _ HR (PF_total s' _) eq_refl eq_refl).
           ++ cbn [is_total iset_total]. apply wrap64_range.
           ++ exact CK0.
           ++ exact (WFACTS_of_UI s' HR).
        -- unfold zret_ok, zret_of_icall, zstrm_of_icall.
           cbn [zr_consumed zr_strm zs_total_in zs_total_out zs_adler zs_data_type ic_next_in ic_total_in ic_total_out
             ic_adler ic_data_type icset_data_type icset_total_out icset_total_in is_bits is_last is_mode iset_total].
           split; [exact F1|]. split; [apply wrap64_range|]. split; [apply wrap64_range|]. split; [exact F4|].
           repeat (match goal with |- context [if ?b then _ else _] => destruct b end); lia.
    + (* a failed allocation: MEM *)
      unfold sret. cbn [mall fst snd]. unfold UIleaf. cbn [fst snd]. split; [exact (UI_mem _ U1)|].
      unfold zret_ok, zret_of_icall, zstrm_of_icall. cbn [zr_consumed zr_strm zs_total_in zs_total_out zs_adler zs_data_type].
      split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. exact F5.
  - (* the window step *)
    destruct (negb (is_wsize _ =? 0) || _) eqn:Eneed; cbv beta iota.
    + refine (updatewindow_post St hooks _ _ _ _ st (fun so => match so with None => True | Some s' => UI s' end) I _ _).
      * intros Hb. cbv beta iota. apply UI_uw_hand; [exact U1 | exact Hb | rewrite F6; lia | rewrite F6; lia |].
        intros j Hj. apply FB. rewrite F6 in Hj. lia.
      * intros b g Hb. cbv beta iota. apply (UI_uw_fresh _ b g); [exact U1 | exact Hb | rewrite F6; lia | rewrite F6; lia |].
        intros j Hj. apply FB. rewrite F6 in Hj. lia.
    + unfold sret. cbn [mall fst]. exact U1.
Qed.

End RtBudS.
