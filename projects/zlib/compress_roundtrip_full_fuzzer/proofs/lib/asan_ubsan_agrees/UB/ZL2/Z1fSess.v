(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fSess — the state invariant at a call boundary, every format (pc-inflate,           ;       , Z1 at zlib /
      raw / auto handles, step 2). NEW.

    R2W/UB.R2W.ZS2m.SIz is UI /\ GZs /\ wbits. [SIzF] replaces the gzip-only GZs with the format invariant FMTs
    (ZL2/Z1fFmtDefs) and adds [LWs] (LENGTH only with wrap <> 0: ZL2/UB.ZL2.Z1fTravP.PHz's first clause, kept across the exit);
    [RIz] is R2W/UB.R2W.ZS2d.RI with FMT for GZ and PHz for PH.
    - [SIzF_chk], [SIzF_entry]: as SIz_chk / SIz_entry;
    - [SIzF_leaveF]: as ZL2/I4bS2l.SIz_leaveF (the last trip at [fl], the exit at Z_NO_FLUSH). The exit keeps the mode
      (or sets MEM), the wrap and the flags, and updates the check by adler32 / crc32 of its output: a canonical value
      stays canonical ([leave_check_canon]). *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarbBase.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvApi.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ModelRel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2f.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZExit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsUH.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac mode_ne := let E := fresh in intros E;
  unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_, COPY,
         TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC in E;
  discriminate E.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition LWs (s : inflate_state) : Prop := is_mode s = LENGTH -> is_wrap s <> 0.

Definition SIzF (WB : Z) (s : inflate_state) : Prop := UI s /\ FMTs s /\ LWs s /\ is_wbits s = WB.

Definition RIz (NI NO WN TOT0 : Z) (w : iw) : Prop := pinv NI NO WN TOT0 w /\ FMT w /\ PHz w /\ PHC w.

Lemma SIzF_chk : forall WB s, SIzF WB s -> inflateStateCheck s = false /\ is_wbits s = WB.
Proof.
  intros WB s ((UR & _) & _ & _ & Hb). split; [| exact Hb]. destruct UR as (SR & _). unfold SRNGq in SR.
  destruct SR as ((M1 & M2) & _). unfold inflateStateCheck.
  destruct (Z.ltb_spec (is_mode s) HEAD) as [X | X]; [exfalso; lia|].
  destruct (Z.ltb_spec SYNC (is_mode s)) as [Y | Y]; [exfalso; lia | reflexivity].
Qed.

Lemma cs_state : forall s zc, w_s (call_start s zc) = if is_mode s =? TYPE then iset_mode s TYPEDO else s.
Proof. intros s zc. reflexivity. Qed.

Lemma SIzF_entry : forall WB s zc, WB <> 0 -> SIzF WB s -> zcall_ok zc ->
  RIz (zlength (zc_input zc)) (zc_avail_out zc) (arr_len (is_window s)) (zs_total_out (zc_strm zc)) (call_start s zc).
Proof.
  intros WB s zc HW0 (HU & (F1 & F2) & LW & Hb) Zc.
  assert (WC : WCL s) by (intros X; rewrite Hb in X; exfalso; exact (HW0 X)).
  pose proof (ui_entry s zc HU Zc WC) as PI. rewrite <- cs_W1M in PI.
  split; [exact PI|]. split; [| split].
  - unfold FMT. rewrite cs_state. destruct (Z.eqb_spec (is_mode s) TYPE) as [T | T].
    + cbv beta iota. unfold FMTs.
      cbn [is_flags is_mode is_check iset_mode]. split.
      * intros F. intros. apply F1; first [ exact F | (rewrite T; mode_ne) ].
      * intros E. exfalso. unfold TYPEDO, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC in E. lia.
    + cbv beta iota. exact (conj F1 F2).
  - unfold PHz. split.
    + rewrite cs_state. destruct (Z.eqb_spec (is_mode s) TYPE) as [T | T].
      * cbv beta iota. cbn [is_mode iset_mode].
        intros E. exfalso. unfold TYPEDO, LENGTH in E. lia.
      * cbv beta iota. exact LW.
    + intros _ _. reflexivity.
  - intros _. change (ir_out (w_r (call_start s zc))) with (zc_avail_out zc).
    change (ir_left (w_r (call_start s zc))) with (zc_avail_out zc).
    change (ir_put (w_r (call_start s zc))) with 0. lia.
Qed.

(** ** The exit keeps a canonical check canonical *)

Lemma tail_canon : forall fl s c r s1 zr, leave_tail fl s c r = (s1, zr) -> is_flags s = 0 ->
  adler_canon (is_check s) -> adler_canon (is_check s1).
Proof.
  intros fl s c r s1 zr H F C. unfold leave_tail in H. cbv zeta in H.
  destruct (negb (Z.land (is_wrap _) 4 =? 0) && negb ((ir_out r - ic_avail_out c) =? 0));
    injection H as <- _.
  - cbn [is_check iset_check]. apply upd_canon; [exact F | exact C].
  - exact C.
Qed.

Lemma leave_check_canon : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  is_flags (w_s w) = 0 -> adler_canon (is_check (w_s w)) -> adler_canon (is_check s1).
Proof.
  intros ans fl w s1 zr asked H F C. unfold inf_leave_p in H. cbv zeta in H.
  destruct (leave_need fl _ _ _).
  - destruct (is_window_blk _) as [b|].
    + injection H as H _. apply (tail_canon _ _ _ _ _ _ H).
      * rewrite uw_core_flags. exact F.
      * rewrite UB.R2W.ZExit.uw_core_check. exact C.
    + destruct ans as [[b g]|].
      * injection H as H _. apply (tail_canon _ _ _ _ _ _ H).
        -- rewrite uw_core_flags. exact F.
        -- rewrite UB.R2W.ZExit.uw_core_check. exact C.
      * injection H as <- _ _. exact C.
  - injection H as H _. apply (tail_canon _ _ _ _ _ _ H); [exact F | exact C].
Qed.

(** ** The exit after a last trip at [fl] lands in [SIzF] again *)

Section LeaveF.
  Variables (WB fl : Z).
  Hypothesis LEAVE : leave_ui_stmt.
  Hypothesis H_KEEPf : forall w, is_wbits (w_s w) = WB ->
    forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1.

  Theorem SIzF_leaveF : forall NI NO WN TOT Vm V' ans s1 zr asked, RIz NI NO WN TOT Vm -> is_wbits (w_s Vm) = WB ->
    dispatch ivar_slow fl Vm = ALeave V' -> inf_leave_p ans NF V' = ((s1, zr), asked) -> SIzF WB s1 /\ zret_ok zr.
  Proof.
    intros NI NO WN TOT Vm V' ans s1 zr asked (PI & G & PZ & _) Hwb Ev El.
    pose proof PI as ((HI & HO) & _).
    destruct (dispatch_ok ivar_slow fl NI NO WN TOT HI HO Vm PI) as (_ & AP). rewrite Ev in AP.
    destruct AP as (LR & SI0 & BI & CK & _).
    assert (XP : XPOST NI NO WN TOT V') by (split; [exact LR|]; split; [exact SI0|]; split; [exact BI | exact CK]).
    destruct (oracle_for ans) as (o & k & Ho).
    pose proof (LEAVE hst hz_hooks NF NI NO WN TOT V' HI HO XP (mkHS o k [] false) I) as H.
    rewrite inf_leave_hz, Ho, El in H. cbn [mall fst snd] in H. destruct H as (HU & HZ).
    split; [| exact HZ]. split; [exact HU|].
    destruct (leave_keep3 ans NF V' s1 zr asked El) as (K1 & K2 & K3 & K4).
    pose proof (proj2 (FMT_dispatch fl Vm G) V' Ev) as (F1 & F2).
    pose proof (proj2 (PHz_dispatch fl Vm PZ) V' Ev) as (P1 & _).
    destruct (H_KEEPf Vm Hwb V' Ev) as (KV & _).
    pose proof (leave_check_canon ans NF V' s1 zr asked El) as CC.
    split; [| split; [| rewrite K1, KV; exact Hwb]].
    - unfold FMTs. split.
      + intros F. intros. destruct K4 as [K4 | K4]; [| exfalso; congruence].
        apply CC; [rewrite <- K3; exact F|].
        apply F1; first [ (rewrite <- K3; exact F) | (rewrite <- K4; assumption) ].
      + intros E. rewrite K3. destruct K4 as [K4 | K4].
        * apply F2. rewrite <- K4. exact E.
        * exfalso. rewrite K4 in E. unfold MEM, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC in E. lia.
    - intros E. rewrite K2. destruct K4 as [K4 | K4].
      + apply P1. rewrite <- K4. exact E.
      + exfalso. rewrite K4 in E. unfold MEM, LENGTH in E. lia.
  Qed.
End LeaveF.

End RtBudS.
