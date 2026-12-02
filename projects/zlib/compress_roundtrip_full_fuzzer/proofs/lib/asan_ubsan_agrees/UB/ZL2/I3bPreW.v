(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bPreW — fast_relW's premises where a ref trip takes the fast path (pc-inflate,           ;        I3b
      link 3). NEW.

    R2/Z5Pre with ZL2/UB.ZL2.I3bLoopW.fast_relW in fast_rel's place: the same premises from        's invariants, plus
    [FastZW W wm] (every fast trip of the loop from [wm] uses a distance at most W), which the ref side supplies.
    [H_FASTW_of_pinv] is ZL2/I3bSimW's H_FASTW for [PRE := pinv NI NO WN TOT0] and any [GOOD] that gives FastZW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateGarb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvKit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateInvLoop.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Pre.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Fast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.S1Adapt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Split.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Sim.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Fast2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bLoopW.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Section PreW.
  Variables (NI NO WN TOT0 : Z).
  Hypothesis NI32 : 0 <= NI < rt_bud.
  Hypothesis NO32 : 0 <= NO < 2 ^ 64.
  Hypothesis WN15 : WN <= 32768.
  Variable W : Z.

  Local Ltac fsolve TL TD TL' TD' Hsane Hbb Hwn Mwm Cby HFZ :=
    lazymatch goal with
    | |- FastZW _ _ => exact HFZ
    | |- TabOK (iset_mode _ _) (is_lencode _) _ _ => exact TL'
    | |- TabOK (iset_mode _ _) (is_distcode _) _ _ => exact TD'
    | |- TabOK _ (is_lencode _) _ _ => exact TL
    | |- TabOK _ (is_distcode _) _ _ => exact TD
    | |- is_sane _ <> 0 => exact Hsane
    | |- _ \/ _ => exact Hbb
    | |- forall i, _ => cbn [w_s w_r w_c setLEN wset_s]; intros i Hi; apply Cby; lia
    | |- is_mode _ = LEN => exact Mwm
    | |- 0 <= is_wnext _ <= _ => exact Hwn
    | |- _ => cbn [w_s w_r w_c setLEN wset_s] in *; lia
    end.
  Local Ltac feed F TL TD TL' TD' Hsane Hbb Hwn Mwm Cby HFZ :=
    repeat (lazymatch type of F with
            | forall _ : Z, _ => specialize (F Z_NO_FLUSH)
            | ?A -> _ => let H := fresh "Hf" in
                         assert (H : A) by (fsolve TL TD TL' TD' Hsane Hbb Hwn Mwm Cby HFZ); specialize (F H)
            end).

  Lemma fast_atW : forall w0 wm, LRNGq NI NO WN TOT0 w0 -> sinv (w_s w0) -> binv w0 ->
    (is_mode (w_s w0) = LEN \/ is_mode (w_s w0) = LEN_) -> (wm = w0 \/ wm = setLEN w0) ->
    is_mode (w_s wm) = LEN -> 6 <= ir_have (w_r wm) -> 258 <= ir_left (w_r wm) -> FastZW W wm ->
    exists m v', (0 < m)%nat /\ StepsN ivar_slow Z_NO_FLUSH m wm v' /\ PathW W Z_NO_FLUSH m wm
      /\ EQD mALL (LOAD (inflate_fast (RESTORE wm))) v'.
  Proof.
    intros [s c r] wm LR SI BI MD Ewm Mwm Hh Hl HFZ.
    apply LRNGq_iff in LR. destruct LR as (SR & CI & RI & WI & _).
    unfold RINV in RI. unfold CINV in CI. unfold WINV in WI. cbn [w_s w_r w_c] in *.
    destruct RI as (Rn & Rh & Rnh & Rp & Rl & Rpl & Rin & Rout & Rwr & Rb & Rhold).
    destruct CI as (_ & _ & _ & _ & _ & _ & _ & _ & Cby & _).
    destruct WI as (Wlen & Wbits & Wblk & Wsize).
    assert (CL : codes_live (is_mode s) = true) by (destruct MD as [M|M]; rewrite M; reflexivity).
    unfold sinv in SI. cbv zeta in SI.
    destruct SI as ((Wh0 & Whs) & (Wn0 & Wns) & _ & Tok & _ & _ & _ & _ & _ & _ & _ & Trep & _).
    destruct (TabOK_of_tables s (Tok CL) (Trep CL)) as (TL & TD).
    assert (Hwn : 0 <= is_wnext s <= 32768) by (destruct Wsize as [HW0|HW1]; lia).
    assert (Hsane : is_sane s <> 0).
    { assert (HS : is_sane s = 1) by (unfold SRNGq in SR; tauto). rewrite HS. discriminate. }
    assert (Hbb : ir_bits r < 8 \/ ir_bits r < s1_lcons s (ir_hold r)).
    { unfold binv in BI. cbn [w_s w_r] in BI. destruct BI as [B|B]; [left; exact B|].
      destruct MD as [M|M]; rewrite M in B; unfold PEND in B; cbn in B; [right; exact B | contradiction]. }
    assert (TL' : TabOK (iset_mode s LEN) (is_lencode s) (is_lenbits s) true)
      by exact (TabOK_codes s (iset_mode s LEN) _ _ _ eq_refl TL).
    assert (TD' : TabOK (iset_mode s LEN) (is_distcode s) (is_distbits s) false)
      by exact (TabOK_codes s (iset_mode s LEN) _ _ _ eq_refl TD).
    destruct Ewm as [-> | ->].
    - pose proof (fast_relW W (mkW s c r)) as F. feed F TL TD TL' TD' Hsane Hbb Hwn Mwm Cby HFZ.
      destruct F as (m & v' & Hm & S & P & D & _).
      exists m, v'. split; [exact Hm|]. split; [exact S|]. split; [exact P | exact (EQD_of_derase _ _ D)].
    - pose proof (fast_relW W (setLEN (mkW s c r))) as F. feed F TL TD TL' TD' Hsane Hbb Hwn Mwm Cby HFZ.
      destruct F as (m & v' & Hm & S & P & D & _).
      exists m, v'. split; [exact Hm|]. split; [exact S|]. split; [exact P | exact (EQD_of_derase _ _ D)].
  Qed.

  Theorem H_FASTW_of_pinv : forall r wm, pinv NI NO WN TOT0 r -> WMID r wm -> is_mode (w_s wm) = LEN ->
    6 <= ir_have (w_r wm) -> 258 <= ir_left (w_r wm) -> FastZW W wm ->
    exists m v', (0 < m)%nat /\ StepsN ivar_slow Z_NO_FLUSH m wm v' /\ PathW W Z_NO_FLUSH m wm
      /\ EQD mALL (LOAD (inflate_fast (RESTORE wm))) v'.
  Proof.
    intros r wm PI WM Mwm Hh Hl HFZ.
    pose proof PI as (_ & LR & SI & _ & BI & _ & _).
    destruct WM as [(M & ->) | [(M & ->) | (w2 & M2 & E2 & ->)]].
    - exact (fast_atW r r LR SI BI (or_introl M) (or_introl eq_refl) Mwm Hh Hl HFZ).
    - exact (fast_atW r _ LR SI BI (or_intror M) (or_intror eq_refl) Mwm Hh Hl HFZ).
    - destruct (dispatch_ok ivar_ref Z_TREES NI NO WN TOT0 NI32 NO32 r PI) as (_ & AP). rewrite E2 in AP.
      cbn [apost] in AP. destruct AP as (LR2 & SI2 & BI2 & _).
      exact (fast_atW w2 _ LR2 SI2 BI2 (or_intror M2) (or_intror eq_refl) Mwm Hh Hl HFZ).
  Qed.
End PreW.

End RtBudS.
