(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZRestart6 — layer 3 at the dispatch: a trip that leaves restarts exactly (pc-inflate,           ; Z1's S2)

    [dispatch_restart]: a trip of the small run [Ws] that leaves at [V'], given the big run's extra input and room
    ([partner]), answers what the big run's trip from [W] answers. Every arm's restart theorem is an [RXP X P arm];
    [PRE] gathers their preconditions by mode. The zlib dictionary modes are excluded, as in layer 1's [Good]: a
    gzip stream never reaches them. The header arms FLAGS .. COMMENT are        's ([ZRestartH]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart5.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestartH.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition PRE (w : iw) : Prop :=
  0 <= ir_bits (w_r w) < 2 ^ 32 /\ UB.R2.ZRestartH.InB w
  /\ is_mode (w_s w) <> DICTID /\ is_mode (w_s w) <> DICT
  /\ (is_mode (w_s w) = EXTRA -> Z.land (is_flags (w_s w)) 1024 <> 0 -> 0 <= is_length (w_s w) < 2 ^ 32)
  /\ (is_mode (w_s w) = CHECK -> is_wrap (w_s w) <> 0)
  /\ (is_mode (w_s w) = DISTEXT -> 0 <= is_extra (w_s w) <= 15)
  /\ (is_mode (w_s w) = DIST -> PD w)
  /\ (is_mode (w_s w) = LENEXT -> PLE w)
  /\ (is_mode (w_s w) = LEN \/ is_mode (w_s w) = LEN_ -> PL w)
  /\ (is_mode (w_s w) = CODELENS -> PCA w)
  /\ (is_mode (w_s w) = LENLENS -> PLL w)
  /\ (is_mode (w_s w) = TABLE -> PT w).

Theorem dispatch_restart : forall dI dO Ws W V', More dI dO Ws W -> PRE Ws ->
  dispatch ivar_slow NF Ws = ALeave V' -> dispatch ivar_slow NF (partner dI dO W V') = dispatch ivar_slow NF W.
Proof.
  intros dI dO Ws W V' M HP E. pose proof (mo_s _ _ _ _ M) as Hs.
  destruct HP as (HB & HIn & ND1 & ND2 & HEX & HCK & HDE & HD & HLE & HL & HCL & HLL & HT).
  assert (Hb : BitsOK Ws) by (unfold BitsOK; lia).
  rewrite (dispatch_sel NF W), Hs. rewrite (dispatch_sel NF Ws) in E.
  unfold sel in E |- *. cbv zeta in E |- *.
  repeat (match goal with |- context [if is_mode (w_s Ws) =? ?X then _ else _] =>
            destruct (Z.eqb_spec (is_mode (w_s Ws)) X); cbv beta iota in E |- * end);
  first
  [ contradiction
  | exact (RX_HEAD dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (UB.R2.ZRestartH.RX_FLAGS dI dO Ws W V' M (conj Hb HIn) ltac:(assumption) E)
  | exact (UB.R2.ZRestartH.RX_TIME dI dO Ws W V' M (conj Hb HIn) ltac:(assumption) E)
  | exact (UB.R2.ZRestartH.RX_OS dI dO Ws W V' M (conj Hb HIn) ltac:(assumption) E)
  | exact (UB.R2.ZRestartH.RX_EXLEN dI dO Ws W V' M (conj Hb HIn) ltac:(assumption) E)
  | (assert (PEW : UB.R2.ZRestartH.PE Ws)
       by (unfold UB.R2.ZRestartH.PE; split; [exact Hb | split; [exact HIn | apply HEX; assumption]]);
     exact (UB.R2.ZRestartH.RX_EXTRA dI dO Ws W V' M PEW ltac:(assumption) E))
  | exact (UB.R2.ZRestartH.RX_NAME dI dO Ws W V' M (conj Hb HIn) ltac:(assumption) E)
  | exact (UB.R2.ZRestartH.RX_COMMENT dI dO Ws W V' M (conj Hb HIn) ltac:(assumption) E)
  | exact (RXP_of_RX _ _ RX_HCRC dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (RX_TYPE dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (RX_TYPEDO dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (RXP_STORED dI dO Ws W V' M HB ltac:(assumption) E)
  | exact (RXT_COPY_ dI dO Ws W V' M I ltac:(assumption) E)
  | exact (RXT_COPY dI dO Ws W V' M I ltac:(assumption) E)
  | exact (RX_TABLE dI dO Ws W V' M ltac:(apply HT; assumption) ltac:(assumption) E)
  | exact (RX_LENLENS dI dO Ws W V' M ltac:(apply HLL; assumption) ltac:(assumption) E)
  | exact (RX_CODELENS dI dO Ws W V' M ltac:(apply HCL; assumption) ltac:(assumption) E)
  | exact (RX_LEN_ dI dO Ws W V' M ltac:(apply HL; right; assumption) ltac:(assumption) E)
  | exact (RX_LEN dI dO Ws W V' M ltac:(apply HL; left; assumption) ltac:(assumption) E)
  | exact (RX_LENEXT dI dO Ws W V' M ltac:(apply HLE; assumption) ltac:(assumption) E)
  | exact (RX_DIST dI dO Ws W V' M ltac:(apply HD; assumption) ltac:(assumption) E)
  | exact (RX_DISTEXT dI dO Ws W V' M (conj Hb ltac:(apply HDE; assumption)) ltac:(assumption) E)
  | exact (RXT_MATCH dI dO Ws W V' M I ltac:(assumption) E)
  | exact (RXT_LIT dI dO Ws W V' M I ltac:(assumption) E)
  | exact (RX_CHECK dI dO Ws W V' M (conj Hb ltac:(apply HCK; assumption)) ltac:(assumption) E)
  | exact (RX_LENGTH dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (RXT_DONE dI dO Ws W V' M I ltac:(assumption) E)
  | exact (RXP_of_RX _ _ RX_BAD dI dO Ws W V' M Hb ltac:(assumption) E)
  | (exfalso; unfold arm_MEM in E; discriminate E)
  | (exfalso; unfold arm_SYNC in E; discriminate E) ].
Qed.

End RtBudS.
