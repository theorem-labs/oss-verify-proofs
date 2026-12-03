(* U twin of                  (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fRestart — layer 3 at the dispatch at every format: a trip that leaves restarts exactly, the zlib
      dictionary modes and raw CHECK included (pc-inflate,           ;       , Z1 at zlib / raw / auto handles,
      step 2). NEW.

    R2/UB.R2.ZRestart6.dispatch_restart asks [PRE], which excludes DICTID / DICT and asks "CHECK -> wrap <> 0": a gzip
    stream never reaches the dictionary modes, and its CHECK always reads a trailer. A zlib stream with FDICT reaches
    DICTID, and a raw stream's CHECK reads nothing and falls through to LENGTH, then DONE's leave.
    [dispatch_restart'] asks [PRE'] = PRE without those two clauses ([PRE_PRE'] : PRE -> PRE'):
    - [RX_CHECKa]: CHECK at every wrap; at wrap 0 it chains through [Kck true] into LENGTH ([RX_LENGTH]);
    - [RX_DICT]: havedict 0 returns Z_NEED_DICT (no leave); otherwise set_adler_check, then TYPE ([RX_TYPE]);
    - [RX_DICTID]: the NEEDBITS 32 leave restarts as HCRC's does; past it, HOLD / set_adler_check / INITBITS are
      peeled ([RXP_peel]) and DICT ([RX_DICT]) finishes. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMono.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZArmsH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistCK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart4.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestartH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDisp.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** CHECK at every wrap *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma RX_CHECKa : RXP CHECK BitsOK arm_CHECK.
Proof.
  intros dI dO Ws W V' M Hb Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  destruct (negb (is_wrap (w_s Ws) =? 0)) eqn:C.
  { apply negb_true_iff, Z.eqb_neq in C. exact (RX_CHECK dI dO Ws W V' M (conj Hb C) Hm E). }
  rewrite arm_CHECK_eq, C in E. rewrite arm_CHECK_eq, Hs, C.
  exact (RXP_chainK (aret true) Kck true LENGTH BitsOK arm_LENGTH dI dO Ws W V' Ws
           (MonoA_ret true) (WC6_of_WCk _ (WC_ret true)) RX_LENGTH M eq_refl eq_refl Hb E).
Qed.

(** ** DICT: Z_NEED_DICT without a dictionary; otherwise TYPE *)

Lemma RX_DICT : RXP DICT BitsOK (arm_DICT ivar_slow NF).
Proof.
  intros dI dO Ws W V' M Hb Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_DICT in E. rewrite gs_bind in E. cbv beta in E.
  destruct (is_havedict (w_s Ws) =? 0) eqn:C.
  { exfalso. eapply NL_use; [| exact E]. unfold amodify. noleave. }
  apply bind_leave in E. destruct E as [E1 | (x & Ws1 & EB & E2)].
  { exfalso. eapply NL_use; [| exact E1]. noleave. }
  assert (B1 : BitsOK (wset_s Ws1 (iset_mode (w_s Ws1) TYPE))).
  { cbv [set_adler_check abind us uc] in EB. injection EB as _ <-. exact Hb. }
  unfold arm_DICT. rewrite gs_bind. cbv beta. rewrite Hs, C.
  exact (RXP_chainK (set_adler_check iadler32_init) (fun _ => abind (set_mode TYPE) (fun _ => arm_TYPE ivar_slow NF))
           x TYPE BitsOK (arm_TYPE ivar_slow NF) dI dO Ws W V' Ws1
           (MonoA_set_adler_check iadler32_init) ltac:(wc6) RX_TYPE M EB eq_refl B1 E2).
Qed.

(** ** DICTID: the NEEDBITS 32 leave, or DICT's *)

Lemma RX_DICTID : RXP DICTID BitsOK (arm_DICTID ivar_slow NF).
Proof.
  intros dI dO Ws W V' M Hb Hm E. pose proof (mo_s _ _ _ _ M) as Hs.
  unfold arm_DICTID in E.
  apply bind_leave in E. destruct E as [NB | (x0 & Ws1 & EN & E1)].
  - destruct (nb_leave8 32 Ws V' NB Hb ltac:(lia)) as (Sv & _).
    rewrite (disp_at _ DICTID) by (cbn [w_s partner]; rewrite Sv; exact Hm).
    change (sel NF DICTID) with (arm_DICTID ivar_slow NF). unfold arm_DICTID.
    unfold abind. rewrite (nb_restart 32 dI dO Ws W V' M NB Hb ltac:(lia)). reflexivity.
  - cbv beta in E1. apply bind_leave in E1. destruct E1 as [HL | (h & Ws2 & EH & E2)].
    { exfalso. eapply NL_use; [| exact HL]. noleave. }
    cbv beta in E2. apply bind_leave in E2. destruct E2 as [SL | (x2 & Ws3 & ES & E3)].
    { exfalso. eapply NL_use; [| exact SL]. noleave. }
    cbv beta in E3. apply bind_leave in E3. destruct E3 as [IL | (x3 & Ws4 & EI & E4)].
    { exfalso. eapply NL_use; [| exact IL]. noleave. }
    assert (B4 : BitsOK (wset_s Ws4 (iset_mode (w_s Ws4) DICT))).
    { cbv [INITBITS ur] in EI. injection EI as _ <-. unfold BitsOK.
      cbn [w_r wset_s wset_r ir_bits irset_bits irset_hold]. lia. }
    unfold arm_DICTID.
    apply (RXP_peel (NEEDBITS 32) _ dI dO Ws W V' x0 Ws1 (MonoA_NEEDBITS 32)
             (WC6_of_WCk _ (WC_NEEDBITS_k 8 32)) M EN).
    intros W1 M1. cbv beta.
    apply (RXP_peel HOLD _ dI dO Ws1 W1 V' h Ws2 MonoA_HOLD ltac:(wc6) M1 EH).
    intros W2 M2. cbv beta.
    apply (RXP_peel (set_adler_check (ZSWAP32 h)) _ dI dO Ws2 W2 V' x2 Ws3 (MonoA_set_adler_check _)
             ltac:(wc6) M2 ES).
    intros W3 M3. cbv beta.
    exact (RXP_chainK INITBITS (fun _ => abind (set_mode DICT) (fun _ => arm_DICT ivar_slow NF))
             x3 DICT BitsOK (arm_DICT ivar_slow NF) dI dO Ws3 W3 V' Ws4
             MonoA_INITBITS ltac:(wc6) RX_DICT M3 EI eq_refl B4 E4).
Qed.

(** ** The dispatch, at every format *)

Definition PRE' (w : iw) : Prop :=
  0 <= ir_bits (w_r w) < 2 ^ 32 /\ UB.R2.ZRestartH.InB w
  /\ (is_mode (w_s w) = EXTRA -> Z.land (is_flags (w_s w)) 1024 <> 0 -> 0 <= is_length (w_s w) < 2 ^ 32)
  /\ (is_mode (w_s w) = DISTEXT -> 0 <= is_extra (w_s w) <= 15)
  /\ (is_mode (w_s w) = DIST -> PD w)
  /\ (is_mode (w_s w) = LENEXT -> PLE w)
  /\ (is_mode (w_s w) = LEN \/ is_mode (w_s w) = LEN_ -> PL w)
  /\ (is_mode (w_s w) = CODELENS -> PCA w)
  /\ (is_mode (w_s w) = LENLENS -> PLL w)
  /\ (is_mode (w_s w) = TABLE -> PT w).

Lemma PRE_PRE' : forall w, PRE w -> PRE' w.
Proof.
  intros w (P1 & P2 & _ & _ & P3 & _ & P4 & P5 & P6 & P7 & P8 & P9 & P10).
  exact (conj P1 (conj P2 (conj P3 (conj P4 (conj P5 (conj P6 (conj P7 (conj P8 (conj P9 P10))))))))).
Qed.

Theorem dispatch_restart' : forall dI dO Ws W V', More dI dO Ws W -> PRE' Ws ->
  dispatch ivar_slow NF Ws = ALeave V' -> dispatch ivar_slow NF (partner dI dO W V') = dispatch ivar_slow NF W.
Proof.
  intros dI dO Ws W V' M HP E. pose proof (mo_s _ _ _ _ M) as Hs.
  destruct HP as (HB & HIn & HEX & HDE & HD & HLE & HL & HCL & HLL & HT).
  assert (Hb : BitsOK Ws) by (unfold BitsOK; lia).
  rewrite (dispatch_sel NF W), Hs. rewrite (dispatch_sel NF Ws) in E.
  unfold sel in E |- *. cbv zeta in E |- *.
  repeat (match goal with |- context [if is_mode (w_s Ws) =? ?X then _ else _] =>
            destruct (Z.eqb_spec (is_mode (w_s Ws)) X); cbv beta iota in E |- * end);
  first
  [ exact (RX_HEAD dI dO Ws W V' M Hb ltac:(assumption) E)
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
  | exact (RX_DICTID dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (RX_DICT dI dO Ws W V' M Hb ltac:(assumption) E)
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
  | exact (RX_CHECKa dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (RX_LENGTH dI dO Ws W V' M Hb ltac:(assumption) E)
  | exact (RXT_DONE dI dO Ws W V' M I ltac:(assumption) E)
  | exact (RXP_of_RX _ _ RX_BAD dI dO Ws W V' M Hb ltac:(assumption) E)
  | (exfalso; unfold arm_MEM in E; discriminate E)
  | (exfalso; unfold arm_SYNC in E; discriminate E) ].
Qed.

End RtBudS.
