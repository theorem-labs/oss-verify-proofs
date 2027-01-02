(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I3bBaseW — BaseD at any distance bound W, from the ref run's facts (pc-inflate,           ;        I3b
      link 3's end). NEW.

    [RefW W y0]: along the ref run from [y0], a MATCH offset is at most W, a trip that is the slow trip and runs on
    from anywhere but LIT to LEN or MATCH ends at most W, and every fast path a trip takes (at its WMID state) uses only
    distances at most W ([FastZW]). Link 2 gives it from RT.
    - [slow_locw]: from [RefW W y0],        's pinv at [y0] and the slow run's leave, every state the slow run reaches
      has [LocW]: ZL2/I3bSimW.sim_runW over the ref run to its end, whose slow state is the slow run's end
      (ZS2a.end_unique), and the end itself by its [DDm] with the ref end.
    - [baseW]: [BaseD W i F x] for a start handle at wbits WB, from [RefW W] at every room: base32's proof with
      [slow_locw] in place of pinv's MATCH clause and Q_dispatch.
    [14] (       ,           , P3 at zlib 1.4): RefW's fast clause is asked only where 1.4's LEN takes the fast
    path, so it gains the premise [ir_bits (w_r wm) < 8] (ZL2/I3bSimW's H_FASTW at 1.4). *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvKit Core.ZlibSpec.zmodel.InflateInvLoop
  Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem Core.R2.ZRestart6
  Core.R2.ZS2e Core.R2.ZS2Defs2 Core.R2.ZS2Defs3 Core.R2.ZS2Defs4 Core.R2.ZS2Defs5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.Z5Dead Core.R2.Z5Dead2
  Core.R2.Z5Dead3 Core.R2.Z5Split Core.R2.Z5Sim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2W.ZTrack Core.R2W.ZS2a
  Core.R2W.ZS2d Core.R2W.ZS2iH Core.R2W.ZS2l Core.R2W.ZS2m Core.R2W.ZS2Defs Core.R2W.ZS2i Core.R2W.ZWinD Core.R2W.ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I3bLKO Core.ZL2.I3bS1P
  Core.ZL2.I3bLoopW Core.ZL2.I3bSplitM Core.ZL2.I3bSimW Core.ZL2.I3bPreW.
Import ListNotations.
Local Open Scope Z_scope.

(* r2 (pc-inflate           , link 2): the fast clause is read at ZL2/I3bSplitM's [WMIDm] (the inline-chain case
   names its start mode) and with the trip's arm_LEN equation, as I3bSimW.sim_stepW now supplies; link 2 needs both
   to pair the fast path with RT's. *)

Definition RefW (W : Z) (y0 : iw) : Prop :=
  (forall r, Steps ivar_ref Z_NO_FLUSH y0 r -> is_mode (w_s r) = MATCH -> is_offset (w_s r) <= W)
  /\ (forall r r', Steps ivar_ref Z_NO_FLUSH y0 r -> is_mode (w_s r) <> LIT -> dispatch ivar_ref Z_NO_FLUSH r = ARun tt r' ->
        dispatch ivar_ref Z_NO_FLUSH r = dispatch ivar_slow Z_NO_FLUSH r ->
        (is_mode (w_s r') = LEN \/ is_mode (w_s r') = MATCH) -> is_offset (w_s r') <= W)
  /\ (forall r wm, Steps ivar_ref Z_NO_FLUSH y0 r -> WMIDm r wm -> is_mode (w_s wm) = LEN ->
        6 <= ir_have (w_r wm) -> 258 <= ir_left (w_r wm) ->
        ir_bits (w_r wm) < 8 ->   (* [14] 1.4's third fast-path test *)
        dispatch ivar_ref Z_NO_FLUSH r = arm_LEN ivar_ref wm -> FastZW W wm).

Theorem slow_locw : forall W NI NO WN TOT0 y0, 0 <= NI < 2 ^ 32 -> 0 <= NO < 2 ^ 32 -> WN <= 32768 ->
  pinv NI NO WN TOT0 y0 -> RefW W y0 ->
  forall n ym zf, StepsN ivar_slow Z_NO_FLUSH n y0 ym -> dispatch ivar_slow Z_NO_FLUSH ym = ALeave zf ->
  forall v, Steps ivar_slow Z_NO_FLUSH y0 v -> LocW W Z_NO_FLUSH v.
Proof.
  intros W NI NO WN TOT0 y0 HI HO HW PI (R1 & R2 & R3) n ym zf SN Eleave v Sv.
  destruct (loop_answers ivar_ref Z_NO_FLUSH NI NO WN TOT0 HI HO y0 PI) as (k & rk & SNr & Hallr & Hend).
  destruct (sim_runW W (pinv NI NO WN TOT0) (fun r => Steps ivar_ref Z_NO_FLUSH y0 r)
              (fun r G M => R1 r G M) (fun r r' G => R2 r r' G)
              (fun r wm P G WM Mwm Hh Hl Hb E1 =>
                 H_FASTW_of_pinv NI NO WN TOT0 HI HO HW W r wm P (WMIDm_WMID r wm WM) Mwm Hh Hl
                   (R3 r wm G WM Mwm Hh Hl Hb E1))
              y0 Hallr (fun r G => G) k rk SNr) as (M & vk & SNs & Pw & Dk).
  assert (Eym : Ends ivar_slow Z_NO_FLUSH ym) by (intros z; rewrite Eleave; discriminate).
  (* the slow state matched with the ref run's end is the slow run's end *)
  assert (Ek : Ends ivar_slow Z_NO_FLUSH vk /\ forall u, dispatch ivar_slow Z_NO_FLUSH vk <> ARun tt u).
  { destruct Hend as [(yf & Ed & _) | (rc & yf & Ed & _)].
    - pose proof (ref_end_same rk (ALeave yf) ltac:(intros u; discriminate) Ed) as Es.
      pose proof (LK_dispatch Z_NO_FLUSH rk vk Dk) as R. rewrite Es in R.
      destruct (dispatch ivar_slow Z_NO_FLUSH vk) as [[] u2 | u2 | rc u2] eqn:Ev; cbn in R; try contradiction.
      split; intros u Hu; try rewrite Ev in Hu; discriminate Hu.
    - pose proof (ref_end_same rk (ARet rc yf) ltac:(intros u; discriminate) Ed) as Es.
      pose proof (LK_dispatch Z_NO_FLUSH rk vk Dk) as R. rewrite Es in R.
      destruct (dispatch ivar_slow Z_NO_FLUSH vk) as [[] u2 | u2 | rc2 u2] eqn:Ev; cbn in R; try contradiction.
      split; intros u Hu; try rewrite Ev in Hu; discriminate Hu. }
  destruct Ek as (Evk & Nvk).
  pose proof (end_unique _ _ _ _ _ _ SN Eym (StepsN_Steps _ _ _ _ _ SNs) Evk) as Eyk.
  destruct (Steps_StepsN _ _ _ _ Sv) as (i & Si).
  destruct (Nat.lt_ge_cases i M) as [Lt|Ge]; [exact (Pw i v Lt Si)|].
  replace i with (M + (i - M))%nat in Si by lia.
  pose proof (StepsN_split _ _ _ _ _ _ SNs Si) as Sk.
  destruct (i - M)%nat as [|j] eqn:Ej.
  - rewrite (StepsN_0_invG _ _ _ _ Sk). split.
    + intros Mv. pose proof (EQD_mode _ _ _ Dk) as Mrk. rewrite <- Mrk in Mv.
      rewrite <- (DDm_match_off rk vk Dk Mv). exact (R1 rk (StepsN_Steps _ _ _ _ _ SNr) Mv).
    + intros _ u' Eu. exfalso. exact (Nvk u' Eu).
  - destruct (StepsN_S_firstG _ _ _ _ _ Sk) as (a & Ea & _). exfalso. exact (Nvk a Ea).
Qed.

(** BaseD at W, for a start handle at wbits WB, from RefW at every room. *)
Section BW.
  Context {ptr : Type}.
  Variable WB : Z.
  Hypothesis HWB : 0 < WB <= 15.
  Hypothesis T : TRAV.

  (** One room at a time (link 2 supplies RefW room by room). *)
  Theorem baseW1 : forall W (i : istate ptr) F x Rz, HStart WB i -> zsdecH i F x -> zlength F < 2 ^ 32 ->
    zlength x <= Rz < 2 ^ 32 -> RefW W (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i))) ->
    FutOK W Z_NO_FLUSH (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i))).
  Proof.
    intros W i F x Rz HS Hdec HF HRz HR1.
    destruct T as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15).
    destruct HS as (HU & HG & Hwb & Hzs & Hwh & Hws & Hmd & Hw).
    assert (HSI : SIz WB (ii_x i)) by exact (conj HU (conj HG Hwb)).
    pose proof (zlength_nonneg x) as Hx0.
    destruct (one_call_end WB T1 T2 T3 T4 T5 T6 T11 T15 (SIz WB) (fun s zc => SIz_entry WB s zc ltac:(lia))
                (SIz_chk WB) i (ii_s i) [] F x Rz Hdec HSI Hzs Hwh Hw HF HRz)
      as (n & ym & zf & SN & Eleave & Hdone & _).
    assert (Zc : zcall_ok (zcb F Rz 0 0 (ii_z i))).
    { unfold zcb. apply zcall_ok_mk; [apply Forall_mod256 | | | exact Hzs].
      - rewrite zlen_map. change (Z.to_nat 0) with O. rewrite skipn_O. exact HF.
      - clear - HRz Hx0. lia. }
    pose proof (SIz_entry WB (ii_x i) _ ltac:(lia) HSI Zc) as RI0.
    destruct RI0 as (PI0 & _).
    pose proof PI0 as ((HI0 & HO0) & _).
    assert (WN15 : arr_len (is_window (ii_x i)) <= 32768).
    { pose proof PI0 as (_ & LR & _). apply LRNGq_iff in LR. destruct LR as (_ & _ & _ & WI & _).
      unfold WINV in WI. destruct WI as (_ & Wb & _ & _).
      pose proof (pow_pos_le WB ltac:(lia)) as P15.
      unfold call_start, LOAD in Wb. cbn [w_s wset_r] in Wb.
      destruct (is_mode (ii_x i) =? TYPE); cbn [is_window is_wbits iset_mode] in Wb;
        destruct Wb as [Wb | Wb]; rewrite Wb; try lia; rewrite Hwb; lia. }
    pose proof (slow_locw W _ _ _ _ _ HI0 HO0 WN15 PI0 HR1 n ym zf SN Eleave) as LW.
    assert (Eym : Ends ivar_slow Z_NO_FLUSH ym) by (intros z; rewrite Eleave; discriminate).
    intros v Sv. split.
    - intros Hm. exact (proj1 (LW v Sv) Hm).
    - intros HL u' Hu'. destruct Hu' as [Eu | Eu].
      + assert (Su : Steps ivar_slow Z_NO_FLUSH (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i))) u')
          by exact (Steps_trans _ _ _ _ _ Sv (St_step _ _ _ _ _ Eu (St_refl _ _ _))).
        split.
        * intros Hb. pose proof (disp_bad Z_NO_FLUSH u' Hb) as DB.
          assert (Eu' : Ends ivar_slow Z_NO_FLUSH u') by (intros z; rewrite DB; discriminate).
          pose proof (end_unique _ _ _ _ _ _ SN Eym Su Eu') as Eyu.
          rewrite <- Eyu, Eleave in DB. injection DB as EZ. rewrite EZ in Hdone. cbn [w_s wset_r] in Hdone.
          rewrite <- Eyu in Hb. rewrite Hb in Hdone. discriminate Hdone.
        * intros Hlm. exact (proj2 (LW v Sv) HL u' Eu Hlm).
      + assert (Ev : Ends ivar_slow Z_NO_FLUSH v) by (intros z; rewrite Eu; discriminate).
        pose proof (end_unique _ _ _ _ _ _ SN Eym Sv Ev) as Eyv.
        rewrite <- Eyv in Eu. rewrite Eleave in Eu. injection Eu as Ez. rewrite <- Ez, Hdone.
        split; [discriminate | intros [X | X]; discriminate X].
  Qed.

  Theorem baseW : forall W (i : istate ptr) F x, HStart WB i -> zsdecH i F x -> zlength F < 2 ^ 32 ->
    (forall Rz, zlength x <= Rz < 2 ^ 32 -> RefW W (call_start (ii_x i) (zcb F Rz 0 0 (ii_z i)))) ->
    BaseD W i F x.
  Proof.
    intros W i F x HS Hdec HF HR Rz HRz. exact (baseW1 W i F x Rz HS Hdec HF HRz (HR Rz HRz)).
  Qed.
End BW.
