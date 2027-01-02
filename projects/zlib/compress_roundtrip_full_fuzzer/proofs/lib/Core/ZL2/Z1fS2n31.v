(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z1fS2n31 — route (B)'s S2 at every format, instantiated (pc-inflate,           ;       , Z1 at zlib / raw /
      auto handles, step 2). NEW.

    ZL2/I4bS2n31.S2_finalWF31 instantiates ZL2/I4bS2l31.S2_genF31 with TRAV (       's trip facts under the gzip-only
    GZ) and SIz. [S2_finalWFz31] instantiates ZL2/Z1fS2l31.S2_genF31 with the format-free facts instead:
    FMT_dispatch (ZL2/Z1fTravG), PHz_dispatch (ZL2/Z1fTravP), PHC_dispatchFl, PREz_of_pinv and QHz_of_pinv
    (ZL2/Z1fBridge), KEEP_dispatch_nz (ZL2/I4bTrav, no GZ), the exit without the dictionary premises
    (ZL2/Z1fExitF) and SIzF (ZL2/Z1fSess). From TRAV it keeps only the format-free facts: WIN, OF, RET, more, RETRET.
    [HStartF] is ZS2n.HStart with FMTs and LWs for GZs. *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateArms
  ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.InflateGarbBase Core.ZlibSpec.zmodel.InflateGarb
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvKit Core.ZlibSpec.zmodel.InflateInvLoop
  Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2W.ZHistDisp Core.R2W.ZS2d
  Core.R2W.ZS2iH Core.R2W.ZS2m Core.R2W.ZS2Defs Core.R2W.ZWinD Core.R2W.ZTW Core.R2W.ZS2n.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.R2.ZSem Core.R2.ZMore Core.R2.ZHist
  Core.R2.ZHistHC Core.R2.ZRestart6 Core.R2.ZRun Core.R2.ZS2e Core.R2.ZS2Defs2 Core.R2.ZS2Defs3 Core.R2.ZS2Defs4
  Core.R2.ZS2Defs5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I4bRun Core.ZL2.I4bS2l
  Core.ZL2.I4bS2l31.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I4bTrav Core.ZL2.Z1fExitF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z1fFmtDefs Core.ZL2.Z1fTravG
  Core.ZL2.Z1fTravP Core.ZL2.Z1fSess Core.ZL2.Z1fDispH Core.ZL2.Z1fBridge Core.ZL2.Z1fRestart Core.ZL2.Z1fS2l31.
Import ListNotations.
Local Open Scope Z_scope.

(** ZS2n.HStart at every format. *)
Definition HStartF {ptr : Type} (WB : Z) (i : istate ptr) : Prop :=
  UI (ii_x i) /\ FMTs (ii_x i) /\ LWs (ii_x i) /\ is_wbits (ii_x i) = WB /\ zsok (ii_z i) /\ is_whave (ii_x i) = 0
  /\ is_wsize (ii_x i) = 0 /\ is_mode (ii_x i) = HEAD /\ ii_w i = None.

Definition S2W_stmtFz31 {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (i' : istate ptr) (u codes outs : list Z),
    HStartF WB i -> zsdecH i F x -> BaseD31 D i F x -> zlength x < 2 ^ 31 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 31) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => zf_fl o <> Z_FINISH) ops ->
    zrun ivar_slow i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).

(** R2W/ZBridge.QH_of_pinv_T's form: the ranges from pinv. *)
Lemma QHz_of_pinv_T : forall D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u,
  pinv NIy NOy WNy TOTy y -> pinv NIu NOu WNu TOTu u -> RelH a b y u -> JR D a b y u -> PHC y -> FMT y -> FMT u ->
  MOK D u -> is_mode (w_s y) <> LENGTH -> QHz D a b y u.
Proof.
  intros D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u Py Pu R J C _ Gu MK ML.
  pose proof Py as ((Ry1 & Ry2) & _). pose proof Pu as ((Ru1 & Ru2) & _).
  exact (QHz_of_pinv D NIy NOy WNy TOTy NIu NOu WNu TOTu a b y u Ry2 Ru2 Ry1 Ru1 Py Pu R J C Gu MK ML).
Qed.

Theorem S2_finalWFz31 : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall ptr : Type, @S2W_stmtFz31 ptr D WB.
Proof.
  intros D WB HWB HDW (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15) LEAVE ptr.
  intros i F x ops i' u codes outs HS Hdec HB0 Hx31 HFr HF Hfed Hao Hbnd Hal Hfl Erun.
  destruct HS as (HU & HG & HL & Hwb & Hzs & Hwh & Hws & Hmd & Hw).
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  assert (HKa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
                  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1)
    by (intros fl w _ E w1 Ed; exact (proj2 (I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed)).
  assert (HGa : forall fl w, FMT w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> FMT w1)
    by (intros fl w G w1 E; exact (proj2 (FMT_dispatch fl w G) w1 E)).
  exact (@S2_genF31 ptr D WB HWB HDW
           (FMT_dispatch Z_NO_FLUSH)
           (fun w _ P => PHz_dispatch Z_NO_FLUSH w P)
           (fun NI NO WN TOT0 w PI _ C => PHC_dispatchFl Z_NO_FLUSH NI NO WN TOT0 w PI C)
           T4 T5
           (fun NI NO WN TOT0 w HNO HNI PI _ => PREz_of_pinv NI NO WN TOT0 w HNO HNI PI)
           (QHz_of_pinv_T D)
           K T11 T14 T15
           HGa
           (fun fl w _ P w1 E => proj2 (PHz_dispatch fl w P) w1 E)
           (fun fl NI NO WN TOT0 w PI _ C w1 E => proj2 (PHC_dispatchFl fl NI NO WN TOT0 w PI C) w1 E)
           (fun fl w w1 E => proj2 (I4bTrav.WIN_dispatch fl w) w1 E)
           (fun fl w h l n w1 E => proj2 (I4bTrav.OF_dispatch fl w h l n) w1 E)
           HKa
           (fun fl => Z1fExitF.pinv_partner_TF fl)
           (fun fl => Z1fExitF.exit_TF fl D)
           (fun fl => I4bTrav.RET_dispatch_T fl)
           (SIzF WB) (fun s zc => SIzF_entry WB s zc ltac:(lia))
           (fun fl => SIzF_leaveF WB fl LEAVE
                        (fun w E w1 Ed => proj2 (I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed))
           (SIzF_chk WB)
           i (ii_s i) [] F x ops i' u codes outs Hdec (conj HU (conj HG (conj HL Hwb))) Hzs Hwh Hws Hmd Hw HB0 Hx31
           HFr HF Hfed Hao Hbnd Hal Hfl Erun).
Qed.
