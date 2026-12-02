(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.Z1fS2n31 — route (B)'s S2 at every format, instantiated (pc-inflate,           ;       , Z1 at zlib / raw /
      auto handles, step 2). NEW.

    ZL2/I4bS2n31.S2_finalWF31 instantiates ZL2/UB.ZL2.I4bS2l31.S2_genF31 with TRAV (       's trip facts under the gzip-only
    GZ) and SIz. [S2_finalWFz31] instantiates ZL2/UB.ZL2.Z1fS2l31.S2_genF31 with the format-free facts instead:
    FMT_dispatch (ZL2/Z1fTravG), PHz_dispatch (ZL2/Z1fTravP), PHC_dispatchFl, PREz_of_pinv and QHz_of_pinv
    (ZL2/Z1fBridge), KEEP_dispatch_nz (ZL2/I4bTrav, no GZ), the exit without the dictionary premises
    (ZL2/Z1fExitF) and SIzF (ZL2/Z1fSess). From TRAV it keeps only the format-free facts: WIN, OF, RET, more, RETRET.
    [HStartF] is UB.R2W.ZS2n.HStart with FMTs and LWs for GZs. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import HarnessFacts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.HarnessFactsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.GzI.IRealSU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZHistDisp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2d.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2iH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2m.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2W Require Import ZS2Defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZWinD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZS2n.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZMore.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHist.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZHistHC.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRestart6.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZS2e.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.R2 Require Import ZS2Defs5.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bRun.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l31.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fExitF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import Z1fFmtDefs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fTravP.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fSess.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fDispH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fRestart.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.Z1fS2l31.
Import ListNotations.
Local Open Scope Z_scope.

(** UB.R2W.ZS2n.HStart at every format. *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition HStartF {ptr : Type} (WB : Z) (i : istate ptr) : Prop :=
  UI (ii_x i) /\ FMTs (ii_x i) /\ LWs (ii_x i) /\ is_wbits (ii_x i) = WB /\ zsok (ii_z i) /\ is_whave (ii_x i) = 0
  /\ is_wsize (ii_x i) = 0 /\ is_mode (ii_x i) = HEAD /\ ii_w i = None.

Definition S2W_stmtFz31 {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (i' : istate ptr) (u codes outs : list Z),
    HStartF WB i -> zsdecH i F x -> BaseD31 D i F x -> zlength x < 2 ^ 31 ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) ops ->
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
  forall ptr : Type, (S2W_stmtFz31 (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15) LEAVE ptr.
  intros i F x ops i' u codes outs HS Hdec HB0 Hx31 HFr HF Hfed Hao Hbnd Hal Hfl Erun.
  destruct HS as (HU & HG & HL & Hwb & Hzs & Hwh & Hws & Hmd & Hw).
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (UB.ZL2.I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  assert (HKa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
                  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1)
    by (intros fl w _ E w1 Ed; exact (proj2 (UB.ZL2.I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed)).
  assert (HGa : forall fl w, FMT w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> FMT w1)
    by (intros fl w G w1 E; exact (proj2 (FMT_dispatch fl w G) w1 E)).
  exact ((S2_genF31 (ptr := ptr)) D WB HWB HDW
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
           (fun fl w w1 E => proj2 (UB.ZL2.I4bTrav.WIN_dispatch fl w) w1 E)
           (fun fl w h l n w1 E => proj2 (UB.ZL2.I4bTrav.OF_dispatch fl w h l n) w1 E)
           HKa
           (fun fl => UB.ZL2.Z1fExitF.pinv_partner_TF fl)
           (fun fl => UB.ZL2.Z1fExitF.exit_TF fl D)
           (fun fl => UB.ZL2.I4bTrav.RET_dispatch_T fl)
           (SIzF WB) (fun s zc => SIzF_entry WB s zc ltac:(lia))
           (fun fl => SIzF_leaveF WB fl LEAVE
                        (fun w E w1 Ed => proj2 (UB.ZL2.I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed))
           (SIzF_chk WB)
           i (ii_s i) [] F x ops i' u codes outs Hdec (conj HU (conj HG (conj HL Hwb))) Hzs Hwh Hws Hmd Hw HB0 Hx31
           HFr HF Hfed Hao Hbnd Hal Hfl Erun).
Qed.

(** P6a (pc-inflate           ): S2W_stmtFz31 at every session size: the base at every room below 2^64 (the body of
    R2W/ZS2n's BaseD), no |x| < 2^31, each output room below 2^64. *)
Definition S2W_stmtFz64 {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (i' : istate ptr) (u codes outs : list Z),
    HStartF WB i -> zsdecH i F x -> BaseD D i F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < rt_bud ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 64) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => zf_fl o <> Z_FINISH) ops ->
    zrun ivar_slow i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).

Theorem S2_finalWFz64 : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall ptr : Type, (S2W_stmtFz64 (ptr := ptr)) D WB.
Proof.
  intros D WB HWB HDW (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15) LEAVE ptr.
  intros i F x ops i' u codes outs HS Hdec HB0 HFr HF Hfed Hao Hbnd Hal Hfl Erun.
  destruct HS as (HU & HG & HL & Hwb & Hzs & Hwh & Hws & Hmd & Hw).
  assert (Wnz : forall w, is_wbits (w_s w) = WB -> is_wbits (w_s w) <> 0) by (intros w E; rewrite E; lia).
  assert (K : forall w, FMT w -> is_wbits (w_s w) = WB ->
                (forall w1, dispatch ivar_slow NF w = ARun tt w1 -> KEEP w w1)
                /\ (forall w1, dispatch ivar_slow NF w = ALeave w1 -> KEEP w w1))
    by (intros w _ E; exact (UB.ZL2.I4bTrav.KEEP_dispatch_nz Z_NO_FLUSH w (Wnz w E))).
  assert (HKa : forall fl w, FMT w -> is_wbits (w_s w) = WB ->
                  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1)
    by (intros fl w _ E w1 Ed; exact (proj2 (UB.ZL2.I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed)).
  assert (HGa : forall fl w, FMT w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> FMT w1)
    by (intros fl w G w1 E; exact (proj2 (FMT_dispatch fl w G) w1 E)).
  exact ((S2_genF64 (ptr := ptr)) D WB HWB HDW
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
           (fun fl w w1 E => proj2 (UB.ZL2.I4bTrav.WIN_dispatch fl w) w1 E)
           (fun fl w h l n w1 E => proj2 (UB.ZL2.I4bTrav.OF_dispatch fl w h l n) w1 E)
           HKa
           (fun fl => UB.ZL2.Z1fExitF.pinv_partner_TF fl)
           (fun fl => UB.ZL2.Z1fExitF.exit_TF fl D)
           (fun fl => UB.ZL2.I4bTrav.RET_dispatch_T fl)
           (SIzF WB) (fun s zc => SIzF_entry WB s zc ltac:(lia))
           (fun fl => SIzF_leaveF WB fl LEAVE
                        (fun w E w1 Ed => proj2 (UB.ZL2.I4bTrav.KEEP_dispatch_nz fl w (Wnz w E)) w1 Ed))
           (SIzF_chk WB)
           i (ii_s i) [] F x ops i' u codes outs Hdec (conj HU (conj HG (conj HL Hwb))) Hzs Hwh Hws Hmd Hw HB0
           HFr HF Hfed Hao Hbnd Hal Hfl Erun).
Qed.

End RtBudS.
