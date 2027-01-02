(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.I4bS2n — S2 for sessions with a flush per call, every flush but Z_FINISH (pc-inflate,           ;
             I4b)

    R2W/ZS2n.S2_finalW for ZL2/I4bRun's [zrun ivar_slow] over [ziopF]: from the same premises (TRAV at Z_NO_FLUSH,
    leave_ui_stmt), every session from a start handle whose calls pass Z_NO_FLUSH, Z_SYNC_FLUSH, Z_BLOCK or Z_TREES
    answers OK / BUF_ERROR / STREAM_END, writes a prefix of x, and answers STREAM_END only with all of x written and
    all of F consumed. The leave facts of a call's last trip at its own flush are ZL2/I4bTrav's (proved at every
    flush), ZL2/I4bExitF's and ZL2/I4bS2l.SIz_leaveF. NEW. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.I4bRun Core.ZL2.I4bTrav
  Core.ZL2.I4bExitF Core.ZL2.I4bS2l.
Import ListNotations.
Local Open Scope Z_scope.

Definition S2W_stmtF {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (i' : istate ptr) (u codes outs : list Z),
    HStart WB i -> zsdecH i F x -> BaseD D i F x ->
    Forall (fun b => 0 <= b < 256) F -> zlength F < 2 ^ 32 ->
    (exists rest, zfed ops ++ rest = F) ->
    Forall (fun o => 0 < zf_ao o < 2 ^ 32) ops ->
    Forall (fun o => zlength x + zf_ao o < 2 ^ 32) ops ->
    Forall (fun o => zf_alloc o <> None) ops ->
    Forall (fun o => zf_fl o <> Z_FINISH) ops ->
    zrun ivar_slow i [] ops = (i', u, codes, outs) ->
    Forall (fun c => c = Z_OK \/ c = Z_BUF_ERROR \/ c = Z_STREAM_END) codes
    /\ (exists y, outs ++ y = x)
    /\ (In Z_STREAM_END codes -> outs = x /\ u = [] /\ zfed ops = F).

Theorem S2_finalWF : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall ptr : Type, @S2W_stmtF ptr D WB.
Proof.
  intros D WB HWB HDW (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13 & T14 & T15) LEAVE ptr.
  intros i F x ops i' u codes outs HS Hdec HB0 HFr HF Hfed Hao Hbnd Hal Hfl Erun.
  destruct HS as (HU & HG & Hwb & Hzs & Hwh & Hws & Hmd & Hw).
  pose proof (KEEP_at T10 WB ltac:(lia)) as K.
  assert (HKa : forall fl w, GZ w -> is_wbits (w_s w) = WB ->
                  forall w1, dispatch ivar_slow fl w = ALeave w1 -> KEEP w w1)
    by (intros fl w G Hw' w1 E; exact (proj2 (KEEP_dispatch_WB fl WB ltac:(lia) w G Hw') w1 E)).
  assert (HGa : forall fl w, GZ w -> forall w1, dispatch ivar_slow fl w = ALeave w1 -> GZ w1)
    by (intros fl w G w1 E; exact (proj2 (GZ_dispatch fl w G) w1 E)).
  exact (@S2_genF ptr D WB HWB HDW T1 T2 T3 T4 T5 T6 (T7 D) K T11 T14 T15
           HGa
           (fun fl w G P w1 E => proj2 (PH_dispatch fl w G P) w1 E)
           (fun fl NI NO WN TOT0 w PI G C w1 E => proj2 (PHC_dispatch fl NI NO WN TOT0 w PI G C) w1 E)
           (fun fl w w1 E => proj2 (WIN_dispatch fl w) w1 E)
           (fun fl w h l n w1 E => proj2 (OF_dispatch fl w h l n) w1 E)
           HKa
           (fun fl => pinv_partner_TF fl)
           (fun fl => exit_TF fl D)
           (fun fl => RET_dispatch_T fl)
           (SIz WB) (fun s zc => SIz_entry WB s zc ltac:(lia))
           (fun fl => SIz_leaveF WB fl LEAVE (HGa fl) (HKa fl)) (SIz_chk WB)
           i (ii_s i) [] F x ops i' u codes outs Hdec (conj HU (conj HG Hwb)) Hzs Hwh Hws Hmd Hw HB0
           HFr HF Hfed Hao Hbnd Hal Hfl Erun).
Qed.
