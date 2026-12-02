(* U twin of              (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bS2n — S2 for sessions with a flush per call, every flush but Z_FINISH (pc-inflate,           ;
             I4b)

    R2W/UB.R2W.ZS2n.S2_finalW for ZL2/I4bRun's [zrun ivar_slow] over [ziopF]: from the same premises (TRAV at Z_NO_FLUSH,
    leave_ui_stmt), every session from a start handle whose calls pass Z_NO_FLUSH, Z_SYNC_FLUSH, Z_BLOCK or Z_TREES
    answers OK / BUF_ERROR / STREAM_END, writes a prefix of x, and answers STREAM_END only with all of x written and
    all of F consumed. The leave facts of a call's last trip at its own flush are ZL2/I4bTrav's (proved at every
    flush), ZL2/I4bExitF's and ZL2/UB.ZL2.I4bS2l.SIz_leaveF. NEW. *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bTrav.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bExitF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I4bS2l.
Import ListNotations.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition S2W_stmtF {ptr : Type} (D WB : Z) : Prop :=
  forall (i : istate ptr) (F x : list Z) (ops : list (@ziopF ptr)) (i' : istate ptr) (u codes outs : list Z),
    HStart WB i -> zsdecH i F x -> BaseD D i F x ->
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

Theorem S2_finalWF : forall D WB, 0 < WB <= 15 -> D <= 2 ^ WB -> TRAV -> leave_ui_stmt ->
  forall ptr : Type, (S2W_stmtF (ptr := ptr)) D WB.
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
  exact ((S2_genF (ptr := ptr)) D WB HWB HDW T1 T2 T3 T4 T5 T6 (T7 D) K T11 T14 T15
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

End RtBudS.
