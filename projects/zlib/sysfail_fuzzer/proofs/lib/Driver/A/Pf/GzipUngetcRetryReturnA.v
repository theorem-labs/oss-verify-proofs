(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Walk RunConst Cells Frame ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcFrameA GzUngetcCellsA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipUngetcSkipInvokeA GzSkipWalkA
  GzipUngetcNegativeA GzUngetcWalkA GzUngetcWalkSeekA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA.
Section Exit.
Context {rc:runConstT}.
Lemma reject Q R top lo p ch m low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  -1<=ch<0 -> 0<p -> 0<=top<2^64 -> mem_inv psegsAS m -> stk psegsAS m lo (top + -192) ->
  nrl_geoA 192 top lo -> nrl_fpA R 192 top -> gz_blkA m p -> gz_fpA R p -> rw_cells psegsAS m (p+112) [C8(wz 0)] ->
  rw_cells psegsAS m (top + -192) (GzUngetcWalkA.gzua_frame0 low ra x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11) ->
  (forall b1 b2,evtF psegsAS R Q (MS (mkR ra (wz top) gp tp t0 t1 t2 x0 x1 (wz(-1)) b1 b2 a3 a4 a5 a6 a7
    x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 t3 t4 t5 (wz ch)) fr (ret_pc ra) fc None m (seg_rom psegsAS))) ->
  evtF psegsAS R Q (MS (mkR link (wz(top + -192)) gp tp t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz GZUA_SEEKT) fc None m (seg_rom psegsAS)).
Proof.
  intros range ptr width valid below geo foot block area skip saved finish.
  eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=0);[exact ptr|lia|exact valid|exact (proj1 foot)|exact block|exact area|exact skip| |intros;lia].
  intros _. eapply GzUngetcWalkSeekA.gzua_noseek with (c:=ch);[lia|intros;lia|].
  intros _. eapply GzipUngetcNegativeA.rejected;[exact width|exact valid|exact below|exact geo|exact foot|exact saved|intros _;apply finish].
Qed.
Lemma buffered Q R top p ch m link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc :
  0<=ch<2^31 -> 0<p -> mem_inv psegsAS m -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
  gz_blkA m p -> gz_fpA R p -> rw_cells psegsAS m (p+112) [C8(wz 0)] ->
  evtF psegsAS R Q (MS (mkR link (wz(top + -192)) gp tp t0 t1 t2 (wz ch) (wz p) (wz 0) a1 a2 a3 a4 a5 a6 a7
    (wz SHB) s3 (wz(p+112)) s5 s6 s7 s8 (wz(Z.shiftr p 3+SHB+14)) s10 s11 t3 t4 t5 (wz ch))
    fr (wz GZUA_MAIN) fc None m (seg_rom psegsAS)) ->
  evtF psegsAS R Q (MS (mkR link (wz(top + -192)) gp tp t0 t1 t2 (wz ch) (wz p) a0 a1 a2 a3 a4 a5 a6 a7
    (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz GZUA_SEEKT) fc None m (seg_rom psegsAS)).
Proof.
  intros range ptr valid footprint block area skip finish.
  eapply GzUngetcWalkSeekA.gzua_seekt with (sk:=0);[exact ptr|lia|exact valid|exact footprint|exact block|exact area|exact skip| |intros;lia].
  intros _. eapply GzUngetcWalkSeekA.gzua_noseek with (c:=ch);[lia|intros _;exact finish|intros;lia].
Qed.
End Exit.
