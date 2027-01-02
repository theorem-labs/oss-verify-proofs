(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenModeFrameAU GzipPrintfPreservationAU.
Local Open Scope Z_scope.

Lemma keep {rc:runConstT} F fb j W m mx :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) -> j=96 \/ j=100 ->
  Forall (GzipOpenModeFrameAU.writes F fb j) W -> munch W m mx -> wmono psegsAUS m mx ->
  KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU mx.
Proof.
  intros ok stack fake index classified stores mono.
  apply (GzipPrintfPreservationAU.outside_writes W m mx stores mono).
  pose proof (GzipPrintfPreservationAU.slot_bounds fb fake) as [slot shadow].
  pose proof ok as (_ & floor & space & _). pose proof (@ATOP_lo rc).
  assert (vm:AddrAUS.img_hi<=V_A F) by (unfold actx_okA in ok;tauto).
  assert (image:GzipPrintfPreservationAU.end_address<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (low:GzipPrintfPreservationAU.end_address<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  unfold GzipPrintfPreservationAU.end_address,ARM_STACK_A,SAU_DS_FRAME in *.
  clear stores. induction classified as [|[a b] rest region _ ih];[exact I|].
  split;[left|exact ih]. unfold GzipOpenModeFrameAU.writes in region. cbn [fst snd] in region. lia.
Qed.
