(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzRunS SysState GzWriteRun GzWrite_m GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintfRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS GzPutDinvS GzPrintfArmS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW DinvKeepS DinvKeepZ DinvKeepH.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma ad_step_48 : GzPrintfRun.gzprintf_run_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d)
    (@GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps).
Proof.
  intros HRUN d0 s (D0 & R0 & HPRE).
  pose proof (proj1 (proj2 HPRE)) as O0. pose proof (DPRE_sys d0 HPRE) as SW0.
  enough (H : dT (fun d => d = d0) (@GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps) (fun _ d => dinv d))
    by exact (H d0 s eq_refl).
  pose proof (WK_start d0 D0 O0 R0) as WK0.
  unfold GzPrintfArmS.op_gz_printf, DslPrimD.ret, znote, GzPrintfArmS.gz_of.
  eapply (stepWK _ _ 0 0 d0 d0 _ _ WK0 ltac:(lia) (hgetok_J K_GZ) (KB_hget K_GZ)). intros w d1 Hw WK1.
  eapply (stepWK _ _ 0 (0 + 0) d0 d1 _ _ WK1 ltac:(lia) (choice_J 9) (KB_choice 9)). intros fmt d2 _ WK2.
  eapply (stepWK _ _ 0 (0 + 0 + 0) d0 d2 _ _ WK2 ltac:(lia) u32_J KB_u32). intros a d3 _ WK3.
  eapply (stepWK _ _ 0 (0 + 0 + 0 + 0) d0 d3 _ _ WK3 ltac:(lia) (GzPutDinvS.cstr_bytes_J 255) (KB_cstr 255)). intros so d4 Hso WK4.
  eapply (stepWK _ _ 0 (0 + 0 + 0 + 0 + 0) d0 d4 _ _ WK4 ltac:(lia) u16_J KB_u16). intros wv d5 _ WK5.
  destruct w as [[slot e]|]; cbv beta iota; [| destruct so; apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK5)))].
  destruct (Hw slot e eq_refl) as (HN & _ & HOK).
  destruct (h_p e) as [[bs|bs|z ds|z st|g|fd]|] eqn:HP; cbv beta iota;
    try (destruct so; apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK5)))).
  destruct so as [cs|]; cbv beta iota zeta; [| apply dT_ret; intros d ->; exact (proj1 (proj1 (proj1 WK5)))].
  pose proof (HRUN g fmt a (GzPutArmsS.cstr_before_nul cs)
                (if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv)
                (GzPutDinvS.wok_of_ok g (HOK g eq_refl)) (GzPutDinvS.cstr_bytes cs (Hso cs eq_refl))) as RUN.
  assert (LOG : gzlogD 16 ZHooksD.G0 (fun hk => GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt fmt)
                  (GzPrintfArmS.pf_args fmt a (GzPutArmsS.cstr_before_nul cs)
                     (if GzPrintfArmS.ASTR_MAX <? wv then GzPrintfArmS.ASTR_MAX else wv))))
    by exact (gzlogD_of_events 16 ZHooksD.G0 _ _ _ ltac:(lia) (gzrunE_of_runS _ _ _ _ _ _ RUN)).
  eapply (zliftSW 16 ZHooksD.G0); [exact (proj1 WK5)| exact (WK_sys _ _ _ WK5 SW0)| lia| unfold ARM_TICKS_MAX; lia| exact LOG|].
  intros [r g'] d6 W6. cbv beta iota. apply TJ_of_W in W6.
  change (@GzPrintfArmS.gz_hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)) with (@hstore PState bptr slot K_GZ (ZO_gz g') (h_n e)).
  eapply hstoreT; [exact W6| unfold K_GZ; lia| exact HN| unfold hbytes_ok; cbn [h_p]; intros bs0 [E0|E0]; discriminate E0|].
  intros d7 T7. cbv beta.
  eapply noteT; [exact T7| unfold ARM_TICKS_MAX; lia|]. intros d8 T8. cbv beta.
  exact (retT _ _ _ _ T8).
Qed.
