(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval RunConst Tac Walk Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA SASpFrame ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.

Tactic Notation "dbgB" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section FB50.
  Context {rc : runConstT}.

  Lemma fb_range50 : forall (F : actxA) (FB : Z),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    0 <= FB < 2^47 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.
  Proof.
    intros F FB AOK BK.
    destruct AOK as (A32 & ALO & ARS & ASP & AAB & _).
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in BK
      by (vm_compute; reflexivity).
    assert (K0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI) by (vm_compute; discriminate).
    assert (K1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS <= 2^47) by (vm_compute; discriminate).
    assert (R : 0 <= FB < 2^47).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, ARM_STACK_A in *.
      destruct BK as [[B1 B2]|[B1 B2]].
      - first [ lia | dbgB "FBRANGE_R1"; fail 1 ].
      - first [ (match type of B1 with ?k <= _ => assert (K2 : 0 <= k) by (vm_compute; discriminate) end; lia)
              | dbgB "FBRANGE_R2"; fail 1 ]. }
    split; [exact R|].
    unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8.
    first [ split; Z.div_mod_to_equations; lia | dbgB "FBRANGE_S"; fail 1 ].
  Qed.

   
  Lemma fb50_of_align : forall (F : actxA) (FB : Z),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    FB mod 64 = 0 ->
    0 <= FB < 2^47 /\ FB mod 8 = 0 /\ 0 <= shadow_of FB /\ shadow_of FB + 32 <= 2^64.
  Proof.
    intros F FB AOK BK A64. destruct (fb_range50 F FB AOK BK) as (R & S0 & S1).
    split; [exact R|]. split; [clear - A64; Z.div_mod_to_equations; lia|]. split; assumption.
  Qed.
End FB50.
