(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface ADslRanges.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require ArmStmtA SpineStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.Sp Require ExitA UnregA EkitPresA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require StdioFilesA RTlsA.
Import ListNotations.
Open Scope Z_scope.

Notation mem := (word -> option byte).

Section GlobShzTopA.
Context {rc : runConstT}.

Definition glob_shzTopA (m : mem) : Prop :=
  GlobShzA.glob_shz_tabA m /\ SpineStmtA.glob_shzS m
  /\ shw psegs m ArmStmtA.A_DSLC_LO (ArmStmtA.A_DSLC_HI - ArmStmtA.A_DSLC_LO).

Lemma gs_tabTopA : forall m, glob_shzTopA m -> GlobShzA.glob_shz_tabA m.
Proof. intros m (G & _ & _). exact G. Qed.

 
Lemma gs_spineTopA : forall m, glob_shzTopA m ->
  SpineStmtA.glob_shzS m /\ shw psegs m ArmStmtA.A_DSLC_LO (ArmStmtA.A_DSLC_HI - ArmStmtA.A_DSLC_LO).
Proof. intros m (_ & S & W). split; [exact S| exact W]. Qed.



Lemma sh_coverA : forall P n x, 0 <= P -> 0 < n ->
  shadow_of P <= x < shadow_of P + Z.of_nat (nshz P n) -> exists a, P <= a < P + n /\ shadow_of a = x.
Proof.
  intros P n x HP Hn Hx. unfold shadow_of, nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
  change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  destruct (Z.eq_dec x (P / 8 + SHB)) as [E|NE].
  - exists P. split; [lia|]. unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. lia.
  - exists (8 * (x - SHB)). unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. split; [|lia]. Z.div_mod_to_equations. lia.
Qed.

Section Agree.
Variables (CI : list (Z * Z)) (m m' : mem).
 
Hypothesis AG : forall a, ABase.in_ranges CI a ->
  m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
  /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None).

 
Lemma bytes_at_agreeA : forall P n bs, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  length bs = nshz P n -> bytes_at psegs m (shadow_of P) bs -> bytes_at psegs m' (shadow_of P) bs.
Proof.
  intros P n bs HP Hn HR HL (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|].
  intros i Hi. rewrite <- (B2 i Hi). unfold mrd.
  destruct (sh_coverA P n (shadow_of P + Z.of_nat i) HP Hn ltac:(rewrite <- HL; lia)) as (a & Ha & Ea).
  rewrite <- Ea. rewrite (proj1 (AG a (HR a Ha))). reflexivity.
Qed.

 
Lemma wr_at_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  wr_at psegs m (shadow_of P) (Z.of_nat (nshz P n)) -> wr_at psegs m' (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros P n HP Hn HR (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|].
  intros i Hi. destruct (sh_coverA P n (shadow_of P + i) HP Hn ltac:(lia)) as (a & Ha & Ea).
  rewrite <- Ea. apply (proj2 (AG a (HR a Ha))). rewrite Ea. exact (W2 i Hi).
Qed.

Lemma shz_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  shz psegs m P n -> shz psegs m' P n.
Proof.
  intros P n HP Hn HR (r & Hr & U). exists r. split; [exact Hr|]. unfold u8ro in *.
  apply (bytes_at_agreeA P n); [exact HP| exact Hn| exact HR| | exact U].
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  pose proof (nshz_pos P n HP Hn). lia.
Qed.

Lemma shz0_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  shz0 psegs m P n -> shz0 psegs m' P n.
Proof.
  intros P n HP Hn HR U. unfold shz0, u8ro in *.
  apply (bytes_at_agreeA P n); [exact HP| exact Hn| exact HR| apply repeat_length| exact U].
Qed.

Lemma shw_agreeA : forall P n, 0 <= P -> 0 < n -> (forall a, P <= a < P + n -> ABase.in_ranges CI a) ->
  shw psegs m P n -> shw psegs m' P n.
Proof. intros P n HP Hn HR W. unfold shw in *. exact (wr_at_agreeA P n HP Hn HR W). Qed.
End Agree.

 
Ltac in_drvA :=
  let a := fresh "a" in let Ha := fresh "Ha" in
  intros a Ha; unfold ADslRanges.drv_img_ranges;
  solve [repeat (apply EkitPresA.in_ranges_consA; cbn [fst snd]; first [left; lia| right])].

 
Lemma gs_frameTopA : forall AI, AMalloc_iface.aci AI = ADslRanges.drv_img_ranges -> forall (m m' : mem),
  glob_shzTopA m ->
  (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
     m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
     /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
  glob_shzTopA m'.
Proof.
  intros AI ACI m m' (G & S & W) AG. rewrite ACI in AG.
  destruct G as (F & W1 & W2 & W3).
  split; [split|split].
  - apply Forall_forall. intros g Ig. cbv beta.
    pose proof GlobShzA.asan_globals_whereA as WH. pose proof GlobShzA.asan_globals_rowsA as RW.
    rewrite Forall_forall in F, WH, RW.
    destruct (RW g Ig) as (R1 & R2 & R3 & R4).
    destruct (WH g Ig) as [(H1 & H2)|[(H1 & H2)|H3]]; [| |left; exact H3];
      (destruct (F g Ig) as [Rg|Hz]; [left; exact Rg| right];
       apply (shz_agreeA _ m m' AG); [lia| lia| in_drvA| exact Hz]).
  - split; [apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W1]|].
    split; [apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W2]|].
    apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W3].
  - unfold SpineStmtA.glob_shzS in *.
    destruct S as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12).
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RTlsA.RERRNO_A in *.
    repeat match goal with |- _ /\ _ => split end;
      first [ apply (shz_agreeA _ m m' AG); [lia| lia| in_drvA| assumption]
            | apply (shz0_agreeA _ m m' AG); [lia| lia| in_drvA| assumption] ].
  - unfold ArmStmtA.A_DSLC_LO, ArmStmtA.A_DSLC_HI in *.
    apply (shw_agreeA _ m m' AG); [lia| lia| in_drvA| exact W].
Qed.



Lemma ekit_presTopA : forall AI, AMalloc_iface.aci AI = ADslRanges.drv_img_ranges -> forall F W (m m' : mem),
  ArmStmtA.presFA AI F W m m' -> ABase.artcells m' -> glob_shzTopA m' ->
  ExitA.exit_kitA UnregA.UPRE_A m -> ExitA.exit_kitA UnregA.UPRE_A m'.
Proof.
  intros AI ACI F W m m' P _ G K. exact (EkitPresA.ekit_presA_inst AI F W m m' ACI P (gs_tabTopA m' G) K).
Qed.

End GlobShzTopA.
