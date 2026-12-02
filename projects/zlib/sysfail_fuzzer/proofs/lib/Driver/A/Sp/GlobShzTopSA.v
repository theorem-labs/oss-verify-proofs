(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA.
Import ListNotations.
Open Scope Z_scope.

 
Lemma gs_tabTopSA : forall m, ArmStmtSA.glob_shzSA m -> GlobShzA.glob_shz_tabA m.
Proof. intros m (G & _ & _). exact G. Qed.

Lemma gs_spineTopSA : forall m, ArmStmtSA.glob_shzSA m ->
  ArmStmtSA.glob_stat_shzSA m
  /\ shw psegsAS m ArmStmtSA.A_DSLC_LO (ArmStmtSA.A_DSLC_HI - ArmStmtSA.A_DSLC_LO).
Proof. intros m (_ & S & W). split; [exact S| exact W]. Qed.



Lemma sh_coverSA : forall P n x, 0 <= P -> 0 < n ->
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
Variables (Pr : Z -> Prop) (m m' : word -> option byte).
 
Hypothesis AG : DrvAgree.magree psegsAS Pr m m'.
Hypothesis SH : forall y, 0 <= y < 2 ^ 47 -> Pr (shadow_of y).

 
Lemma bytes_at_agreeSA : forall P n bs, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  length bs = nshz P n -> bytes_at psegsAS m (shadow_of P) bs -> bytes_at psegsAS m' (shadow_of P) bs.
Proof.
  intros P n bs HP Hn HT HL B.
  apply (DrvAgree.bytes_at_magree psegsAS Pr m m' (shadow_of P) bs AG B).
  intros a Ha. rewrite HL in Ha.
  destruct (sh_coverSA P n a HP Hn Ha) as (a0 & Ha0 & Ea). rewrite <- Ea. apply SH. lia.
Qed.

 
Lemma wr_at_agreeSA : forall P n, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  wr_at psegsAS m (shadow_of P) (Z.of_nat (nshz P n)) -> wr_at psegsAS m' (shadow_of P) (Z.of_nat (nshz P n)).
Proof.
  intros P n HP Hn HT W.
  apply (DrvAgree.wr_at_magree psegsAS Pr m m' (shadow_of P) (Z.of_nat (nshz P n)) AG W).
  intros a Ha. destruct (sh_coverSA P n a HP Hn Ha) as (a0 & Ha0 & Ea). rewrite <- Ea. apply SH. lia.
Qed.

Lemma shz_agreeSA : forall P n, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  shz psegsAS m P n -> shz psegsAS m' P n.
Proof.
  intros P n HP Hn HT (r & Hr & U). exists r. split; [exact Hr|]. unfold u8ro in *.
  apply (bytes_at_agreeSA P n); [exact HP| exact Hn| exact HT| | exact U].
  unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
  pose proof (nshz_pos P n HP Hn). lia.
Qed.

Lemma shz0_agreeSA : forall P n, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  shz0 psegsAS m P n -> shz0 psegsAS m' P n.
Proof.
  intros P n HP Hn HT U. unfold shz0, u8ro in *.
  apply (bytes_at_agreeSA P n); [exact HP| exact Hn| exact HT| apply repeat_length| exact U].
Qed.

Lemma shw_agreeSA : forall P n, 0 <= P -> 0 < n -> P + n <= 2 ^ 47 ->
  shw psegsAS m P n -> shw psegsAS m' P n.
Proof. intros P n HP Hn HT W. unfold shw in *. exact (wr_at_agreeSA P n HP Hn HT W). Qed.
End Agree.

 
Lemma glob_shzSA_magree : forall (Pr : Z -> Prop) (m m' : word -> option byte),
  DrvAgree.magree psegsAS Pr m m' ->
  (forall a, (exists y, 0 <= y < 2 ^ 47 /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad y) -> Pr a) ->
  ArmStmtSA.glob_shzSA m -> ArmStmtSA.glob_shzSA m'.
Proof.
  intros Pr m m' AG SD (G & S & W).
  assert (SH : forall y, 0 <= y < 2 ^ 47 -> Pr (shadow_of y)).
  { intros y Hy. apply SD. exists y. split; [exact Hy|].
    unfold shadow_of, AsanEmbed.shad, SHB, AsanEmbed.ASHOFF. lia. }
  destruct G as (F & W1 & W2 & W3).
  split; [split|split].
  - apply Forall_forall. intros g Ig. cbv beta.
    pose proof GlobShzA.asan_globals_rowsA as RW. rewrite Forall_forall in F, RW.
    destruct (RW g Ig) as (R1 & R2 & R3 & R4).
    destruct (F g Ig) as [Rg|Hz]; [left; exact Rg| right].
    apply (shz_agreeSA Pr m m' AG SH); [lia| lia| lia| exact Hz].
  - split; [apply (shw_agreeSA Pr m m' AG SH); [lia| lia| lia| exact W1]|].
    split; [apply (shw_agreeSA Pr m m' AG SH); [lia| lia| lia| exact W2]|].
    apply (shw_agreeSA Pr m m' AG SH); [lia| lia| lia| exact W3].
  - unfold ArmStmtSA.glob_stat_shzSA in *.
    destruct S as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & S12 & S13 & strerror_table).
    unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RTlsA.RERRNO_A,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.PLAN_TAB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.SYS_END in *.
    repeat match goal with |- _ /\ _ => split end;
      first [ apply (shz_agreeSA Pr m m' AG SH); [lia| lia| lia| assumption]
            | apply (shz0_agreeSA Pr m m' AG SH); [lia| lia| lia| assumption] ].
  - unfold ArmStmtSA.A_DSLC_LO, ArmStmtSA.A_DSLC_HI in *.
    apply (shw_agreeSA Pr m m' AG SH); [lia| lia| lia| exact W].
Qed.
