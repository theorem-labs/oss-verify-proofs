(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA ArmStmtSAU ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ADslRanges AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU EkitPresAS.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation CIL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AciLocaleSAU.drv_img_rangesL.

 
Definition covb (R : list (Z * Z)) (lo hi : Z) : bool :=
  existsb (fun iv => (fst iv <=? lo) && (hi <=? snd iv)) R.

Lemma covb_ok : forall R lo hi, covb R lo hi = true -> exists iv, In iv R /\ fst iv <= lo /\ hi <= snd iv.
Proof.
  intros R lo hi H. unfold covb in H. apply existsb_exists in H as (iv & I & E).
  apply andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2.
  exists iv. split; [exact I|]. split; [exact E1| exact E2].
Qed.

Lemma covb_in_ranges : forall R a lo hi, lo <= a < hi -> covb R lo hi = true -> ABase.in_ranges R a.
Proof.
  intros R a lo hi Ha H. destruct (covb_ok R lo hi H) as (iv & I & L & U).
  exists iv. split; [exact I|]. lia.
Qed.

Section AgreeL.
  Variables (Pr : Z -> Prop) (m m' : word -> option byte).
   
  Hypothesis AG : DrvAgree.magree psegsAUS Pr m m'.
  Hypothesis SHL : forall y, ABase.in_ranges CIL y -> Pr (shadow_of y).

  Lemma bytes_at_agreeL : forall P n bs, 0 <= P -> 0 < n -> covb CIL P (P + n) = true ->
    length bs = nshz P n -> bytes_at psegsAUS m (shadow_of P) bs -> bytes_at psegsAUS m' (shadow_of P) bs.
  Proof.
    intros P n bs HP Hn C HL B.
    apply (DrvAgree.bytes_at_magree psegsAUS Pr m m' (shadow_of P) bs AG B).
    intros a Ha. rewrite HL in Ha.
    destruct (GlobShzTopSAU.sh_coverSAU P n a HP Hn Ha) as (a0 & Ha0 & Ea). rewrite <- Ea. apply SHL.
    exact (covb_in_ranges CIL a0 P (P + n) Ha0 C).
  Qed.

  Lemma wr_at_agreeL : forall P n, 0 <= P -> 0 < n -> covb CIL P (P + n) = true ->
    wr_at psegsAUS m (shadow_of P) (Z.of_nat (nshz P n)) -> wr_at psegsAUS m' (shadow_of P) (Z.of_nat (nshz P n)).
  Proof.
    intros P n HP Hn C W.
    apply (DrvAgree.wr_at_magree psegsAUS Pr m m' (shadow_of P) (Z.of_nat (nshz P n)) AG W).
    intros a Ha. destruct (GlobShzTopSAU.sh_coverSAU P n a HP Hn Ha) as (a0 & Ha0 & Ea). rewrite <- Ea. apply SHL.
    exact (covb_in_ranges CIL a0 P (P + n) Ha0 C).
  Qed.

  Lemma shz_agreeL : forall P n, 0 <= P -> 0 < n -> covb CIL P (P + n) = true ->
    shz psegsAUS m P n -> shz psegsAUS m' P n.
  Proof.
    intros P n HP Hn C (r & Hr & U). exists r. split; [exact Hr|]. unfold u8ro in *.
    apply (bytes_at_agreeL P n); [exact HP| exact Hn| exact C| | exact U].
    unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
    pose proof (nshz_pos P n HP Hn). lia.
  Qed.

  Lemma shz0_agreeL : forall P n, 0 <= P -> 0 < n -> covb CIL P (P + n) = true ->
    shz0 psegsAUS m P n -> shz0 psegsAUS m' P n.
  Proof.
    intros P n HP Hn C U. unfold shz0, u8ro in *.
    apply (bytes_at_agreeL P n); [exact HP| exact Hn| exact C| apply repeat_length| exact U].
  Qed.

  Lemma shw_agreeL : forall P n, 0 <= P -> 0 < n -> covb CIL P (P + n) = true ->
    shw psegsAUS m P n -> shw psegsAUS m' P n.
  Proof. intros P n HP Hn C W. unfold shw in *. exact (wr_at_agreeL P n HP Hn C W). Qed.
End AgreeL.

 
Definition relro_globAb (P : Z) : bool :=
  (AddrAUS.d_switch__table__dsl_op_name <=? P)
  && (P <? (AddrAUS.d_z_errmsg + AddrAUS.dz_z_errmsg)).

 
Lemma globals_covL :
  forallb (fun g => relro_globAb (fst g) || covb CIL (fst g) (fst g + snd g)) GlobShzA.ASAN_GLOBALS_A = true.
Proof. vm_compute. reflexivity. Qed.



Lemma gs_frameL : forall m m', ArmStmtSAU.glob_shzSAU m ->
  (forall a, ABase.in_ranges CIL a ->
     m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
     /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
  ArmStmtSAU.glob_shzSAU m'.
Proof.
  intros m m' (G & S & W) H.
  set (Pr := fun x : Z => exists a, ABase.in_ranges CIL a /\ x = shadow_of a).
  assert (AG : DrvAgree.magree psegsAUS Pr m m').
  { intros x _ (a & Ha & ->). exact (H a Ha). }
  assert (SHL : forall y, ABase.in_ranges CIL y -> Pr (shadow_of y)).
  { intros y Hy. exists y. split; [exact Hy| reflexivity]. }
  destruct G as (F & W1 & W2 & W3).
  split; [split|split].
  - apply Forall_forall. intros g Ig. cbv beta.
    pose proof GlobShzA.asan_globals_rowsA as RW. rewrite Forall_forall in F, RW.
    pose proof globals_covL as GC. rewrite forallb_forall in GC. specialize (GC g Ig). cbv beta in GC.
    destruct (RW g Ig) as (R1 & R2 & R3 & R4).
    destruct (F g Ig) as [Rg|Hz]; [left; exact Rg|].
    destruct (relro_globAb (fst g)) eqn:RB.
    + left. unfold relro_globAb in RB. apply andb_true_iff in RB as [B1 B2].
      apply Z.leb_le in B1. apply Z.ltb_lt in B2. unfold GlobShzA.relro_globA. split; [exact B1| exact B2].
    + right. cbn [orb] in GC. apply (shz_agreeL Pr m m' AG SHL); [lia| lia| exact GC| exact Hz].
  - split; [apply (shw_agreeL Pr m m' AG SHL);
             [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity|
              vm_compute; reflexivity| exact W1]|].
    split; [apply (shw_agreeL Pr m m' AG SHL);
             [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity|
              vm_compute; reflexivity| exact W2]|].
    apply (shw_agreeL Pr m m' AG SHL);
      [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity|
       vm_compute; reflexivity| exact W3].
  - unfold ArmStmtSAU.glob_stat_shzSAU in *.
    repeat match goal with Hc : _ /\ _ |- _ => destruct Hc as [? ?] end.
    repeat match goal with |- _ /\ _ => split end;
      first [ apply (shz_agreeL Pr m m' AG SHL);
                [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity|
                 vm_compute; reflexivity| assumption]
            | apply (shz0_agreeL Pr m m' AG SHL);
                [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity|
                 vm_compute; reflexivity| assumption] ].
  - apply (shw_agreeL Pr m m' AG SHL);
      [apply Z.leb_le; vm_compute; reflexivity| apply Z.ltb_lt; vm_compute; reflexivity|
       vm_compute; reflexivity| exact W].
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
Import ArmStmtSAU.
Section GsFrameAISA.
  Context {rc : runConstT}.

  Lemma gs_frame_AI_SA : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m (wa (shadow_of a)) <> None -> wview psegsAUS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Proof.
    intros m m' G H. apply (gs_frameL m m' G).
    intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges in Ha. destruct Ha as (iv & Hin & Hr).
    apply H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges. exists iv. split; [|exact Hr].
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA_aci.
    apply in_or_app. left. exact Hin.
  Qed.
End GsFrameAISA.
