(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainExport. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SysfailMainStmtAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pStk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_j2pShd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
Local Notation mem := (word -> option byte).

Definition mwr_covers (A k : Z) (f : mfact) : bool :=
  match f with MWr (ZLit b) n => (b <=? A) && (A + k <=? b + n) | _ => false end.

Lemma mwr_cover : forall segs V m fs A k, Forall (mfact_ok segs V m) fs -> existsb (mwr_covers A k) fs = true ->
  0 <= k -> wr_at segs m A k.
Proof.
  intros segs V m fs A k HF HE Hk. apply existsb_exists in HE as (f & Hin & Hf).
  destruct f as [b w v|b n|b w v|b n|b n c|lo hi|b n|b n|b n]; cbn in Hf; try discriminate.
  destruct b as [b| | | | |]; try discriminate.
  apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  pose proof (proj1 (Forall_forall _ _) HF _ Hin) as W. cbn [mfact_ok zv] in W. destruct W as (W1 & W2 & W3).
  split; [lia|]. split; [lia|]. intros i Hi. specialize (W3 (A - b + i) ltac:(lia)).
  replace (b + (A - b + i)) with (A + i) in W3 by lia. exact W3.
Qed.

 
Definition lit_at (a : Z) : Z := match lit_find asan_mem_facts a with Some z => z | None => 0 end.

Section JZ.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : mem) (mo : Model).
  Hypothesis J : j2at en inp w V m mo.

  Lemma j_u8ro : forall A bs, lit_bytes_ok asan_mem_facts A bs = true -> 0 <= A -> A + Z.of_nat (length bs) <= 2 ^ 64 ->
    u8ro asegs m A bs.
  Proof.
    intros A bs H H0 H1. destruct (j_lit_cells en inp w V m mo J A bs H H0 H1) as [[_ B] _].
    unfold u8ro. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  Qed.

  Lemma j_wr : forall A k, existsb (mwr_covers A k) asan_mem_facts = true -> 0 <= k -> wr_at asegs m A k.
  Proof. intros A k H. exact (mwr_cover asegs V m _ A k (j_mfc en inp w V m mo J) H). Qed.

  Ltac jshz0 := unfold shz0; apply j_u8ro; [vm_compute; reflexivity | vm_compute; intro; discriminate
                                          | vm_compute; intro; discriminate].
  Ltac jshz :=
    lazymatch goal with |- shz _ _ ?P ?len =>
      let r := eval vm_compute in (lit_at (shadow_of (P + len - 1))) in
      exists r; split; [unfold shz_last_ok; first [left; reflexivity
                                                  | right; split; [split; vm_compute; intro; discriminate
                                                                  | vm_compute; reflexivity]]
                       | apply j_u8ro; [vm_compute; reflexivity
                                                              | vm_compute; intro; discriminate
                                                              | vm_compute; intro; discriminate]]
    end.
  Ltac jshw := unfold shw; apply j_wr; [vm_compute; reflexivity | vm_compute; intro; discriminate].
   
  Ltac jzr0 :=
    lazymatch goal with |- shz0 _ _ ?P ?len =>
      unfold shz0, u8ro;
      let nn := eval vm_compute in (Z.of_nat (nshz P len)) in
      let a := eval vm_compute in (shadow_of P) in
      let f := eval vm_compute in
        (List.find (fun g => match g with
                             | MZeroC (ZLit b) k => (b <=? a) && (a + nn <=? b + k)
                             | _ => false end) asan_mem_facts) in
      lazymatch f with
      | Some (MZeroC (ZLit ?b) ?kz) =>
        assert (Hn : Z.of_nat (nshz P len) = nn) by (vm_compute; reflexivity);
        assert (Ha : shadow_of P = a) by (vm_compute; reflexivity);
        rewrite Ha; clear Ha; revert Hn;
        generalize (nshz P len) as n; intros n Hn;
        pose proof (j_find en inp w V m mo J (MZeroC (ZLit b) kz) ltac:(vm_compute; reflexivity)) as HF;
        cbn [mfact_ok zv] in HF; destruct HF as [[_ B] _];
        cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B; unfold zeros in B;
        pose proof (Z2Nat.id kz ltac:(lia)) as HK; revert B HK;
        generalize (Z.to_nat kz) as k; intros k B HK;
        destruct B as (_ & B2 & B); rewrite repeat_length in B2;
        split; [lia|]; split; [rewrite repeat_length; lia|];
        intros i Hi; rewrite repeat_length in Hi;
        rewrite nth_error_repeat by lia;
        specialize (B (Z.to_nat ((a - b) + Z.of_nat i))); rewrite repeat_length in B;
        rewrite Z2Nat.id in B by lia; rewrite nth_error_repeat in B by lia;
        replace (a + Z.of_nat i) with (b + ((a - b) + Z.of_nat i)) by lia;
        apply B; lia
      end
    end.

  Lemma j_amp_gshS : ArmStmtSAU.glob_stat_shzSAU m.
  Proof.
    unfold ArmStmtSAU.glob_stat_shzSAU.
    repeat (match goal with |- _ /\ _ => split end); first [jshz | jzr0 | jshz0].
  Qed.

  Lemma j_amp_dslw : shw psegsAUS m ArmStmtSAU.A_DSLC_LO (ArmStmtSAU.A_DSLC_HI - ArmStmtSAU.A_DSLC_LO).
  Proof. jshw. Qed.

  Lemma j_stage_shz : shz psegsAUS m SysfailMainStmtAU.A_READ_STAGE SysfailMainStmtAU.A_READ_STAGE_LEN.
  Proof.
    

    unfold shz. exists 0. split; [left; reflexivity|].
    unfold u8ro, shz_bytes.
    let nn := eval vm_compute in (Z.of_nat (Nat.pred (nshz SysfailMainStmtAU.A_READ_STAGE SysfailMainStmtAU.A_READ_STAGE_LEN))) in
    let a := eval vm_compute in (shadow_of SysfailMainStmtAU.A_READ_STAGE) in
    let f := eval vm_compute in
      (List.find (fun g => match g with
                           | MZeroC (ZLit b) k => (b <=? a) && (a + nn + 1 <=? b + k)
                           | _ => false end) asan_mem_facts) in
    lazymatch f with
    | Some (MZeroC (ZLit ?b) ?kz) =>
      assert (Hn : Z.of_nat (Nat.pred (nshz SysfailMainStmtAU.A_READ_STAGE SysfailMainStmtAU.A_READ_STAGE_LEN)) = nn)
        by (vm_compute; reflexivity);
      assert (Ha : shadow_of SysfailMainStmtAU.A_READ_STAGE = a) by (vm_compute; reflexivity);
      rewrite Ha; clear Ha; revert Hn;
      generalize (Nat.pred (nshz SysfailMainStmtAU.A_READ_STAGE SysfailMainStmtAU.A_READ_STAGE_LEN)) as n; intros n Hn;
      pose proof (j_find en inp w V m mo J (MZeroC (ZLit b) kz) ltac:(vm_compute; reflexivity)) as HF;
      cbn [mfact_ok zv] in HF; destruct HF as [[_ B] _];
      cbn [cells_bytes cbytes] in B; rewrite app_nil_r in B; unfold zeros in B;
      pose proof (Z2Nat.id kz ltac:(lia)) as HK; revert B HK;
      generalize (Z.to_nat kz) as k; intros k B HK;
      destruct B as (_ & B2 & B); rewrite repeat_length in B2;
      assert (L : length (repeat (Z_to_bv 8 0) n ++ [Z_to_bv 8 0]) = S n)
        by (rewrite length_app, repeat_length; cbn [length]; lia);
      split; [lia|]; split; [rewrite L; lia|];
      intros i Hi; rewrite L in Hi;
      rewrite <- repeat_cons; change (Z_to_bv 8 0 :: repeat (Z_to_bv 8 0) n) with (repeat (Z_to_bv 8 0) (S n));
      rewrite nth_error_repeat by lia;
      specialize (B (Z.to_nat ((a - b) + Z.of_nat i))); rewrite repeat_length in B;
      rewrite Z2Nat.id in B by lia; rewrite nth_error_repeat in B by lia;
      replace (a + Z.of_nat i) with (b + ((a - b) + Z.of_nat i)) by lia;
      apply B; lia
    end.
  Qed.

  Lemma j_stage_win : Callee6a.asan_win m SysfailMainStmtAU.A_READ_STAGE SysfailMainStmtAU.A_READ_STAGE_LEN.
  Proof.
    unfold Callee6a.asan_win, SysfailMainStmtAU.A_READ_STAGE, SysfailMainStmtAU.A_READ_STAGE_LEN.
    split; [unfold amem_rng, SHB; left; vm_compute; split; intro; discriminate|].
    split; [vm_compute; intro; discriminate|].
    let lo := eval vm_compute in (64 * (AddrAUS.d_read_stage / 64)) in
    let hi := eval vm_compute in (64 * ((AddrAUS.d_read_stage + AddrAUS.dz_read_stage + 63) / 64)) in
    exists lo, hi.
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; intro; discriminate|].
    split; [vm_compute; intro; discriminate|]. jshw.
  Qed.

  

  Lemma j_amp_cli : StderrW0A.cli_strs_okA m.
  Proof.
    unfold StderrW0A.cli_strs_okA, StderrW0A.CLI_STRS_A. split.
    - repeat (apply Forall_cons; [cbn [fst snd]; jshz0|]). apply Forall_nil.
    - jshw.
  Qed.
End JZ.
