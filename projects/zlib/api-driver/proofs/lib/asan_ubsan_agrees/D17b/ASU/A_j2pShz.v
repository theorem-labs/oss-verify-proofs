From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem Cells Step Frame Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require SpineStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_mainStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StderrW0A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pBase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pStk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import A_j2pShd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation asegs := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs.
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
  Proof using J.
    intros A bs H H0 H1. destruct (j_lit_cells en inp w V m mo J A bs H H0 H1) as [[_ B] _].
    unfold u8ro. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B.
  Qed.

  Lemma j_wr : forall A k, existsb (mwr_covers A k) asan_mem_facts = true -> 0 <= k -> wr_at asegs m A k.
  Proof using J. intros A k H. exact (mwr_cover asegs V m _ A k (j_mfc en inp w V m mo J) H). Qed.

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

  Lemma j_amp_gshS : SpineStmtA.glob_shzS m.
  Proof using J.
    unfold SpineStmtA.glob_shzS.
    repeat (match goal with |- _ /\ _ => split end); first [jshz | jshz0].
  Qed.

  Lemma j_amp_dslw : shw psegs m ArmStmtA.A_DSLC_LO (ArmStmtA.A_DSLC_HI - ArmStmtA.A_DSLC_LO).
  Proof using J. jshw. Qed.

  Lemma j_stage_shz : shz psegs m A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN.
  Proof using J.

    unfold shz. exists 0. split; [left; reflexivity|].
    unfold u8ro, shz_bytes.
    assert (Hn : Z.of_nat (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN))
                 = ltac:(let r := eval vm_compute in
                           (Z.of_nat (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN))) in
                         exact r))
      by (vm_compute; reflexivity).
    assert (Ha : shadow_of A_mainStmt.A_READ_STAGE
                 = ltac:(let r := eval vm_compute in (shadow_of A_mainStmt.A_READ_STAGE) in exact r))
      by (vm_compute; reflexivity).
    revert Hn.
    generalize (Nat.pred (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN)) as n. intros n Hn.
    pose proof (j_find en inp w V m mo J
      ltac:(let r := eval vm_compute in
              (match List.find (fun f => match f with
                                         | MZeroC (ZLit b) l =>
                                             (b <=? shadow_of A_mainStmt.A_READ_STAGE)
                                             && (shadow_of A_mainStmt.A_READ_STAGE
                                                 + Z.of_nat (nshz A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN)
                                                 <=? b + l)
                                         | _ => false end) asan_mem_facts with
               | Some f => f | None => MImg 0 0 end) in exact r)
      ltac:(vm_compute; reflexivity)) as HF.
    lazymatch type of HF with
    | mfact_ok _ _ _ (MZeroC (ZLit ?a) ?l) =>
        set (a0 := a) in HF; set (l0 := l) in HF;
        assert (Ea : a0 = a) by reflexivity; assert (El : l0 = l) by reflexivity;
        clearbody a0 l0
    end.
    cbn [mfact_ok zv] in HF. destruct HF as [[_ B] _].
    cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. unfold zeros in B.
    pose proof (Z2Nat.id l0 ltac:(lia)) as HK. revert B HK.
    generalize (Z.to_nat l0) as k. intros k B HK.
    destruct B as (_ & B2 & B). rewrite repeat_length in B2.
    assert (L : length (repeat (Z_to_bv 8 0) n ++ [Z_to_bv 8 0]) = S n)
      by (rewrite length_app, repeat_length; cbn [length]; lia).
    split; [lia|]. split; [rewrite L; lia|].
    intros i Hi. rewrite L in Hi.
    rewrite <- repeat_cons. change (Z_to_bv 8 0 :: repeat (Z_to_bv 8 0) n) with (repeat (Z_to_bv 8 0) (S n)).
    rewrite nth_error_repeat by lia.
    specialize (B (Z.to_nat (shadow_of A_mainStmt.A_READ_STAGE - a0 + Z.of_nat i))). rewrite repeat_length in B.
    rewrite Z2Nat.id in B by lia. rewrite nth_error_repeat in B by lia.
    replace (shadow_of A_mainStmt.A_READ_STAGE + Z.of_nat i)
      with (a0 + (shadow_of A_mainStmt.A_READ_STAGE - a0 + Z.of_nat i)) by lia.
    apply B. lia.
  Qed.

  Lemma j_stage_win : Callee6a.asan_win m A_mainStmt.A_READ_STAGE A_mainStmt.A_READ_STAGE_LEN.
  Proof using J.
    unfold Callee6a.asan_win, A_mainStmt.A_READ_STAGE, A_mainStmt.A_READ_STAGE_LEN.
    split; [unfold amem_rng, SHB; left; vm_compute; split; intro; discriminate|].
    split; [vm_compute; intro; discriminate|].
    let lo := eval vm_compute in (64 * (AddrAU.d_read_stage / 64)) in
    let hi := eval vm_compute in (64 * ((AddrAU.d_read_stage + AddrAU.dz_read_stage + 63) / 64)) in
    exists lo, hi.
    split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; intro; discriminate|].
    split; [vm_compute; intro; discriminate|]. jshw.
  Qed.

  Lemma j_amp_cli : StderrW0A.cli_strs_okA m.
  Proof using J.
    unfold StderrW0A.cli_strs_okA, StderrW0A.CLI_STRS_A. split.
    - repeat (apply Forall_cons; [cbn [fst snd]; jshz0|]). apply Forall_nil.
    - jshw.
  Qed.
End JZ.
