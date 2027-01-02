(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree Startup_kit STRW_tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_syscalls StdioFiles Startup Exit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks MallocTree MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface Stdio_iface AllocationControlWalk RDriver_iface RDriver_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Lemma locc_le_bytes_inv : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hr. change (bv_modulus 8) with (2^8) in Hr.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 8 ?x) with (x mod 2^8).
    rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) at 2 by lia.
    apply Z.bits_inj'. intros k Hk. destruct (Z.ltb_spec0 k 8).
    + rewrite !Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite (Z.testbit_neg_r _ (k - 8)) by lia. apply orb_false_r.
    + rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    apply Z.bits_inj'. intros k Hk.
    rewrite Z.shiftr_spec, Z.lor_spec, Z.shiftl_spec by lia.
    replace (k + 8 - 8) with k by lia.
    rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia.
    rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma locc_le8_bytes : forall bs : list byte, length bs = 8%nat -> le8 (Z_to_bv 64 (bytes_le_to_Z bs)) = bs.
Proof.
  intros bs Hl. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. change (bv_wrap 64 ?x) with (x mod 2^64).
  rewrite (Z_to_le_bytes_mod 8 _ 64) by lia. rewrite <- Hl. apply locc_le_bytes_inv.
Qed.

Section CANSEC1. Context {rc : runConstT}.

   
  Definition LOCC_A : Z := addr! (AddrUS.d_builtin_tls + 0x98).
  Definition LOCC_L : Z := addr! (AddrUS.d___libc + 0x38).

  Definition LOCC (mm : mem) : Prop := rw_cells psegsUS mm LOCC_A [C8 (Z_to_bv 64 LOCC_L)].

  Definition locc_addr (a : Z) : Prop := LOCC_A <= a < LOCC_A + 8.

  Lemma LOCC_A_tp : LOCC_A = RATP - 48.
  Proof. unfold LOCC_A, RATP. lia. Qed.

   
  Lemma LOCC_agree : forall (P : Z -> Prop) m m', magree psegsUS P m m' -> (forall a, locc_addr a -> P a) -> LOCC m -> LOCC m'.
  Proof.
    intros P m m' AG HP A. unfold LOCC in *.
    eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; unfold locc_addr; cbn in Ha; lia].
  Qed.

  Lemma LOCC_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> LOCC m -> LOCC m'.
  Proof.
    intros LB SP m m' HP. apply (LOCC_agree _ _ _ HP). intros a Ha. right; left.
    unfold locc_addr, LOCC_A, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
  Qed.

  Lemma LOCC_drv_pres : forall LB SP m m', pdrv_pres LB SP m m' -> LOCC m -> LOCC m'.
  Proof.
    intros LB SP m m' HP. apply (LOCC_agree _ _ _ (pdrv_pres_agree _ _ _ _ HP)). intros a Ha. split.
    - right; left. unfold locc_addr, LOCC_A, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - unfold locc_addr, LOCC_A, pstdout_ivs, PLIB_W_LO, PLIB_W_HI in *. cbn. lia.
  Qed.

  Lemma LOCC_munch : forall W m m', munch W m m' -> wmono psegsUS m m' -> (forall a, locc_addr a -> outside W a) -> LOCC m -> LOCC m'.
  Proof.
    intros W m m' MU WM HW. apply (LOCC_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha.
  Qed.

   
  Lemma LOCC_of_cells : forall m A pre post,
    rw_cells psegsUS m A (pre ++ C8 (Z_to_bv 64 LOCC_L) :: post) -> A + Z.of_nat (cells_size pre) = LOCC_A -> LOCC m.
  Proof.
    intros m A pre post H E. apply rw_cells_app in H. destruct H as [_ H].
    apply (proj1 (rw_cells_app _ _ _ [C8 (Z_to_bv 64 LOCC_L)] post)) in H. destruct H as [H _].
    unfold LOCC. rewrite <- E. exact H.
  Qed.

  Lemma LOCC_of_pthread : forall m (c : word),
    rw_cells psegsUS m (addr! (AddrUS.d_builtin_tls + 0x28))
      [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 (addr! (AddrUS.d_builtin_tls + 0x78)));
       CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 (addr! (AddrUS.d___libc + 0x38))); CB 24 (repeat (Z_to_bv 8 0) 24); C8 c;
       C8 (Z_to_bv 64 (addr! (AddrUS.d_builtin_tls + 0xd8))); CB 16 (repeat (Z_to_bv 8 0) 16); C8 (Z_to_bv 64 0); CB 112 (repeat (Z_to_bv 8 0) 112)] ->
    LOCC m.
  Proof.
    intros m c H.
    exact (LOCC_of_cells m _ [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 (addr! (AddrUS.d_builtin_tls + 0x78)));
                              CB 24 (repeat (Z_to_bv 8 0) 24)] _ H eq_refl).
  Qed.

   
  Lemma locc_rom : forall i, 0 <= i < 8 -> seg_rom psegsUS (Mem.wa (LOCC_L + 40 + i)) <> None.
  Proof.
    intros i Hi. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) as Hc by lia.
    unfold LOCC_L.
    destruct Hc as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; vm_compute; discriminate.
  Qed.

  Definition locc_byte (m : mem) (k : Z) : byte :=
    match mrd psegsUS m (Mem.wa (LOCC_L + 40 + k)) with Some b => b | None => Z_to_bv 8 0 end.

  Definition locc_bytes (m : mem) : list byte :=
    [locc_byte m 0; locc_byte m 1; locc_byte m 2; locc_byte m 3; locc_byte m 4; locc_byte m 5; locc_byte m 6; locc_byte m 7].

  Lemma locc_mrd : forall m k, 0 <= k < 8 -> mrd psegsUS m (Mem.wa (LOCC_L + 40 + k)) = Some (locc_byte m k).
  Proof.
    intros m k Hk. unfold locc_byte.
    destruct (mrd psegsUS m (Mem.wa (LOCC_L + 40 + k))) as [b|] eqn:E; [reflexivity|].
    exfalso. unfold mrd in E. destruct (m (Mem.wa (LOCC_L + 40 + k))); [discriminate|]. exact (locc_rom k Hk E).
  Qed.

   
  Lemma LOCALE_OK_of_LOCC : forall m, LOCC m -> GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP).
  Proof.
    intros m H. unfold GzLocaleP.LOCALE_OK.
    assert (TPV : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (unfold RATP; vm_compute; reflexivity).
    assert (LV : bv_unsigned (Z_to_bv 64 LOCC_L) = LOCC_L) by (unfold LOCC_L; vm_compute; reflexivity).
    rewrite TPV. split; [unfold RATP; lia|].
    exists (Z_to_bv 64 LOCC_L), (Z_to_bv 64 (bytes_le_to_Z (locc_bytes m))).
    rewrite LV. split; [| split].
    - rewrite <- LOCC_A_tp. unfold LOCC, rw_cells in H. exact (proj1 H).
    - unfold ro_cells, cells_at. split; [cbn; tauto|].
      cbn [cells_bytes cbytes]. rewrite app_nil_r, locc_le8_bytes by reflexivity.
      split; [unfold LOCC_L; lia|].
      split; [unfold locc_bytes; cbn [length]; change (Z.of_nat 8) with 8; unfold LOCC_L; lia|].
      intros i Hi. unfold locc_bytes in Hi. cbn [length] in Hi.
      destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; [| | | | | | | | lia]; cbn [nth_error locc_bytes]; apply locc_mrd; lia.
    - exact locc_rom.
  Qed.

  Lemma LOCALE_OK_of_pthread : forall m (c : word),
    rw_cells psegsUS m (addr! (AddrUS.d_builtin_tls + 0x28))
      [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 (addr! (AddrUS.d_builtin_tls + 0x78)));
       CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 (addr! (AddrUS.d___libc + 0x38))); CB 24 (repeat (Z_to_bv 8 0) 24); C8 c;
       C8 (Z_to_bv 64 (addr! (AddrUS.d_builtin_tls + 0xd8))); CB 16 (repeat (Z_to_bv 8 0) 16); C8 (Z_to_bv 64 0); CB 112 (repeat (Z_to_bv 8 0) 112)] ->
    GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP).
  Proof. intros m c H. apply LOCALE_OK_of_LOCC. exact (LOCC_of_pthread m c H). Qed.
End CANSEC1.
