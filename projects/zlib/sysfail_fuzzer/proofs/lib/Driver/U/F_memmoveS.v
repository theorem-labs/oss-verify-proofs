(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate F_memmoveS to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ADepotKit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun STRW_tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import MoveBytesS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
 
 
Definition memmove_postS (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (B : Z) (bs' : list byte) (D n : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(D, D + n)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ u8arr psegsUS m' B bs'.



Definition memcpy_postS (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ rw_cells psegsUS m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at psegsUS m' (bv_unsigned a1) src.

Definition memcpy_stmtS : Prop :=
  forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (src junk : list byte),
  bytes_at psegsUS m (bv_unsigned a1) src ->
  length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells psegsUS m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1) ->
  mem_inv psegsUS m ->
  evt psegsUS (memcpy_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_memcpy) fc None m (seg_rom psegsUS)).

 
Definition memmove_stmtS : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (B D S n : Z) (bs : list byte),
    a0 = Z_to_bv 64 D -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 n ->
    u8arr psegsUS m B bs -> mem_inv psegsUS m ->
    0 <= B -> B + Z.of_nat (length bs) <= 2^47 -> B <= D -> D + n <= B + Z.of_nat (length bs) ->
    B <= S -> S + n <= B + Z.of_nat (length bs) -> 0 <= n ->
    evt psegsUS (memmove_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 B
                  (move_bytes bs (Z.to_nat (D - B)) (Z.to_nat (S - B)) (Z.to_nat n)) D n m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_memmove) fc None m (seg_rom psegsUS)).

Section Walk.
  Variables (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (B D S n : Z) (bs : list byte).
  Hypothesis HB : 0 <= B /\ B + Z.of_nat (length bs) <= 2^47.
  Hypothesis HD : B <= D /\ D + n <= B + Z.of_nat (length bs).
  Hypothesis HS : B <= S /\ S + n <= B + Z.of_nat (length bs).
  Hypothesis Hn : 0 <= n.

  Notation dO := (Z.to_nat (D - B)).
  Notation sO := (Z.to_nat (S - B)).
  Notation POST := (memmove_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (Z_to_bv 64 D) B
                      (move_bytes bs dO sO (Z.to_nat n)) D n m).
   
  Notation ST pc mm x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 :=
    (MS (mkR ra sp gp tp x5 x6 x7 s0 s1 (Z_to_bv 64 D) x11 x12 x13 x14 x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom psegsUS)).

   
  Definition INV (m1 : word -> option byte) (arr : list byte) : Prop :=
    u8arr psegsUS m1 B arr /\ mem_inv psegsUS m1 /\ munch [(D, D + n)] m m1 /\ wmono psegsUS m m1.

  Lemma mm_store : forall m1 arr (a : Z) xs,
    INV m1 arr -> length arr = length bs -> D <= a -> a + Z.of_nat (length xs) <= D + n ->
    INV (write_to_mem m1 (Z_to_bv 64 a) xs) (upd_bytes arr (Z.to_nat (a - B)) xs).
  Proof.
    intros m1 arr a xs (ARR & MI & MU & WM) LA H1 H2.
    assert (SOK : store_ok psegsUS m1 (Z_to_bv 64 a) (length xs) = true)
      by (eapply (u8arr_store_ok_n psegsUS m1 B arr (a - B) (length xs) (Z_to_bv 64 a) ARR);
          [lia | rewrite LA; lia | unfold wa; f_equal; lia]).
    split; [|split; [|split]].
    - pose proof (u8arr_write_bytes psegsUS m1 B arr (a - B) xs ARR ltac:(lia) ltac:(rewrite LA; lia)) as W.
      replace (B + (a - B)) with a in W by lia. exact W.
    - apply mem_inv_store; assumption.
    - change (Z_to_bv 64 a) with (wa a). apply munch_write; [exact MU | lia | lia |]. cbn [inside]. left. lia.
    - apply wmono_write. exact WM.
  Qed.

  Lemma mm_store_ok : forall m1 arr (a : Z) (j : nat),
    INV m1 arr -> length arr = length bs -> D <= a -> a + Z.of_nat j <= D + n ->
    store_ok psegsUS m1 (wa a) j = true.
  Proof.
    intros m1 arr a j (ARR & _) LA H1 H2.
    eapply (u8arr_store_ok_n psegsUS m1 B arr (a - B) j (wa a) ARR); [lia | rewrite LA; lia | f_equal; lia].
  Qed.

   
  Lemma mm_readf : forall m1 (k : Z) (j : nat),
    INV m1 (mvf bs dO sO (Z.to_nat k)) -> D <= S -> 0 <= k -> k + Z.of_nat j <= n ->
    ov_read_bytes psegsUS m1 (wa (S + k)) j = Some (firstn j (skipn (sO + Z.to_nat k) bs)).
  Proof.
    intros m1 k j (ARR & _) HDS Hk Hj.
    assert (LM : length (mvf bs dO sO (Z.to_nat k)) = length bs) by (apply mvf_length; lia).
    pose proof (bytes_at_read psegsUS m1 B _ (S + k - B) j (proj1 ARR) ltac:(lia) ltac:(rewrite LM; lia)) as RD.
    replace (B + (S + k - B)) with (S + k) in RD by lia. rewrite RD. f_equal. f_equal.
    replace (Z.to_nat (S + k - B)) with (sO + Z.to_nat k)%nat by lia. apply mvf_skipn_src; lia.
  Qed.

  Ltac mfin := apply evt_done; unfold memmove_postS; hnf;
    repeat (lazymatch goal with |- ex _ => eexists end);
    split; [cbv delta [mkR]; reflexivity|];
    repeat match goal with |- _ /\ _ => split end; try eassumption.

  Lemma mm_ext64 : forall v : word, bv_extract 0 64 v = v.
  Proof. intros v. apply bv_eq. rewrite bv_extract_unsigned, Z.shiftr_0_r. apply bv_wrap_bv_unsigned. Qed.

  Ltac st_bytes := first [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.le1_zxb
                         | rewrite mm_ext64, mvb_le8_word by (rewrite length_firstn, length_skipn; lia) ].

   

   
  Lemma mm_f38 : forall (K : nat) m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    Z.to_nat (n - k) = K -> INV m1 (mvf bs dO sO (Z.to_nat k)) -> D < S -> 0 <= k < n ->
    x12 = Z_to_bv 64 (D + n) -> x13 = Z_to_bv 64 (D + k) -> x14 = Z_to_bv 64 (S + k) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x38)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    induction K as [K IH] using lt_wf_ind;
      intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 HK I HDS Hk -> -> ->.
    assert (LM : length (mvf bs dO sO (Z.to_nat k)) = length bs) by (apply mvf_length; lia).
    pose proof (mm_readf m1 k 1 I ltac:(lia) ltac:(lia) ltac:(lia)) as RD.
    rewrite mvb_firstn1 in RD by lia.
    zstep. zstep. zstep.
    pose proof (mm_store_ok m1 _ (D + k) 1 I LM ltac:(lia) ltac:(lia)) as SOK.
    zstep. st_bytes.
    rewrite <- mvb_firstn1 by lia.
    pose proof (mm_store m1 _ (D + k) (firstn 1 (skipn (sO + Z.to_nat k) bs)) I LM ltac:(lia)
                  ltac:(rewrite length_firstn, length_skipn; lia)) as I2.
    replace (Z.to_nat (D + k - B)) with (dO + Z.to_nat k)%nat in I2 by lia.
    rewrite mvf_step in I2 by lia.
    replace (Z.to_nat k + 1)%nat with (Z.to_nat (k + 1)) in I2 by lia.
    clear I SOK RD.
    zstep. zstep. if_cases K1; zify_cond K1.
    - eapply (IH (Z.to_nat (n - (k + 1)))); [lia | reflexivity | exact I2 | lia | lia | reflexivity | f_equal; lia | f_equal; lia].
    - zstep. zstep. replace (Z.to_nat (k + 1)) with (Z.to_nat n) in I2 by lia.
      destruct I2 as (ARR & MI & MU & WM). mfin.
  Qed.

   
  Lemma mm_f30 : forall m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    INV m1 (mvf bs dO sO (Z.to_nat k)) -> D < S -> 0 <= k <= n ->
    x12 = Z_to_bv 64 (n - k) -> x13 = Z_to_bv 64 (D + k) -> x14 = Z_to_bv 64 (S + k) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x30)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 I HDS Hk -> -> ->.
    zstep. if_cases K0; zify_cond K0.
    - zstep. replace (Z.to_nat k) with (Z.to_nat n) in I by lia. destruct I as (ARR & MI & MU & WM). mfin.
    - zstep. eapply (mm_f38 (Z.to_nat (n - k))); [reflexivity | exact I | lia | lia | f_equal; lia | reflexivity | reflexivity].
  Qed.

   
  Lemma mm_f160 : forall (K : nat) m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    Z.to_nat (n - k) = K -> INV m1 (mvf bs dO sO (Z.to_nat k)) -> D < S -> 0 <= k -> 8 <= n - k ->
    x11 = Z_to_bv 64 7 -> x12 = Z_to_bv 64 (n - k) -> x13 = Z_to_bv 64 (D + k) -> x14 = Z_to_bv 64 (S + k) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x160)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    induction K as [K IH] using lt_wf_ind;
      intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 HK I HDS Hk H8 -> -> -> ->.
    assert (LM : length (mvf bs dO sO (Z.to_nat k)) = length bs) by (apply mvf_length; lia).
    pose proof (mm_readf m1 k 8 I ltac:(lia) ltac:(lia) ltac:(lia)) as RD.
    zstep. zstep.
    pose proof (mm_store_ok m1 _ (D + k) 8 I LM ltac:(lia) ltac:(lia)) as SOK.
    zstep. st_bytes.
    pose proof (mm_store m1 _ (D + k) (firstn 8 (skipn (sO + Z.to_nat k) bs)) I LM ltac:(lia)
                  ltac:(rewrite length_firstn, length_skipn; lia)) as I2.
    replace (Z.to_nat (D + k - B)) with (dO + Z.to_nat k)%nat in I2 by lia.
    rewrite mvf_step in I2 by lia.
    replace (Z.to_nat k + 8)%nat with (Z.to_nat (k + 8)) in I2 by lia.
    clear I SOK RD.
    zstep. zstep. zstep. if_cases K1; zify_cond K1.
    - eapply (IH (Z.to_nat (n - (k + 8)))); [lia | reflexivity | exact I2 | lia | lia | lia | reflexivity | f_equal; lia | f_equal; lia | f_equal; lia].
    - zstep. eapply (mm_f30 _ (k + 8)); [exact I2 | lia | lia | f_equal; lia | f_equal; lia | f_equal; lia].
  Qed.

   
  Lemma mm_f154 : forall m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    INV m1 (mvf bs dO sO (Z.to_nat k)) -> D < S -> 0 <= k <= n ->
    x12 = Z_to_bv 64 (n - k) -> x13 = Z_to_bv 64 (D + k) -> x14 = Z_to_bv 64 (S + k) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x154)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 I HDS Hk -> -> ->.
    zstep. zstep. if_cases K8; zify_cond K8.
    - eapply (mm_f30 _ k); [exact I | lia | lia | reflexivity | reflexivity | reflexivity].
    - zstep. eapply (mm_f160 (Z.to_nat (n - k)) _ k); [reflexivity | exact I | lia | lia | lia | reflexivity | reflexivity | reflexivity | reflexivity].
  Qed.

   
  Lemma mm_fa0 : forall (K : nat) m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    Z.to_nat (n - k) = K -> INV m1 (mvf bs dO sO (Z.to_nat k)) -> D < S -> 0 <= k <= n ->
    x11 = Z_to_bv 64 (S + k) -> x12 = Z_to_bv 64 (n - k) -> x15 = Z_to_bv 64 (D + k + 1) -> x16 = Z_to_bv 64 (D + k) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0xa0)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    induction K as [K IH] using lt_wf_ind;
      intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 HK I HDS Hk -> -> -> ->.
    zstep. if_cases K0; zify_cond K0.
    - zstep. replace (Z.to_nat k) with (Z.to_nat n) in I by lia. destruct I as (ARR & MI & MU & WM). mfin.
    - assert (LM : length (mvf bs dO sO (Z.to_nat k)) = length bs) by (apply mvf_length; lia).
      pose proof (mm_readf m1 k 1 I ltac:(lia) ltac:(lia) ltac:(lia)) as RD.
      rewrite mvb_firstn1 in RD by lia.
      zstep. zstep. zstep. zstep. zstep.
      pose proof (mm_store_ok m1 _ (D + k) 1 I LM ltac:(lia) ltac:(lia)) as SOK.
      zstep. st_bytes.
      rewrite <- mvb_firstn1 by lia.
      pose proof (mm_store m1 _ (D + k) (firstn 1 (skipn (sO + Z.to_nat k) bs)) I LM ltac:(lia)
                    ltac:(rewrite length_firstn, length_skipn; lia)) as I2.
      replace (Z.to_nat (D + k - B)) with (dO + Z.to_nat k)%nat in I2 by lia.
      rewrite mvf_step in I2 by lia.
      replace (Z.to_nat k + 1)%nat with (Z.to_nat (k + 1)) in I2 by lia.
      clear I SOK RD.
      zstep. zstep. zstep. zstep. if_cases K1; zify_cond K1.
      + eapply (IH (Z.to_nat (n - (k + 1)))); [lia | reflexivity | exact I2 | lia | lia | f_equal; lia | f_equal; lia | f_equal; lia | f_equal; lia].
      + zstep. eapply (mm_f154 _ (k + 1)); [exact I2 | lia | lia | f_equal; lia | f_equal; lia | f_equal; lia].
  Qed.

   
  Lemma mm_f90 : forall x5 x6 x7 x13 x14 x15 x16 x17 x28,
    INV m bs -> D < S ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x90)) m x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x28).
  Proof.
    intros x5 x6 x7 x13 x14 x15 x16 x17 x28 I HDS.
    assert (I0 : INV m (mvf bs dO sO (Z.to_nat 0))) by (rewrite mvf_0 by lia; exact I).
    zstep. zstep. if_cases KA; zify_cond KA.
    - zstep. zstep. eapply (mm_f154 _ 0); [exact I0 | lia | lia | f_equal; lia | f_equal; lia | f_equal; lia].
    - zstep. zstep. eapply (mm_fa0 (Z.to_nat (n - 0)) _ 0); [reflexivity | exact I0 | lia | lia | f_equal; lia | f_equal; lia | f_equal; lia | f_equal; lia].
  Qed.

   
  Lemma mm_f28 : forall x5 x6 x7 x13 x14 x15 x16 x17 x28,
    INV m bs -> D < S ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x28)) m x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x28).
  Proof.
    intros x5 x6 x7 x13 x14 x15 x16 x17 x28 I HDS.
    assert (I0 : INV m (mvf bs dO sO (Z.to_nat 0))) by (rewrite mvf_0 by lia; exact I).
    zstep. zstep. eapply (mm_f30 _ 0); [exact I0 | lia | lia | f_equal; lia | f_equal; lia | f_equal; lia].
  Qed.

   

  Lemma mm_wrap : forall x c, Z_to_bv 64 (bv_unsigned (Z_to_bv 64 x) + c) = Z_to_bv 64 (x + c).
  Proof. intros x c. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. apply Zplus_mod_idemp_l. Qed.

  Ltac req := first [ reflexivity | f_equal; lia | rewrite ?mm_wrap; f_equal; lia
                    | apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap;
                      change (bv_modulus 64) with 18446744073709551616%Z;
                      rewrite ?Zplus_mod_idemp_l, ?Zplus_mod_idemp_r, ?Zminus_mod_idemp_l, ?Zminus_mod_idemp_r, ?Z.mod_mod by lia;
                      f_equal; lia ].

   
  Lemma mm_readb : forall m1 (k p : Z) (aw : word) (j : nat),
    INV m1 (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) -> S <= D -> 0 <= k <= n -> 0 <= p -> p + Z.of_nat j <= n - k ->
    aw = Z_to_bv 64 (S + p) ->
    ov_read_bytes psegsUS m1 aw j = Some (firstn j (skipn (sO + Z.to_nat p) bs)).
  Proof.
    intros m1 k p aw j (ARR & _) HSD Hk Hp Hj ->.
    assert (LM : length (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) = length bs) by (apply mvb_length; lia).
    pose proof (bytes_at_read psegsUS m1 B _ (S + p - B) j (proj1 ARR) ltac:(lia) ltac:(rewrite LM; lia)) as RD.
    replace (B + (S + p - B)) with (S + p) in RD by lia. unfold wa in RD. rewrite RD. f_equal.
    replace (Z.to_nat (S + p - B)) with (sO + Z.to_nat p)%nat by lia. apply mvb_firstn_src; lia.
  Qed.

  Lemma mm_store_okw : forall m1 arr (a : Z) (aw : word) (j : nat),
    INV m1 arr -> length arr = length bs -> D <= a -> a + Z.of_nat j <= D + n -> aw = Z_to_bv 64 a ->
    store_ok psegsUS m1 aw j = true.
  Proof. intros m1 arr a aw j I LA H1 H2 ->. exact (mm_store_ok m1 arr a j I LA H1 H2). Qed.

   
  Ltac bstep_inv k j :=
    let jz := eval cbv in (Z.of_nat j) in
    lazymatch goal with I : INV ?m1 (mvb _ _ _ _ (Z.to_nat k)), LM : length _ = length bs |- _ =>
    lazymatch goal with |- context [write_to_mem m1 ?aw ?xs] =>
      replace aw with (Z_to_bv 64 (D + (n - k - jz))) by (f_equal; lia);
      let I2 := fresh "I2" in
      pose proof (mm_store m1 _ (D + (n - k - jz)) xs I LM ltac:(lia) ltac:(rewrite length_firstn, length_skipn; lia)) as I2;
      replace (Z.to_nat (D + (n - k - jz) - B)) with (dO + (Z.to_nat n - Z.to_nat k - j))%nat in I2 by lia;
      replace (sO + Z.to_nat (n - k - jz))%nat with (sO + (Z.to_nat n - Z.to_nat k - j))%nat in I2 |- * by lia;
      rewrite mvb_step in I2 by lia;
      replace (Z.to_nat k + j)%nat with (Z.to_nat (k + jz)) in I2 by lia;
      clear I LM
    end end.

   
  Lemma mm_b74 : forall (K : nat) m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    Z.to_nat (n - k) = K -> INV m1 (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) -> S < D -> 0 <= k < n ->
    x11 = Z_to_bv 64 (S + (n - k) - 1) -> x12 = Z_to_bv 64 (k - n) -> x13 = Z_to_bv 64 (D + (n - k) - 1) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x74)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    induction K as [K IH] using lt_wf_ind;
      intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 HK I HSD Hk -> -> ->.
    assert (LM : length (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) = length bs) by (apply mvb_length; lia).
    let a := cur_mem_addr in
    pose proof (mm_readb m1 k (n - k - 1) a 1 I ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(f_equal; lia)) as RD.
    rewrite mvb_firstn1 in RD by lia.
    zstep. zstep.
    let a := cur_mem_addr in
    pose proof (mm_store_okw m1 _ (D + (n - k - 1)) a 1 I LM ltac:(lia) ltac:(lia) ltac:(f_equal; lia)) as SOK.
    zstep. st_bytes. rewrite <- mvb_firstn1 by lia.
    bstep_inv k 1%nat. clear SOK RD.
    zstep. zstep. zstep. rewrite ?mm_wrap. if_cases K1; zify_cond K1.
    - eapply (IH (Z.to_nat (n - (k + 1)))); [lia | f_equal; lia | exact I2 | lia | lia | req | req | req].
    - zstep. replace (Z.to_nat (k + 1)) with (Z.to_nat n) in I2 by lia. rewrite mvb_n in I2.
      destruct I2 as (ARR & MI & MU & WM). mfin.
  Qed.

   
  Lemma mm_b60 : forall m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    INV m1 (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) -> S < D -> 0 <= k <= n ->
    x11 = Z_to_bv 64 S -> x13 = Z_to_bv 64 (n - k) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x60)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 I HSD Hk -> ->.
    zstep. if_cases K0; zify_cond K0.
    - zstep. replace (Z.to_nat k) with (Z.to_nat n) in I by lia. rewrite mvb_n in I.
      destruct I as (ARR & MI & MU & WM). mfin.
    - zstep. zstep. zstep. zstep. rewrite ?mm_wrap.
      eapply (mm_b74 (Z.to_nat (n - k))); [reflexivity | exact I | lia | lia | req | req | req].
  Qed.

   
  Lemma mm_b12c : forall (K : nat) m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    Z.to_nat (n - k) = K -> INV m1 (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) -> S < D -> 0 <= k -> 8 <= n - k ->
    x11 = Z_to_bv 64 S -> x12 = Z_to_bv 64 (n - k) -> x14 = Z_to_bv 64 (S - 8) -> x15 = Z_to_bv 64 (D - 8) ->
    x16 = Z_to_bv 64 7 ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x12c)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    induction K as [K IH] using lt_wf_ind;
      intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 HK I HSD Hk H8 -> -> -> -> ->.
    assert (LM : length (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) = length bs) by (apply mvb_length; lia).
    zstep.
    let a := cur_mem_addr in
    pose proof (mm_readb m1 k (n - k - 8) a 8 I ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(f_equal; lia)) as RD.
    zstep. zstep. zstep.
    let a := cur_mem_addr in
    pose proof (mm_store_okw m1 _ (D + (n - k - 8)) a 8 I LM ltac:(lia) ltac:(lia) ltac:(f_equal; lia)) as SOK.
    zstep. st_bytes.
    bstep_inv k 8%nat. clear SOK RD.
    zstep. zstep. if_cases K1; zify_cond K1.
    - eapply (IH (Z.to_nat (n - (k + 8)))); [lia | f_equal; lia | exact I2 | lia | lia | lia | req | req | req | req | req].
    - zstep. eapply (mm_b60 _ (k + 8)); [exact I2 | lia | lia | req | req].
  Qed.

   
  Lemma mm_b118 : forall m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    INV m1 (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) -> S < D -> 0 <= k <= n ->
    x11 = Z_to_bv 64 S -> x12 = Z_to_bv 64 (n - k) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x118)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 I HSD Hk -> ->.
    zstep. zstep. if_cases K8; zify_cond K8.
    - zstep. eapply (mm_b60 _ k); [exact I | lia | lia | req | req].
    - zstep. zstep. zstep.
      eapply (mm_b12c (Z.to_nat (n - k)) _ k); [reflexivity | exact I | lia | lia | lia | req | req | req | req | req].
  Qed.

   
  Lemma mm_bf0 : forall (K : nat) m1 (k : Z) x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28,
    Z.to_nat (n - k) = K -> INV m1 (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) -> S < D -> 0 <= k <= n ->
    x11 = Z_to_bv 64 S -> x12 = Z_to_bv 64 (D + (n - k) - 1) -> x13 = Z_to_bv 64 (k - n) ->
    x14 = Z_to_bv 64 (S + (n - k) - 1) -> x15 = Z_to_bv 64 (D + (n - k) - 1) ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0xf0)) m1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28).
  Proof.
    induction K as [K IH] using lt_wf_ind;
      intros m1 k x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 HK I HSD Hk -> -> -> -> ->.
    zstep. if_cases K0; zify_cond K0.
    - zstep. replace (Z.to_nat k) with (Z.to_nat n) in I by lia. rewrite mvb_n in I.
      destruct I as (ARR & MI & MU & WM). mfin.
    - assert (LM : length (mvb bs dO sO (Z.to_nat n) (Z.to_nat k)) = length bs) by (apply mvb_length; lia).
      let a := cur_mem_addr in
      pose proof (mm_readb m1 k (n - k - 1) a 1 I ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(f_equal; lia)) as RD.
      rewrite mvb_firstn1 in RD by lia.
      zstep.
      let a := cur_mem_addr in
      pose proof (mm_store_okw m1 _ (D + (n - k - 1)) a 1 I LM ltac:(lia) ltac:(lia) ltac:(f_equal; lia)) as SOK.
      zstep. st_bytes. rewrite <- mvb_firstn1 by lia.
      bstep_inv k 1%nat. clear SOK RD.
      zstep. zstep. zstep. zstep. zstep. zstep. rewrite ?mm_wrap. if_cases K1; zify_cond K1.
      + eapply (IH (Z.to_nat (n - (k + 1)))); [lia | f_equal; lia | exact I2 | lia | lia | req | req | req | req | req].
      + zstep. rewrite ?mm_wrap.
        eapply (mm_b118 _ (k + 1)); [exact I2 | lia | lia | req | req].
  Qed.

   
  Lemma mm_bd0 : forall x5 x6 x7 x13 x14 x15 x16 x17 x28,
    INV m bs -> S < D ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0xd0)) m x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x28).
  Proof.
    intros x5 x6 x7 x13 x14 x15 x16 x17 x28 I HSD.
    assert (I0 : INV m (mvb bs dO sO (Z.to_nat n) (Z.to_nat 0))) by (rewrite mvb_0 by lia; exact I).
    zstep. zstep. zstep. if_cases KA; zify_cond KA.
    - eapply (mm_b118 _ 0); [exact I0 | lia | lia | req | req].
    - zstep. zstep. zstep. zstep. zstep. rewrite ?mm_wrap.
      eapply (mm_bf0 (Z.to_nat (n - 0)) _ 0); [reflexivity | exact I0 | lia | lia | req | req | req | req | req].
  Qed.

   
  Lemma mm_b5c : forall x5 x6 x7 x13 x14 x15 x16 x17 x28,
    INV m bs -> S < D ->
    evt psegsUS POST (ST (addr! (AddrUS.f_memmove + 0x5c)) m x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x28).
  Proof.
    intros x5 x6 x7 x13 x14 x15 x16 x17 x28 I HSD.
    assert (I0 : INV m (mvb bs dO sO (Z.to_nat n) (Z.to_nat 0))) by (rewrite mvb_0 by lia; exact I).
    zstep. eapply (mm_b60 _ 0); [exact I0 | lia | lia | req | req].
  Qed.

   
  Lemma rwc_eq : forall m1 A A' cs, rw_cells psegsUS m1 A cs -> A = A' -> rw_cells psegsUS m1 A' cs.
  Proof. intros m1 A A' cs H ->. exact H. Qed.

   
  Lemma mm_wr_at_app : forall segs m1 a n1 n2, (0 <= n1)%Z -> (0 <= n2)%Z ->
    wr_at segs m1 a (n1 + n2) <-> wr_at segs m1 a n1 /\ wr_at segs m1 (a + n1) n2.
  Proof.
    intros segs m1 a n1 n2 H1 H2. unfold wr_at. split.
    - intros (Ha & Hb & H). repeat split; try lia.
      + intros i Hi. apply H. lia.
      + intros i Hi. replace (a + n1 + i)%Z with (a + (n1 + i))%Z by lia. apply H. lia.
    - intros ((Ha & Hb & WA) & (Ha' & Hb' & WB)). repeat split; try lia.
      intros i Hi. destruct (Z.lt_ge_cases i n1).
      + apply WA. lia.
      + replace (a + i)%Z with (a + n1 + (i - n1))%Z by lia. apply WB. lia.
  Qed.

  Lemma mm_rw_cells_app : forall segs m1 A cs1 cs2,
    rw_cells segs m1 A (cs1 ++ cs2) <-> rw_cells segs m1 A cs1 /\ rw_cells segs m1 (A + Z.of_nat (cells_size cs1)) cs2.
  Proof.
    intros segs m1 A cs1 cs2. unfold rw_cells, cells_at.
    rewrite cells_wf_app, cells_bytes_app, cells_size_app, Nat2Z.inj_add.
    rewrite mm_wr_at_app by lia. rewrite bytes_at_app.
    split.
    - intros (((W1 & W2) & (B1 & B2)) & (R1 & R2)).
      rewrite (cells_bytes_length cs1 W1) in B2. tauto.
    - intros (((W1 & B1) & R1) & ((W2 & B2) & R2)).
      rewrite <- (cells_bytes_length cs1 W1) in B2. tauto.
  Qed.

   
  Lemma mm_memcpy : memcpy_stmtS -> (S + n <= D \/ D + n <= S) ->
    forall x5 x6 x7 x13 x14 x15 x16 x17 x28, INV m bs ->
    evt psegsUS POST (ST AddrUS.f_memcpy m x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x28).
  Proof.
    intros MC SEP x5 x6 x7 x13 x14 x15 x16 x17 x28 (ARR & MI & _ & _).
    assert (SRC : bytes_at psegsUS m S (firstn (Z.to_nat n) (skipn sO bs))).
    { pose proof (proj1 ARR) as BA.
      rewrite <- (firstn_skipn sO bs) in BA. apply (proj1 (bytes_at_app psegsUS m B _ _)) in BA. destruct BA as [_ BA].
      rewrite <- (firstn_skipn (Z.to_nat n) (skipn sO bs)) in BA. apply (proj1 (bytes_at_app psegsUS m _ _ _)) in BA.
      destruct BA as [BA _]. rewrite length_firstn in BA.
      replace (B + Z.of_nat (Init.Nat.min sO (length bs))) with S in BA by lia. exact BA. }
    pose proof (rw_cells_of_u8arr psegsUS m B bs ARR) as W.
    apply (rw_cells_split_CB psegsUS m B [] (length bs) bs [] [dO; Z.to_nat n; (length bs - dO - Z.to_nat n)%nat]) in W;
      [|cbn; lia].
    cbn [app mk_CB_cells] in W.
    apply (proj1 (mm_rw_cells_app psegsUS _ _ [_] _)) in W. destruct W as [W1 W23].
    apply (proj1 (mm_rw_cells_app psegsUS _ _ [_] _)) in W23. destruct W23 as [W2 W3].
    cbn [cells_size csize] in W2, W3. rewrite ?Nat.add_0_r in W2, W3.
    eapply evt_cut.
    { eapply MC with (src := firstn (Z.to_nat n) (skipn sO bs)) (junk := firstn (Z.to_nat n) (skipn dO bs));
        rewrite ?unsigned_lit by lia.
      - exact SRC.
      - rewrite length_firstn, length_skipn. lia.
      - eapply rwc_eq; [exact W2 | lia].
      - lia.
      - exact MI. }
    cbv beta. intros ms' P. unfold memcpy_postS in P. rewrite !unsigned_lit in P by lia.
    destruct P as (y5 & y6 & y7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & m' & -> & MU & WM & MI' & DST' & _).
    pose proof (rw_cells_transport psegsUS _ _ _ _ _ W1 MU WM ltac:(cbn [disjoint_from cells_size csize]; lia)) as W1'.
    pose proof (rw_cells_transport psegsUS _ _ _ _ _ W3 MU WM ltac:(cbn [disjoint_from cells_size csize]; lia)) as W3'.
    assert (WALL : rw_cells psegsUS m' B ([CB dO (firstn dO bs)] ++ [CB (Z.to_nat n) (firstn (Z.to_nat n) (skipn sO bs))] ++
               [CB (length bs - dO - Z.to_nat n) (firstn (length bs - dO - Z.to_nat n) (skipn (Z.to_nat n) (skipn dO bs)))])).
    { apply (proj2 (mm_rw_cells_app psegsUS _ _ _ _)). split; [exact W1'|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
      apply (proj2 (mm_rw_cells_app psegsUS _ _ _ _)). split; [eapply rwc_eq; [exact DST' | lia]|].
      cbn [cells_size csize]. rewrite Nat.add_0_r. eapply rwc_eq; [exact W3' | lia]. }
    change ([CB dO (firstn dO bs)] ++ [CB (Z.to_nat n) (firstn (Z.to_nat n) (skipn sO bs))] ++
            [CB (length bs - dO - Z.to_nat n) (firstn (length bs - dO - Z.to_nat n) (skipn (Z.to_nat n) (skipn dO bs)))])
      with ([] ++ [CB dO (firstn dO bs); CB (Z.to_nat n) (firstn (Z.to_nat n) (skipn sO bs));
                   CB (length bs - dO - Z.to_nat n) (firstn (length bs - dO - Z.to_nat n) (skipn (Z.to_nat n) (skipn dO bs)))] ++ []) in WALL.
    apply rw_cells_merge in WALL. cbn [app cells_bytes cbytes] in WALL. rewrite app_nil_r in WALL.
    apply u8arr_of_rw_cells in WALL.
    rewrite skipn_skipn in WALL.
    rewrite (firstn_all2 (skipn (Z.to_nat n + dO) bs)) in WALL by (rewrite length_skipn; lia).
    apply evt_done. unfold memmove_postS.
    exists y5, y6, y7, b1, b2, b3, b4, b5, b6, b7, y28, y29, y30, y31, m'.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
    unfold move_bytes, mvf. replace (dO + Z.to_nat n)%nat with (Z.to_nat n + dO)%nat by lia. exact WALL.
  Qed.

  Lemma mm_self : forall d k, (d + k <= length bs)%nat -> mvf bs d d k = bs.
  Proof.
    intros d k H. unfold mvf. rewrite (Nat.add_comm d k), <- skipn_skipn, !firstn_skipn. reflexivity.
  Qed.

   
  Lemma mm_entry : memcpy_stmtS ->
    forall x5 x6 x7 x13 x14 x15 x16 x17 x28, INV m bs ->
    evt psegsUS POST (ST AddrUS.f_memmove m x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 n) x13 x14 x15 x16 x17 x28).
  Proof.
    intros MC x5 x6 x7 x13 x14 x15 x16 x17 x28 I.
    zstep. if_cases K0; zify_cond K0.
    - zstep. replace (Z.to_nat (S - B)) with (Z.to_nat (D - B)) by (f_equal; lia).
      unfold move_bytes. rewrite mm_self by lia. destruct I as (ARR & MI & MU & WM). mfin.
    - zstep. zstep. zstep. zstep. zstep. if_cases K1; zify_cond K1.
      + zstep. eapply mm_memcpy; [exact MC | | exact I].
        rewrite Z.shiftl_mul_pow2 in K1 by lia. Z.div_mod_to_equations. lia.
      + zstep. zstep. zstep. if_cases K2; zify_cond K2.
        * zstep. if_cases K3; zify_cond K3.
          -- eapply mm_bd0; [exact I | lia].
          -- eapply mm_b5c; [exact I | lia].
        * zstep. if_cases K3; zify_cond K3.
          -- eapply mm_f90; [exact I | lia].
          -- eapply mm_f28; [exact I | lia].
  Qed.
End Walk.

Section Memmove.
  Hypothesis MEMCPY : memcpy_stmtS.

  Theorem memmove_proofS : memmove_stmtS.
  Proof.
    unfold memmove_stmtS. intros until bs. intros -> -> -> ARR MI HB0 HB1 HD0 HD1 HS0 HS1 Hn.
    eapply mm_entry; [lia | lia | lia | lia | exact MEMCPY |].
    split; [exact ARR|]. split; [exact MI|]. split; [apply munch_refl | apply wmono_refl].
  Qed.
End Memmove.
