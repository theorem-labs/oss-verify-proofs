(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA StoreFast Mem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(* flush 1.4 ASan: test_sync (0x84f44 .. 0x853c8) and the callees it reaches *)
Definition F_TEST_SYNC : Z := 0x85138.
Definition F_STACK_MALLOC2 : Z := 0x41358.   (* __asan_stack_malloc_2, a0 = 192 *)
Definition F_RA_SM : Z := 0x851b0.
Definition F_MEMSET : Z := 0x55cbc.          (* the memset of zalloc / zfree / opaque *)
Definition F_RA_MS : Z := 0x8528c.
Definition F_INFLATEINIT_ : Z := 0x9d644.
Definition F_RA_II : Z := 0x852ac.
Definition F_PC_L : Z := 0x852b0.            (* the first inflate's setup *)
Definition F_INFLATE : Z := 0x9d900.
Definition F_RA_I1 : Z := 0x852c4.           (* after inflate(Z_NO_FLUSH) *)
Definition F_INFLATESYNC : Z := 0xa4830.
Definition F_RA_IS : Z := 0x852d8.
Definition F_RA_I2 : Z := 0x852e8.           (* after inflate(Z_FINISH) *)
Definition F_INFLATEEND : Z := 0xa4618.
Definition F_RA_IE : Z := 0x85300.
Definition F_FPRINTF : Z := 0x4624c.
Definition F_FWRITE : Z := 0x46234.
Definition F_PC_CL : Z := 0x853d4.           (* the frame cleanup; also fprintf's return address *)
Definition F_RA_FW : Z := 0x85580.           (* after fwrite of the bad-rc message *)
Definition F_PC_E1B : Z := 0x854a4.          (* ld a0,248(s2): the fake frame's flag *)
Definition F_PC_E2 : Z := 0x85510.           (* li a0,0; the epilogue *)

(* ASan client constants (GOT slots and their targets) *)
Definition F_GOT_SHOFF : Z := 0xbe5f0.
Definition F_SHOFF : Z := 0xc7638.
Definition F_GOT_UAR : Z := 0xbe648.
Definition F_UAR : Z := 0xc7640.

(* stderr: GOT slot -> the stderr variable -> its FILE *)
Definition F_GOT_STDERR : Z := 0xbf250.
Definition F_STDERR_VAR : Z := 0xbe4e8.
Definition F_STDERR_FILE : Z := 0xc2ba8.
Definition F_STDERR_SH : Z := 2147548317.
Lemma F_STDERR_SH_eq : F_STDERR_SH = shad F_STDERR_VAR.
Proof. reflexivity. Qed.

(* the strings test_sync prints *)
Definition F_FMT_ERR : Z := 0x20f80.         (* "%s error: %d\n" *)
Definition F_N_IINIT : Z := 0x21020.         (* "inflateInit" *)
Definition F_N_INFLATE : Z := 0x21040.       (* "inflate" *)
Definition F_N_ISYNC : Z := 0x21060.         (* "inflateSync" *)
Definition F_N_IEND : Z := 0x210e0.          (* "inflateEnd" *)
Definition F_MSG_BAD : Z := 0x21080.         (* "inflate should report DATA_ERROR or Z_STREAM_END\n", 49 bytes *)
Definition F_ZVERSION : Z := 0x20f60.        (* "1.4" *)
Definition F_ZS_SIZEOF : Z := 112.

(* A/RT_iface's entry_st / ret_st, restated *)
Definition entry_stF (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (pc : Z) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 pc) fc None m (seg_rom bsegs).

Definition ret_stF (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (m' : mem) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc' None m' (seg_rom bsegs).

(* test_sync's frame: 12 saved registers at sp+32 .. sp+128 *)
Definition tsy_saved (s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* the fake frame's shadow after the poisoning (f1 x4, 00 x14, f3 x6) *)
Definition tsy_sh0 : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15));
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
   C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].

Definition tsy_consts (m : mem) : Prop :=
  ro_cells bsegs m F_GOT_SHOFF [C8 (Z_to_bv 64 F_SHOFF)]
  /\ ro_cells bsegs m F_SHOFF [C8 (Z_to_bv 64 SHB)]
  /\ ro_cells bsegs m F_GOT_UAR [C8 (Z_to_bv 64 F_UAR)]
  /\ ro_cells bsegs m F_UAR [C4 (Z_to_bv 64 1)].

Definition tsy_errenv (m : mem) : Prop :=
  ro_cells bsegs m F_GOT_STDERR [C8 (Z_to_bv 64 F_STDERR_VAR)]
  /\ ro_cells bsegs m F_STDERR_VAR [C8 (Z_to_bv 64 F_STDERR_FILE)]
  /\ ro_cells bsegs m F_STDERR_SH [C1 (Z_to_bv 8 0)].

(* A/Zlib_iface's zs_pub, restated (same cells) *)
Definition zs_pubF (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

(* arithmetic *)
Lemma tsy_land_m32 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551584 = 32 * (x / 32).
Proof.
  intros x Hx.
  replace 18446744073709551584 with (Z.land (Z.lnot (Z.ones 5)) (Z.ones 64)) by reflexivity.
  rewrite Z.land_assoc. rewrite Z.land_ones by lia.
  rewrite <- Z.ldiff_land. rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  change (2 ^ 5) with 32.
  rewrite Z.mod_small; [lia|].
  change (2 ^ 64) with 18446744073709551616 in *. Z.div_mod_to_equations. lia.
Qed.

Lemma tsy_le1_lit : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn [Z_to_le_bytes]. f_equal. apply Z_to_bv8_mod.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  symmetry. apply Znumtheory.Zmod_div_mod; [lia | lia | exists (2^56); reflexivity].
Qed.

Lemma tsy_unsigned_wz : forall z, bv_unsigned (Z_to_bv 64 z) = z mod 2^64.
Proof. intros z. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). reflexivity. Qed.

Lemma tsy_int_nz : forall rc, - 2^31 <= rc < 2^31 -> rc <> 0 -> rc mod 2^64 <> 0.
Proof. intros rc H H0 E. apply H0. change (2^31) with 2147483648 in H. change (2^64) with 18446744073709551616 in E. Z.div_mod_to_equations. lia. Qed.

Lemma tsy_int_ne : forall rc k, - 2^31 <= rc < 2^31 -> - 2^31 <= k < 2^31 -> rc <> k -> rc mod 2^64 <> k mod 2^64.
Proof.
  intros rc k H Hk H0 E. apply H0. change (2^31) with 2147483648 in H, Hk. change (2^64) with 18446744073709551616 in E.
  Z.div_mod_to_equations. lia.
Qed.

Definition tsy_zal (k x r : Z) : Prop := (x mod k = r)%Z.
Lemma tsy_zal_ex : forall k x r : Z, (0 < k)%Z -> (x mod k = r)%Z -> exists q, x = (k * q + r)%Z.
Proof. intros k x r Hk H. exists (x / k). rewrite <- H. apply Z.div_mod. lia. Qed.

(* tactics: A/X_atexit's xstep helpers and A/Zh_kit's zhide / sb_fix, restated under tsy_ names *)
Ltac tsy_fold_sx32 :=
  repeat match goal with
  | |- context [sx32 (Z_to_bv 64 ?z)] => is_Zlit z; let v := eval vm_compute in (bv_unsigned (sx32 (Z_to_bv 64 z))) in
        replace (sx32 (Z_to_bv 64 z)) with (Z_to_bv 64 v) by (vm_compute; reflexivity)
  end.
Ltac tsy_xstep := lstep; tsy_fold_sx32; fold_closed_in_goal; try (first [if_true | if_false]).
Ltac tsy_xsteps_to p := repeat (tryif at_pc p then fail else tsy_xstep).

Ltac tsy_zlit x := lazymatch x with Zpos _ => idtac | Z0 => idtac | Zneg _ => idtac end.
Ltac tsy_zhide :=
  repeat match goal with
  | H : context [(?x mod ?k)%Z] |- _ => tsy_zlit x; tsy_zlit k; let v := eval cbv in (x mod k)%Z in change (x mod k)%Z with v in H
  end;
  repeat match goal with
  | H : (?x mod ?k = ?r)%Z |- _ =>
      let q := fresh "zq" in let Hq := fresh "Hzq" in
      destruct (tsy_zal_ex k x r (eq_refl : (0 < k)%Z) H) as [q Hq]; change (tsy_zal k x r) in H
  end.

Ltac tsy_sb_fix := lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (tsy_le1_lit z); mem_after_store
  end.
Ltac tsy_ls := lstep; try tsy_sb_fix.
