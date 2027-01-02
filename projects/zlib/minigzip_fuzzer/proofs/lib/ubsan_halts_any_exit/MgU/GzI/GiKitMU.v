(** * MgU.GzI.GiKitMU — GzI/GiKit on minigzip's UBSan image MU (       , H-ubsan U5 (a) (ii), 2026-11-04)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)

    rme's u2t GzU/UGiKit (GzI/GiKit on gzio's patched UBSan image) relocated to MU: the same pieces over        's MU
    deflate kit (MgU/P/Z_dkit's stepping tactic, MgU/P/Z_drep's zcalloc / zcfree 0x1c400 / 0x1c410), with MU's
    addresses (rme's u2/reloc/map-gu-mu.r3, checked against MU's symbols): inflateReset2 0x211a8, inflateEnd 0x23e7c
    and its two returns from zfree 0x23ef4 / 0x23f0c, inflateInit2_ 0x2136c, malloc 0x25dc4, free 0x25c84.  MU's
    inflateInit2_, inflateReset2 and inflateEnd are instruction for instruction gzio's UBSan ones (       's
                          72 / 113 / 43 instructions, 0 differing pairs).  UBSan's alignment checks
    ([andi rX, p, 7; bnez rX, trap]) leave a branch on [Z.land p 7]; [br_false] reads it as [p mod 8].  NEW. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Mem Cells Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Export Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Export Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Export ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Notation mem := (word -> option byte) (only parsing).

(** MU's entries and returns. *)
Definition GI_INFLATERESET2 : Z := (symaddr Symbols.Ubsan.s_inflateReset2).
Definition GI_INFLATEEND : Z := (symaddr Symbols.Ubsan.s_inflateEnd).
Definition PC_GIE_RET1 : Z := (symaddr (Symbols.Ubsan.s_inflateEnd + 0x78)%Z).
Definition PC_GIE_RET2 : Z := (symaddr (Symbols.Ubsan.s_inflateEnd + 0x90)%Z).
Definition GI_INFLATEINIT2_ : Z := (symaddr Symbols.Ubsan.s_inflateInit2_).
Definition GI_MALLOC : Z := (symaddr Symbols.Ubsan.s_default_malloc).
Definition GI_FREE : Z := (symaddr Symbols.Ubsan.s_free).
Definition GI_ZS_SIZE : Z := 112.

Lemma bv_swrap32_eqm : forall a b, (a - b) mod 2^32 = 0 -> bv_swrap 32 a = bv_swrap 32 b.
Proof.
  intros a b H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (2 ^ 32) with 4294967296 in H. change (4294967296 / 2) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Lemma swrap32_sub : forall x k c, c = 18446744073709551616 - k -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> H. rewrite (bv_swrap32_eqm _ (x - k)); [apply bv_swrap32_id; exact H|].
  replace (x + (18446744073709551616 - k) - (x - k)) with (4294967296 * 4294967296) by lia. apply Z.mod_mul. lia.
Qed.

Lemma land_ones64 : forall x, 0 <= x < 2^64 -> Z.land x 18446744073709551615 = x.
Proof. intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

(** An alignment check's low bits, as a remainder lia reads. *)
Lemma ugk_land7 : forall x, Z.land x 7 = x mod 8.
Proof. intros x. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma gi_cells_recast : forall m A cs cs', rw_cells usegs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells usegs m A cs'.
Proof.
  intros m A cs cs' [[W B] R] W' E. split; [split; [exact W'| rewrite E; exact B]|].
  rewrite <- (cells_bytes_length cs' W'), E, (cells_bytes_length cs W). exact R.
Qed.

Lemma gi_le8_Z : forall v, le8 (wz v) = Z_to_le_bytes 8 v.
Proof. intros v. unfold le8, word_to_le_bytes. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
Lemma gi_le4_Z : forall v, le4 (wz v) = Z_to_le_bytes 4 v.
Proof. intros v. unfold le4. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64). apply Z_to_le_bytes_mod. cbn; lia. Qed.
(** inflateReset2 stores mode HEAD and last 0 with one 8-byte store; inflateEnd reads mode alone. *)
Lemma gi_le8_mode_last : le8 (wz 16180) = le4 (wz 16180) ++ le4 (wz 0).
Proof. rewrite gi_le8_Z, !gi_le4_Z. cbn [Z_to_le_bytes app]. repeat (apply f_equal2; [apply bv_eq; vm_compute; reflexivity|]). reflexivity. Qed.

Ltac br_norm K := zify_cond K; rewrite ?unsigned_lit in K by lia; rewrite ?land_ones64 in K by lia; rewrite ?ugk_land7 in K.
Ltac br_true := let K := fresh "K" in if_cases K; br_norm K; [clear K | exfalso; lia].
Ltac br_false := let K := fresh "K" in if_cases K; br_norm K; [exfalso; lia | clear K].

(** The z_stream's public 48 bytes ([P.Zlib_iface.zs_pub]). *)
Definition gi_pub (next_in avail_in total_in next_out avail_out total_out : Z) (pad1 pad2 : list byte) : list cell :=
  [C8 (wz next_in); C4 (wz avail_in); CB 4 pad1; C8 (wz total_in); C8 (wz next_out); C4 (wz avail_out); CB 4 pad2; C8 (wz total_out)].

(** The inflate state's first 152 bytes as inflateReset2 finds them ([P.Z_ireset2.ireset_pre]): strm, mode HEAD,
    window NULL. *)
Definition gi_reset_pre (S : Z) (v12 v16 v20 v24 v32 v40 v48 v56 v60 v64 v80 v88 v92 v96 v100 v104 v112 v120 v124 v128 v132 v136 v140 v144 : word) : list cell :=
  [C8 (wz S); C4 (wz 16180); C4 v12; C4 v16; C4 v20; C8 v24; C8 v32; C8 v40; C8 v48; C4 v56; C4 v60; C8 v64; C8 (wz 0);
   C8 v80; C4 v88; C4 v92; C4 v96; C4 v100; C8 v104; C8 v112; C4 v120; C4 v124; C4 v128; C4 v132; C4 v136; C4 v140; C8 v144].

(** inflateEnd at its zfree call ([P.Z_iend.ie_at_free]). *)
Definition gie_at_free (S lo ret ptr : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz ret) (wz (bv_unsigned sp + -16)) gp tp t0 t1 t2 (wz S) s1 a0 (wz ptr) a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz Z_ZCFREE) fc None m' (seg_rom usegs)
    /\ rw_cells usegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ stk usegs m' lo (bv_unsigned sp + -16)
    /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'.
