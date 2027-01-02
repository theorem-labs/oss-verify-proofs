(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_iinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names, addresses and numbers changed; 166 of its 239 lines of code are new or changed and 761 lines of the source are left out. *)
(** * GzU.UGiInit2 — U5: inflateInit2_(strm, 31, "1.3.1", 112) on gzio's patched UBSan image (GzI/GiInit2 at
    [usegs])

    inflateInit2_ (0x198b4, 72 instructions) on the UBSan link, in GzI/GiInit2's three segments:
    - [gi2_to_malloc]: entry to malloc's entry (through zcalloc, 0x1c4d0), with zalloc / zfree set from the GOT
      (0x302d8 / 0x302e0, in U1's RELRO);
    - [gi2_null]: malloc returned NULL: Z_MEM_ERROR;
    - [gi2_block]: malloc returned [A]: the state is set up and inflateReset2(strm, 31) runs
      ([GzU.UGiReset2.ireset2_spec31]); Z_OK.
    The UBSan build checks the stream's alignment after the NULL test and the new state's before its first use, so
    [S mod 8 = 0] and [A mod 8 = 0] are premises; it saves windowBits in s0 on the zalloc-default arm and returns the
    code through s0.  What each segment stores and returns is GzI/GiInit2's. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UGiKit UGiReset2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import F_memset.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** The UBSan 1.4 link's addresses: the return from inflateInit2_'s zalloc call and from inflateReset2. *)
Definition PC_GI2_RET : Z := 0x19e88.
Definition PC_GI2_RET2 : Z := 0x19ec4.
Definition A_ZVERSION_GZ : Z := 0x10427.

Lemma gi2_rw_cells_app : forall m A cs1 cs2,
  rw_cells usegs m A (cs1 ++ cs2) <->
  rw_cells usegs m A cs1 /\ rw_cells usegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2. unfold rw_cells, cells_at.
  rewrite cells_wf_app, cells_bytes_app, cells_size_app, bytes_at_app.
  split.
  - intros [[[W1 W2] [B1 B2]] WR].
    pose proof (cells_bytes_length cs1 W1) as L1. rewrite L1 in B2.
    destruct WR as (HA & HN & HW).
    split; [split; [split; assumption|] | split; [split; assumption|]].
    + split; [lia|]. split; [lia|]. intros i Hi. apply HW. lia.
    + split; [lia|]. split; [lia|]. intros i Hi.
      replace (A + Z.of_nat (cells_size cs1) + i) with (A + (Z.of_nat (cells_size cs1) + i)) by lia. apply HW. lia.
  - intros [[[W1 B1] (HA1 & HN1 & HW1)] [[W2 B2] (HA2 & HN2 & HW2)]].
    pose proof (cells_bytes_length cs1 W1) as L1.
    split; [split; [split; assumption| split; [exact B1| rewrite L1; exact B2]] |].
    split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z_lt_dec i (Z.of_nat (cells_size cs1))).
    + apply HW1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply HW2. lia.
Qed.

(** The 160 bytes of scalars after the stream back-pointer, all zero (memset). *)
Definition gi_z160 : list cell :=
  [C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0);
   C8 (wz 0); C8 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0); C8 (wz 0);
   C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C4 (wz 0); C8 (wz 0)].

Definition gi_zeros (n : nat) : list byte := repeat (Z_to_bv 8 0) n.

Definition gi_blk_pre (m : mem) (A : Z) (junk : list byte) : Prop := rw_cells usegs m A [CB 7176 junk].
Definition gi_mid_post (m : mem) (A : Z) : Prop := rw_cells usegs m (A + 168) [CB 6992 (gi_zeros 6992)].

(** memset(state, 0, 7176)'s bytes, cut: the scalars, the arrays, the tail (sane / back, was, padding). *)
Lemma gi_memset_cut : forall m A,
  rw_cells usegs m A [CB (Z.to_nat 7176) (repeat (Z_to_bv 8 (0 mod 256)) (Z.to_nat 7176))] ->
  rw_cells usegs m A (C8 (wz 0) :: gi_z160) /\ rw_cells usegs m (A + 168) [CB 6992 (gi_zeros 6992)]
  /\ rw_cells usegs m (A + 7160) [C8 (wz 0); C4 (wz 0); CB 4 (gi_zeros 4)].
Proof.
  intros m A H.
  assert (H' : rw_cells usegs m A ((C8 (wz 0) :: gi_z160) ++ [CB 6992 (gi_zeros 6992)] ++ [C8 (wz 0); C4 (wz 0); CB 4 (gi_zeros 4)])).
  { eapply gi_cells_recast; [exact H| |].
    - unfold gi_z160, gi_zeros. cbn [app cells_wf cell_wf]. repeat split; try exact I; apply repeat_length.
    - vm_compute. reflexivity. }
  apply gi2_rw_cells_app in H'. destruct H' as [H1 H2]. apply gi2_rw_cells_app in H2. destruct H2 as [H2 H3].
  change (Z.of_nat (cells_size (C8 (wz 0) :: gi_z160))) with 168 in H2, H3. change (Z.of_nat (cells_size [CB 6992 (gi_zeros 6992)])) with 6992 in H3.
  replace (A + 168 + 6992) with (A + 7160) in H3 by lia.
  split; [exact H1| split; [exact H2| exact H3]].
Qed.

(** inflateReset2 at 0x3fac0 <= lo (the base lemma asks 0x43000, which the env laws do not give). *)
Lemma ireset2_spec31B : forall (S As lo : Z) (ni ai ti no ao to : Z) (p1 p2 jdt jad jrs : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> 0x3fae0 <= lo ->
  rw_cells usegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 8 jdt; CB 8 jad; CB 8 jrs]) ->
  rw_cells usegs m As (ireset2_pre14U S) ->
  rw_cells usegs m (As + 7160) [C8 (wz 0)] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < As -> As + 7176 <= lo -> (S + 112 <= As \/ As + 7176 <= S) ->
  S mod 8 = 0 -> As mod 8 = 0 ->
  mem_inv usegs m ->
  evt usegs (ireset2_post31 S As lo ni ai no ao p1 p2 jdt jrs ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) (wz 31) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATERESET2) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS GA GT SPS S63 LO63 As0 As1 SA S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (As, As + 168); (As + 7160, As + 7168)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS.
  apply (rw_cells_split_CB usegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to);
                                      C8 (wz 0); C8 (wz As); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0)]
           8 jdt [CB 8 jad; CB 8 jrs] [4; 4]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  unfold ireset2_pre14U in GA.
  unfold GI_INFLATERESET2. carve_frame 48%nat STK.
  (* inflateReset2: the frame; strm != NULL, aligned; zalloc, zfree, state != NULL, aligned, state->strm, mode *)
  do 7 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false.
  do 6 zs. br_false.
  (* windowBits 31: wrap 6, windowBits 15, in range; the window NULL *)
  zs. br_false. do 3 zs. br_false. do 3 zs. do 3 zs. br_false.
  do 2 zs. br_true.
  (* wrap / reqwrap 6, reqbits / wbits 15; the frame popped; the tail call *)
  do 4 zs. do 6 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  (* inflateReset (GzI/GiReset2.ireset14_spec's walk, plus UBSan's alignment checks) *)
  carve_frame 32%nat STK.
  do 8 zs. br_false. do 2 zs. br_false.
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_true.
  do 6 zs. br_false.
  (* wbits = reqbits: no window free *)
  do 3 zs. br_true.
  do 6 zs. br_false.
  (* inflateResetKeep: inflateStateCheck again *)
  do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 2 zs. br_false. do 4 zs. br_false.
  do 10 zs. br_false.
  do 2 zs.
  do 12 zs.
  apply (rw_cells_merge usegs _ As [C8 (wz S)] [C4 (wz 16180); C4 (wz 0)]) in GA. cbn [cells_size csize cells_bytes cbytes app Nat.add] in GA.
  do 6 zs.
  do 5 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. unfold ireset2_post31. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK|].
  split; [| split; [exact GA| exact GT]].
  unfold gi_pub, Z_ZCALLOC, Z_ZCFREE, GiReset2.gi_dt14; cbn [app].
  eapply gi_cells_recast; [exact ZS| |].
  - pose proof ZS as Z'. destruct Z' as [[W _] _]. cbn [cells_wf cell_wf] in W |- *.
    repeat match type of W with _ /\ _ => let A := fresh "Wa" in destruct W as [A W] end.
    repeat split; try exact I; try assumption.
    rewrite length_app, length_le4. lia.
  - cbn [cells_bytes cbytes]. rewrite <- !app_assoc. reflexivity.
Qed.

Definition gi2_at_malloc (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest : list byte)
    (wb ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists fj t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (wz PC_GI2_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz 7176) s1 (wz 7176) a1 a2 a3 a4 a5 a6 a7
                  (wz S) wb s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GI_MALLOC) fc None m' (seg_rom usegs)
    /\ rw_cells usegs m' (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk usegs m' lo (bv_unsigned sp + -48)
    /\ rw_cells usegs m' S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest])
    /\ munch [(lo, bv_unsigned sp); (S, S + 112)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'.

Lemma gi2_to_malloc : forall (S lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate : word) (jrest : list byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> 0x3fae0 <= lo ->
  rw_cells usegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 jrest]) ->
  0 < S -> (S + 112 <= 0x10000 \/ 0x3fae0 <= S) -> S + 112 <= lo -> lo < 2^63 -> S mod 8 = 0 ->
  mem_inv usegs m ->
  evt usegs (gi2_at_malloc S lo ni ai ti no ao to p1 p2 jstate jrest a1 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz S) a1 (wz A_ZVERSION_GZ) (wz GI_ZS_SIZE) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz GI_INFLATEINIT2_) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 LO2 ZS S0 SPS S63 LO63 S8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS.
  unfold GI_INFLATEINIT2_, A_ZVERSION_GZ, GI_ZS_SIZE. carve_frame 48%nat STK.
  (* the frame, the argument checks, strm != NULL, strm aligned, zalloc NULL *)
  do 8 zs. br_false. do 2 zs. br_false. do 3 zs. br_false. zs. br_false. do 2 zs. br_false.
  do 3 zs. br_true.
  (* the default zalloc / opaque, zfree *)
  do 7 zs. br_false. do 4 zs.
  (* zalloc(opaque, 1, 7176), then zcalloc's tail call of malloc *)
  do 7 zs.
  do 4 zs.
  apply evt_done. unfold gi2_at_malloc. do 16 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [unfold gi_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; exact ZS|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma gi2_null : forall (lo : Z) (fj : list byte) (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 x8 x9 x18 x19 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 64 -> 0x3fae0 <= lo -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
               ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-4)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (ret_pc ra) fc None m' (seg_rom usegs)
               /\ munch [(lo, bv_unsigned sp)] m m' /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp))
    (MS (mkR (wz PC_GI2_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 x8 x9 (wz 0) a1 a2 a3 a4 a5 a6 a7 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GI2_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 SP63 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold PC_GI2_RET. zs. br_true. do 3 zs. do 6 zs.
  release_frame FR STK (bv_unsigned sp).
  zs.
  apply evt_done. do 15 eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption| exact STK].
Qed.

Definition gi2_block_post (S A lo : Z) (ni ai no ao : Z) (p1 p2 jrest : list byte)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' S (gi_pub ni ai 0 no ao 0 p1 p2 ++ [C8 (wz 0); C8 (wz A); C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0);
                                                           CB 8 (gi_dt14 (firstn 8 jrest)); C8 (wz 0); CB 8 (firstn 8 (skipn 8 (skipn 8 jrest)))])
    /\ rw_cells usegs m' A (ireset_post31 S A (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0) (wz 0))
    /\ rw_cells usegs m' (A + 168) [CB 6992 (gi_zeros 6992)]
    /\ rw_cells usegs m' (A + 7160) [C8 (wz 18446744069414584321); C4 (wz 0); CB 4 (gi_zeros 4)].

Lemma gi2_block : forall (S A lo : Z) (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate : word) (jrest junk fj : list byte)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s0 s1 x9 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m (bv_unsigned sp + -48) [CB 8 fj; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  stk usegs m lo (bv_unsigned sp + -48) -> lo <= bv_unsigned sp - 128 -> 0x3fae0 <= lo ->
  rw_cells usegs m S (gi_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz Z_ZCALLOC); C8 (wz Z_ZCFREE); C8 (wz 0); CB 24 jrest]) ->
  rw_cells usegs m A [CB (Z.to_nat 7176) junk] ->
  0 < S -> S + 112 <= lo -> lo < 2^63 -> 0 < A -> A + 7176 <= lo -> (S + 112 <= A \/ A + 7176 <= S) ->
  S mod 8 = 0 -> A mod 8 = 0 ->
  mem_inv usegs m ->
  evt usegs (gi2_block_post S A lo ni ai no ao p1 p2 jrest ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m)
    (MS (mkR (wz PC_GI2_RET) (wz (bv_unsigned sp + -48)) gp tp t0 t1 t2 (wz 7176) x9 (wz A) a1 a2 a3 a4 a5 a6 a7 (wz S) (wz 31) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GI2_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros FR STK LO1 LO2 ZS GB SPS S63 LO63 A0 A1 SA S8 A8 MI.
  pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 7176)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold gi_pub in ZS. cbn [app] in ZS. unfold Z_ZCALLOC, Z_ZCFREE in ZS.
  apply (rw_cells_split_CB usegs m S [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to); C8 (wz 0); C8 jstate; C8 (wz 117340); C8 (wz 117356); C8 (wz 0)]
           24 jrest [] [8; 8; 8]%nat) in ZS; [|reflexivity]. cbn [app mk_CB_cells] in ZS.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  assert (E32 : bv_unsigned (wz (bv_unsigned sp + -48)) = bv_unsigned sp + -48) by (apply unsigned_lit; lia).
  assert (GMh : gi_blk_pre m A junk) by exact GB. clear GB.
  unfold PC_GI2_RET. zs. br_false.
  do 4 zs.
  (* memset(state, 0, 7176) *)
  unfold gi_blk_pre in GMh.
  lazymatch goal with |- evt ?segs _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply memset_callZ with (D := A) (C := 0) (N := 7176); [exact GMh| eassumption| lia| lia| lia| lia]
                    | clear GMh; post_call segs mm] end.
  destruct (gi_memset_cut _ A POST) as (GZ & GMid & GT). clear POST. unfold gi_z160 in GZ. cbn [app] in GZ.
  lazymatch type of GMid with rw_cells _ ?mm _ _ =>
    pose proof (munch_refl [(lo, bv_unsigned sp); (S, S + 112); (A, A + 168); (A + 7160, A + 7168)] mm) as MUm;
    pose proof (wmono_refl usegs mm) as WMm end.
  lazymatch type of GMid with rw_cells _ ?mm _ _ => assert (GMh : gi_mid_post mm A) by exact GMid end. clear GMid.
  change [C8 (wz 0); C4 (wz 0); CB 4 (gi_zeros 4)] with ([C8 (wz 0)] ++ [C4 (wz 0); CB 4 (gi_zeros 4)]) in GT.
  apply gi2_rw_cells_app in GT. destruct GT as [GT1 GT2]. change (Z.of_nat (cells_size [C8 (wz 0)])) with 8 in GT2.
  replace (A + 7160 + 8) with (A + 7168) in GT2 by lia.
  (* the stores, the call *)
  do 3 zs. br_false. do 7 zs.
  eapply evt_cut.
  { eapply (ireset2_spec31B S A lo ni ai ti no ao to p1 p2 (firstn 8 jrest) (firstn 8 (skipn 8 jrest)) (firstn 8 (skipn 8 (skipn 8 jrest))));
      [rewrite E32; exact STK| rewrite E32; lia| exact LO2| unfold gi_pub, Z_ZCALLOC, Z_ZCFREE; cbn [app]; eassumption| unfold ireset2_pre14U; eassumption| exact GT1
      | exact SPS| exact S63| exact LO63| exact A0| exact A1| exact SA| exact S8| exact A8| eassumption]. }
  intros ms' PO. unfold ireset2_post31 in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUc & WMc & MIc & STK' & ZS' & GA' & GT').
  rewrite E32 in *. clear GT1 GZ STK.
  lazymatch type of MUc with munch _ ?mm _ => transport_after_call usegs mm m' MUc WMc end. clear MUc WMc.
  replace (ret_pc (wz 0x19ec4)) with (wz 0x19ec4) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
  zs. br_true. do 2 zs. do 6 zs.
  release_frame FR STK' (bv_unsigned sp).
  zs.
  apply evt_done. unfold gi2_block_post. do 15 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [exact STK'|].
  split; [exact ZS'|]. split; [exact GA'|].
  split; [unfold gi_mid_post in GMh; eapply (rw_cells_transport usegs _ _ _ _ _ GMh MUm WMm);
          change (Z.of_nat (cells_size [CB 6992 (gi_zeros 6992)])) with 6992;
          cbn [disjoint_from]; repeat split; try exact I; lia|].
  change [C8 (wz 18446744069414584321); C4 (wz 0); CB 4 (gi_zeros 4)] with ([C8 (wz 18446744069414584321)] ++ [C4 (wz 0); CB 4 (gi_zeros 4)]).
  apply gi2_rw_cells_app. split; [exact GT'|]. change (Z.of_nat (cells_size [C8 (wz 18446744069414584321)])) with 8.
  replace (A + 7160 + 8) with (A + 7168) by lia. eassumption.
Qed.
