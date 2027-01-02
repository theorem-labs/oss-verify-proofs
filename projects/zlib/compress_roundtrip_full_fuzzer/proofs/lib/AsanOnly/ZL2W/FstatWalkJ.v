(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.FstatWalkJ: the walk of fstat(fd, st) from musl's fstat to the return, for every answer the harness's
    decode accepts.  NEW.
    [fstat_walkJ]: from RtSymsA.s_fstat + 0 (0 <= fd: the tail call to fstatat(fd, "", st, AT_EMPTY_PATH), a 192-byte
    frame with the stack protector; with the flag AT_EMPTY_PATH and the empty name it issues the fstat syscall on the
    kernel's struct stat in its own frame, 160 bytes below the caller's sp) to the trap 80, where the state is at the
    node NFstat fd (sp - 160); then for each answer that RtMSpec.dec_fstat_rt decodes, the walk back:
    - a refusal other than EBADF: __syscall_ret stores the errno and answers -1;
    - a struct stat (128 bytes at the kernel's buffer): the members are copied out to st (zero at the two padding
      members and the unused tail), __syscall_ret answers 0.
    Every path checks fstatat's canary.  The post [fstw_post] is the J contract's without ART; st's mode word is the
    kernel's st_mode on a delivery, and the act's bool is "a delivery of a regular file".  The byte lemmas for the
    struct copy are ZL2L/RtSysW's (generic in the image). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Spec.Canon.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Stdio.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM2FileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtM2FileDefsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_open.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_read.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.

(** ** byte lemmas for the struct stat copy (ZL2L/RtSysW's, generic in the image) *)

Lemma fw_le_of_le : forall l : list byte, Z_to_le_bytes (length l) (bytes_le_to_Z l) = l.
Proof.
  induction l as [|b l IH]; [reflexivity|].
  cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. unfold bv_modulus in Hb.
  assert (H8 : (2 ^ 8 = 256)%Z) by reflexivity.
  change (2 ^ Z.of_N 8)%Z with (2 ^ 8)%Z in Hb.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned, bv_wrap8_mod.
    apply Z.bits_inj'. intros i Hi.
    destruct (Z.lt_ge_cases i 8) as [Hi8|Hi8].
    + rewrite Z.mod_pow2_bits_low by lia. rewrite Z.lor_spec, Z.shiftl_spec by lia.
      rewrite (Z.testbit_neg_r _ (i - 8)) by lia. apply orb_false_r.
    + rewrite Z.mod_pow2_bits_high by lia.
      rewrite <- (Z.mod_small (bv_unsigned b) (2 ^ 8)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z l) 8)) 8) with (bytes_le_to_Z l); [exact IH|].
    apply Z.bits_inj'. intros i Hi. rewrite Z.shiftr_spec by lia. rewrite Z.lor_spec, Z.shiftl_spec by lia.
    replace (i + 8 - 8)%Z with i by lia.
    rewrite <- (Z.mod_small (bv_unsigned b) (2 ^ 8)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma fw_le_nonneg : forall l : list byte, (0 <= bytes_le_to_Z l)%Z.
Proof.
  induction l as [|b l IH]; cbn [bytes_le_to_Z]; [lia|].
  pose proof (bv_unsigned_in_range 8 b) as Hb.
  apply Z.lor_nonneg. split; [lia| apply Z.shiftl_nonneg; exact IH].
Qed.

Lemma fw_le8_rt : forall l : list byte, length l = 8%nat -> le8 (le_bytes_to_word l) = l.
Proof.
  intros l Hl. unfold le8, word_to_le_bytes, le_bytes_to_word. rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z.
  rewrite Z_to_le_bytes_mod by lia. pose proof (fw_le_of_le l) as E. rewrite Hl in E. exact E.
Qed.

Lemma fw_le4_rt : forall l : list byte, length l = 4%nat -> le4 (Z_to_bv 64 (bytes_le_to_Z l)) = l.
Proof.
  intros l Hl. unfold le4. rewrite Z_to_bv_unsigned.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z.
  rewrite Z_to_le_bytes_mod by lia. pose proof (fw_le_of_le l) as E. rewrite Hl in E. exact E.
Qed.

Lemma fw_le4_bound : forall l : list byte, length l = 4%nat -> (0 <= bytes_le_to_Z l < 2 ^ 32)%Z.
Proof.
  intros l Hl. pose proof (fw_le_nonneg l) as N.
  pose proof (bytes_le_to_Z_of_le_bytes 4 (bytes_le_to_Z l) N) as E.
  pose proof (fw_le_of_le l) as R. rewrite Hl in R. rewrite R in E.
  change (2 ^ (8 * Z.of_nat 4))%Z with (2 ^ 32)%Z in E.
  rewrite E. apply Z.mod_pos_bound. reflexivity.
Qed.

Lemma fw_recell : forall segs m A cs cs',
  rw_cells segs m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> rw_cells segs m A cs'.
Proof.
  intros segs m A cs cs' [[Hwf Hb] Hw] Hwf' Hbe.
  split; [split; [exact Hwf'| rewrite Hbe; exact Hb]|].
  rewrite <- (cells_bytes_length cs' Hwf'), Hbe, (cells_bytes_length cs Hwf). exact Hw.
Qed.

Lemma fw_drop0 : forall segs m A n bs x, rw_cells segs m A [CB n bs; CB 0 x] -> rw_cells segs m A [CB n bs].
Proof.
  intros segs m A n bs x H. pose proof H as [[[W1 [W2 _]] _] _]. cbn [cell_wf] in W1, W2.
  destruct x as [|? ?]; [|cbn in W2; discriminate W2].
  eapply fw_recell; [exact H| |].
  - cbn. split; [exact W1| exact I].
  - cbn. rewrite !app_nil_r. reflexivity.
Qed.

Lemma fw_join : forall (n k k' : nat) (bs : list byte), k' = (k + n)%nat ->
  firstn n (skipn k bs) ++ skipn k' bs = skipn k bs.
Proof. intros n k k' bs ->. rewrite Nat.add_comm, <- skipn_skipn. apply firstn_skipn. Qed.

(** the kernel's struct stat [bs] as the cells musl's copy reads: the eight-byte members as words, st_blksize as a
    four-byte word, the padding and the unused tail as bytes *)
Definition fkw (bs : list byte) (k : nat) : word := le_bytes_to_word (firstn 8 (skipn k bs)).
Definition fkw4 (bs : list byte) (k : nat) : word := Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn k bs))).

Definition fkcells (bs : list byte) : list cell :=
  [C8 (fkw bs 0); C8 (fkw bs 8); C8 (fkw bs 16); C8 (fkw bs 24); C8 (fkw bs 32); CB 8 (firstn 8 (skipn 40 bs));
   C8 (fkw bs 48); C4 (fkw4 bs 56); CB 4 (firstn 4 (skipn 60 bs)); C8 (fkw bs 64); C8 (fkw bs 72); C8 (fkw bs 80);
   C8 (fkw bs 88); C8 (fkw bs 96); C8 (fkw bs 104); C8 (fkw bs 112); CB 8 (skipn 120 bs)].

Lemma fkcells_ok : forall segs m A bs, length bs = 128%nat -> rw_cells segs m A [CB 128 bs] ->
  rw_cells segs m A (fkcells bs).
Proof.
  intros segs m A bs HL H. eapply fw_recell; [exact H| |].
  - unfold fkcells. cbn [cells_wf cell_wf]. rewrite !firstn_length, !skipn_length, HL.
    repeat split; try reflexivity.
  - unfold fkcells, fkw, fkw4. cbn [cells_bytes cbytes].
    rewrite !fw_le8_rt, !fw_le4_rt by (rewrite firstn_length, skipn_length, HL; reflexivity).
    rewrite !app_nil_r.
    rewrite (fw_join 8 112 120), (fw_join 8 104 112), (fw_join 8 96 104), (fw_join 8 88 96), (fw_join 8 80 88),
      (fw_join 8 72 80), (fw_join 8 64 72), (fw_join 4 60 64), (fw_join 4 56 60), (fw_join 8 48 56),
      (fw_join 8 40 48), (fw_join 8 32 40), (fw_join 8 24 32), (fw_join 8 16 24), (fw_join 8 8 16),
      (fw_join 8 0 8) by reflexivity.
    reflexivity.
Qed.

(** after the copy: st_mode (four bytes at 16) as a C4 cell *)
Lemma fw_mode_cells : forall segs m A x0 x8 rest bs, length bs = 128%nat -> cells_size rest = 104%nat ->
  rw_cells segs m A (C8 x0 :: C8 x8 :: C8 (fkw bs 16) :: rest) ->
  rw_cells segs m A [CB 16 (le8 x0 ++ le8 x8); C4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 16 bs))));
                     CB 108 (skipn 4 (le8 (fkw bs 16)) ++ cells_bytes rest)].
Proof.
  intros segs m A x0 x8 rest bs HL HR H.
  pose proof H as [[[_ [_ [_ WR]]] _] _].
  assert (CORE : le4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 16 bs)))) ++ skipn 4 (le8 (fkw bs 16))
                 = le8 (fkw bs 16)).
  { rewrite fw_le4_rt by (rewrite firstn_length, skipn_length, HL; reflexivity).
    unfold fkw. rewrite fw_le8_rt by (rewrite firstn_length, skipn_length, HL; reflexivity).
    replace (firstn 4 (skipn 16 bs)) with (firstn 4 (firstn 8 (skipn 16 bs))) by (rewrite firstn_firstn; reflexivity).
    apply firstn_skipn. }
  eapply fw_recell; [exact H| |].
  - cbn [cells_wf cell_wf]. rewrite !app_length, skipn_length, !length_le8, (cells_bytes_length rest WR), HR.
    repeat split; try reflexivity.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r.
    rewrite <- (app_assoc (le8 x0) (le8 x8)). f_equal. f_equal.
    rewrite (app_assoc (le4 _) (skipn 4 (le8 (fkw bs 16)))). f_equal. exact CORE.
Qed.

(** a struct the callee left as it was, in the same form *)
Lemma fw_cb128_mode : forall segs m A junk, rw_cells segs m A [CB 128 junk] ->
  rw_cells segs m A [CB 16 (firstn 16 junk); C4 (Z_to_bv 64 (bytes_le_to_Z (firstn 4 (skipn 16 junk))));
                     CB 108 (skipn 20 junk)].
Proof.
  intros segs m A junk H. pose proof H as [[[HL _] _] _]. cbn [cell_wf] in HL.
  eapply fw_recell; [exact H| |].
  - cbn [cells_wf cell_wf]. rewrite firstn_length, skipn_length, HL. repeat split; try reflexivity.
  - cbn [cells_bytes cbytes]. rewrite fw_le4_rt by (rewrite firstn_length, skipn_length, HL; reflexivity).
    rewrite !app_nil_r. rewrite (fw_join 4 16 20) by reflexivity. apply firstn_skipn.
Qed.

(** the mode word's bound, and the act's bool at a delivery (Uapi.stat_is_reg reads the same four bytes) *)
Lemma fw_mode_bound : forall bs, length bs = 128%nat ->
  0 <= bytes_le_to_Z (firstn 4 (skipn 16 bs)) < 2 ^ 32.
Proof. intros bs HL. apply fw_le4_bound. rewrite firstn_length, skipn_length, HL. reflexivity. Qed.

Lemma fw_cb128_post : forall segs m A junk, rw_cells segs m A [CB 128 junk] ->
  exists j1 j2 MODE, rw_cells segs m A [CB 16 j1; C4 (Z_to_bv 64 MODE); CB 108 j2] /\ 0 <= MODE < 2 ^ 32.
Proof.
  intros segs m A junk H. pose proof H as [[[HL _] _] _]. cbn [cell_wf] in HL.
  exists (firstn 16 junk), (skipn 20 junk), (bytes_le_to_Z (firstn 4 (skipn 16 junk))).
  split; [exact (fw_cb128_mode segs m A junk H)| apply fw_mode_bound; exact HL].
Qed.

Lemma fw_is_reg : forall bs,
  Uapi.stat_is_reg bs = (Z.land (bytes_le_to_Z (firstn 4 (skipn 16 bs))) 61440 =? 32768).
Proof. reflexivity. Qed.

(** the decode's two kinds of answers *)
Lemma fw_dec : forall kb rsp a, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.dec_fstat_rt
  kb rsp = Some a ->
  (exists e, rsp = efferr e /\ 1 <= e <= 4095 /\ e <> 9 /\ a = false)
  \/ (exists bs, rsp = mkEffectU (Z_to_bv 64 0) [(Z_to_bv 64 kb, bs)] [] [] [] [] /\ length bs = 128%nat
                 /\ a = Uapi.stat_is_reg bs).
Proof.
  intros kb [r ws zs us cs ci] a H. unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.dec_fstat_rt in H.
  destruct ws as [|[a0 bs] [|? ?]]; try discriminate.
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate].
    destruct (errno_of r) as [e|] eqn:E; [|discriminate].
    destruct (Z.eqb_spec e LinuxProcessSemantics.LinuxProcessSem.State.EBADF) as [_|NE]; [discriminate|].
    injection H as <-. apply errno_of_Some in E as [-> He]. left. exists e.
    split; [reflexivity|]. split; [exact He|]. split; [exact NE| reflexivity].
  - destruct zs; [|discriminate]. destruct us; [|discriminate]. destruct cs; [|discriminate].
    destruct ci; [|discriminate].
    destruct (bv_eqb a0 (Z_to_bv 64 kb)) eqn:E1; [|discriminate].
    destruct (Z.eqb_spec (bv_unsigned r) 0) as [R0|]; [|discriminate].
    destruct (Z.eqb_spec (Z.of_nat (length bs)) 128) as [L|]; [|discriminate].
    cbn [andb] in H. injection H as <-. unfold bv_eqb in E1. apply Z.eqb_eq in E1. apply bv_eq in E1. subst a0.
    right. exists bs. split; [|split; [lia| reflexivity]]. f_equal. apply bv_eq. rewrite R0. rewrite unsigned_lit by lia.
    reflexivity.
Qed.

(** the walk's post at an answer decoded as [a]: the J contract's post without ART *)
Definition fstw_post (sp lo ST : Z) (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (m : mem) (a : bool)
    : machine_state -> Prop :=
  fun ms' => exists (m' : mem) (x : word) (res MODE : Z) (j1 j2 : list byte),
    ret_stF ra (Z_to_bv 64 sp) gp (Z_to_bv 64 TP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 res) m' ms'
    /\ munch [(sp - RT_STACK, sp); (ERRNO_A, ERRNO_A + 4); (ST, ST + 128)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo sp
    /\ rw_cells asegs m' ERRNO_A [C4 x]
    /\ rw_cells asegs m' ST [CB 16 j1; C4 (Z_to_bv 64 MODE); CB 108 j2] /\ 0 <= MODE < 2 ^ 32
    /\ (res = 0 \/ res = -1)
    /\ (a = true <-> (res = 0 /\ (Z.land MODE 61440 =? 32768) = true)).

(* a branch on a closed condition: compute it *)
Local Ltac if_lit := lazymatch goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
  let v := eval vm_compute in c in
  lazymatch v with
  | true => replace c with true by (vm_compute; reflexivity)
  | false => replace c with false by (vm_compute; reflexivity)
  end; cbv_concl_iota end.

(* one step; a store of a literal word is first written as le8 (the walks' form), then the cells are updated *)
Local Ltac st := step;
  try (lazymatch goal with |- context [Z_to_le_bytes 8 ?x] => change (Z_to_le_bytes 8 x) with (le8 (Z_to_bv 64 x)) end);
  try mem_after_store.

Lemma fw_signed_small : forall z, 0 <= z < 2 ^ 63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z Hz. unfold bv_signed. rewrite unsigned_lit by lia. apply bv_swrap_small.
  change (bv_half_modulus 64) with (2^63). lia.
Qed.

(* a [bne] on the sign-extended errno result that falls through would need the result to equal the other side *)
Local Ltac fw_kill_ne K :=
  exfalso; rewrite ?sextw_errno in K by lia; apply Bool.negb_false_iff in K; unfold bv_eqb in K;
  apply Z.eqb_eq in K; rewrite ?unsigned_errno_ret in K by lia;
  try change (bv_unsigned (Z_to_bv 64 (-9))) with (2 ^ 64 - 9)%Z in K;
  try change (bv_unsigned (Z_to_bv 64 0)) with 0%Z in K;
  lia.

Section FstatWalkJ.

Lemma fstat_walkJ : forall (sp SB fd : Z) (ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : fcsr0) (m : mem) (lo : Z) (g errv : word) (jk : list byte),
  stk asegs m lo sp -> SEGTOP_A <= lo -> lo + RT_STACK <= sp -> sp < 2^47 ->
  3 <= fd < 2^31 -> 0 <= SB -> SB mod 8 = 0 ->
  ro_cells asegs m GOT_SSP [C8 (Z_to_bv 64 SSP_GUARD)] -> ro_cells asegs m SSP_GUARD [C8 g] ->
  mem_inv asegs m ->
  rw_cells asegs m ERRNO_A [C4 errv] -> rw_cells asegs m SB [CB 128 jk] -> (SB + 128 <= lo \/ sp <= SB) ->
  (SB + 128 <= ERRNO_A \/ ERRNO_A + 4 <= SB) -> (SB + 128 <= SSP_GUARD \/ SSP_GUARD + 8 <= SB) ->
  evt asegs (fun ms1 => at_node asegs (NFstat fd (sp - 160)) ms1 /\
      forall rsp a, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.dec_fstat_rt (sp - 160)
        rsp = Some a ->
        evt asegs (fstw_post sp lo SB ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m a) (nret ms1 rsp))
    (entry_st ra (Z_to_bv 64 sp) gp (Z_to_bv 64 TP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 fd) (Z_to_bv 64 SB) a2 a3 a4 a5 a6 a7
       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
       (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileDefsA.rta_fcallee_pc
         OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM2FileDefs.RFFstat) m).
Proof.
  intros until jk. intros ST LO0 LO UT FD SB0 SBA G1 G2 MI ERR DST DLO DER DSSP.
  unfold ERRNO_A, TP_A in *.
  lazymatch type of ERR with rw_cells _ _ ?a _ => let v := eval vm_compute in a in change a with v in ERR end.
  unfold entry_st, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtM2FileDefsA.rta_fcallee_pc.
  pose proof ST as (STa & STb & _).
  pose proof (rw_cells_below asegs m SB [CB 128 jk] MI DST ltac:(cbn; lia)) as TOP.
  cbn [cells_size csize] in TOP. unfold UTOP in TOP.
  pose proof (munch_refl [(sp - RT_STACK, sp); (ERRNO_A, ERRNO_A + 4); (SB, SB + 128)] m) as MU.
  unfold ERRNO_A, TP_A in MU. lazymatch type of MU with context [(?a, ?b) :: (SB, SB + 128) :: nil] =>
    let v := eval vm_compute in a in let w := eval vm_compute in b in change a with v in MU; change b with w in MU end.
  pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; unfold RT_STACK, SEGTOP_A in *; lia).
  assert (EUS : bv_unsigned (Z_to_bv 64 SB) = SB) by (apply unsigned_lit; lia).
  unfold RT_STACK, SEGTOP_A in *.
  unfold GOT_SSP, SSP_GUARD in *.
  replace (sp - 160) with (sp + -160) by lia.
  carve_frame 32%nat ST. rename FR into FRa.
  carve_frame 128%nat ST. rename FR into FRk.
  carve_frame 32%nat ST. rename FR into FRb.
  (* fstat: 0 <= fd, the tail call *)
  step. if_cases K0.
  { exfalso. unfold bv_lts in K0. apply Z.ltb_lt in K0. rewrite !fw_signed_small in K0 by lia. lia. }
  do 5 step.
  (* fstatat: the frame, the stack protector's word, 0 <= fd, AT_EMPTY_PATH, the empty name *)
  do 9 step.
  step. if_cases K1.
  { exfalso. unfold bv_lts in K1. apply Z.ltb_lt in K1. rewrite !fw_signed_small in K1 by lia. lia. }
  do 2 step. if_cases Kc; [vm_compute in Kc; discriminate Kc|].
  do 2 step. if_cases Kz; [|vm_compute in Kz; discriminate Kz].
  do 4 step.
  step_ecall.
  split.
  { at_node_solve. all: unfold Uapi.STAT_SIZE.
    all: first [ lia
               | lazymatch goal with |- wr_at ?segs ?m ?A ?n =>
                   match goal with H : rw_cells segs m A ?cs |- _ =>
                     apply (rw_cells_wr_at segs m A cs n H); cbn [cells_size csize]; lia end end ]. }
  intros rsp a Hdec. apply fw_dec in Hdec.
  destruct Hdec as [(e & -> & He & HE9 & ->) | (bs & -> & HL & ->)].
  - (* a refusal other than EBADF: -1, errno the syscall's *)
    unfold efferr, eff0. sys_nret.
    do 3 step. if_cases K2; [| fw_kill_ne K2].
    do 2 step. if_cases K3; [| fw_kill_ne K3].
    do 2 step.
    rewrite ?sextw_errno by lia.
    (* __syscall_ret: a refusal, so the errno store through __errno_location and -1 *)
    carve_frame 16%nat ST. rename FR into FRs.
    do 2 step. step. if_cases K4.
    { exfalso. unfold bv_ltu in K4. rewrite unsigned_errno_ret in K4 by lia. apply Z.ltb_lt in K4.
      lazymatch type of K4 with context [bv_unsigned ?w] =>
        let v := eval vm_compute in (bv_unsigned w) in change (bv_unsigned w) with v in K4 end. lia. }
    do 14 st.
    release_frame FRs ST (sp + -192).
    (* fstatat's canary check and return *)
    do 3 step. if_false. do 6 step.
    release_frame FRb ST (sp + -160). release_frame FRk ST (sp + -32). release_frame FRa ST sp.
    destruct (fw_cb128_post _ _ _ _ DST) as (j1 & j2 & MODE & DSTm & MB).
    apply evt_done. unfold fstw_post. do 6 eexists.
    split; [do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|]. split; [exact ERR|].
    split; [exact DSTm|]. split; [exact MB|]. split; [right; reflexivity|].
    split; [intros HH; discriminate HH| intros (HH & _); lia].
  - (* a struct stat: copied out member by member, 0 *)
    sys_nret.
    rewrite HL in FRk. cbn [Nat.sub] in FRk. apply fw_drop0 in FRk. apply (fkcells_ok _ _ _ bs HL) in FRk.
    unfold fkcells in FRk.
    do 3 step. if_cases K2; [| vm_compute in K2; discriminate K2].
    do 2 step. if_cases K3; [vm_compute in K3; discriminate K3|].
    step.
    (* the fourteen loads from the kernel's struct, then the sixteen stores to st *)
    do 14 step.
    do 5 step.
    st.
    step. step. step.
    do 7 step.
    st.
    pose proof (fun HR => fw_mode_cells _ _ _ _ _ _ bs HL HR DST) as DSTm. specialize (DSTm eq_refl). clear DST.
    pose proof (fw_mode_bound bs HL) as MB.
    do 2 step.
    (* __syscall_ret: 0 is no refusal *)
    do 2 step. step. if_lit. step.
    do 3 step. if_false. do 6 step.
    release_frame FRb ST (sp + -160). release_frame FRk ST (sp + -32). release_frame FRa ST sp.
    apply evt_done. unfold fstw_post. do 6 eexists.
    split; [do 16 eexists; reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|]. split; [exact ERR|].
    split; [exact DSTm|]. split; [exact MB|]. split; [left; reflexivity|].
    rewrite fw_is_reg. split; [intros HH; split; [reflexivity| exact HH]| intros (_ & HH); exact HH].
Qed.

End FstatWalkJ.
