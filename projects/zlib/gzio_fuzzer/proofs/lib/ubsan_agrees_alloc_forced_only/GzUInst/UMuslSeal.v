(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UF_memcpy.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require F_memset.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UMuslSys UMuslStr.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Open Scope bv_scope.

Definition mkstemp_entry := 0x271cc%Z.
Definition seal_open_entry := 0x271d4%Z.
Definition seal_rom := 0x13188%Z.

Definition XS : list byte := repeat (Z_to_bv 8 88) 6.
Definition SEAL : list byte := map (Z_to_bv 8) [48; 48; 48; 48; 48; 48]%Z.
Definition SLASH : byte := Z_to_bv 8 47.

Lemma len_XS : length XS = 6%nat.
Proof. reflexivity. Qed.

Lemma len_SEAL : length SEAL = 6%nat.
Proof. reflexivity. Qed.


Local Ltac byte_neq H := apply (f_equal (@bv_unsigned 8)) in H; vm_compute in H; discriminate.

(** Step (deciding branches) until the pc is [pc], or no step applies. *)
Local Ltac go_until pc :=
  repeat (lazymatch goal with
          | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
          | _ => first [ if_true | if_false | step ]
          end).

Lemma XS_nonul : ~ In (Z_to_bv 8 0) XS.
Proof. intros H. unfold XS in H. apply repeat_spec in H. byte_neq H. Qed.

Lemma SEAL_nonul : ~ In (Z_to_bv 8 0) SEAL.
Proof. unfold SEAL. cbn [map In]. intros H. repeat destruct H as [H|H]; try contradiction; byte_neq H. Qed.

Lemma SEAL_noslash : ~ In SLASH SEAL.
Proof. unfold SEAL, SLASH. cbn [map In]. intros H. repeat destruct H as [H|H]; try contradiction; byte_neq H. Qed.

Lemma NUL_noslash : ~ In SLASH [Z_to_bv 8 0].
Proof. unfold SLASH. cbn [In]. intros H. destruct H as [H|H]; [byte_neq H | exact H]. Qed.

Lemma bytes_at_join3 : forall m A xs ys zs,
  bytes_at usegs m A xs -> bytes_at usegs m (A + Z.of_nat (length xs)) ys ->
  bytes_at usegs m (A + Z.of_nat (length xs) + Z.of_nat (length ys)) zs ->
  bytes_at usegs m A (xs ++ ys ++ zs).
Proof.
  intros m A xs ys zs H1 H2 H3. apply bytes_at_app. split; [exact H1|]. apply bytes_at_app. split; assumption.
Qed.

Lemma bytes_at_prefix : forall m A xs ys, bytes_at usegs m A (xs ++ ys) -> bytes_at usegs m A xs.
Proof. intros m A xs ys H. exact (proj1 (proj1 (bytes_at_app usegs m A xs ys) H)). Qed.

Lemma open_words_577 : In 577%Z open_words.
Proof. unfold open_words. cbn [In]. do 10 right. left. reflexivity. Qed.

(** The sealed open is the harness's [MKSTEMP_FLAGS] open: musl's O_LARGEFILE makes 577 the "w" word 33345. *)
Lemma open_tree_mkstemp : forall p, open_tree p 577 = open_tree p 33345.
Proof. reflexivity. Qed.

Lemma memrchr_res_absent : forall P0 bs c r, memrchr_res P0 bs c r -> ~ In c bs -> r = Z_to_bv 64 0.
Proof.
  intros P0 bs c r [[-> _] | (k & Hk & _ & Hn & _)] Hno; [reflexivity|].
  exfalso. apply Hno. eapply nth_error_In. exact Hn.
Qed.

(** memcpy (P/F_memcpy.v) with its addresses and count as plain integers, so its footprint is [(D, D + n)].
    [D], [S], [n], [src] and [junk] come first: [call] transports the caller's facts over the footprint before
    the premises are discharged, so they must be given with the lemma. *)
Definition memcpy_post_z (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (D : Z) (n : nat) (src : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(D, D + Z.of_nat n)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' D [CB n src].

Lemma memcpy_z : forall (D S : Z) (n : nat) (src junk : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  rw_cells usegs m D [CB n junk] ->
  bytes_at usegs m S src ->
  length src = n ->
  bv_unsigned a0 = D -> bv_unsigned a1 = S -> bv_unsigned a2 = Z.of_nat n ->
  (S + Z.of_nat n <= D \/ D + Z.of_nat n <= S)%Z ->
  mem_inv usegs m ->
  evt usegs (memcpy_post_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 D n src m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2f040) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros DST SRC LEN H0 H1 H2 SEP MI. subst D S n.
  eapply evt_mono.
  - eapply memcpy_spec_u; [exact SRC | rewrite H2, Nat2Z.id; reflexivity | rewrite H2, Nat2Z.id; exact DST
                         | rewrite H2; exact SEP | exact MI].
  - intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & RW & _).
    rewrite H2 in MU. rewrite H2, Nat2Z.id in RW.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. auto.
Qed.

(** memset(D, 0, n) (P/F_memset.v, musl's memset at 0x2ec24 in the patched link) in [memcpy_z]'s shape: the
    harness's zero-filled VLA cells (harness patch 03). *)
Definition memset_post_z (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (D : Z) (n : nat) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(D, D + Z.of_nat n)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' D [CB n (repeat (Z_to_bv 8 0%Z) n)].

Lemma memset_z : forall (D : Z) (n : nat) (junk : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  rw_cells usegs m D [CB n junk] ->
  bv_unsigned a0 = D -> bv_unsigned a1 = 0%Z -> bv_unsigned a2 = Z.of_nat n ->
  mem_inv usegs m ->
  evt usegs (memset_post_z ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 D n m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2f5c0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros DST H0 H1 H2 MI.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64%Z in R.
  rewrite <- (Z_to_bv_bv_unsigned a0), <- (Z_to_bv_bv_unsigned a1), <- (Z_to_bv_bv_unsigned a2), H0, H1, H2.
  eapply evt_mono.
  - apply (F_memset.memset_callZ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
             t6 F fc m D 0%Z (Z.of_nat n) junk); [rewrite Nat2Z.id; exact DST | exact MI | lia | lia | lia | lia].
  - intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM
                & MI' & RW).
    rewrite Nat2Z.id, Z.mod_0_l in RW by lia.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. auto.
Qed.

(** memset(D, C, n) for a byte [C] in [memcpy_z]'s shape: this build's seal, memset(t + k, '0', 6). *)
Definition memset_post_c (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 : word) (D C : Z) (n : nat) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(D, D + Z.of_nat n)]%Z m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ rw_cells usegs m' D [CB n (repeat (Z_to_bv 8 C) n)].

Lemma memset_c : forall (D C : Z) (n : nat) (junk : list byte)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  rw_cells usegs m D [CB n junk] ->
  bv_unsigned a0 = D -> bv_unsigned a1 = C -> bv_unsigned a2 = Z.of_nat n -> (0 <= C < 256)%Z ->
  mem_inv usegs m ->
  evt usegs (memset_post_c ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 D C n m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x2f5c0) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros DST H0 H1 H2 HC MI.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R. change (Z.of_N 64) with 64%Z in R.
  rewrite <- (Z_to_bv_bv_unsigned a0), <- (Z_to_bv_bv_unsigned a1), <- (Z_to_bv_bv_unsigned a2), H0, H1, H2.
  eapply evt_mono.
  - apply (F_memset.memset_callZ ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
             t6 F fc m D C (Z.of_nat n) junk); [rewrite Nat2Z.id; exact DST | exact MI | lia | lia | lia | lia].
  - intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM
                & MI' & RW).
    rewrite Nat2Z.id, (Z.mod_small C 256) in RW by lia.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'. auto.
Qed.

(** What the sealed mkstemp leaves: open's result in a0 and errno, the six sealed bytes, and nothing else
    written outside open's frame. *)
Definition mkstemp_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (errv : word) (lo T : Z) (m : word -> option byte) (v : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (cret v) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch [(bv_unsigned sp - 112, bv_unsigned sp); (T, T + 6); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 (cerrno v errv)]
    /\ rw_cells usegs m' T [CB 6 SEAL]
    /\ (3 <= v <= 4096 \/ -4095 <= v <= -1)%Z.

(** [__wrap_mkstemp(a0)] on the template [pre ++ "XXXXXX" ++ NUL] (then [slack], the bytes strlen's word read
    may touch), the X's at [T]. *)
Lemma mkstemp_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 F fc m (pre slack : list byte) (T : Z) (errv canary : word) (lo : Z),
  stk usegs m lo (bv_unsigned sp) ->
  bytes_at usegs m (bv_unsigned a0) pre ->
  T = (bv_unsigned a0 + Z.of_nat (length pre))%Z ->
  rw_cells usegs m T [CB 6 XS] ->
  bytes_at usegs m (T + 6) [Z_to_bv 8 0] ->
  bytes_at usegs m (T + 7) slack ->
  ~ In (Z_to_bv 8 0) pre ->
  ~ In SLASH pre ->
  ((- (T + 7)) mod 8 <= Z.of_nat (length slack))%Z ->
  (Z.of_nat (length pre) < 2^40)%Z ->
  rw_cells usegs m (errno_addr tp) [C4 errv] ->
  rw_cells usegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] ->
  rw_cells usegs m ssp_guard [C8 canary] ->
  mem_inv usegs m ->
  (lo <= bv_unsigned sp - 112)%Z ->
  (bv_unsigned sp <= bv_unsigned a0)%Z ->
  (errno_addr tp + 4 <= bv_unsigned sp - 112)%Z ->
  (ssp_guard + 8 <= bv_unsigned sp - 112)%Z ->
  (errno_addr tp + 4 <= ssp_guard \/ ssp_guard + 8 <= errno_addr tp)%Z ->
  (got_ssp + 8 <= errno_addr tp \/ errno_addr tp + 4 <= got_ssp)%Z ->
  (164 <= bv_unsigned tp)%Z ->
  impl usegs (at_node usegs) (open_tree (pre ++ SEAL) 577)
       (epost (mkstemp_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv lo T m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 0x271cc) fc None m (seg_rom usegs)).
Proof.
  intros until lo. intros ST PRE ET DST NUL SLK NONUL NOSL PAD SMALL ERR GOT SSP MI LO SEPT SEP1 SEP4 SEP5 SEP6 TP.
  pose proof (bytes_at_bound _ _ _ _ PRE) as PB.
  pose proof (bytes_at_bound _ _ _ _ SLK) as SB.
  assert (POS : (ssp_guard + 8 <= bv_unsigned a0)%Z) by lia.
  assert (POS0 : (0 < bv_unsigned a0)%Z) by (unfold ssp_guard in POS; lia).
  assert (GS : (got_ssp + 8 <= ssp_guard)%Z) by (unfold got_ssp, ssp_guard; lia).
  assert (POSR : (seal_rom + 6 <= bv_unsigned a0)%Z) by (unfold seal_rom, ssp_guard in *; lia).
  assert (NONUL2 : ~ In (Z_to_bv 8 0) (pre ++ XS)).
  { intros H. apply in_app_or in H as [H|H]; [exact (NONUL H) | exact (XS_nonul H)]. }
  assert (PAD2 : ((- (bv_unsigned a0 + Z.of_nat (length (pre ++ XS)) + 1)) mod 8 <= Z.of_nat (length slack))%Z).
  { rewrite length_app, len_XS. replace (bv_unsigned a0 + Z.of_nat (length pre + 6) + 1)%Z with (T + 7)%Z by lia.
    exact PAD. }
  subst T.
  pose proof (munch_refl [(bv_unsigned sp - 112, bv_unsigned sp);
                          (bv_unsigned a0 + Z.of_nat (length pre), bv_unsigned a0 + Z.of_nat (length pre) + 6);
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  iprefix.
  do 2 step.
  carve_frame 32%nat ST.
  do 4 step. step. if_false. step. step. if_false. do 2 step.
  lazymatch type of DST with rw_cells ?sg ?mm _ _ =>
    assert (TPL : bytes_at sg mm (bv_unsigned a0) ((pre ++ XS) ++ Z_to_bv 8 0 :: slack)) end.
  { rewrite <- app_assoc. apply bytes_at_join3; [exact PRE | exact (rw_cells_bytes_at _ _ _ _ DST) |].
    rewrite len_XS. change (Z_to_bv 8 0 :: slack) with ([Z_to_bv 8 0] ++ slack).
    apply bytes_at_app. split; [exact NUL|]. cbn [length]. replace (_ + 6 + 1)%Z with (bv_unsigned a0 + Z.of_nat (length pre) + 7)%Z by lia.
    exact SLK. }
  call strlen_spec; [exact TPL | exact NONUL2 | exact PAD2 | assumption | ].
  rewrite length_app, len_XS.
  step. step. if_cases K; zify_cond K; [| exfalso; rewrite ?unsigned_lit in K by lia; lia].
  do 6 step.
  rewrite (unsigned_lit (bv_unsigned a0 + Z.of_nat (length pre + 6))) by lia.
  replace (bv_unsigned a0 + Z.of_nat (length pre + 6) - 0 + -6)%Z with (bv_unsigned a0 + Z.of_nat (length pre))%Z by lia.
  pose proof (rw_cells_bytes_at _ _ _ _ DST) as XB. cbn [cells_bytes cbytes] in XB. rewrite ?app_nil_r in XB.
  pose proof (u8ro_read usegs _ _ XS 0 (Z_to_bv 8 88) _ XB eq_refl ltac:(lia) eq_refl) as RD0.
  pose proof (u8ro_read usegs _ _ XS 1 (Z_to_bv 8 88) _ XB eq_refl ltac:(lia) eq_refl) as RD1.
  pose proof (u8ro_read usegs _ _ XS 2 (Z_to_bv 8 88) _ XB eq_refl ltac:(lia) eq_refl) as RD2.
  pose proof (u8ro_read usegs _ _ XS 3 (Z_to_bv 8 88) _ XB eq_refl ltac:(lia) eq_refl) as RD3.
  pose proof (u8ro_read usegs _ _ XS 4 (Z_to_bv 8 88) _ XB eq_refl ltac:(lia) eq_refl) as RD4.
  pose proof (u8ro_read usegs _ _ XS 5 (Z_to_bv 8 88) _ XB eq_refl ltac:(lia) eq_refl) as RD5.
  (* this build's seal: li a1, 48; li a2, 6; jal memset *)
  go_until 160324%Z.
  clear RD0 RD1 RD2 RD3 RD4 RD5 XB.
  do 3 step.
  call (memset_c (bv_unsigned a0 + Z.of_nat (length pre)) 48 6 XS); [ exact DST | rewrite unsigned_lit by lia; reflexivity
                 | rewrite unsigned_lit by lia; reflexivity | rewrite unsigned_lit by lia; reflexivity
                 | lia | assumption | ].
  lazymatch goal with H : rw_cells _ _ _ [CB 6 (repeat _ 6)] |- _ => rename H into SLC end.
  change (repeat (Z_to_bv 8 48) 6) with SEAL in SLC.
  do 3 step.
  lazymatch type of SLC with rw_cells ?sg ?mm _ _ =>
    assert (TPL : bytes_at sg mm (bv_unsigned a0) ((pre ++ SEAL) ++ Z_to_bv 8 0 :: slack)) end.
  { rewrite <- app_assoc. apply bytes_at_join3; [exact PRE | exact (rw_cells_bytes_at _ _ _ _ SLC) |].
    rewrite len_SEAL. change (Z_to_bv 8 0 :: slack) with ([Z_to_bv 8 0] ++ slack).
    apply bytes_at_app. split; [exact NUL|]. cbn [length]. replace (_ + 6 + 1)%Z with (bv_unsigned a0 + Z.of_nat (length pre) + 7)%Z by lia.
    exact SLK. }
  assert (NONUL3 : ~ In (Z_to_bv 8 0) (pre ++ SEAL)).
  { intros H. apply in_app_or in H as [H|H]; [exact (NONUL H) | exact (SEAL_nonul H)]. }
  assert (PAD3 : ((- (bv_unsigned a0 + Z.of_nat (length (pre ++ SEAL)) + 1)) mod 8 <= Z.of_nat (length slack))%Z).
  { rewrite length_app, len_SEAL. rewrite length_app, len_XS in PAD2. exact PAD2. }
  call_sp strrchr_spec; [ exact ST | exact TPL | exact NONUL3 | exact PAD3 | rewrite length_app, len_SEAL; lia
                        | lazymatch goal with |- _ = bv_unsigned ?c => unify c SLASH end; vm_compute; reflexivity
                        | lia | right; lia | assumption | ].
  try clear ST. rename PC into ST.
  lazymatch goal with H : memrchr_res _ _ _ ?r |- _ =>
    apply memrchr_res_absent in H; [subst r | ] end.
  2:{ intros Hin. apply in_app_or in Hin as [Hin|Hin]; [apply in_app_or in Hin as [Hin|Hin]|].
      - exact (NOSL Hin). - exact (SEAL_noslash Hin). - exact (NUL_noslash Hin). }
  go_until 163220%Z.
  release_frame FR ST (bv_unsigned sp).
  lazymatch type of TPL with bytes_at _ ?mm _ _ =>
    assert (PATH : bytes_at usegs mm (bv_unsigned a0) ((pre ++ SEAL) ++ [Z_to_bv 8 0])) end.
  { apply (bytes_at_prefix _ _ _ slack). rewrite <- app_assoc. exact TPL. }
  ihere.
  eapply impl_epost_mono.
  { eapply open_spec;
      [ exact open_words_577 | exact ST | exact PATH | exact NONUL3 | exact ERR | exact GOT | exact SSP | assumption
      | reflexivity | lia | left; lia | right; lia | right; lia | lia | exact SEP5 | exact SEP6 | exact TP ]. }
  intros v ms' PO. unfold open_post in PO.
  destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E
                  & MUo & WMo & MIo & STo & ERRo & RNG).
  subst ms'.
  lazymatch type of MUo with munch _ ?mm ?mm' => transport_after_call usegs mm mm' MUo WMo end.
  sys_finish.
Qed.
