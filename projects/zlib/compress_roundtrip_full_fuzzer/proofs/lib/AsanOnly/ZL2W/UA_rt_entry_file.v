(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UA_rt_entry_file.v: LLVMFuzzerTestOneInput.file's statements for zlib-compress_roundtrip_full_fuzzer-repro-asan.
              (             group A1,           ): WRITTEN ANEW on the v6 harness (the release build), replacing the A
   walk of the unpatched link (md5                                 ).  The v6 file pass is new code: the name is checked
   against "sys" / "proc" (bcmp) and then getcwd(buf, 2) must fail with ERANGE, and each open is followed by fstat and an
   S_ISREG test (the struct stat's shadow is unpoisoned around them).  The segments mirror the plain v6 walk
   ZL2W/U_rt_entry_file.v (lffa_X <-> lff_X) and the ASan+UBSan v6 walk ZL2W/UB_rt_entry_file.v (lffa_X <-> lffb_X);
   cuts that exist only in the sanitizer builds carry the prefix ext_ (lffa_ext_X), as in the B walk.  Every program
   point is symbol + offset of the v6 asan build (ZL2W/RtSymsA; [symaddr] elaborates to the number).
   The frame: s1 = the spill slots (slot 8 = F0 + 688 = the run record r, slot 16 = F0 + 512 = getcwd's buffer, slot
   24 = F0 + 528 = the struct stat, slot 48 = F0 + 1120 = d[], slot 56 = F0 + 1072 = the plan), s3 = shad F0, s4 = the
   fake-stack frame FK (or 0), s5 = SHB, s11 = F0 (the 1568-byte ASan frame).  In the file pass s9 = the name P, s7 =
   its length N, s2 = the path copy C (then r), s8 = the struct stat (then the running total), s6 = FD0, s7 = FD1 once
   opened, s9 = BUF, s10 = k.  Shadow bytes of the frame: 64 = getcwd's 2-byte buffer, 66 .. 81 = the struct stat,
   86 .. 125 = r, 134 .. 187 = the plan.  The malloc calls are __wrap_malloc with a NULL test (NULL goes to abort,
   which the composition does not walk: each segment after a malloc takes the non-NULL answer as a premise).  Every
   exit ends at the frame's release call (+ 0xcc0 / + 0xcd0); lffa_ext_fx1 / lffa_ext_fx2 are the returns after it.
   The sanitizer reports are excluded by the premises. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_entry_file Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 Asan.ZL2W.UA_run_end AsanOnly.ZL2W.UA_run_init
  AsanOnly.ZL2W.UA_inflate_call AsanOnly.ZL2W.UA_deflate_step AsanOnly.ZL2W.UA_stream_done AsanOnly.ZL2W.UA_rt_alloc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtSymsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.Byte_stores.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation symaddr x := ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
(** the load of a shadow byte that stays a variable *)
Local Ltac load_sh :=
  match goal with
  | |- context [ov_read_bytes psegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      match goal with
      | H : ro_cells psegs m (Z.shiftr E 3 + SHB) [C1 ?b] |- _ => is_var b;
          rewrite (sh_rd1 psegs m E b (Z_to_bv 64 (Z.shiftr E 3 + SHB)) H eq_refl)
      end
  end; load_post.
Local Ltac solve_load ::=
  first [ load_sh | solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base
    | solve_load_image ].

Lemma lffa_le1_m8 : le1 (wz (-8)) = [Z_to_bv 8 (-8)].
Proof. unfold le1. cbn [Z_to_le_bytes]. f_equal.
  all: first [ (apply Z_to_bv8_mod; rewrite unsigned_lit_wrap; vm_compute; reflexivity) | reflexivity | (cbn; reflexivity) ]. Qed.
Lemma lffa_le1_0 : le1 (wz 0) = [Z_to_bv 8 0].
Proof. unfold le1. cbn [Z_to_le_bytes]. f_equal.
  all: first [ (apply Z_to_bv8_mod; rewrite unsigned_lit_wrap; vm_compute; reflexivity) | reflexivity | (cbn; reflexivity) ]. Qed.
Lemma lffa_le1_2 : le1 (wz 2) = [Z_to_bv 8 2].
Proof. unfold le1. cbn [Z_to_le_bytes]. f_equal.
  all: first [ (apply Z_to_bv8_mod; rewrite unsigned_lit_wrap; vm_compute; reflexivity) | reflexivity | (cbn; reflexivity) ]. Qed.
Local Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz 0))) _) => rewrite lffa_le1_0; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz (-8)))) _) => rewrite lffa_le1_m8; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz 2))) _) => rewrite lffa_le1_2; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) =>
      change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store
  end.
Local Ltac zsl := zstep; try fix_lit_store.

(** The callees, as symbol + offset of the v6 asan build. *)
Definition lffa_memchr : Z := symaddr (RtSymsA.s___wrap_memchr + 0x0).
Definition lffa_bcmp : Z := symaddr (RtSymsA.s___wrap_bcmp + 0x0).
Definition lffa_getcwd : Z := symaddr (RtSymsA.s___wrap_getcwd + 0x0).
Definition lffa_errno : Z := symaddr (RtSymsA.s___errno_location + 0x0).
Definition lffa_malloc : Z := symaddr (RtSymsA.s___wrap_malloc + 0x0).
Definition lffa_memcpy : Z := symaddr (RtSymsA.s___asan_memcpy + 0x0).
Definition lffa_open : Z := symaddr (RtSymsA.s_open + 0x0).
Definition lffa_fstat : Z := symaddr (RtSymsA.s_fstat + 0x0).
Definition lffa_free : Z := symaddr (RtSymsA.s___wrap_free + 0x0).
Definition lffa_close : Z := symaddr (RtSymsA.s_close + 0x0).
Definition lffa_read : Z := symaddr (RtSymsA.s___wrap_read + 0x0).
Definition lffa_run_init : Z := symaddr (RtSymsA.s_run_init + 0x0).
Definition lffa_deflate_step : Z := symaddr (RtSymsA.s_deflate_step + 0x0).
Definition lffa_stream_done : Z := symaddr (RtSymsA.s_stream_done + 0x0).
Definition lffa_run_end : Z := symaddr (RtSymsA.s_run_end + 0x0).
Definition lffa_fake_free : Z := symaddr (RtSymsA.s___asan_stack_free_5 + 0x0).   (* release of the fake-stack frame *)
Definition lffa_real_free : Z := symaddr (RtSymsA.s___asan_set_shadow_00 + 0x0).  (* release of the real-stack frame *)

(** the static strings "proc" and "sys" the harness compares a four- / three-byte name with *)
Definition lffa_proc : Z := symaddr (RtSymsA.sec_rodata + 0x10de0).
Definition lffa_sys : Z := symaddr (RtSymsA.sec_rodata + 0x10e00).
(** O_RDONLY | O_NOFOLLOW | O_NONBLOCK, the harness's open flags *)
Definition lffa_oflags : Z := 131072 + 2048.
(** ERANGE *)
Definition lffa_erange : Z := 34.

(** the return addresses: LLVMFuzzerTestOneInput + offset after each call *)
Definition lffa_ret_mc1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x7e8).  (* after the first jal memchr *)
Definition lffa_ret_mc2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x7fc).  (* after the second jal memchr *)
Definition lffa_ret_bc : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xd2c).   (* after jal bcmp ("sys" or "proc") *)
Definition lffa_ret_gc : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x1030).  (* after jal getcwd *)
Definition lffa_ret_er : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x1038).  (* after jal __errno_location *)
Definition lffa_ret_mp : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xd40).   (* after jal malloc (the path) *)
Definition lffa_ret_cp : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xd54).   (* after jal __asan_memcpy *)
Definition lffa_ret_o1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xd80).   (* after the first jal open *)
Definition lffa_ret_s1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xdd0).   (* after the first jal fstat *)
Definition lffa_ret_o2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xdf8).   (* after the second jal open *)
Definition lffa_ret_fp : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xe04).   (* after jal free (the path), both opens done *)
Definition lffa_ret_s2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xe14).   (* after the second jal fstat *)
Definition lffa_ret_cx : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xfc0).   (* after jal close (FD0, a first fstat check failed) *)
Definition lffa_ret_fpx : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xfc8).  (* after jal free (the path, after that close) *)
Definition lffa_ret_fpo : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x1018). (* after jal free (the path, the first open failed) *)
Definition lffa_ret_cx2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x1074). (* after jal close (FD0, a second fstat check failed) *)
Definition lffa_ret_cl : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x1084).  (* after jal close (FD1 then, or FD0 alone) *)
Definition lffa_ret_ri : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xedc).   (* after jal run_init *)
Definition lffa_ret_mb : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xee4).   (* after jal malloc (BUF) *)
Definition lffa_ret_me : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xef8).   (* after jal malloc (EBUF) *)
Definition lffa_ret_rd : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xf48).   (* after the loop's jal read *)
Definition lffa_ret_ds : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xf98).   (* after the loop's jal deflate_step *)
Definition lffa_ret_dsf : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x10c0). (* after the closing jal deflate_step *)
Definition lffa_ret_sd : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x11a4).  (* after jal stream_done *)
Definition lffa_ret_rd2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x11c0). (* after the EOF check's jal read *)
Definition lffa_ret_re : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x10d0).  (* after jal run_end *)
Definition lffa_ret_fb : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x10d8).  (* after jal free (BUF) *)
Definition lffa_ret_fe : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x10e0).  (* after jal free (EBUF) *)
Definition lffa_ret_c0 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x10e8).  (* after jal close (FD0, the cleanup) *)
Definition lffa_ret_c1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x10f0).  (* after jal close (FD1, the cleanup) *)
Definition lffa_ret_rel1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xcc4). (* after jal __asan_stack_free_5 *)
Definition lffa_ret_rel2 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xcd4). (* after jal __asan_set_shadow_00 *)
Definition lffa_chk0 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x1038).    (* the errno cell's shadow test *)
Definition lffa_chk1 : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0x1048).    (* the errno load after it *)

(** S_IFMT and S_IFREG: st_mode names a regular file *)
Definition lffa_isreg (mode : Z) : bool := Z.land mode 61440 =? 32768.

(** The frame: s1 = the spill slots (s1 .. s1 + 96), F0 = the 1568-byte ASan frame (fake stack or carved on the
    stack), shad F0 = its 196 shadow bytes.  The slots, the frame and its shadow bytes are pairwise disjoint. *)
Definition lffa_geom (S1 F0 : Z) : Prop :=
  0 <= F0 /\ F0 mod 32 = 0 /\ F0 + 1568 <= 2 ^ 64 /\ 0 <= S1 /\ S1 + 96 <= 2 ^ 64 /\
  (F0 + 1568 <= S1 \/ S1 + 96 <= F0) /\ (shad F0 + 196 <= S1 \/ S1 + 96 <= shad F0) /\
  (shad F0 + 196 <= F0 \/ F0 + 1568 <= shad F0).

Definition lffa_fb (k : nat) : list byte := repeat (Z_to_bv 8 (-8)) k.
Definition lffa_z (k : nat) : list byte := repeat (Z_to_bv 8 0) k.

(** ASan's partial-granule test of a 4-byte access at A: the shadow byte is 0, or (signed) positive and above
    A mod 8 + 3 *)
Definition lffa_chk4 (b : byte) (A : Z) : Prop :=
  bv_unsigned b = 0 \/ (bv_unsigned b < 128 /\ A mod 8 + 3 < bv_unsigned b).

(** the 13 registers the prologue saves, from the 192-byte save area's offset 88 up: s11 .. s0, ra *)
Definition lffa_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma lffa_shad_add : forall F0 k, F0 mod 8 = 0 -> shad (F0 + 8 * k) = shad F0 + k.
Proof. intros F0 k H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma lffa_zsh : forall (m : mem) (A : Z) (k : nat),
  rw_cells psegs m (shad A) [CB k (lffa_z k)] -> zshR psegs m A k.
Proof.
  intros m A k [[_ Hb] _]. unfold zshR. cbn [cells_bytes cbytes] in Hb. rewrite ?app_nil_r in Hb. exact Hb.
Qed.

(** the first of three zero shadow granules, as the cell a shadow load reads (it survives stores elsewhere) *)
Lemma lffa_zsh1 : forall (m : mem) (Q : Z), zshR psegs m Q 3 -> 0 <= Q -> ro_cells psegs m (Z.shiftr Q 3 + SHB) [C1 z8].
Proof.
  intros m Q ZS HQ.
  unfold zshR, shad in ZS. destruct ZS as (Za & Zb & Zc).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes]. split; [repeat split; exact I|].
  unfold bytes_at. cbn [length]. split; [|split].
  - lia.
  - cbn [length repeat app] in Zb |- *. lia.
  - intros i Hi. cbn [length app] in Hi. assert (i = 0%nat) by lia. subst i. cbn [app nth_error].
    rewrite (Zc 0%nat ltac:(cbn [length repeat]; lia)). reflexivity.
Qed.

(** malloc's argument len + 1 + (len + 1 == 0): the seqz term is 0 for a length below 2 ^ 63 *)
Lemma lffa_np1 : forall N, 0 <= N < 2 ^ 63 -> (N + 1 <? 1) = false.
Proof. intros N H. apply Z.ltb_ge. lia. Qed.
Local Ltac lffa_seqz N :=
  try (rewrite (lffa_np1 N) by lia); cbn [Z.b2z]; rewrite ?Z.add_0_r.

Local Ltac lffa_cbm :=
  match goal with H : rw_cells psegs ?mm ?a (C1 _ :: _) |- rw_cells psegs ?mm ?a [CB _ _] =>
    let HM := fresh "HM" in
    pose proof (rw_cells_merge psegs mm a [] _ [] ltac:(rewrite app_nil_r; exact H)) as HM; exact HM end.

(** The exit at + 0xbcc, from its first instruction to the release call: the plan's 54 shadow bytes poisoned, the
    frame's first word := the retired-frame magic, then __asan_stack_free_5(FK, 1568) when s4 = FK <> 0, else
    __asan_set_shadow_00(shad F0, 196).  Eight segments below end with it. *)
Definition lffa_exit : Z := symaddr (RtSymsA.s_LLVMFuzzerTestOneInput + 0xbcc).

Lemma lffa_fb_num : forall k, lffa_fb k = map (Z_to_bv 8) (repeat 248 k).
Proof. intros k. unfold lffa_fb. rewrite map_repeat. f_equal. apply bv_eq. reflexivity. Qed.

(** [n] stores of the byte -8 at the shadow of the frame + [d], over the [n] bytes of the hypothesis [H]. *)
Local Ltac lffa_poison d n H :=
  lazymatch type of H with rw_cells _ _ _ [CB _ ?js] =>
    rewrite (bytes_as_numbers js n) in H by (destruct H as [[[W _] _] _]; exact W) end;
  zstep; sb_steps_at (Z_to_bv 5 19) d n H;
  lazymatch type of H with rw_cells _ _ _ [CB _ ?bs] => change bs with (map (Z_to_bv 8) (repeat 248 n)) in H end;
  rewrite <- lffa_fb_num in H.

Lemma lffa_exit_core :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (S1 F0 : Z),
    lffa_geom S1 F0 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_exit) fc None m (seg_rom psegs)).
Proof.
  unfold lffa_exit, lffa_ret_rel1, lffa_ret_rel2, lffa_real_free, lffa_fake_free.
  intros until F0. intros G J2 X0 MI.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lffa_poison 134 54%nat J2.
  zstep. zstep. zsl.
  zstep. if_cases KA; zify_cond KA;
    [rewrite (proj2 (Z.eqb_eq _ _) KA) | rewrite (proj2 (Z.eqb_neq _ _) KA)]; do 3 zstep; apply evt_done;
    eexists; (split; [reflexivity|]); repeat (split; [eassumption|]); assumption.
Qed.

(** the rest of a segment that ends with the exit *)
Local Ltac lffa_tail :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply lffa_exit_core; eassumption |];
    match goal with H : rw_cells _ mm (shad _ + 134) _ |- _ => clear H end;
    match goal with H : rw_cells _ mm _ [C8 _] |- _ => clear H end;
    post_call psegs mm end.

Local Ltac lffa_fin1 :=
  apply evt_done; eexists; split; [ first [ reflexivity | match goal with |- ?g => fail 0 "FINEQ" end ] |];
  repeat (split; [ first [ eassumption | lffa_cbm ] |]);
  first [ eassumption | match goal with |- ?g => fail 0 "FINREM" end ].

Local Ltac lffa_fin2 :=
  apply evt_done; do 2 eexists; split; [ first [ reflexivity | match goal with |- ?g => fail 0 "FINEQ" end ] |];
  repeat (split; [ first [ eassumption | lffa_cbm ] |]);
  first [ eassumption | match goal with |- ?g => fail 0 "FINREM" end ].


(** ASan's test of the errno cell (4 bytes at A, A mod 4 = 0): from the shadow load (+ 0x1038) to the load of the
    cell (+ 0x1048), whatever the accepted shadow byte; a1 / a2 are clobbered. *)
Definition lffa_chke_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (A : Z) (b : byte),
    0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 ->
    ro_cells psegs m (Z.shiftr A 3 + SHB) [C1 b] -> lffa_chk4 b A ->
    evt psegs (fun ms' => exists a1' a2' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9
                               s10 s11 t3 t4 t5 t6)
                          F (wz lffa_chk1) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_chk0) fc None m (seg_rom psegs)).

Lemma lffa_chke_core : lffa_chke_stmt.
Proof.
  unfold lffa_chke_stmt, lffa_chk0, lffa_chk1. intros until b. intros HA HA4 HA3 SB CHK.
  assert (BR : bv_unsigned b < 128) by (unfold lffa_chk4 in CHK; lia).
  pose proof (proj1 (bv_unsigned_in_range 8 b)) as Hb.
  assert (SB1 : sxb b = wz (bv_unsigned b)).
  { unfold sxb, sext. f_equal. unfold bv_signed. apply bv_swrap_small.
    unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8 / 2) with 128. lia. }
  zstep. zstep. zstep. rewrite SB1. zstep. if_cases K0; zify_cond K0.
  2: { apply evt_done. do 2 eexists. reflexivity. }
  zstep. zstep. zstep. if_cases KH; zify_cond KH; [apply evt_done; do 2 eexists; reflexivity|].
  exfalso. rewrite ?UU_rt_cur.land7_mod8 in KH by lia. rewrite ?UA_rt_u16.signed_small in KH by lia.
  unfold lffa_chk4 in CHK. lia.
Qed.

(** ** The name checks *)

(** Segment F1r: the first memchr found a '/' in the name (a0 = M <> 0): the exit (+ 0xbcc), up to the frame's
    release call. *)
Definition lffa_f1r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 M : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    0 < M < 2 ^ 64 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_ret_mc1) fc None m (seg_rom psegs)).

Theorem lffa_f1r_proof : lffa_f1r_stmt.
Proof.
  unfold lffa_f1r_stmt, lffa_ret_mc1.
  intros until M. intros GE RM J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep; if_cases KM; zify_cond KM; [|exfalso; lia].
  lffa_tail.
  lffa_fin1.
Qed.

(** Segment F1c: no '/' in the name: on to memchr(name, 0, len). *)
Definition lffa_f1c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_mc2) sp gp tp t0 t1 t2 s0 s1 (wz P) (wz 0) (wz N) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_mc1) fc None m (seg_rom psegs)).

Theorem lffa_f1c_proof : lffa_f1c_stmt.
Proof.
  unfold lffa_f1c_stmt, lffa_ret_mc1, lffa_ret_mc2, lffa_memchr. intros until P.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2r: the second memchr found a NUL in the name: the exit, up to the release call. *)
Definition lffa_f2r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 M : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    0 < M < 2 ^ 64 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffa_f2r_proof : lffa_f2r_stmt.
Proof.
  unfold lffa_f2r_stmt, lffa_ret_mc2.
  intros until M. intros GE RM J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep; if_cases KM; zify_cond KM; [|exfalso; lia].
  lffa_tail.
  lffa_fin1.
Qed.

(** Segment F2s: no NUL, and the name has three bytes: on to bcmp(name, "sys", 3). *)
Definition lffa_f2s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    N = 3 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_bc) sp gp tp t0 t1 t2 s0 s1 (wz P) (wz lffa_sys) (wz 3) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_bcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffa_f2s_proof : lffa_f2s_stmt.
Proof.
  unfold lffa_f2s_stmt, lffa_ret_mc2, lffa_ret_bc, lffa_bcmp, lffa_sys. intros until P. intros HN. subst N.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2p (this build's extra cut; the plain build compares a four-byte name inline, its F2g / F2pm): no NUL,
    and the name has four bytes: on to bcmp(name, "proc", 4). *)
Definition lffa_ext_f2p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    N = 4 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_bc) sp gp tp t0 t1 t2 s0 s1 (wz P) (wz lffa_proc) (wz 4) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_bcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffa_ext_f2p_proof : lffa_ext_f2p_stmt.
Proof.
  unfold lffa_ext_f2p_stmt, lffa_ret_mc2, lffa_ret_bc, lffa_bcmp, lffa_proc. intros until P. intros HN. subst N.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 6 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2m: no NUL, and the name has neither three nor four bytes: on to malloc(len + 1) for a NUL-terminated
    copy (the harness adds (len + 1 == 0), which is 0 here). *)
Definition lffa_f2m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    0 <= N < 2 ^ 63 -> N <> 3 -> N <> 4 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N + 1)) (wz 0) a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffa_f2m_proof : lffa_f2m_stmt.
Proof.
  unfold lffa_f2m_stmt, lffa_ret_mc2, lffa_ret_mp, lffa_malloc. intros until P. intros RN N3 N4.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 4 zstep. lffa_seqz N.
  apply evt_done. reflexivity.
Qed.

(** Segment F3g: bcmp answered 0 (the name is "sys" or "proc"): getcwd's buffer F0 + 512 (slot 16) made addressable
    for 2 bytes (its shadow byte := 2); on to getcwd(buf, 2). *)
Definition lffa_f3g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (b64 : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 16) [C8 (wz (F0 + 512))] ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffa_ret_gc) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 512)) (wz 2) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_getcwd) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 2)]
                 /\ munch [(shad F0 + 64, shad F0 + 65)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_bc) fc None m (seg_rom psegs)).

Theorem lffa_f3g_proof : lffa_f3g_stmt.
Proof.
  unfold lffa_f3g_stmt, lffa_ret_bc, lffa_ret_gc, lffa_getcwd. intros until F0. intros G C16 J64 MI.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zsl.
  do 3 zstep.
  lffa_fin1.
Qed.

(** Segment F3m: bcmp answered non-zero (the name is not "sys" / "proc"): on to malloc(len + 1). *)
Definition lffa_f3m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N R : Z),
    0 <= N < 2 ^ 63 -> R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N + 1)) (wz 0) a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz N) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz N) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_bc) fc None m (seg_rom psegs)).

Theorem lffa_f3m_proof : lffa_f3m_stmt.
Proof.
  unfold lffa_f3m_stmt, lffa_ret_bc, lffa_ret_mp, lffa_malloc. intros until R. intros RN RR RR2.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep. lffa_seqz N.
  apply evt_done. reflexivity.
Qed.

(** Segment F4r: getcwd answered a buffer (G <> NULL: the working directory is the root): its shadow byte := -8
    again, the exit, up to the release call. *)
Definition lffa_f4r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (b64 : byte) (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 G : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    0 < G < 2 ^ 64 ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 (-8))]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_ret_gc) fc None m (seg_rom psegs)).

Theorem lffa_f4r_proof : lffa_f4r_stmt.
Proof.
  unfold lffa_f4r_stmt, lffa_ret_gc.
  intros until G. intros GE RG J64 J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep; if_cases KM; zify_cond KM; [|exfalso; lia].
  do 3 zsl.
  lffa_tail.
  lffa_fin1.
Qed.

(** Segment F4e: getcwd answered NULL: on to __errno_location(). *)
Definition lffa_f4e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_er) sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_errno) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_gc) fc None m (seg_rom psegs)).

Theorem lffa_f4e_proof : lffa_f4e_stmt.
Proof.
  unfold lffa_f4e_stmt, lffa_ret_gc, lffa_ret_er, lffa_errno. intros until m.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F5r: errno (the int at the address A __errno_location answered: A <> NULL, 4-aligned, its shadow byte
    accepted) is not ERANGE: getcwd's shadow byte := -8 again, the exit, up to the release call. *)
Definition lffa_f5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (b b64 : byte) (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 A E : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 ->
    ro_cells psegs m (Z.shiftr A 3 + SHB) [C1 b] -> lffa_chk4 b A ->
    ro_cells psegs m A [C4 (wz E)] -> 0 <= E < 2 ^ 31 -> E <> lffa_erange ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2' a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw (wz SHB) s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 (-8))]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw (wz SHB) s6 s7 s8 s9 s10
               (wz F0) t3 t4 t5 t6)
          F (wz lffa_ret_er) fc None m (seg_rom psegs)).

Theorem lffa_f5r_proof : lffa_f5r_stmt.
Proof.
  unfold lffa_f5r_stmt, lffa_ret_er, lffa_erange.
  intros until E. intros GE HA HA4 HA3 SB CHK CE RE NE J64 J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof lffa_chke_core as CK. unfold lffa_chke_stmt, lffa_chk0, lffa_chk1 in CK.
  eapply evt_cut; [ eapply CK; [ exact HA | exact HA4 | exact HA3 | exact SB | exact CHK ] | ].
  intros ms' (a1' & a2' & ->). clear CK.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 3 zsl.
  lffa_tail.
  lffa_fin2.
Qed.

(** Segment F5m: errno is ERANGE (the working directory is longer than "/"): getcwd's shadow byte := -8 again; on
    to malloc(len + 1). *)
Definition lffa_f5m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (b b64 : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N A : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 ->
    ro_cells psegs m (Z.shiftr A 3 + SHB) [C1 b] -> lffa_chk4 b A ->
    ro_cells psegs m A [C4 (wz lffa_erange)] -> 0 <= N < 2 ^ 63 ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lffa_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N + 1)) (wz 0) a2' a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 (wz SHB) s6 (wz N) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 (-8))]
                 /\ munch [(shad F0 + 64, shad F0 + 65)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 (wz SHB) s6 (wz N) s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_er) fc None m (seg_rom psegs)).

Theorem lffa_f5m_proof : lffa_f5m_stmt.
Proof.
  unfold lffa_f5m_stmt, lffa_ret_er, lffa_ret_mp, lffa_malloc, lffa_erange.
  intros until A. intros GE HA HA4 HA3 SB CHK CE RN J64 MI.
  unfold lffa_geom in GE. destruct GE as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  pose proof lffa_chke_core as CK. unfold lffa_chke_stmt, lffa_chk0, lffa_chk1 in CK.
  eapply evt_cut; [ eapply CK; [ exact HA | exact HA4 | exact HA3 | exact SB | exact CHK ] | ].
  intros ms' (a1' & a2' & ->). clear CK.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 3 zsl.
  do 4 zstep. lffa_seqz N.
  lffa_fin2.
Qed.

(** ** The path copy, the two opens and their fstat checks *)

(** Segment F6: malloc returned the path copy C (not NULL): s2 = C; on to memcpy(C, name, len). *)
Definition lffa_f6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C : Z),
    0 < C < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_cp) sp gp tp t0 t1 t2 s0 s1 (wz C) (wz P) (wz N) a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_memcpy) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz N) s8 (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_mp) fc None m (seg_rom psegs)).

Theorem lffa_f6_proof : lffa_f6_stmt.
Proof.
  unfold lffa_f6_stmt, lffa_ret_mp, lffa_ret_cp, lffa_memcpy. intros until C. intros RC.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F7: memcpy returned: the store's shadow byte accepted (partial-granule test), s8 = the struct stat F0 + 528
    (slot 24), the copy is NUL-terminated (C[len] = 0); on to open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) for the
    data. *)
Definition lffa_f7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (xb b : byte) (F0 N C E : Z),
    0 < C ->
    E = C + N ->
    E < 2 ^ 64 ->
    0 <= N ->
    rw_cells psegs m E [C1 xb] ->
    ro_cells psegs m (Z.shiftr E 3 + SHB) [C1 b] ->
    sh_ok b E ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 528))] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lffa_ret_o1) sp gp tp t0 t1 t2 s0 s1 (wz C) (wz lffa_oflags) a2' a3 a4 a5 a6 a7
                               (wz C) s3 s4 (wz SHB) s6 (wz N) (wz (F0 + 528)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_open) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' E [C1 (Z_to_bv 8 0)]
                 /\ munch [(E, E + 1)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 (wz SHB) s6 (wz N) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_cp) fc None m (seg_rom psegs)).

Theorem lffa_f7_proof : lffa_f7_stmt.
Proof.
  unfold lffa_f7_stmt, lffa_ret_cp, lffa_ret_o1, lffa_open, lffa_oflags. intros until E.
  intros RC EQ RE RN CB SBR OK S24 MI.
  pose proof (munch_refl [(E, E + 1)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (rw_cells_store_ok psegs m E [C1 xb] 0 (C1 xb) 1 CB eq_refl eq_refl) as HS.
  cbn [Z.of_nat] in HS. rewrite Z.add_0_r in HS.
  UA_rt_u16.chk_lits OK SBR.
  all: do 6 zstep.
  1: if_cases KB; zify_cond KB; [exfalso; lia|].
  2-8: if_cases KB; zify_cond KB; [|exfalso; lia]; zstep; zstep; if_cases KC; zify_cond KC;
       [ | rewrite UU_rt_cur.land7_mod8 in KC by lia; rewrite UA_rt_u16.signed_small in KC by (pose proof (Z.mod_pos_bound (C + N) 8 ltac:(lia)); lia); exfalso; lia ].
  all: zstep; rewrite ?lffa_le1_0; try change (le1 (wz 0)) with [Z_to_bv 8 0];
      replace (wz (C + N)) with (wa (C + N + Z.of_nat 0)) by (cbn [Z.of_nat]; rewrite Z.add_0_r; reflexivity);
      mem_after_store; do 4 zstep.
  all: apply evt_done; do 2 eexists; split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment F8f: the first open failed (fd < 0): on to free(the path copy). *)
Definition lffa_f8f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD0 : Z),
    - 2 ^ 31 <= FD0 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_fpo) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_o1) fc None m (seg_rom psegs)).

Theorem lffa_f8f_proof : lffa_f8f_stmt.
Proof.
  unfold lffa_f8f_stmt, lffa_ret_o1, lffa_ret_fpo, lffa_free. intros until FD0. intros RF.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F8c: the first open gave the data's descriptor FD0 >= 0: s6 = FD0, the struct stat F0 + 528 (in s8): its
    16 shadow bytes zeroed; on to fstat(FD0, &st). *)
Definition lffa_f8c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (jk3 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    0 <= FD0 < 2 ^ 31 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffa_ret_s1) sp gp tp t0 t1 t2 s0 s1 (wz FD0) (wz (F0 + 528)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 (wz FD0) s7 (wz (F0 + 528)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_fstat) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffa_z 16)]
                 /\ zshR psegs m' (F0 + 528) 16
                 /\ munch [(shad F0 + 66, shad F0 + 82)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 (wz (F0 + 528)) s9
               s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_o1) fc None m (seg_rom psegs)).

Theorem lffa_f8c_proof : lffa_f8c_stmt.
Proof.
  unfold lffa_f8c_stmt, lffa_ret_o1, lffa_ret_s1, lffa_fstat. intros until FD0. intros G RF J3 MI.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (ESH : shad (F0 + 528) = shad F0 + 66) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  do 16 zsl.
  zstep; zstep.
  lazymatch goal with H : rw_cells psegs ?mm (shad F0 + 66) (C1 _ :: _) |- _ =>
    pose proof (rw_cells_merge psegs mm (shad F0 + 66) [] _ [] ltac:(rewrite app_nil_r; exact H)) as HM3 end.
  apply evt_done; eexists; split; [reflexivity|].
  split; [ exact HM3 |].
  split; [ apply lffa_zsh; rewrite ESH; exact HM3 |].
  split; [eassumption|]. split; eassumption.
Qed.

(** Segment F9e: the first fstat failed (non-zero): on to close(FD0). *)
Definition lffa_f9e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_cx) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 (wz FD0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz FD0) s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_s1) fc None m (seg_rom psegs)).

Theorem lffa_f9e_proof : lffa_f9e_stmt.
Proof.
  unfold lffa_f9e_stmt, lffa_ret_s1, lffa_ret_cx, lffa_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F9n: the first fstat answered 0, and st_mode (F0 + 544) is not a regular file: on to close(FD0). *)
Definition lffa_f9n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 MODE : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffa_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lffa_ret_cx) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 (wz FD0) s7 (wz (F0 + 528)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz FD0) s7 (wz (F0 + 528)) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_s1) fc None m (seg_rom psegs)).

Theorem lffa_f9n_proof : lffa_f9n_stmt.
Proof.
  unfold lffa_f9n_stmt, lffa_ret_s1, lffa_ret_cx, lffa_close, lffa_isreg. intros until MODE. intros G CM RM NR.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (U_rt_entry_file.lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F9o: the first fstat answered a regular file: on to open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) again
    for the expected bytes. *)
Definition lffa_f9o_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 C MODE : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffa_isreg MODE = true ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_o2) sp gp tp t0 t1 t2 s0 s1 (wz C) (wz lffa_oflags) a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 (wz (F0 + 528)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_open) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 (wz (F0 + 528)) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_s1) fc None m (seg_rom psegs)).

Theorem lffa_f9o_proof : lffa_f9o_stmt.
Proof.
  unfold lffa_f9o_stmt, lffa_ret_s1, lffa_ret_o2, lffa_open, lffa_oflags, lffa_isreg. intros until MODE.
  intros G CM RM IR. apply Z.eqb_eq in IR.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (U_rt_entry_file.lff_zx32 MODE RM) in KB; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10: close(FD0) returned (a first fstat check failed): on to free(the path copy). *)
Definition lffa_f10_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_fpx) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_cx) fc None m (seg_rom psegs)).

Theorem lffa_f10_proof : lffa_f10_stmt.
Proof.
  unfold lffa_f10_stmt, lffa_ret_cx, lffa_ret_fpx, lffa_free. intros until C.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10r: free(the path copy) after a failed first fstat check returned (+ 0xfc8): the struct stat's
    shadow := -8 again, the exit, up to the release call. *)
Definition lffa_f10r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (jk2 jk3 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffa_fb 16)]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_ret_fpx) fc None m (seg_rom psegs)).

Theorem lffa_f10r_proof : lffa_f10r_stmt.
Proof.
  unfold lffa_f10r_stmt, lffa_ret_fpx.
  intros until F0. intros GE J3 J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lffa_poison 66 16%nat J3. zstep.
  lffa_tail.
  lffa_fin1.
Qed.

(** Segment F10q (this build's extra cut): free(the path copy) after the first open failed returned (+ 0x1018): the
    exit, up to the release call. *)
Definition lffa_ext_f10q_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_ret_fpo) fc None m (seg_rom psegs)).

Theorem lffa_ext_f10q_proof : lffa_ext_f10q_stmt.
Proof.
  unfold lffa_ext_f10q_stmt, lffa_ret_fpo.
  intros until F0. intros GE J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep.
  lffa_tail.
  lffa_fin1.
Qed.

(** Segment F11: the second open returned FD1: s7 = FD1; on to free(the path copy). *)
Definition lffa_f11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_fp) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 (wz FD1) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_o2) fc None m (seg_rom psegs)).

Theorem lffa_f11_proof : lffa_f11_stmt.
Proof.
  unfold lffa_f11_stmt, lffa_ret_o2, lffa_ret_fp, lffa_free. intros until FD1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12x: the path copy is freed and the second open had failed (FD1 < 0): on to close(FD0). *)
Definition lffa_f12x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 : Z),
    - 2 ^ 31 <= FD1 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_cl) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 (wz FD0) (wz FD1) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz FD0) (wz FD1) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_fp) fc None m (seg_rom psegs)).

Theorem lffa_f12x_proof : lffa_f12x_stmt.
Proof.
  unfold lffa_f12x_stmt, lffa_ret_fp, lffa_ret_cl, lffa_close. intros until FD1. intros RF.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12f: the path copy is freed and both descriptors are open: on to fstat(FD1, &st). *)
Definition lffa_f12f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 : Z),
    0 <= FD1 < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_s2) sp gp tp t0 t1 t2 s0 s1 (wz FD1) (wz (F0 + 528)) a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz FD1) (wz (F0 + 528)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_fstat) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz FD1) (wz (F0 + 528)) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_fp) fc None m (seg_rom psegs)).

Theorem lffa_f12f_proof : lffa_f12f_stmt.
Proof.
  unfold lffa_f12f_stmt, lffa_ret_fp, lffa_ret_s2, lffa_fstat. intros until FD1. intros RF.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13e: the second fstat failed (non-zero): on to close(FD0), then close(FD1) (F13c). *)
Definition lffa_f13e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_cx2) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 (wz FD0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz FD0) s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_s2) fc None m (seg_rom psegs)).

Theorem lffa_f13e_proof : lffa_f13e_stmt.
Proof.
  unfold lffa_f13e_stmt, lffa_ret_s2, lffa_ret_cx2, lffa_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13n: the second fstat answered 0 and st_mode is not a regular file: on to close(FD0). *)
Definition lffa_f13n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 MODE : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffa_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lffa_ret_cx2) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 (wz FD0) s7 (wz (F0 + 528)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz FD0) s7 (wz (F0 + 528)) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_s2) fc None m (seg_rom psegs)).

Theorem lffa_f13n_proof : lffa_f13n_stmt.
Proof.
  unfold lffa_f13n_stmt, lffa_ret_s2, lffa_ret_cx2, lffa_close, lffa_isreg. intros until MODE. intros G CM RM NR.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (U_rt_entry_file.lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F13c (this build's extra cut; the plain build reuses F25): close(FD0) after a failed second fstat check
    returned (+ 0x1074): on to close(FD1). *)
Definition lffa_ext_f13c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_cl) sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz FD1) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz FD1) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_cx2) fc None m (seg_rom psegs)).

Theorem lffa_ext_f13c_proof : lffa_ext_f13c_stmt.
Proof.
  unfold lffa_ext_f13c_stmt, lffa_ret_cx2, lffa_ret_cl, lffa_close. intros until FD1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13r: the second fstat answered a regular file: the run record's 40 shadow bytes zeroed; on to
    run_init(&r, &plan), &r = F0 + 688 (slot 8), &plan = F0 + 1072 (slot 56). *)
Definition lffa_f13r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (jk4 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 MODE : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffa_isreg MODE = true ->
    ro_cells psegs m (bv_unsigned s1 + 8) [C8 (wz (F0 + 688))] ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz (F0 + 1072))] ->
    rw_cells psegs m (shad F0 + 86) [CB 40 jk4] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffa_ret_ri) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz (F0 + 1072)) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) (wz (shad F0)) s4 s5 s6 s7 (wz (F0 + 528)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_run_init) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 86) [CB 40 (lffa_z 40)]
                 /\ zshR psegs m' (F0 + 688) 40
                 /\ munch [(shad F0 + 86, shad F0 + 126)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 (wz (F0 + 528)) s9
               s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_s2) fc None m (seg_rom psegs)).

Theorem lffa_f13r_proof : lffa_f13r_stmt.
Proof.
  unfold lffa_f13r_stmt, lffa_ret_s2, lffa_ret_ri, lffa_run_init, lffa_isreg. intros until MODE.
  intros G CM RM IR H8 H56 J4 MI. apply Z.eqb_eq in IR.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (ESH : shad (F0 + 688) = shad F0 + 86) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(shad F0 + 86, shad F0 + 126)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (U_rt_entry_file.lff_zx32 MODE RM) in KB; [exfalso; lia|].
  rewrite (bytes_as_numbers jk4 40) in J4 by (destruct J4 as [[[W _] _] _]; exact W).
  sb_steps_at (Z_to_bv 5 19) 86 40%nat J4.
  do 4 zstep. rename J4 into HM4.
  apply evt_done; eexists; split; [reflexivity|].
  split; [ exact HM4 |].
  split; [ apply lffa_zsh; rewrite ESH; exact HM4 |].
  split; [eassumption|]. split; eassumption.
Qed.

(** ** run_init, the buffers and the read loop *)

(** Segment F14: run_init returned: on to malloc(65536) for the read buffer. *)
Definition lffa_f14_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_mb) sp gp tp t0 t1 t2 s0 s1 (wz 65536) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_ri) fc None m (seg_rom psegs)).

Theorem lffa_f14_proof : lffa_f14_stmt.
Proof.
  unfold lffa_f14_stmt, lffa_ret_ri, lffa_ret_mb, lffa_malloc. intros until m.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F15: malloc returned the read buffer BUF (not NULL): s9 = BUF; FD1 saved in r.efd (F0 + 976); on to
    malloc(65536) for the expected-bytes buffer. *)
Definition lffa_f15_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 xe : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 BUF : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (F0 + 976) [C4 xe] ->
    0 <= FD1 < 2 ^ 31 ->
    0 < BUF < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffa_ret_me) sp gp tp t0 t1 t2 s0 s1 (wz 65536) a1 a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 (wz FD1) s8 (wz BUF) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (F0 + 976) [C4 (wz FD1)]
                 /\ munch [(F0 + 976, F0 + 980)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz BUF) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 (wz FD1) s8 s9 s10
               s11 t3 t4 t5 t6)
          F (wz lffa_ret_mb) fc None m (seg_rom psegs)).

Theorem lffa_f15_proof : lffa_f15_stmt.
Proof.
  unfold lffa_f15_stmt, lffa_ret_mb, lffa_ret_me, lffa_malloc. intros until BUF.
  intros G RS2 PD PB MI.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(F0 + 976, F0 + 980)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  zsl.
  zstep. zstep.
  lffa_fin1.
Qed.

(** Segment F16: malloc returned the expected-bytes buffer EBUF (not NULL): r.ebuf = EBUF (F0 + 984), k = 0 (s10),
    total = 0 (s8); the loop's first read: d[0 mod nd] = Q = F0 + 1120 (d[] in slot 48, nd at F0 + 1108 through the
    plan in slot 56), its shadow granules zero, on to read(FD0, BUF, d[0].in). *)
Definition lffa_f16_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s10 s11 t3 t4 t5 t6 xe : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 BUF EBUF ND Q DIN : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (F0 + 984) [C8 xe] ->
    ro_cells psegs m (bv_unsigned s1 + 48) [C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz (F0 + 1072))] ->
    ro_cells psegs m (F0 + 1108) [C4 (wz ND)] ->
    Q = F0 + 1120 ->
    ro_cells psegs m Q [C8 (wz DIN)] ->
    zshR psegs m Q 3 ->
    1 <= ND <= 8 ->
    0 < EBUF < 2 ^ 64 ->
    0 <= DIN < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffa_ret_rd) sp gp tp t0 t1 t2 s0 s1 (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7
                               (wz Q) s3 s4 (wz SHB) (wz FD0) s7 (wz 0) (wz BUF) (wz 0) s11 t3 t4 t5 t6)
                          F (wz lffa_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (F0 + 984) [C8 (wz EBUF)]
                 /\ munch [(F0 + 984, F0 + 992)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz EBUF) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 (wz SHB) (wz FD0) s7 s8
               (wz BUF) s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_me) fc None m (seg_rom psegs)).

Theorem lffa_f16_proof : lffa_f16_stmt.
Proof.
  unfold lffa_f16_stmt, lffa_ret_rd, lffa_ret_me, lffa_read. intros until DIN.
  intros G RS1 RO1 RO2 RO3 EQ RO4 ZS ND1 PE PD MI.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(F0 + 984, F0 + 992)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zsl.
  (* the r.ebuf store is apart from d[0]'s shadow granules: carry them over it, then as the cell the load reads *)
  lazymatch goal with H : munch _ m ?mm |- _ =>
    assert (ZS0 : zshR psegs mm Q 3)
      by (unfold zshR in *; eapply (bytes_at_transport psegs _ m mm); [exact ZS | exact H |];
          cbn [disjoint_from]; replace (Z.of_nat (length (repeat z8 3))) with 3 by reflexivity;
          split; [|exact I]; subst Q; unfold shad in *; Z.div_mod_to_equations; lia) end.
  pose proof (lffa_zsh1 _ Q ZS0 ltac:(lia)) as RZ. clear ZS ZS0.
  zstep. zstep. zstep.
  assert (E0 : mul_div M_REMU (wz 0) (zx32 (wz ND)) = wz (0 mod ND)).
  { apply bv_eq. pose proof (U_inflate_call.ic_remu_zx32 0 ND ltac:(lia) ltac:(lia)) as H0.
    rewrite H0. rewrite (unsigned_lit (0 mod ND)) by (pose proof (Z.mod_pos_bound 0 ND ltac:(lia)); lia). reflexivity. }
  rewrite ?E0.
  pose proof (Z.mod_pos_bound 0 ND ltac:(lia)) as RJ.
  do 3 zstep. rewrite (U_inflate_call.ic_times24 (0 mod ND)) by lia.
  zstep. zstep.
  assert (Z0 : 0 mod ND = 0) by (apply Z.mod_0_l; lia).
  rewrite ?Z0, ?Z.mul_0_r, ?Z.add_0_r.
  rewrite <- EQ.
  do 3 zstep. zstep. if_cases K4; zify_cond K4; [exfalso; lia|].
  do 4 zstep.
  lffa_fin1.
Qed.

(** Segment F17e: the loop's read failed (< 0): s2 = &r (slot 8); on to run_end(&r, 0), the cleanup. *)
Definition lffa_f17e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 NR : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 8) [C8 (wz (F0 + 688))] ->
    - 2 ^ 63 <= NR < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 0) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_rd) fc None m (seg_rom psegs)).

Theorem lffa_f17e_proof : lffa_f17e_stmt.
Proof.
  unfold lffa_f17e_stmt, lffa_ret_rd, lffa_ret_re, lffa_run_end. intros until NR. intros G S8 RN.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17z: the loop's read hit EOF (0 bytes): the closing step (d[k mod nd] = Q, its shadow granules zero:
    the out field's 8-byte test), s2 = &r (slot 8), on to deflate_step(&r, BUF, 0, Z_FINISH, d[k % nd].out). *)
Definition lffa_f17z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 BUF Q DIN DOUT DFL : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 8) [C8 (wz (F0 + 688))] ->
    0 <= Q ->
    Q mod 8 = 0 ->
    Q + 24 < 2 ^ 64 ->
    zshR psegs m Q 3 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    0 <= DOUT < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_dsf) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz BUF) (wz 0) (wz 4) (wz DOUT)
                               a5 a6 a7 (wz (F0 + 688)) s3 s4 (wz SHB) s6 s7 s8 (wz BUF) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_deflate_step) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 s4 (wz SHB) s6 s7 s8 (wz BUF) s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_rd) fc None m (seg_rom psegs)).

Theorem lffa_f17z_proof : lffa_f17z_stmt.
Proof.
  unfold lffa_f17z_stmt, lffa_ret_rd, lffa_ret_dsf, lffa_deflate_step. intros until DFL.
  intros G S8 Q0 Q1 Q2 ZS RO2 RD.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 3 zstep. zstep. if_cases KC; zify_cond KC; [exfalso; first [lia | (match goal with H : ?T |- _ => fail 100 T end)]|].
  do 7 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17p: the loop's read gave NR > 0 bytes: d[k mod nd] = Q, its shadow granules zero (the flush field's
    4-byte and the out field's 8-byte tests); total += NR (s8); s2 = &r (slot 8); on to deflate_step(&r, BUF, NR,
    d[k % nd].flush, d[k % nd].out). *)
Definition lffa_f17p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 BUF TOT NR Q DIN DOUT DFL : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 8) [C8 (wz (F0 + 688))] ->
    0 <= Q ->
    Q mod 8 = 0 ->
    Q + 24 < 2 ^ 64 ->
    zshR psegs m Q 3 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    0 <= DOUT < 2 ^ 64 ->
    0 <= DFL < 2 ^ 31 ->
    0 < NR < 2 ^ 63 ->
    0 <= TOT ->
    NR + TOT < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_ds) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz BUF) (wz NR) (wz DFL) (wz DOUT)
                               a5 a6 a7 (wz (F0 + 688)) s3 s4 (wz SHB) s6 s7 (wz (NR + TOT)) (wz BUF) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_deflate_step) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 s4 (wz SHB) s6 s7 (wz TOT) (wz BUF) s10
               s11 t3 t4 t5 t6)
          F (wz lffa_ret_rd) fc None m (seg_rom psegs)).

Theorem lffa_f17p_proof : lffa_f17p_stmt.
Proof.
  unfold lffa_f17p_stmt, lffa_ret_rd, lffa_ret_ds, lffa_deflate_step. intros until DFL.
  intros G S8 Q0 Q1 Q2 ZS RO2 RD RDF RNR RT RNT.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 4 zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 3 zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 7 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment F18l: the loop's deflate_step returned 0 (go on): k + 1 (s10); the next read: d[(k + 1) mod nd] = Q, its
    shadow granules zero, on to read(FD0, BUF, d[(k + 1) mod nd].in). *)
Definition lffa_f18l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 BUF K ND Q DIN : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 48) [C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (bv_unsigned s1 + 56) [C8 (wz (F0 + 1072))] ->
    ro_cells psegs m (F0 + 1108) [C4 (wz ND)] ->
    1 <= ND <= 8 ->
    0 <= K < 2 ^ 64 - 1 ->
    Q = F0 + 1120 + 24 * ((K + 1) mod ND) ->
    zshR psegs m Q 3 ->
    ro_cells psegs m Q [C8 (wz DIN)] ->
    0 <= DIN < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_rd) sp gp tp t0 t1 t2 s0 s1 (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7
                               (wz Q) s3 s4 (wz SHB) (wz FD0) s7 s8 (wz BUF) (wz (K + 1)) s11 t3 t4 t5 t6)
                          F (wz lffa_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) (wz FD0) s7 s8 (wz BUF) (wz K)
               s11 t3 t4 t5 t6)
          F (wz lffa_ret_ds) fc None m (seg_rom psegs)).

Theorem lffa_f18l_proof : lffa_f18l_stmt.
Proof.
  unfold lffa_f18l_stmt, lffa_ret_ds, lffa_ret_rd, lffa_read. intros until DIN.
  intros G RO1 RO2 RO3 RND RK EQ ZS RDI RD.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zstep. zstep.
  assert (E0 : mul_div M_REMU (wz (K + 1)) (zx32 (wz ND)) = wz ((K + 1) mod ND)).
  { apply bv_eq. pose proof (U_inflate_call.ic_remu_zx32 (K + 1) ND ltac:(lia) ltac:(lia)) as H0.
    rewrite H0. rewrite (unsigned_lit ((K + 1) mod ND)) by lia. reflexivity. }
  rewrite ?E0.
  do 3 zstep. rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  zstep. zstep. rewrite ?Z.add_0_r. rewrite <- EQ.
  do 3 zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F18e: the loop's deflate_step returned non-zero (stop): k + 1; on to run_end(&r, 0), the cleanup. *)
Definition lffa_f18e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 K G : Z),
    G <> 0 ->
    - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 0) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 (wz (K + 1)) s11 t3 t4 t5 t6)
                          F (wz lffa_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 (wz K) s11
               t3 t4 t5 t6)
          F (wz lffa_ret_ds) fc None m (seg_rom psegs)).

Theorem lffa_f18e_proof : lffa_f18e_stmt.
Proof.
  unfold lffa_f18e_stmt, lffa_ret_ds, lffa_ret_re, lffa_run_end. intros until G. intros GNZ GB.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19s: the closing deflate_step returned 0: on to stream_done(&r, total). *)
Definition lffa_f19s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 TOT : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_sd) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz TOT) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 (wz TOT) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_stream_done) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 s7 (wz TOT) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_dsf) fc None m (seg_rom psegs)).

Theorem lffa_f19s_proof : lffa_f19s_stmt.
Proof.
  unfold lffa_f19s_stmt, lffa_ret_dsf, lffa_ret_sd, lffa_stream_done. intros until TOT.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19e: the closing deflate_step returned non-zero (stop): on to run_end(&r, 0), the cleanup. *)
Definition lffa_f19e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 G : Z),
    G <> 0 ->
    - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 0) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_dsf) fc None m (seg_rom psegs)).

Theorem lffa_f19e_proof : lffa_f19e_stmt.
Proof.
  unfold lffa_f19e_stmt, lffa_ret_dsf, lffa_ret_re, lffa_run_end. intros until G. intros RG RG2.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F20: stream_done returned, and the expected-bytes buffer is used up (e_off = e_have, F0 + 992 / + 1000;
    otherwise abort): the EOF check, on to read(FD1, EBUF, 65536). *)
Definition lffa_f20_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 EBUF EH : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 984) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] ->
    0 <= EBUF < 2 ^ 64 ->
    0 <= EH < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_rd2) sp gp tp t0 t1 t2 s0 s1 (wz FD1) (wz EBUF) (wz 65536) a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 (wz FD1) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 (wz FD1) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_sd) fc None m (seg_rom psegs)).

Theorem lffa_f20_proof : lffa_f20_stmt.
Proof.
  unfold lffa_f20_stmt, lffa_ret_sd, lffa_ret_rd2, lffa_read. intros until EH. intros G CE RE RH.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  do 3 zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F21: the EOF check's read returned NR <= 0 (no expected byte left over; otherwise abort): on to
    run_end(&r, 1). *)
Definition lffa_f21_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 NR : Z),
    - 2 ^ 63 <= NR <= 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 1) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_rd2) fc None m (seg_rom psegs)).

Theorem lffa_f21_proof : lffa_f21_stmt.
Proof.
  unfold lffa_f21_stmt, lffa_ret_rd2, lffa_ret_re, lffa_run_end. intros until NR. intros RN.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The cleanup (F22 - F25): run_end returned, then free(BUF), free(EBUF), close(FD0), close(FD1); ext_f25r is
    the exit after it. *)
Definition lffa_f22_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_fb) sp gp tp t0 t1 t2 s0 s1 (wz BUF) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 (wz BUF) s10 s11 t3 t4 t5 t6)
                          F (wz lffa_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz BUF) s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_re) fc None m (seg_rom psegs)).

Theorem lffa_f22_proof : lffa_f22_stmt.
Proof.
  unfold lffa_f22_stmt, lffa_ret_re, lffa_ret_fb, lffa_free. intros until BUF.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffa_f23_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 EBUF : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 984) [C8 (wz EBUF)] -> 0 <= EBUF < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_fe) sp gp tp t0 t1 t2 s0 s1 (wz EBUF) a1 a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_fb) fc None m (seg_rom psegs)).

Theorem lffa_f23_proof : lffa_f23_stmt.
Proof.
  unfold lffa_f23_stmt, lffa_ret_fb, lffa_ret_fe, lffa_free. intros until EBUF. intros G CE RE.
  unfold lffa_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffa_f24_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_c0) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 (wz FD0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz FD0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_fe) fc None m (seg_rom psegs)).

Theorem lffa_f24_proof : lffa_f24_stmt.
Proof.
  unfold lffa_f24_stmt, lffa_ret_fe, lffa_ret_c0, lffa_close. intros until FD0.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffa_f25_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffa_ret_c1) sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 (wz FD1) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffa_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz FD1) s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffa_ret_c0) fc None m (seg_rom psegs)).

Theorem lffa_f25_proof : lffa_f25_stmt.
Proof.
  unfold lffa_f25_stmt, lffa_ret_c0, lffa_ret_c1, lffa_close. intros until FD1.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F25r (this build's extra cut): the cleanup's close(FD1) returned (+ 0x10f0): the run record's shadow
    := -8 again, then the struct stat's, the exit, up to the release call. *)
Definition lffa_ext_f25r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (jk2 jk3 jk4 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    rw_cells psegs m (shad F0 + 86) [CB 40 jk4] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffa_fb 16)]
                 /\ rw_cells psegs m' (shad F0 + 86) [CB 40 (lffa_fb 40)]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 66, shad F0 + 82); (shad F0 + 86, shad F0 + 126); (shad F0 + 134, shad F0 + 188);
                           (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_ret_c1) fc None m (seg_rom psegs)).

Theorem lffa_ext_f25r_proof : lffa_ext_f25r_stmt.
Proof.
  unfold lffa_ext_f25r_stmt, lffa_ret_c1.
  intros until F0. intros GE J3 J4 J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82); (shad F0 + 86, shad F0 + 126); (shad F0 + 134, shad F0 + 188);
                          (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lffa_poison 86 40%nat J4. zstep.
  lffa_poison 66 16%nat J3. zstep.
  lffa_tail.
  lffa_fin1.
Qed.

(** Segment F26: a close returned at + 0x1084 (FD1 after a failed second fstat check, or FD0 alone after the second
    open failed): the struct stat's shadow := -8 again, the exit, up to the release call. *)
Definition lffa_f26_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 FKw t3 t4 t5 t6 x0 : word)
         (jk2 jk3 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffa_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffa_ret_rel2 else lffa_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffa_real_free else lffa_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffa_fb 16)]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffa_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) FKw s5 s6 s7 s8 s9 s10 (wz F0)
               t3 t4 t5 t6)
          F (wz lffa_ret_cl) fc None m (seg_rom psegs)).

Theorem lffa_f26_proof : lffa_f26_stmt.
Proof.
  unfold lffa_f26_stmt, lffa_ret_cl.
  intros until F0. intros GE J3 J2 X0 MI.
  pose proof GE as GX. unfold lffa_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep.
  lffa_poison 66 16%nat J3. zstep.
  lffa_tail.
  lffa_fin1.
Qed.

(** ** The returns after the frame's release *)

(** Extra cut: the fake-stack release (__asan_stack_free_5) returned (+ 0xcc4): the epilogue returns 0 (restores
    the 13 saved registers from the 192-byte save area at SP0 = s0 - 192). *)
Definition lffa_ext_fx1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 : Z),
    stk psegs m lo SP0 -> lo <= SP0 -> SP0 + 192 <= 2 ^ 64 ->
    rw_cells psegs m SP0 ([CB 88 jk] ++ lffa_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (SP0 + 192)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x
                               s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (SP0 + 192))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (SP0 + 192)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_rel1) fc None m (seg_rom psegs)).

(** Extra cut: the real-stack release (__asan_set_shadow_00) returned (+ 0xcd4): the epilogue returns 0. *)
Definition lffa_ext_fx2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 : Z),
    stk psegs m lo SP0 -> lo <= SP0 -> SP0 + 192 <= 2 ^ 64 ->
    rw_cells psegs m SP0 ([CB 88 jk] ++ lffa_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (SP0 + 192)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x
                               s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (SP0 + 192))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (SP0 + 192)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffa_ret_rel2) fc None m (seg_rom psegs)).

Theorem lffa_ext_fx1_proof : lffa_ext_fx1_stmt.
Proof.
  unfold lffa_ext_fx1_stmt, lffa_ret_rel1, lffa_saved. intros until SP0. intros ST LO SP2 FR MI. cbn [app] in FR.
  do 3 zstep. do 13 zstep. do 2 zstep.
  release_frame FR ST (SP0 + 192).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

Theorem lffa_ext_fx2_proof : lffa_ext_fx2_stmt.
Proof.
  unfold lffa_ext_fx2_stmt, lffa_ret_rel2, lffa_saved. intros until SP0. intros ST LO SP2 FR MI. cbn [app] in FR.
  do 2 zstep. do 13 zstep. do 2 zstep.
  release_frame FR ST (SP0 + 192).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
