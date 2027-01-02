(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UB_rt_entry_file.v: LLVMFuzzerTestOneInput.file's statements for zlib-compress_roundtrip_full_fuzzer-repro-asanubsan.
            (        G3,           ): WRITTEN ANEW on the v6 harness (the release build), replacing the B walk of the
   unpatched link (md5                                 ).  The v6 file pass is new code: the name is checked against
   "sys" / "proc" (bcmp) and then getcwd(buf, 2) must fail with ERANGE, and each open is followed by fstat and an
   S_ISREG test (the struct stat's shadow is unpoisoned around them).  The segments mirror the plain v6 walk
   ZL2W/U_rt_entry_file.v (lffb_X <-> lff_X), as the old B walk mirrored the old plain one; cuts that exist only in
   this build carry the prefix ext_ (lffb_ext_X).  Every program point is symbol + offset of the v6 asan-ubsan build
   (ZL2W/RtSymsB; [symaddr] elaborates to the number).
   The frame: s1 = the spill slots (slot 24 = F0 + 688 = the run record r, slot 32 = F0 + 528 = the struct stat,
   slot 56 = the fake-stack frame or 0, slot 64 / 72 = ~D / D = F0 + 1120 = d[], slot 80 = FD1 once saved, slot 88 =
   F0 + 1072 = the plan), s3 = shad F0, s7 = SHB, s10 = the fake-stack frame FK (or 0), s11 = F0 (the 1568-byte ASan
   frame).  Shadow bytes of the frame: 64 = getcwd's 2-byte buffer at F0 + 512, 66 .. 81 = the struct stat, 86 .. 125
   = r, 134 .. 187 = the plan.  Every exit ends at the frame's release call (+ 0xc18 / + 0xc28); lffb_ext_fx1 /
   lffb_ext_fx2 are the returns after it.  The sanitizer reports and the UBSan traps are excluded by the premises. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_entry_file Core.ZL2W.UU_rt_cur Core.ZL2W.UU_inflate_call Asan.ZL2W.UA_rt_u16 AsanUbsan.ZL2W.UB_rt_cur
  AsanUbsan.ZL2W.UB_rt_alloc AsanUbsan.ZL2W.UB_run_init AsanUbsan.ZL2W.UB_inflate_call AsanUbsan.ZL2W.UB_deflate_step
  AsanUbsan.ZL2W.UB_stream_done AsanUbsan.ZL2W.UB_run_end.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.Byte_stores.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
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

Lemma lffb_le1_m8 : le1 (wz (-8)) = [Z_to_bv 8 (-8)].
Proof. unfold le1. cbn [Z_to_le_bytes]. f_equal.
  all: first [ (apply Z_to_bv8_mod; rewrite unsigned_lit_wrap; vm_compute; reflexivity) | reflexivity | (cbn; reflexivity) ]. Qed.
Lemma lffb_le1_0 : le1 (wz 0) = [Z_to_bv 8 0].
Proof. unfold le1. cbn [Z_to_le_bytes]. f_equal.
  all: first [ (apply Z_to_bv8_mod; rewrite unsigned_lit_wrap; vm_compute; reflexivity) | reflexivity | (cbn; reflexivity) ]. Qed.
Lemma lffb_le1_2 : le1 (wz 2) = [Z_to_bv 8 2].
Proof. unfold le1. cbn [Z_to_le_bytes]. f_equal.
  all: first [ (apply Z_to_bv8_mod; rewrite unsigned_lit_wrap; vm_compute; reflexivity) | reflexivity | (cbn; reflexivity) ]. Qed.
Local Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz 0))) _) => rewrite lffb_le1_0; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz (-8)))) _) => rewrite lffb_le1_m8; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (wz 2))) _) => rewrite lffb_le1_2; mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?v)) _) =>
      change (Z_to_le_bytes 4 v) with (le4 (wz v)); mem_after_store
  end.
Local Ltac zsl := zstep; try fix_lit_store.

(** The callees, as symbol + offset of the v6 asan-ubsan build. *)
Definition lffb_memchr : Z := symaddr (RtSymsB.s___wrap_memchr + 0x0).
Definition lffb_bcmp : Z := symaddr (RtSymsB.s___wrap_bcmp + 0x0).
Definition lffb_getcwd : Z := symaddr (RtSymsB.s___wrap_getcwd + 0x0).
Definition lffb_errno : Z := symaddr (RtSymsB.s___errno_location + 0x0).
Definition lffb_malloc : Z := symaddr (RtSymsB.s_rt_xmalloc + 0x0).
Definition lffb_memcpy : Z := symaddr (RtSymsB.s___asan_memcpy + 0x0).
Definition lffb_open : Z := symaddr (RtSymsB.s_open + 0x0).
Definition lffb_fstat : Z := symaddr (RtSymsB.s_fstat + 0x0).
Definition lffb_free : Z := symaddr (RtSymsB.s___wrap_free + 0x0).
Definition lffb_close : Z := symaddr (RtSymsB.s_close + 0x0).
Definition lffb_read : Z := symaddr (RtSymsB.s___wrap_read + 0x0).
Definition lffb_run_init : Z := symaddr (RtSymsB.s_run_init + 0x0).
Definition lffb_deflate_step : Z := symaddr (RtSymsB.s_deflate_step + 0x0).
Definition lffb_stream_done : Z := symaddr (RtSymsB.s_stream_done + 0x0).
Definition lffb_run_end : Z := symaddr (RtSymsB.s_run_end + 0x0).
Definition lffb_fake_free : Z := symaddr (RtSymsB.s___asan_stack_free_5 + 0x0).   (* release of the fake-stack frame *)
Definition lffb_real_free : Z := symaddr (RtSymsB.s___asan_set_shadow_00 + 0x0).  (* release of the real-stack frame *)

(** the static strings "proc" and "sys" the harness compares a four- / three-byte name with *)
Definition lffb_proc : Z := symaddr (RtSymsB.sec_rodata + 0x10de0).
Definition lffb_sys : Z := symaddr (RtSymsB.sec_rodata + 0x10e00).
(** O_RDONLY | O_NOFOLLOW | O_NONBLOCK, the harness's open flags (0 + 131072 + 2048) *)
Definition lffb_oflags : Z := 131072 + 2048.
(** ERANGE *)
Definition lffb_erange : Z := 34.

(** the return addresses: LLVMFuzzerTestOneInput + offset after each call *)
Definition lffb_ret_mc1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x700).  (* after the first jal memchr *)
Definition lffb_ret_mc2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x714).  (* after the second jal memchr *)
Definition lffb_ret_bc : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc84).   (* after jal bcmp ("sys" or "proc") *)
Definition lffb_ret_gc : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xf8c).   (* after jal getcwd *)
Definition lffb_ret_er : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xf94).   (* after jal __errno_location *)
Definition lffb_ret_mp : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc90).   (* after jal rt_xmalloc (the path) *)
Definition lffb_ret_cp : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xca0).   (* after jal __asan_memcpy *)
Definition lffb_ret_o1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xcd0).   (* after the first jal open *)
Definition lffb_ret_s1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xd24).   (* after the first jal fstat *)
Definition lffb_ret_o2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xd4c).   (* after the second jal open *)
Definition lffb_ret_fp : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xd58).   (* after jal free (the path), both opens done *)
Definition lffb_ret_s2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xd68).   (* after the second jal fstat *)
Definition lffb_ret_cx : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xf1c).   (* after jal close (FD0, a first fstat check failed) *)
Definition lffb_ret_fpx : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xf24).  (* after jal free (the path, after that close) *)
Definition lffb_ret_fpo : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xf74).  (* after jal free (the path, the first open failed) *)
Definition lffb_ret_cx2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xfdc).  (* after jal close (FD0, a second fstat check failed) *)
Definition lffb_ret_cl : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xfec).   (* after jal close (FD1 then, or FD0 alone) *)
Definition lffb_ret_ri : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xe30).   (* after jal run_init *)
Definition lffb_ret_mb : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xe38).   (* after jal rt_xmalloc (BUF) *)
Definition lffb_ret_me : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xe4c).   (* after jal rt_xmalloc (EBUF) *)
Definition lffb_ret_rd : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xeac).   (* after the loop's jal read *)
Definition lffb_ret_ds : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xef8).   (* after the loop's jal deflate_step *)
Definition lffb_ret_dsf : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x101c). (* after the closing jal deflate_step *)
Definition lffb_ret_sd : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x1110).  (* after jal stream_done *)
Definition lffb_ret_rd2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x1134). (* after the EOF check's jal read *)
Definition lffb_ret_re : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x1034).  (* after jal run_end *)
Definition lffb_ret_fb : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x103c).  (* after jal free (BUF) *)
Definition lffb_ret_fe : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x1044).  (* after jal free (EBUF) *)
Definition lffb_ret_c0 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x104c).  (* after jal close (FD0, the cleanup) *)
Definition lffb_ret_c1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0x1054).  (* after jal close (FD1, the cleanup) *)
Definition lffb_ret_rel1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc1c). (* after jal __asan_stack_free_5 *)
Definition lffb_ret_rel2 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xc2c). (* after jal __asan_set_shadow_00 *)
Definition lffb_chk0 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xfa0).    (* the errno cell's shadow test *)
Definition lffb_chk1 : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xfb0).    (* the errno load after it *)

(** S_IFMT and S_IFREG: st_mode names a regular file *)
Definition lffb_isreg (mode : Z) : bool := Z.land mode 61440 =? 32768.

(** The frame: s1 = the spill slots (s1 + 24 .. s1 + 136), F0 = the 1568-byte ASan frame (fake stack or carved on
    the stack), shad F0 = its 196 shadow bytes.  The slots, the frame and its shadow bytes are pairwise disjoint. *)
Definition lffb_geom (S1 F0 : Z) : Prop :=
  0 <= F0 /\ F0 mod 32 = 0 /\ F0 + 1568 <= 2 ^ 64 /\ 0 <= S1 /\ S1 + 136 <= 2 ^ 64 /\
  (F0 + 1568 <= S1 \/ S1 + 136 <= F0) /\ (shad F0 + 196 <= S1 \/ S1 + 136 <= shad F0) /\
  (shad F0 + 196 <= F0 \/ F0 + 1568 <= shad F0).

Definition lffb_fb (k : nat) : list byte := repeat (Z_to_bv 8 (-8)) k.
Definition lffb_z (k : nat) : list byte := repeat (Z_to_bv 8 0) k.

(** ASan's partial-granule test of a 4-byte access at A: the shadow byte is 0, or (signed) positive and above
    A mod 8 + 3 *)
Definition lffb_chk4 (b : byte) (A : Z) : Prop :=
  bv_unsigned b = 0 \/ (bv_unsigned b < 128 /\ A mod 8 + 3 < bv_unsigned b).

(** the 13 registers the prologue saves, from the 256-byte save area's offset 152 up: s11 .. s0, ra *)
Definition lfb_saved (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

Lemma lffb_shad_add : forall F0 k, F0 mod 8 = 0 -> shad (F0 + 8 * k) = shad F0 + k.
Proof. intros F0 k H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma lffb_zsh : forall (m : mem) (A : Z) (k : nat),
  rw_cells psegs m (shad A) [CB k (lffb_z k)] -> zshR psegs m A k.
Proof.
  intros m A k [[_ Hb] _]. unfold zshR. cbn [cells_bytes cbytes] in Hb. rewrite ?app_nil_r in Hb. exact Hb.
Qed.

(** the first of three zero shadow granules, as the cell a shadow load reads (it survives stores elsewhere) *)
Lemma lffb_zsh1 : forall (m : mem) (Q : Z), zshR psegs m Q 3 -> 0 <= Q -> ro_cells psegs m (Z.shiftr Q 3 + SHB) [C1 z8].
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

Lemma lffb_land3 : forall x, 0 <= x -> Z.land x 3 = x mod 4.
Proof. intros x H. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

Local Ltac lffb_cbm :=
  match goal with H : rw_cells psegs ?mm ?a (C1 _ :: _) |- rw_cells psegs ?mm ?a [CB _ _] =>
    let HM := fresh "HM" in
    pose proof (rw_cells_merge psegs mm a [] _ [] ltac:(rewrite app_nil_r; exact H)) as HM; exact HM end.

(** The exit at + 0xb24, from its first instruction to the release call: the plan's 54 shadow bytes poisoned, the
    frame's first word := the retired-frame magic, then __asan_stack_free_5(FK, 1568) when s10 = FK <> 0, else
    __asan_set_shadow_00(shad F0, 196).  Eight segments below end with it. *)
Definition lffb_exit : Z := symaddr (RtSymsB.s_LLVMFuzzerTestOneInput + 0xb24).

Lemma lffb_fb_num : forall k, lffb_fb k = map (Z_to_bv 8) (repeat 248 k).
Proof. intros k. unfold lffb_fb. rewrite map_repeat. f_equal. apply bv_eq. reflexivity. Qed.

(** [n] stores of the byte -8 at the shadow of the frame + [d], over the [n] bytes of the hypothesis [H]. *)
Local Ltac lffb_poison d n H :=
  lazymatch type of H with rw_cells _ _ _ [CB _ ?js] =>
    rewrite (bytes_as_numbers js n) in H by (destruct H as [[[W _] _] _]; exact W) end;
  zstep; sb_steps_at (Z_to_bv 5 19) d n H;
  lazymatch type of H with rw_cells _ _ _ [CB _ ?bs] => change bs with (map (Z_to_bv 8) (repeat 248 n)) in H end;
  rewrite <- lffb_fb_num in H.

Lemma lffb_exit_core :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (S1 F0 : Z),
    lffb_geom S1 F0 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m'
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)])
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_exit) fc None m (seg_rom psegs)).
Proof.
  unfold lffb_exit, lffb_ret_rel1, lffb_ret_rel2, lffb_real_free, lffb_fake_free.
  intros until F0. intros G J2 X0 MI.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lffb_poison 134 54%nat J2.
  zstep. zstep. zsl.
  zstep. if_cases KA; zify_cond KA;
    [rewrite (proj2 (Z.eqb_eq _ _) KA) | rewrite (proj2 (Z.eqb_neq _ _) KA)]; do 3 zstep; apply evt_done;
    eexists; (split; [reflexivity|]); repeat (split; [eassumption|]); assumption.
Qed.

(** the rest of a segment that ends with the exit *)
Local Ltac lffb_tail :=
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    eapply evt_cut; [eapply lffb_exit_core; eassumption |];
    match goal with H : rw_cells _ mm (shad _ + 134) _ |- _ => clear H end;
    match goal with H : rw_cells _ mm _ [C8 _] |- _ => clear H end;
    post_call psegs mm end.

Local Ltac lffb_fin1 :=
  apply evt_done; eexists; split; [ first [ reflexivity | match goal with |- ?g => fail 0 "FINEQ" end ] |];
  repeat (split; [ first [ eassumption | lffb_cbm ] |]);
  first [ eassumption | match goal with |- ?g => fail 0 "FINREM" end ].

Local Ltac lffb_fin2 :=
  apply evt_done; do 2 eexists; split; [ first [ reflexivity | match goal with |- ?g => fail 0 "FINEQ" end ] |];
  repeat (split; [ first [ eassumption | lffb_cbm ] |]);
  first [ eassumption | match goal with |- ?g => fail 0 "FINREM" end ].


(** ASan's test of the errno cell (4 bytes at A, A mod 4 = 0): from the shadow load (+ 0xfa0) to the load of the
    cell (+ 0xfb0), whatever the accepted shadow byte; a1 / a2 are clobbered. *)
Definition lffb_chke_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (A : Z) (b : byte),
    0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 ->
    ro_cells psegs m (Z.shiftr A 3 + SHB) [C1 b] -> lffb_chk4 b A ->
    evt psegs (fun ms' => exists a1' a2' : word,
                 ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) s8 s9
                               s10 s11 t3 t4 t5 t6)
                          F (wz lffb_chk1) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_chk0) fc None m (seg_rom psegs)).

Lemma lffb_chke_core : lffb_chke_stmt.
Proof.
  unfold lffb_chke_stmt, lffb_chk0, lffb_chk1. intros until b. intros HA HA4 HA3 SB CHK.
  assert (BR : bv_unsigned b < 128) by (unfold lffb_chk4 in CHK; lia).
  pose proof (proj1 (bv_unsigned_in_range 8 b)) as Hb.
  assert (SB1 : sxb b = wz (bv_unsigned b)).
  { unfold sxb, sext. f_equal. unfold bv_signed. apply bv_swrap_small.
    unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 8 / 2) with 128. lia. }
  zstep. zstep. zstep. rewrite SB1. zstep. if_cases K0; zify_cond K0.
  2: { apply evt_done. do 2 eexists. reflexivity. }
  zstep. zstep. zstep. if_cases KH; zify_cond KH; [apply evt_done; do 2 eexists; reflexivity|].
  exfalso. rewrite ?UU_rt_cur.land7_mod8 in KH by lia. rewrite ?UA_rt_u16.signed_small in KH by lia.
  unfold lffb_chk4 in CHK. lia.
Qed.

(** ** The name checks *)

(** Segment F1r: the first memchr found a '/' in the name (a0 = M <> 0): the exit (+ 0xb24), up to the frame's
    release call. *)
Definition lffb_f1r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 M : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    0 < M < 2 ^ 64 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_ret_mc1) fc None m (seg_rom psegs)).

Theorem lffb_f1r_proof : lffb_f1r_stmt.
Proof.
  unfold lffb_f1r_stmt, lffb_ret_mc1.
  intros until M. intros GE RM J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep; if_cases KM; zify_cond KM; [|exfalso; lia].
  lffb_tail.
  lffb_fin1.
Qed.

(** Segment F1c: no '/' in the name: on to memchr(name, 0, len). *)
Definition lffb_f1c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_mc2) sp gp tp t0 t1 t2 s0 s1 (wz P) (wz 0) (wz N) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_memchr) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_mc1) fc None m (seg_rom psegs)).

Theorem lffb_f1c_proof : lffb_f1c_stmt.
Proof.
  unfold lffb_f1c_stmt, lffb_ret_mc1, lffb_ret_mc2, lffb_memchr. intros until P.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2r: the second memchr found a NUL in the name: the exit, up to the release call. *)
Definition lffb_f2r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 M : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    0 < M < 2 ^ 64 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz M) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffb_f2r_proof : lffb_f2r_stmt.
Proof.
  unfold lffb_f2r_stmt, lffb_ret_mc2.
  intros until M. intros GE RM J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep; if_cases KM; zify_cond KM; [|exfalso; lia].
  lffb_tail.
  lffb_fin1.
Qed.

(** Segment F2s: no NUL, and the name has three bytes: on to bcmp(name, "sys", 3). *)
Definition lffb_f2s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    N = 3 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_bc) sp gp tp t0 t1 t2 s0 s1 (wz P) (wz lffb_sys) (wz 3) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_bcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffb_f2s_proof : lffb_f2s_stmt.
Proof.
  unfold lffb_f2s_stmt, lffb_ret_mc2, lffb_ret_bc, lffb_bcmp, lffb_sys. intros until P. intros HN. subst N.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2p (this build's extra cut; the plain build compares a four-byte name inline, its F2g / F2pm): no NUL,
    and the name has four bytes: on to bcmp(name, "proc", 4). *)
Definition lffb_ext_f2p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    N = 4 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_bc) sp gp tp t0 t1 t2 s0 s1 (wz P) (wz lffb_proc) (wz 4) a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_bcmp) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffb_ext_f2p_proof : lffb_ext_f2p_stmt.
Proof.
  unfold lffb_ext_f2p_stmt, lffb_ret_mc2, lffb_ret_bc, lffb_bcmp, lffb_proc. intros until P. intros HN. subst N.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 6 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F2m: no NUL, and the name has neither three nor four bytes: on to rt_xmalloc(len + 1) for a
    NUL-terminated copy. *)
Definition lffb_f2m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P : Z),
    0 <= N < 2 ^ 63 -> N <> 3 -> N <> 4 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_mc2) fc None m (seg_rom psegs)).

Theorem lffb_f2m_proof : lffb_f2m_stmt.
Proof.
  unfold lffb_f2m_stmt, lffb_ret_mc2, lffb_ret_mp, lffb_malloc. intros until P. intros RN N3 N4.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  zstep. zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F3g: bcmp answered 0 (the name is "sys" or "proc"): getcwd's buffer F0 + 512 (in s2) made addressable
    for 2 bytes (its shadow byte := 2); on to getcwd(buf, 2). *)
Definition lffb_f3g_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (b64 : byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffb_ret_gc) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 512)) (wz 2) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 512)) (wz (shad F0)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_getcwd) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 2)]
                 /\ munch [(shad F0 + 64, shad F0 + 65)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 512)) (wz (shad F0)) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_bc) fc None m (seg_rom psegs)).

Theorem lffb_f3g_proof : lffb_f3g_stmt.
Proof.
  unfold lffb_f3g_stmt, lffb_ret_bc, lffb_ret_gc, lffb_getcwd. intros until F0. intros G J64 MI.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  zstep. zsl.
  do 3 zstep.
  lffb_fin1.
Qed.

(** Segment F3m: bcmp answered non-zero (the name is not "sys" / "proc"): on to rt_xmalloc(len + 1). *)
Definition lffb_f3m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N R : Z),
    0 <= N < 2 ^ 63 -> R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N + 1)) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 (wz N) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz N) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_bc) fc None m (seg_rom psegs)).

Theorem lffb_f3m_proof : lffb_f3m_stmt.
Proof.
  unfold lffb_f3m_stmt, lffb_ret_bc, lffb_ret_mp, lffb_malloc. intros until R. intros RN RR RR2.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F4r: getcwd answered a buffer (G <> NULL: the working directory is the root): its shadow byte := -8
    again, the exit, up to the release call. *)
Definition lffb_f4r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (b64 : byte) (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 G : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    0 < G < 2 ^ 64 ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 (-8))]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_ret_gc) fc None m (seg_rom psegs)).

Theorem lffb_f4r_proof : lffb_f4r_stmt.
Proof.
  unfold lffb_f4r_stmt, lffb_ret_gc.
  intros until G. intros GE RG J64 J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep; if_cases KM; zify_cond KM; [|exfalso; lia].
  do 3 zsl.
  lffb_tail.
  lffb_fin1.
Qed.

(** Segment F4e: getcwd answered NULL: on to __errno_location(). *)
Definition lffb_f4e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_er) sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_errno) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_gc) fc None m (seg_rom psegs)).

Theorem lffb_f4e_proof : lffb_f4e_stmt.
Proof.
  unfold lffb_f4e_stmt, lffb_ret_gc, lffb_ret_er, lffb_errno. intros until m.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F5r: errno (the int at the address A __errno_location answered: A <> NULL, 4-aligned, its shadow byte
    accepted) is not ERANGE: getcwd's shadow byte := -8 again, the exit, up to the release call. *)
Definition lffb_f5r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (b b64 : byte) (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 A E : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 ->
    ro_cells psegs m (Z.shiftr A 3 + SHB) [C1 b] -> lffb_chk4 b A ->
    ro_cells psegs m A [C4 (wz E)] -> 0 <= E < 2 ^ 31 -> E <> lffb_erange ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2' a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 (wz SHB) s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 (-8))]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) s8 s9 FKw
               (wz F0) t3 t4 t5 t6)
          F (wz lffb_ret_er) fc None m (seg_rom psegs)).

Theorem lffb_f5r_proof : lffb_f5r_stmt.
Proof.
  unfold lffb_f5r_stmt, lffb_ret_er, lffb_erange.
  intros until E. intros GE HA HA4 HA3 SB CHK CE RE NE J64 J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; rewrite ?lffb_land3 in KB by lia; lia|].
  pose proof lffb_chke_core as CK. unfold lffb_chke_stmt, lffb_chk0, lffb_chk1 in CK.
  eapply evt_cut; [ eapply CK; [ exact HA | exact HA4 | exact HA3 | exact SB | exact CHK ] | ].
  intros ms' (a1' & a2' & ->). clear CK.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KC; zify_cond KC; [|exfalso; lia].
  do 3 zsl.
  lffb_tail.
  lffb_fin2.
Qed.

(** Segment F5m: errno is ERANGE (the working directory is longer than "/"): getcwd's shadow byte := -8 again; on
    to rt_xmalloc(len + 1). *)
Definition lffb_f5m_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word)
         (b b64 : byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 N A : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    0 < A -> A + 4 <= 2 ^ 64 -> A mod 4 = 0 ->
    ro_cells psegs m (Z.shiftr A 3 + SHB) [C1 b] -> lffb_chk4 b A ->
    ro_cells psegs m A [C4 (wz lffb_erange)] -> 0 <= N < 2 ^ 63 ->
    rw_cells psegs m (shad F0 + 64) [C1 b64] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lffb_ret_mp) sp gp tp t0 t1 t2 s0 s1 (wz (N + 1)) (wz lffb_erange) a2' a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 64) [C1 (Z_to_bv 8 (-8))]
                 /\ munch [(shad F0 + 64, shad F0 + 65)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 (wz SHB) (wz N) s9
               s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_er) fc None m (seg_rom psegs)).

Theorem lffb_f5m_proof : lffb_f5m_stmt.
Proof.
  unfold lffb_f5m_stmt, lffb_ret_er, lffb_ret_mp, lffb_malloc, lffb_erange.
  intros until A. intros GE HA HA4 HA3 SB CHK CE RN J64 MI.
  unfold lffb_geom in GE. destruct GE as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 64, shad F0 + 65)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; rewrite ?lffb_land3 in KB by lia; lia|].
  pose proof lffb_chke_core as CK. unfold lffb_chke_stmt, lffb_chk0, lffb_chk1 in CK.
  eapply evt_cut; [ eapply CK; [ exact HA | exact HA4 | exact HA3 | exact SB | exact CHK ] | ].
  intros ms' (a1' & a2' & ->). clear CK.
  zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 3 zsl.
  do 2 zstep.
  lffb_fin2.
Qed.

(** ** The path copy, the two opens and their fstat checks *)

(** Segment F6: rt_xmalloc returned the path copy [C] (not NULL): s2 = C; on to memcpy(C, name, len). *)
Definition lffb_f6_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (N P C : Z),
    0 < C < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_cp) sp gp tp t0 t1 t2 s0 s1 (wz C) (wz P) (wz N) a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_memcpy) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz N) (wz P) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_mp) fc None m (seg_rom psegs)).

Theorem lffb_f6_proof : lffb_f6_stmt.
Proof.
  unfold lffb_f6_stmt, lffb_ret_mp, lffb_ret_cp, lffb_memcpy. intros until C. intros RC.
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F7: memcpy returned: no pointer-overflow trap (C + len < 2^64), the store's shadow byte accepted
    (partial-granule test), the copy is NUL-terminated (C[len] = 0); on to open(C, O_RDONLY | O_NOFOLLOW |
    O_NONBLOCK) for the data. *)
Definition lffb_f7_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (xb b : byte) (N C E : Z),
    0 < C ->
    E = C + N ->
    E < 2 ^ 64 ->
    0 <= N ->
    rw_cells psegs m E [C1 xb] ->
    ro_cells psegs m (Z.shiftr E 3 + SHB) [C1 b] ->
    sh_ok b E ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (a2' : word) (m' : mem),
                 ms' = MS (mkR (wz lffb_ret_o1) sp gp tp t0 t1 t2 s0 s1 (wz C) (wz lffb_oflags) a2' a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 (wz SHB) (wz N) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_open) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' E [C1 (Z_to_bv 8 0)]
                 /\ munch [(E, E + 1)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 (wz SHB) (wz N) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_cp) fc None m (seg_rom psegs)).

Theorem lffb_f7_proof : lffb_f7_stmt.
Proof.
  unfold lffb_f7_stmt, lffb_ret_cp, lffb_ret_o1, lffb_open, lffb_oflags. intros until E.
  intros RC EQ RE RN CB SBR OK MI.
  pose proof (munch_refl [(E, E + 1)]%Z m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (rw_cells_store_ok psegs m E [C1 xb] 0 (C1 xb) 1 CB eq_refl eq_refl) as HS.
  cbn [Z.of_nat] in HS. rewrite Z.add_0_r in HS.
  UA_rt_u16.chk_lits OK SBR.
  all: zstep. all: zstep. all: if_cases KA; zify_cond KA; try (rewrite ?UU_inflate_call.icu_xor_ones64 in KA by lia; rewrite ?unsigned_lit in KA by lia; exfalso; lia).
  all: do 5 zstep.
  1: if_cases KB; zify_cond KB; [exfalso; lia|].
  2-8: if_cases KB; zify_cond KB; [|exfalso; lia]; zstep; zstep; if_cases KC; zify_cond KC;
       [ | rewrite UU_rt_cur.land7_mod8 in KC by lia; rewrite UA_rt_u16.signed_small in KC by (pose proof (Z.mod_pos_bound (C + N) 8 ltac:(lia)); lia); exfalso; lia ].
  all: zstep; rewrite ?lffb_le1_0; try change (le1 (wz 0)) with [Z_to_bv 8 0];
      replace (wz (C + N)) with (wa (C + N + Z.of_nat 0)) by (cbn [Z.of_nat]; rewrite Z.add_0_r; reflexivity);
      mem_after_store; do 4 zstep.
  all: apply evt_done; do 2 eexists; split; [reflexivity|]; split; [eassumption|]; split; [eassumption|]; split; eassumption.
Qed.

(** Segment F8f: the first open failed (fd < 0): s4 = the struct stat (slot 32); on to free(the path copy). *)
Definition lffb_f8f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 C FD0 : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 32) [C8 (wz (F0 + 528))] ->
    - 2 ^ 31 <= FD0 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_fpo) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 (wz (F0 + 528)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_o1) fc None m (seg_rom psegs)).

Theorem lffb_f8f_proof : lffb_f8f_stmt.
Proof.
  unfold lffb_f8f_stmt, lffb_ret_o1, lffb_ret_fpo, lffb_free. intros until FD0. intros G C32 RF.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F8c: the first open gave the data's descriptor FD0 >= 0: s9 = FD0, s4 = the struct stat F0 + 528 (slot
    32), its 16 shadow bytes zeroed; on to fstat(FD0, &st). *)
Definition lffb_f8c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (jk3 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 32) [C8 (wz (F0 + 528))] ->
    0 <= FD0 < 2 ^ 31 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffb_ret_s1) sp gp tp t0 t1 t2 s0 s1 (wz FD0) (wz (F0 + 528)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) (wz (F0 + 528)) s5 s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_fstat) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffb_z 16)]
                 /\ zshR psegs m' (F0 + 528) 16
                 /\ munch [(shad F0 + 66, shad F0 + 82)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_o1) fc None m (seg_rom psegs)).

Theorem lffb_f8c_proof : lffb_f8c_stmt.
Proof.
  unfold lffb_f8c_stmt, lffb_ret_o1, lffb_ret_s1, lffb_fstat. intros until FD0. intros G C32 RF J3 MI.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (ESH : shad (F0 + 528) = shad F0 + 66) by (unfold shad; Z.div_mod_to_equations; lia).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  do 16 zsl.
  zstep; zstep.
  lazymatch goal with H : rw_cells psegs ?mm (shad F0 + 66) (C1 _ :: _) |- _ =>
    pose proof (rw_cells_merge psegs mm (shad F0 + 66) [] _ [] ltac:(rewrite app_nil_r; exact H)) as HM3 end.
  apply evt_done; eexists; split; [reflexivity|].
  split; [ exact HM3 |].
  split; [ apply lffb_zsh; rewrite ESH; exact HM3 |].
  split; [eassumption|]. split; eassumption.
Qed.

(** Segment F9e: the first fstat failed (non-zero): on to close(FD0). *)
Definition lffb_f9e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_cx) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz FD0) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_s1) fc None m (seg_rom psegs)).

Theorem lffb_f9e_proof : lffb_f9e_stmt.
Proof.
  unfold lffb_f9e_stmt, lffb_ret_s1, lffb_ret_cx, lffb_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F9n: the first fstat answered 0, and st_mode (F0 + 544) is not a regular file: on to close(FD0). *)
Definition lffb_f9n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 MODE : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffb_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lffb_ret_cx) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 (wz (F0 + 528)) s5 s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (F0 + 528)) s5 s6 s7 s8 (wz FD0) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_s1) fc None m (seg_rom psegs)).

Theorem lffb_f9n_proof : lffb_f9n_stmt.
Proof.
  unfold lffb_f9n_stmt, lffb_ret_s1, lffb_ret_cx, lffb_close, lffb_isreg. intros until MODE. intros G CM RM NR.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (U_rt_entry_file.lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F9o: the first fstat answered a regular file: on to open(C, O_RDONLY | O_NOFOLLOW | O_NONBLOCK) again
    for the expected bytes. *)
Definition lffb_f9o_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 C MODE : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffb_isreg MODE = true ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_o2) sp gp tp t0 t1 t2 s0 s1 (wz C) (wz lffb_oflags) a2 a3 a4 a5 a6 a7
                               (wz C) s3 (wz (F0 + 528)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_open) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 (wz (F0 + 528)) s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_s1) fc None m (seg_rom psegs)).

Theorem lffb_f9o_proof : lffb_f9o_stmt.
Proof.
  unfold lffb_f9o_stmt, lffb_ret_s1, lffb_ret_o2, lffb_open, lffb_oflags, lffb_isreg. intros until MODE.
  intros G CM RM IR. apply Z.eqb_eq in IR.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (U_rt_entry_file.lff_zx32 MODE RM) in KB; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10: close(FD0) returned (a first fstat check failed): on to free(the path copy). *)
Definition lffb_f10_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_fpx) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_cx) fc None m (seg_rom psegs)).

Theorem lffb_f10_proof : lffb_f10_stmt.
Proof.
  unfold lffb_f10_stmt, lffb_ret_cx, lffb_ret_fpx, lffb_free. intros until C.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F10r: free(the path copy) after a failed first fstat check returned (+ 0xf24): the struct stat's
    shadow := -8 again, the exit, up to the release call. *)
Definition lffb_f10r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (jk2 jk3 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffb_fb 16)]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_ret_fpx) fc None m (seg_rom psegs)).

Theorem lffb_f10r_proof : lffb_f10r_stmt.
Proof.
  unfold lffb_f10r_stmt, lffb_ret_fpx.
  intros until F0. intros GE J3 J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lffb_poison 66 16%nat J3. zstep.
  lffb_tail.
  lffb_fin1.
Qed.

(** Segment F10q (this build's extra cut): free(the path copy) after the first open failed returned (+ 0xf74): the
    exit, up to the release call. *)
Definition lffb_ext_f10q_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (jk2 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_ret_fpo) fc None m (seg_rom psegs)).

Theorem lffb_ext_f10q_proof : lffb_ext_f10q_stmt.
Proof.
  unfold lffb_ext_f10q_stmt, lffb_ret_fpo.
  intros until F0. intros GE J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep.
  lffb_tail.
  lffb_fin1.
Qed.

(** Segment F11: the second open returned FD1: s5 = FD1; on to free(the path copy). *)
Definition lffb_f11_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (C FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_fp) sp gp tp t0 t1 t2 s0 s1 (wz C) a1 a2 a3 a4 a5 a6 a7
                               (wz C) s3 s4 (wz FD1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7 (wz C) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_o2) fc None m (seg_rom psegs)).

Theorem lffb_f11_proof : lffb_f11_stmt.
Proof.
  unfold lffb_f11_stmt, lffb_ret_o2, lffb_ret_fp, lffb_free. intros until FD1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12x: the path copy is freed and the second open had failed (FD1 < 0): on to close(FD0). *)
Definition lffb_f12x_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 FD1 : Z),
    - 2 ^ 31 <= FD1 < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_cl) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 (wz FD1) s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz FD1) s6 s7 s8 (wz FD0) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_fp) fc None m (seg_rom psegs)).

Theorem lffb_f12x_proof : lffb_f12x_stmt.
Proof.
  unfold lffb_f12x_stmt, lffb_ret_fp, lffb_ret_cl, lffb_close. intros until FD1. intros RF.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F12f: the path copy is freed and both descriptors are open: on to fstat(FD1, &st). *)
Definition lffb_f12f_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 : Z),
    0 <= FD1 < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_s2) sp gp tp t0 t1 t2 s0 s1 (wz FD1) (wz (F0 + 528)) a2 a3 a4 a5 a6 a7
                               s2 s3 (wz (F0 + 528)) (wz FD1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_fstat) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (F0 + 528)) (wz FD1) s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_fp) fc None m (seg_rom psegs)).

Theorem lffb_f12f_proof : lffb_f12f_stmt.
Proof.
  unfold lffb_f12f_stmt, lffb_ret_fp, lffb_ret_s2, lffb_fstat. intros until FD1. intros RF.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13e: the second fstat failed (non-zero): on to close(FD0), then close(FD1) (F13c). *)
Definition lffb_f13e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 R : Z),
    R <> 0 -> - 2 ^ 31 <= R < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_cx2) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz R) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz FD0) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_s2) fc None m (seg_rom psegs)).

Theorem lffb_f13e_proof : lffb_f13e_stmt.
Proof.
  unfold lffb_f13e_stmt, lffb_ret_s2, lffb_ret_cx2, lffb_close. intros until R. intros RR RR2.
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13n: the second fstat answered 0 and st_mode is not a regular file: on to close(FD0). *)
Definition lffb_f13n_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 MODE : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffb_isreg MODE = false ->
    evt psegs (fun ms' => exists a1' : word,
                 ms' = MS (mkR (wz lffb_ret_cx2) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1' a2 a3 a4 a5 a6 a7
                               s2 s3 (wz (F0 + 528)) s5 s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (F0 + 528)) s5 s6 s7 s8 (wz FD0) s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_s2) fc None m (seg_rom psegs)).

Theorem lffb_f13n_proof : lffb_f13n_stmt.
Proof.
  unfold lffb_f13n_stmt, lffb_ret_s2, lffb_ret_cx2, lffb_close, lffb_isreg. intros until MODE. intros G CM RM NR.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  apply Z.eqb_neq in NR.
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep. if_cases KB; zify_cond KB; rewrite (U_rt_entry_file.lff_zx32 MODE RM) in KB; [|exfalso; lia].
  do 2 zstep.
  apply evt_done. eexists. reflexivity.
Qed.

(** Segment F13c (this build's extra cut; the plain build reuses F25): close(FD0) after a failed second fstat check
    returned (+ 0xfdc): on to close(FD1). *)
Definition lffb_ext_f13c_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_cl) sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 (wz FD1) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz FD1) s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_cx2) fc None m (seg_rom psegs)).

Theorem lffb_ext_f13c_proof : lffb_ext_f13c_stmt.
Proof.
  unfold lffb_ext_f13c_stmt, lffb_ret_cx2, lffb_ret_cl, lffb_close. intros until FD1.
  do 3 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F13r: the second fstat answered a regular file: the run record's 40 shadow bytes zeroed; on to
    run_init(&r, &plan), &r = F0 + 688 (slot 24), &plan = F0 + 1072 (slot 88). *)
Definition lffb_f13r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (jk4 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 MODE : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 544) [C4 (wz MODE)] -> 0 <= MODE < 2 ^ 32 -> lffb_isreg MODE = true ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz (F0 + 1072))] ->
    rw_cells psegs m (shad F0 + 86) [CB 40 jk4] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffb_ret_ri) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz (F0 + 1072)) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) (wz (shad F0)) (wz (F0 + 528)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_run_init) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 86) [CB 40 (lffb_z 40)]
                 /\ zshR psegs m' (F0 + 688) 40
                 /\ munch [(shad F0 + 86, shad F0 + 126)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) (wz (F0 + 528)) s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_s2) fc None m (seg_rom psegs)).

Theorem lffb_f13r_proof : lffb_f13r_stmt.
Proof.
  unfold lffb_f13r_stmt, lffb_ret_s2, lffb_ret_ri, lffb_run_init, lffb_isreg. intros until MODE.
  intros G CM RM IR C24 C88 J4 MI. apply Z.eqb_eq in IR.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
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
  split; [ apply lffb_zsh; rewrite ESH; exact HM4 |].
  split; [eassumption|]. split; eassumption.
Qed.

(** ** run_init, the buffers and the read loop *)

(** Segment F14: run_init returned: on to rt_xmalloc(65536) for the read buffer. *)
Definition lffb_f14_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_mb) sp gp tp t0 t1 t2 s0 s1 (wz 65536) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_malloc) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_ri) fc None m (seg_rom psegs)).

Theorem lffb_f14_proof : lffb_f14_stmt.
Proof.
  unfold lffb_f14_stmt, lffb_ret_ri, lffb_ret_mb, lffb_malloc. intros until m.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F15: rt_xmalloc returned the read buffer BUF (not NULL): s6 = BUF; FD1 saved in slot 80 and in r.efd
    (F0 + 976); on to rt_xmalloc(65536) for the expected-bytes buffer. *)
Definition lffb_f15_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 xe x80 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 BUF : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (bv_unsigned s1 + 80) [C8 x80] ->
    rw_cells psegs m (F0 + 976) [C4 xe] ->
    0 <= FD1 < 2 ^ 31 ->
    0 < BUF < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffb_ret_me) sp gp tp t0 t1 t2 s0 s1 (wz 65536) a1 a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 (wz FD1) (wz BUF) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_malloc) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (bv_unsigned s1 + 80) [C8 (wz FD1)]
                 /\ rw_cells psegs m' (F0 + 976) [C4 (wz FD1)]
                 /\ munch [(bv_unsigned s1 + 80, bv_unsigned s1 + 88); (F0 + 976, F0 + 980)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz BUF) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 (wz FD1) s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6)
          F (wz lffb_ret_mb) fc None m (seg_rom psegs)).

Theorem lffb_f15_proof : lffb_f15_stmt.
Proof.
  unfold lffb_f15_stmt, lffb_ret_mb, lffb_ret_me, lffb_malloc. intros until BUF.
  intros G RS1 RS2 PD PB MI.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(bv_unsigned s1 + 80, bv_unsigned s1 + 88); (F0 + 976, F0 + 980)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep.
  zsl.
  zsl.
  zstep. zstep.
  lffb_fin1.
Qed.

(** Segment F16: rt_xmalloc returned the expected-bytes buffer EBUF (not NULL): r.ebuf = EBUF (F0 + 984), k = 0,
    total = 0, s5 = 9; the loop's first read: nd (F0 + 1108) is not 0, d[0 mod nd] = Q = F0 + 1120 (d[] in slot 72,
    its complement in slot 64), its shadow granules zero, on to read(FD0, BUF, d[0].in). *)
Definition lffb_f16_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s8 s10 s11 t3 t4 t5 t6 xe : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 BUF EBUF ND Q DIN : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (F0 + 984) [C8 xe] ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz (F0 + 1072))] ->
    ro_cells psegs m (bv_unsigned s1 + 64) [C8 (wz (2 ^ 64 - 1 - (F0 + 1120))); C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (F0 + 1108) [C4 (wz ND)] ->
    Q = F0 + 1120 ->
    ro_cells psegs m Q [C8 (wz DIN)] ->
    zshR psegs m Q 3 ->
    1 <= ND <= 8 ->
    0 < EBUF < 2 ^ 64 ->
    0 <= DIN < 2 ^ 64 ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz lffb_ret_rd) sp gp tp t0 t1 t2 s0 s1 (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7
                               (wz Q) s3 (wz 0) (wz 9) (wz BUF) (wz SHB) (wz 0) (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_read) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (F0 + 984) [C8 (wz EBUF)]
                 /\ munch [(F0 + 984, F0 + 992)] m m' /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz EBUF) a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 (wz BUF) (wz SHB) s8
               (wz FD0) s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_me) fc None m (seg_rom psegs)).

Theorem lffb_f16_proof : lffb_f16_stmt.
Proof.
  unfold lffb_f16_stmt, lffb_ret_rd, lffb_ret_me, lffb_read. intros until DIN.
  intros G RS1 RO1 RO2 RO3 EQ RO4 ZS ND1 PE PD MI.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(F0 + 984, F0 + 992)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  do 3 zsl.
  (* the r.ebuf store is apart from d[0]'s shadow granules: carry them over it, then as the cell the load reads *)
  lazymatch goal with H : munch _ m ?mm |- _ =>
    assert (ZS0 : zshR psegs mm Q 3)
      by (unfold zshR in *; eapply (bytes_at_transport psegs _ m mm); [exact ZS | exact H |];
          cbn [disjoint_from]; replace (Z.of_nat (length (repeat z8 3))) with 3 by reflexivity;
          split; [|exact I]; subst Q; unfold shad in *; Z.div_mod_to_equations; lia) end.
  pose proof (lffb_zsh1 _ Q ZS0 ltac:(lia)) as RZ. clear ZS ZS0.
  zstep. zstep. zstep.
  zstep. if_cases K1; zify_cond K1; [exfalso; rewrite (U_inflate_call.ic_zx32_small ND) in K1 by lia; rewrite (unsigned_lit ND) in K1 by lia; lia|].
  zstep. zstep.
  assert (E0 : mul_div M_REMU (wz 0) (zx32 (wz ND)) = wz (0 mod ND)).
  { apply bv_eq. pose proof (U_inflate_call.ic_remu_zx32 0 ND ltac:(lia) ltac:(lia)) as H0.
    rewrite H0. rewrite (unsigned_lit (0 mod ND)) by (pose proof (Z.mod_pos_bound 0 ND ltac:(lia)); lia). reflexivity. }
  rewrite E0.
  pose proof (Z.mod_pos_bound 0 ND ltac:(lia)) as RJ.
  if_cases K2; zify_cond K2; [exfalso; lia|].
  do 3 zstep. rewrite (U_inflate_call.ic_times24 (0 mod ND)) by lia.
  zstep. zstep.
  if_cases K3; zify_cond K3; [exfalso; rewrite ?unsigned_lit in K3 by lia; rewrite ?Z.mod_small in K3 by lia; lia|].
  zstep. zstep.
  assert (Z0 : 0 mod ND = 0) by (apply Z.mod_0_l; lia).
  rewrite ?Z0, ?Z.mul_0_r, ?Z.add_0_r.
  rewrite <- EQ.
  do 3 zstep. zstep. if_cases K4; zify_cond K4; [exfalso; lia|].
  do 4 zstep.
  lffb_fin1.
Qed.

(** Segment F17e: the loop's read failed (< 0): s4 = FD1 (slot 80), s2 = &r (slot 24); on to run_end(&r, 0), the
    cleanup. *)
Definition lffb_f17e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 NR : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz FD1)] ->
    - 2 ^ 63 <= NR < 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 0) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 (wz FD1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_rd) fc None m (seg_rom psegs)).

Theorem lffb_f17e_proof : lffb_f17e_stmt.
Proof.
  unfold lffb_f17e_stmt, lffb_ret_rd, lffb_ret_re, lffb_run_end. intros until NR. intros G C24 C80 RN.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17z: the loop's read hit EOF (0 bytes): the closing step (d[k mod nd] = Q, its shadow granules zero),
    on to deflate_step(&r, BUF, 0, Z_FINISH, d[k % nd].out). *)
Definition lffb_f17z_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 BUF Q DIN DOUT DFL : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    0 <= Q ->
    Q mod 8 = 0 ->
    Q + 24 < 2 ^ 64 ->
    zshR psegs m Q 3 ->
    ro_cells psegs m Q [C8 (wz DIN); C8 (wz DOUT); C4 (wz DFL)] ->
    0 <= DOUT < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_dsf) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz BUF) (wz 0) (wz 4) (wz DOUT)
                               a5 a6 a7 (wz Q) s3 s4 s5 (wz BUF) (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_deflate_step) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 s4 s5 (wz BUF) (wz SHB) s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_rd) fc None m (seg_rom psegs)).

Theorem lffb_f17z_proof : lffb_f17z_stmt.
Proof.
  unfold lffb_f17z_stmt, lffb_ret_rd, lffb_ret_dsf, lffb_deflate_step. intros until DFL.
  intros G C24 Q0 Q1 Q2 ZS RO2 RD.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  do 4 zstep. zstep. if_cases KC; zify_cond KC; [exfalso; first [lia | (match goal with H : ?T |- _ => fail 100 T end)]|].
  do 6 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F17p: the loop's read gave NR > 0 bytes: total += NR (s8); d[k mod nd] = Q, its shadow granules zero
    (the flush field's 4-byte and the out field's 8-byte tests); on to deflate_step(&r, BUF, NR, d[k % nd].flush,
    d[k % nd].out), s2 = Q + 8. *)
Definition lffb_f17p_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 BUF TOT NR Q DIN DOUT DFL : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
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
                 ms' = MS (mkR (wz lffb_ret_ds) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz BUF) (wz NR) (wz DFL) (wz DOUT)
                               a5 a6 a7 (wz (Q + 8)) s3 s4 s5 (wz BUF) (wz SHB) (wz (NR + TOT)) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_deflate_step) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 (wz Q) s3 s4 s5 (wz BUF) (wz SHB) (wz TOT) s9 s10
               s11 t3 t4 t5 t6)
          F (wz lffb_ret_rd) fc None m (seg_rom psegs)).

Theorem lffb_f17p_proof : lffb_f17p_stmt.
Proof.
  unfold lffb_f17p_stmt, lffb_ret_rd, lffb_ret_ds, lffb_deflate_step. intros until DFL.
  intros G C24 Q0 Q1 Q2 ZS RO2 RD RDF RNR RT RNT.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. zstep. if_cases KB; zify_cond KB; [exfalso; lia|].
  do 4 zstep. zstep. if_cases KC; zify_cond KC; [exfalso; lia|].
  do 4 zstep. zstep. if_cases KD; zify_cond KD; [exfalso; lia|].
  do 6 zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  apply evt_done. reflexivity.
Qed.

(** Segment F18l: the loop's deflate_step returned 0 (go on): k + 1 (s4); the next read: d[(k + 1) mod nd] = Q, its
    shadow granules zero, on to read(FD0, BUF, d[(k + 1) mod nd].in). *)
Definition lffb_f18l_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD0 BUF K ND Q DIN : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 88) [C8 (wz (F0 + 1072))] ->
    ro_cells psegs m (bv_unsigned s1 + 64) [C8 (wz (2 ^ 64 - 1 - (F0 + 1120))); C8 (wz (F0 + 1120))] ->
    ro_cells psegs m (F0 + 1108) [C4 (wz ND)] ->
    1 <= ND <= 8 ->
    0 <= K < 2 ^ 62 ->
    Q = F0 + 1120 + 24 * ((K + 1) mod ND) ->
    zshR psegs m Q 3 ->
    ro_cells psegs m Q [C8 (wz DIN)] ->
    0 <= DIN < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_rd) sp gp tp t0 t1 t2 s0 s1 (wz FD0) (wz BUF) (wz DIN) a3 a4 a5 a6 a7
                               (wz Q) s3 (wz (K + 1)) (wz 9) (wz BUF) (wz SHB) s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz K) (wz 9) (wz BUF) (wz SHB) s8 (wz FD0)
               s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_ds) fc None m (seg_rom psegs)).

Theorem lffb_f18l_proof : lffb_f18l_stmt.
Proof.
  unfold lffb_f18l_stmt, lffb_ret_ds, lffb_ret_rd, lffb_read. intros until DIN.
  intros G RO1 RO2 RO3 RND RK EQ ZS RDI RD.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (Z.mod_pos_bound (K + 1) ND ltac:(lia)) as RJ.
  zstep. zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 2 zstep. zstep. if_cases KB; zify_cond KB; [exfalso; rewrite (U_inflate_call.ic_zx32_small ND) in KB by lia; rewrite (unsigned_lit ND) in KB by lia; lia|].
  zstep. zstep.
  assert (E0 : mul_div M_REMU (wz (K + 1)) (zx32 (wz ND)) = wz ((K + 1) mod ND)).
  { apply bv_eq. pose proof (U_inflate_call.ic_remu_zx32 (K + 1) ND ltac:(lia) ltac:(lia)) as H0.
    rewrite H0. rewrite (unsigned_lit ((K + 1) mod ND)) by lia. reflexivity. }
  rewrite E0.
  if_cases KC; zify_cond KC; [exfalso; lia|].
  do 3 zstep. rewrite (U_inflate_call.ic_times24 ((K + 1) mod ND)) by lia.
  zstep. zstep.
  if_cases KD; zify_cond KD; [exfalso; lia|].
  zstep. zstep. rewrite ?Z.add_0_r. rewrite <- EQ.
  do 3 zstep. zstep. if_cases KE; zify_cond KE; [exfalso; lia|].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F18e: the loop's deflate_step returned non-zero (stop): s4 = FD1 (slot 80), s2 = &r; on to
    run_end(&r, 0), the cleanup. *)
Definition lffb_f18e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 K G : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz FD1)] ->
    G <> 0 ->
    - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 0) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 (wz FD1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz K) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_ds) fc None m (seg_rom psegs)).

Theorem lffb_f18e_proof : lffb_f18e_stmt.
Proof.
  unfold lffb_f18e_stmt, lffb_ret_ds, lffb_ret_re, lffb_run_end. intros until G. intros GE C24 C80 GNZ GB.
  unfold lffb_geom in GE. destruct GE as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep.
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19s: the closing deflate_step returned 0: s2 = &r; on to stream_done(&r, total). *)
Definition lffb_f19s_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 TOT : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_sd) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz TOT) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 (wz TOT) s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_stream_done) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 (wz TOT) s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_dsf) fc None m (seg_rom psegs)).

Theorem lffb_f19s_proof : lffb_f19s_stmt.
Proof.
  unfold lffb_f19s_stmt, lffb_ret_dsf, lffb_ret_sd, lffb_stream_done. intros until TOT. intros G C24.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [|exfalso; lia].
  do 4 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F19e: the closing deflate_step returned non-zero (stop): on to run_end(&r, 0), the cleanup. *)
Definition lffb_f19e_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 G : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz FD1)] ->
    G <> 0 ->
    - 2 ^ 31 <= G < 2 ^ 31 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 0) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 (wz FD1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz G) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_dsf) fc None m (seg_rom psegs)).

Theorem lffb_f19e_proof : lffb_f19e_stmt.
Proof.
  unfold lffb_f19e_stmt, lffb_ret_dsf, lffb_ret_re, lffb_run_end. intros until G. intros GE C24 C80 RG RG2.
  unfold lffb_geom in GE. destruct GE as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F20: stream_done returned, and the expected-bytes buffer is used up (e_off = e_have, F0 + 992 / + 1000):
    the EOF check, s4 = FD1 (slot 80), on to read(FD1, EBUF, 65536). *)
Definition lffb_f20_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 FD1 EBUF EH : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    ro_cells psegs m (bv_unsigned s1 + 80) [C8 (wz FD1)] ->
    ro_cells psegs m (F0 + 984) [C8 (wz EBUF); C8 (wz EH); C8 (wz EH)] ->
    0 <= EBUF < 2 ^ 64 ->
    0 <= EH < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_rd2) sp gp tp t0 t1 t2 s0 s1 (wz FD1) (wz EBUF) (wz 65536) a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 (wz FD1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_read) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_sd) fc None m (seg_rom psegs)).

Theorem lffb_f20_proof : lffb_f20_stmt.
Proof.
  unfold lffb_f20_stmt, lffb_ret_sd, lffb_ret_rd2, lffb_read. intros until EH. intros G C24 C80 CE RE RH.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  do 4 zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F21: the EOF check's read returned NR <= 0 (no expected byte left over): s2 = &r; on to run_end(&r, 1). *)
Definition lffb_f21_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 NR : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (bv_unsigned s1 + 24) [C8 (wz (F0 + 688))] ->
    - 2 ^ 63 <= NR <= 0 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_re) sp gp tp t0 t1 t2 s0 s1 (wz (F0 + 688)) (wz 1) a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_run_end) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz NR) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_rd2) fc None m (seg_rom psegs)).

Theorem lffb_f21_proof : lffb_f21_stmt.
Proof.
  unfold lffb_f21_stmt, lffb_ret_rd2, lffb_ret_re, lffb_run_end. intros until NR. intros G C24 RN.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  do 5 zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The cleanup (F22 - F25): run_end returned, then free(BUF), free(EBUF), close(FD0), close(FD1); ext_f25r is
    the exit after it. *)
Definition lffb_f22_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (BUF : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_fb) sp gp tp t0 t1 t2 s0 s1 (wz BUF) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 (wz BUF) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz BUF) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_re) fc None m (seg_rom psegs)).

Theorem lffb_f22_proof : lffb_f22_stmt.
Proof.
  unfold lffb_f22_stmt, lffb_ret_re, lffb_ret_fb, lffb_free. intros until BUF.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffb_f23_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 EBUF : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    ro_cells psegs m (F0 + 984) [C8 (wz EBUF)] -> 0 <= EBUF < 2 ^ 64 ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_fe) sp gp tp t0 t1 t2 s0 s1 (wz EBUF) a1 a2 a3 a4 a5 a6 a7
                               (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_free) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (F0 + 688)) s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_fb) fc None m (seg_rom psegs)).

Theorem lffb_f23_proof : lffb_f23_stmt.
Proof.
  unfold lffb_f23_stmt, lffb_ret_fb, lffb_ret_fe, lffb_free. intros until EBUF. intros G CE RE.
  unfold lffb_geom in G. destruct G as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffb_f24_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD0 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_c0) sp gp tp t0 t1 t2 s0 s1 (wz FD0) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 s4 s5 s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 (wz FD0) s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_fe) fc None m (seg_rom psegs)).

Theorem lffb_f24_proof : lffb_f24_stmt.
Proof.
  unfold lffb_f24_stmt, lffb_ret_fe, lffb_ret_c0, lffb_close. intros until FD0.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

Definition lffb_f25_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (FD1 : Z),
    evt psegs (fun ms' =>
                 ms' = MS (mkR (wz lffb_ret_c1) sp gp tp t0 t1 t2 s0 s1 (wz FD1) a1 a2 a3 a4 a5 a6 a7
                               s2 s3 (wz FD1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (wz lffb_close) fc None m (seg_rom psegs))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz FD1) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz lffb_ret_c0) fc None m (seg_rom psegs)).

Theorem lffb_f25_proof : lffb_f25_stmt.
Proof.
  unfold lffb_f25_stmt, lffb_ret_c0, lffb_ret_c1, lffb_close. intros until FD1.
  do 2 zstep.
  apply evt_done. reflexivity.
Qed.

(** Segment F25r (this build's extra cut): the cleanup's close(FD1) returned (+ 0x1054): the run record's shadow
    := -8 again, then the struct stat's, the exit, up to the release call. *)
Definition lffb_ext_f25r_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (jk2 jk3 jk4 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    rw_cells psegs m (shad F0 + 86) [CB 40 jk4] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffb_fb 16)]
                 /\ rw_cells psegs m' (shad F0 + 86) [CB 40 (lffb_fb 40)]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 66, shad F0 + 82); (shad F0 + 86, shad F0 + 126); (shad F0 + 134, shad F0 + 188);
                           (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_ret_c1) fc None m (seg_rom psegs)).

Theorem lffb_ext_f25r_proof : lffb_ext_f25r_stmt.
Proof.
  unfold lffb_ext_f25r_stmt, lffb_ret_c1.
  intros until F0. intros GE J3 J4 J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82); (shad F0 + 86, shad F0 + 126); (shad F0 + 134, shad F0 + 188);
                          (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  lffb_poison 86 40%nat J4. zstep.
  lffb_poison 66 16%nat J3. zstep.
  lffb_tail.
  lffb_fin1.
Qed.

(** Segment F26: a close returned at + 0xfec (FD1 after a failed second fstat check, or FD0 alone after the second
    open failed): the struct stat's shadow := -8 again, the exit, up to the release call. *)
Definition lffb_f26_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 FKw t3 t4 t5 t6 x0 : word)
         (jk2 jk3 : list byte) (F : bvmap 5 word) (fc : bv 32) (m : mem) (F0 : Z),
    lffb_geom (bv_unsigned s1) F0 ->
    rw_cells psegs m (shad F0 + 66) [CB 16 jk3] ->
    rw_cells psegs m (shad F0 + 134) [CB 54 jk2] ->
    rw_cells psegs m F0 [C8 x0] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ms' = MS (mkR (wz (if bv_unsigned FKw =? 0 then lffb_ret_rel2 else lffb_ret_rel1)) sp gp tp t0 t1 t2 s0 s1
                               (if bv_unsigned FKw =? 0 then wz (shad F0) else FKw)
                               (wz (if bv_unsigned FKw =? 0 then 196 else 1568)) a2 a3 a4 a5 a6 a7
                               s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0) t3 t4 t5 t6)
                          F (wz (if bv_unsigned FKw =? 0 then lffb_real_free else lffb_fake_free)) fc None m' (seg_rom psegs)
                 /\ rw_cells psegs m' (shad F0 + 66) [CB 16 (lffb_fb 16)]
                 /\ rw_cells psegs m' (shad F0 + 134) [CB 54 (lffb_fb 54)]
                 /\ rw_cells psegs m' F0 [C8 (wz 1172321806)]
                 /\ munch [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad F0)) s4 s5 s6 s7 s8 s9 FKw (wz F0)
               t3 t4 t5 t6)
          F (wz lffb_ret_cl) fc None m (seg_rom psegs)).

Theorem lffb_f26_proof : lffb_f26_stmt.
Proof.
  unfold lffb_f26_stmt, lffb_ret_cl.
  intros until F0. intros GE J3 J2 X0 MI.
  pose proof GE as GX. unfold lffb_geom in GX. destruct GX as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  pose proof (munch_refl [(shad F0 + 66, shad F0 + 82); (shad F0 + 134, shad F0 + 188); (F0, F0 + 8)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  zstep.
  lffb_poison 66 16%nat J3. zstep.
  lffb_tail.
  lffb_fin1.
Qed.

(** ** The returns after the frame's release *)

(** Extra cut: the fake-stack release (__asan_stack_free_5) returned (+ 0xc1c): the epilogue returns 0 (restores
    the 13 saved registers from the 256-byte save area at SP0 = s0 - 256). *)
Definition lffb_ext_fx1_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 : Z),
    stk psegs m lo SP0 -> lo <= SP0 -> SP0 + 256 <= 2 ^ 64 ->
    rw_cells psegs m SP0 ([CB 152 jk] ++ lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (SP0 + 256)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x
                               s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (SP0 + 256))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (SP0 + 256)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_rel1) fc None m (seg_rom psegs)).

(** Extra cut: the real-stack release (__asan_set_shadow_00) returned (+ 0xc2c): the epilogue returns 0. *)
Definition lffb_ext_fx2_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x : word) (jk : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo SP0 : Z),
    stk psegs m lo SP0 -> lo <= SP0 -> SP0 + 256 <= 2 ^ 64 ->
    rw_cells psegs m SP0 ([CB 152 jk] ++ lfb_saved rax s0x s1x s2x s3x s4x s5x s6x s7x s8x s9x s10x s11x) ->
    mem_inv psegs m ->
    evt psegs (fun ms' =>
                 ms' = MS (mkR rax (wz (SP0 + 256)) gp tp t0 t1 t2 s0x s1x (wz 0) a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x
                               s6x s7x s8x s9x s10x s11x t3 t4 t5 t6)
                          F (ret_pc rax) fc None m (seg_rom psegs)
                 /\ stk psegs m lo (SP0 + 256))
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (SP0 + 256)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               t3 t4 t5 t6)
          F (wz lffb_ret_rel2) fc None m (seg_rom psegs)).

Theorem lffb_ext_fx1_proof : lffb_ext_fx1_stmt.
Proof.
  unfold lffb_ext_fx1_stmt, lffb_ret_rel1, lfb_saved. intros until SP0. intros ST LO SP2 FR MI. cbn [app] in FR.
  do 3 zstep. do 13 zstep. do 2 zstep.
  release_frame FR ST (SP0 + 256).
  apply evt_done. split; [reflexivity | exact ST].
Qed.

Theorem lffb_ext_fx2_proof : lffb_ext_fx2_stmt.
Proof.
  unfold lffb_ext_fx2_stmt, lffb_ret_rel2, lfb_saved. intros until SP0. intros ST LO SP2 FR MI. cbn [app] in FR.
  do 2 zstep. do 13 zstep. do 2 zstep.
  release_frame FR ST (SP0 + 256).
  apply evt_done. split; [reflexivity | exact ST].
Qed.
