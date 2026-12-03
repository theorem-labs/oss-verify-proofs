(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessCase113W — the machine stretches of the switch's case 11/3, gzprintf(file, "%s", cell), on
    gzio_fuzzer's PATCHED ASan+UBSan harness (the both image)

    Plain evt lemmas, no runtime state, from 0x86994 (GzBH/HarnessCase11W's [c11_sel_st], the selector 3).  From the
    VLA to the NUL the code is case 1's (GzBH/HarnessCase1W) at other addresses and with other registers: s11 the
    cell's size [S], s9 the saved sp, s5 the VLA's base (then S - 1), s10 its data; s2 (the fake frame's shadow),
    s4, s7 are not written; the handle and the shadow base are read from the frame.
    - [c113_dec_0] / [c113_dec_e]: the cell's size [S], 8 with no byte left, else the next byte's low nibble plus 1
      (the UBSan pointer check on its address WALKED and not taken, its inline shadow check), in s11, to 0x873c4.
    - [c113_vla], [c113_store_memset], [c113_memcpy]: case 1's [c1_vla], [c1_store_memset], [c1_memcpy].
    - [c113_nul_call]: the UBSan pointer check on [A + (S - 1)] (walked), the cell's last byte := 0 (its inline
      shadow check), the format's address formats + 12 with its UBSan check (closed, walked), then
      gzprintf(file, "%s", V + 32) with the handle from the frame.
    - [c113_ret_printf]: after gzprintf, __asan_allocas_unpoison(V, sp1 - 96).
    - [c113_ret_unpoison]: after the unpoison, sp := sp1 - 96, the join. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessProP HarnessDefsP HarnessWalkS HarnessVlaK HarnessCase3W
  HarnessCase1W HarnessCase11W.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The return addresses of the sub-operation's five calls. *)
Definition C113_RA1 : Z := 0x87418.   (* after __asan_alloca_poison *)
Definition C113_RA2 : Z := 0x8742c.   (* after __asan_memset *)
Definition C113_RA3 : Z := 0x87448.   (* after __asan_memcpy *)
Definition C113_RA4 : Z := 0x87488.   (* after gzprintf *)
Definition C113_RA5 : Z := 0x871ec.   (* after __asan_allocas_unpoison (case 19's shared tail) *)

(** The state at 0x873c4, where the two size paths meet: s11 the cell's size [S], s3 the input left, s8 its address;
    s2 is the fake frame's shadow, s5 / s6 / s9 / s10 leftovers (s9 the saved sp, s5 the base, s10 the data next). *)
Definition c113_mid_st (sp1 usp f k dp' rlen S : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s10 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz dp') s9 s10 (wz S)
          t3 t4 t5 t6) F (wz 0x873c4) fc None m (seg_rom bsegs).

(** No byte left after the selector: `beqz s3` to `li s11,8`. *)
Lemma c113_dec_0 : forall (sp1 usp f k dp e : Z)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 3 ->
  evt bsegs (eq (c113_mid_st sp1 usp f k (dp + 2) 0 8 ra gp tp t0 t1 t2 (wz 3) (wz 3) a2 (wz 2147450880) a4 a5 a6 a7
                   s5 s6 (wz dp) s10 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m))
    (c11_sel_st sp1 usp f k dp 0 e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM. unfold c11_sel_st, c113_mid_st. rewrite HM.
  zstep. if_true. zs1. zstep. if_false. zs1. zstep. if_false. zstep. if_true. zs1.
  apply evt_done. reflexivity.
Qed.

(** A byte [e2] at [dp + 2]: the UBSan pointer check on [dp + 2] (walked, not taken), its inline shadow check, then
    s11 := (e2 & 15) + 1. *)
Lemma c113_dec_e : forall (lo usp sp1 f dp k b e e2 : Z) (d2 : list Z) (bsh : byte)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 3 -> 0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e :: e2 :: d2) <= lo -> 0x7fff7f800000 <= lo ->
  lo < 2 ^ 47 ->
  bytes_at bsegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at bsegs m (shad (dp + 2)) [bsh] -> sh_ok bsh (dp + 2) ->
  evt bsegs (fun ms => exists a0' a1' : word,
      ms = c113_mid_st sp1 usp f k (dp + 3) (zlen d2) (Z.land e2 15 + 1) ra gp tp t0 t1 t2 a0' a1' a2 (wz 2147450880)
             a4 a5 a6 a7 (wz (zlen (b :: e :: e2 :: d2))) s6 (wz dp) s10 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m)
    (c11_sel_st sp1 usp f k dp (zlen (e2 :: d2)) e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7
       (wz (zlen (b :: e :: e2 :: d2))) s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold c11_sel_st, c113_mid_st. rewrite HM.
  assert (ZL : zlen (b :: e :: e2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e2 :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E3 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m ((dp + 2) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells bsegs m (dp + 2) [C1 (Z_to_bv 8 e2)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB : bv_unsigned (Z_to_bv 8 e2) = e2) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 2) 7 = (dp + 2) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB8.
  rewrite ZL1.
  zstep. if_true. zs1. zstep. if_false. zs1. zstep. if_false. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; beq s8,a0,877f8`: dp + 2 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; rewrite ?EB; zstep; zstep; zstep.
  all: replace (zlen (b :: e :: e2 :: d2) + -3) with (zlen d2) by lia.
  all: apply evt_done; do 2 eexists; reflexivity.
Qed.

(** The VLA from 0x873c4 (case 1's [c1_vla]; s9 := sp1 - 96, s5 := the base, s10 := the data). *)
Lemma c113_vla : forall (sp1 usp lo f k dp' rlen S : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s10 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 ->
  stk bsegs m lo (sp1 - 96) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz C113_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1)
             (wz (sp1 - 128 - vla_R S)) (wz S) a2 a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k)
             (wz (sp1 - 160 - vla_R S)) s6 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz (sp1 - 128 - vla_R S)) (wz S)
             t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp1 - 4192)
      /\ rw_cells bsegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c113_mid_st sp1 usp f k dp' rlen S ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s10 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HS ST MI.
  unfold c113_mid_st, entry_st, C113_RA1, e_apoison.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 - 4192, sp1 - 96)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (RB : vla_R S = 32) by (unfold vla_R; Z.div_mod_to_equations; lia).
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  replace (sp1 - 96 + -4096) with (sp1 + -4192) in FR, ST by lia.
  do 12 zs1.
  rewrite ?land_w64.
  match goal with |- context [Z.land ?x 240] => change (Z.land x 240) with (c1_sz_expr S) end.
  rewrite (c1_sz_eq S HS), RB.
  rewrite (Z.mod_small (sp1 + -96 + - (32 + 64))) by lia.
  rewrite (land_m32 (sp1 + -96 + - (32 + 64))) by lia.
  replace (32 * ((sp1 + -96 + - (32 + 64)) / 32)) with (sp1 - 160 - 32) by (Z.div_mod_to_equations; lia).
  zs1. zs1. lstep. zstep. ifF_s.
  do 5 zs1.
  replace (sp1 - 160 - 32 + 32) with (sp1 - 128 - 32) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact FR].
Qed.

(** After __asan_alloca_poison: the last-VLA cell := the base [V], then __asan_memset(V + 32, 0, S). *)
Lemma c113_store_memset : forall (sp1 usp f V A vb S : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] -> mem_inv bsegs m ->
  0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz C113_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6 a7
             s2 s3 s4 (wz V) s6 s7 s8 (wz (sp1 - 96)) (wz A) (wz S) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f hd w8 j0 j16 j1)
    (MS (mkR (wz C113_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz V) s6 s7 s8
             (wz (sp1 - 96)) (wz A) (wz S) t3 t4 t5 t6) F (wz C113_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C113_RA1, C113_RA2, e_asan_memset.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After the memset: s5 := S - 1, then __asan_memcpy(V + 32, input, len). *)
Lemma c113_memcpy : forall (sp1 usp V A S rlen dp' : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 16 -> 0 <= rlen < 2 ^ 31 ->
  evt bsegs (eq (entry_st (wz C113_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz dp')
                   (wz (if S <=? rlen then S - 1 else rlen)) a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz (S - 1)) s6 s7 (wz dp')
                   s9 (wz A) (wz S) t3 t4 t5 t6 F fc e_asan_memcpy m))
    (MS (mkR (wz C113_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4 s5 s6 s7
             (wz dp') s9 (wz A) (wz S) t3 t4 t5 t6) F (wz C113_RA2) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HS HR.
  unfold entry_st, C113_RA2, C113_RA3, e_asan_memcpy.
  zs1. zs1. zstep.
  destruct (Z.leb_spec S rlen) as [L|L].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    zs1. zs1. zs1. zs1. apply evt_done. replace (S + -1) with (S - 1) by lia. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
    zs1. zs1. zs1. apply evt_done. replace (S + -1) with (S - 1) by lia. reflexivity.
Qed.

(** After the memcpy: the UBSan pointer check on the cell's last byte [A + (S - 1)] (`not a0,s10; ld a2,80(s1);
    bltu a0,s5` to the trap: not taken), that byte := 0 (its inline shadow check), the format's address
    formats + 12 (its UBSan check `bltu a1,a2`: closed), then gzprintf(file, "%s", A) with the handle from the
    frame. *)
Lemma c113_nul_call : forall (sp1 usp f V A S : Z) (hd w8 : word) (j0 j16 j1 : list byte) (bsh bz : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  1 <= S <= 16 -> 0x7fff7f800000 <= A -> A + S <= sp1 ->
  bytes_at bsegs m (shad (A + S - 1)) [bsh] -> sh_ok bsh (A + S - 1) ->
  rw_cells bsegs m (A + S - 1) [C1 bz] ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz C113_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_S_A) (wz A) a3 a4 a5 a6 a7
             s2 s3 s4 (wz (S - 1)) s6 s7 s8 (wz (sp1 - 96)) (wz A) (wz S) t3 t4 t5 t6 F fc HW_GZPRINTF m'
      /\ munch [(A + S - 1, A + S)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (A + S - 1) [C1 (Z_to_bv 8 0)] /\ hframe m' sp1 f hd w8 j0 j16 j1)
    (MS (mkR (wz C113_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (S - 1)) s6
             s7 s8 (wz (sp1 - 96)) (wz A) (wz S) t3 t4 t5 t6) F (wz C113_RA3) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF MI S0 SPH HS AL AH SHB0 SHOK BZ.
  unfold hframe in HF |- *. unfold entry_st, C113_RA3, C113_RA4, HW_GZPRINTF, FMT_S_A.
  pose proof (munch_refl [(A + S - 1, A + S)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (E3 : (A + S - 1) ≫ 3 = (A + S - 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m ((A + S - 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (A + S - 1) 7 = (A + S - 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (A + S - 1) 8 ltac:(lia)) as RB8.
  assert (EX : Z.lxor A 18446744073709551615 = 18446744073709551615 - A) by (apply lxor_ones64; lia).
  (* `not a0,s10; ld a2,80(s1); bltu a0,s5,877f8`: ~A is not below S - 1 *)
  zstep. lstep. zstep. rewrite EX. ifF_s.
  zs1. replace (A + (S - 1)) with (A + S - 1) by lia.
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  (* `auipc a1; add a2,a1,-1072; add a1,a2,12; sb zero,0(a0); bltu a1,a2,877f8; ld a0,72(s1); mv a2,s10; jal` *)
  all: zs1; zs1; zs1; lstep; zstep; if_false; lstep; zstep; zstep.
  all: apply evt_done; refine (ex_intro _ _ (conj eq_refl (conj MU (conj WM (conj MI (conj BZ HF)))))).
Qed.

(** After gzprintf (`j 0x871e0`, case 19's tail): __asan_allocas_unpoison(V, sp1 - 96), the base back from the
    cell at sp1 + 128. *)
Lemma c113_ret_printf : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (eq (entry_st (wz C113_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C113_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C113_RA4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C113_RA4, C113_RA5, e_aunpoison.
  zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96 (from s9), then the join (`j 0x874a8`); no frame cell is read on the both
    image. *)
Lemma c113_ret_unpoison : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs
    (eq (MS (mkR (wz C113_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                 s5 s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6)
            F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR (wz C113_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C113_RA5) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros S0 SPH.
  unfold C113_RA5, loopP_join.
  zstep. zstep. apply evt_done. reflexivity.
Qed.
