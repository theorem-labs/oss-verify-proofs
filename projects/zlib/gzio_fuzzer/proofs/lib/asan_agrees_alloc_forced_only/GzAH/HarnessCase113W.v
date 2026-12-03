(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase113W — the machine stretches of the switch's case 11/3, gzprintf(file, "%s", cell), on
    gzio_fuzzer's PATCHED ASan harness

    Plain evt lemmas, no runtime state, from 0x86714 (GzAH/HarnessCase11W's [c11_sel_st], the selector 3).  From the
    VLA to the NUL the code is case 1's (GzAH/HarnessCase1W) at other addresses, the same registers.  g14a keeps the
    handle in the frame's cell at sp1 + 80 (hframe's [j2]) while s10 holds the cell's data, and after gzprintf jumps
    into case 8's tail (`j 0x86cb4`: the unpoison and the join):
    - [c113_dec_0] / [c113_dec_e]: the cell's size [S], 8 with no byte left, else the next byte's low nibble plus 1
      (its inline shadow check first), in s9, to 0x870d4.
    - [c113_spill]: at 0x870d4, `sd s10,80(s1)`: the handle into the frame's cell at sp1 + 80.
    - [c113_vla], [c113_store_memset], [c113_memcpy]: case 1's [c1_vla], [c1_store_memset], [c1_memcpy].
    - [c113_nul_call]: the cell's last byte := 0 (its inline shadow check), then gzprintf(file, "%s", V + 32) with
      the handle from sp1 + 80.
    - [c113_ret_printf]: after gzprintf, `j 0x86cb4` (case 8's tail), __asan_allocas_unpoison(V, sp1 - 96).
    - [c113_ret_unpoison]: after the unpoison (case 8's return address 0x86cc0), sp := sp1 - 96, the join. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessDefsP HarnessWalkS HarnessVlaK HarnessCase3W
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

(** The return addresses of the sub-operation's five calls (the unpoison is case 8's call, at 0x86cbc). *)
Definition C113_RA1 : Z := 0x8712c.   (* after __asan_alloca_poison *)
Definition C113_RA2 : Z := 0x87140.   (* after __asan_memset *)
Definition C113_RA3 : Z := 0x8715c.   (* after __asan_memcpy *)
Definition C113_RA4 : Z := 0x8718c.   (* after gzprintf *)
Definition C113_RA5 : Z := 0x86cc0.   (* after __asan_allocas_unpoison (case 8's tail) *)

(** The state at [pc], where the two size paths meet (0x870d4, before the handle's store) or just after that store
    (0x870d8): s9 the cell's size [S], s2 the input left, s7 its address, s3 the frame's shadow, the handle [hd] in
    s10. *)
Definition c113_at_st (pc : Z) (sp1 usp f k dp' rlen S : Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') s8 (wz S) hd (wz 2147450880)
          t3 t4 t5 t6) F (wz pc) fc None m (seg_rom asegs).

Definition c113_mid_st := c113_at_st 0x870d8.

(** No byte left after the selector: `beqz s2` to `li s9,8`. *)
Lemma c113_dec_0 : forall (sp1 usp f k dp e : Z)
    (hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 3 ->
  evt asegs (eq (c113_at_st 0x870d4 sp1 usp f k (dp + 2) 0 8 hd ra gp tp t0 t1 t2 (wz 3) (wz 3) a2 a3 a4 a5 a6 a7 s5
                   (wz dp) t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m))
    (c11_sel_st sp1 usp f k dp 0 e hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM. unfold c11_sel_st, c113_at_st. rewrite HM.
  zstep. if_true. zs1. zstep. if_false. zs1. zstep. if_false. zstep. if_true. zs1.
  apply evt_done. reflexivity.
Qed.

(** A byte [e2] at [dp + 2]: its inline shadow check, then s9 := (e2 & 15) + 1, s2 := the input left. *)
Lemma c113_dec_e : forall (lo usp sp1 f dp k b e e2 : Z) (d2 : list Z) (bsh : byte)
    (hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 3 -> 0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e :: e2 :: d2) <= lo -> 0x7fff7f800000 <= lo ->
  lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at asegs m (shad (dp + 2)) [bsh] -> sh_ok bsh (dp + 2) ->
  evt asegs (fun ms => exists a0' a1' : word,
      ms = c113_at_st 0x870d4 sp1 usp f k (dp + 3) (zlen d2) (Z.land e2 15 + 1) hd ra gp tp t0 t1 t2 a0' a1' a2 a3 a4
             a5 a6 a7 (wz (zlen (b :: e :: e2 :: d2))) (wz dp) t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m)
    (c11_sel_st sp1 usp f k dp (zlen (e2 :: d2)) e hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7
       (wz (zlen (b :: e :: e2 :: d2))) s9 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold c11_sel_st, c113_at_st. rewrite HM.
  assert (ZL : zlen (b :: e :: e2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e2 :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E3 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells asegs m ((dp + 2) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells asegs m (dp + 2) [C1 (Z_to_bv 8 e2)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB : bv_unsigned (Z_to_bv 8 e2) = e2) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 2) 7 = (dp + 2) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB8.
  rewrite ZL1.
  zstep. if_true. zs1. zstep. if_false. zs1. zstep. if_false. zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; rewrite ?EB; zstep; zstep; zstep.
  all: replace (zlen (b :: e :: e2 :: d2) + -3) with (zlen d2) by lia.
  all: apply evt_done; do 2 eexists; reflexivity.
Qed.

(** Where the size paths meet: `sd s10,80(s1)`, the handle into the frame's cell at sp1 + 80. *)
Lemma c113_spill : forall (sp1 usp f k dp' rlen S : Z) (hd : word) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m0 : mem,
      ms = c113_mid_st sp1 usp f k dp' rlen S hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m0
      /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0 /\ hframe m0 sp1 f j0 j1 (le8 hd))
    (c113_at_st 0x870d4 sp1 usp f k dp' rlen S hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH.
  unfold hframe in HF. unfold c113_mid_st, c113_at_st.
  pose proof (munch_refl [(sp1 + 80, sp1 + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  lstep.
  pose proof (hspill_frame _ sp1 f hd j0 j1 HF) as (HF0 & _).
  apply evt_done. eexists. split; [reflexivity |]. split; [exact MU |]. split; [exact WM |]. split; [exact MI | exact HF0].
Qed.

(** The VLA from 0x870d8 (case 1's [c1_vla]). *)
Lemma c113_vla : forall (sp1 usp lo f k dp' rlen S : Z)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 ->
  stk asegs m lo (sp1 - 96) -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz C113_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1)
             (wz (sp1 - 128 - vla_R S)) (wz S) a2 a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k)
             (wz (sp1 - 160 - vla_R S)) (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz S) (wz (sp1 - 128 - vla_R S))
             (wz 2147450880) t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 - 4192)
      /\ rw_cells asegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c113_mid_st sp1 usp f k dp' rlen S hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HS ST MI.
  unfold c113_mid_st, c113_at_st, entry_st, C113_RA1, e_apoison.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 - 4192, sp1 - 96)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (RB : vla_R S = 32) by (unfold vla_R; Z.div_mod_to_equations; lia).
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  replace (sp1 - 96 + -4096) with (sp1 + -4192) in FR, ST by lia.
  do 12 zs1.
  match goal with |- context [Z.land ?x 240] => change (Z.land x 240) with (c1_sz_expr S) end.
  rewrite (c1_sz_eq S HS), RB.
  rewrite ?(land_m64 (sp1 - 96 + - (32 + 64))). rewrite (Z.mod_small (sp1 - 96 + - (32 + 64))) by lia.
  rewrite (land_m32 (sp1 - 96 + - (32 + 64))) by lia.
  replace (32 * ((sp1 - 96 + - (32 + 64)) / 32)) with (sp1 - 160 - 32) by (Z.div_mod_to_equations; lia).
  zs1. zs1. lstep. zstep. ifF_s.
  do 5 zs1.
  replace (sp1 - 160 - 32 + 32) with (sp1 - 128 - 32) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact FR].
Qed.

(** After __asan_alloca_poison: the last-VLA cell := the base [V], then __asan_memset(V + 32, 0, S). *)
Lemma c113_store_memset : forall (sp1 usp f V A vb S : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 128) [C8 (wz vb)] -> mem_inv asegs m ->
  0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C113_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6 a7
             s2 s3 s4 (wz V) s6 s7 (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f j0 j1 j2)
    (MS (mkR (wz C113_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz V) s6 s7
             (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6) F (wz C113_RA1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C113_RA1, C113_RA2, e_asan_memset.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After the memset: s5 := S - 1, then __asan_memcpy(V + 32, input, len), [rlen] in s2. *)
Lemma c113_memcpy : forall (sp1 usp V A S rlen dp' : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 16 -> 0 <= rlen < 2 ^ 31 ->
  evt asegs (eq (entry_st (wz C113_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz dp')
                   (wz (if S <=? rlen then S - 1 else rlen)) a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz (S - 1)) s6 (wz dp')
                   (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6 F fc e_asan_memcpy m))
    (MS (mkR (wz C113_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4 s5 s6
             (wz dp') (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6) F (wz C113_RA2) fc None m (seg_rom asegs)).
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

(** After the memcpy: the cell's last byte [A + S - 1] := 0 (its inline shadow check, the shadow base in s11), then
    gzprintf(file, "%s", A) with the handle back from the frame's cell at sp1 + 80 (also into s10, `mv s10,a0`). *)
Lemma c113_nul_call : forall (sp1 usp f V A S : Z) (hd : word) (j0 j1 j2 : list byte) (bsh bz : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 80) [C8 hd] -> mem_inv asegs m -> 0 <= sp1 ->
  sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 -> 0x7fff7f800000 <= A -> A + S <= sp1 ->
  bytes_at asegs m (shad (A + S - 1)) [bsh] -> sh_ok bsh (A + S - 1) ->
  rw_cells asegs m (A + S - 1) [C1 bz] ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C113_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz FMT_S_A) (wz A) a3 a4 a5 a6 a7
             s2 s3 s4 (wz (S - 1)) s6 s7 (wz (sp1 - 96)) (wz S) hd (wz 2147450880) t3 t4 t5 t6 F fc HW_GZPRINTF m'
      /\ munch [(A + S - 1, A + S)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (A + S - 1) [C1 (Z_to_bv 8 0)] /\ hframe m' sp1 f j0 j1 j2)
    (MS (mkR (wz C113_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (S - 1)) s6
             s7 (wz (sp1 - 96)) (wz S) (wz A) (wz 2147450880) t3 t4 t5 t6) F (wz C113_RA3) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF H80 MI S0 SPH HS AL AH SHB0 SHOK BZ.
  unfold hframe in HF |- *. unfold entry_st, C113_RA3, C113_RA4, HW_GZPRINTF, FMT_S_A.
  pose proof (munch_refl [(A + S - 1, A + S)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (E3 : (A + S - 1) ≫ 3 = (A + S - 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells asegs m ((A + S - 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (A + S - 1) 7 = (A + S - 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (A + S - 1) 8 ltac:(lia)) as RB8.
  zs1. replace (S - 1 + A) with (A + S - 1) by lia.
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: lstep; zs1; zs1; zstep; zstep; zstep; zstep.
  all: apply evt_done; refine (ex_intro _ _ (conj eq_refl (conj MU (conj WM (conj MI (conj BZ HF)))))).
Qed.

(** After gzprintf: `j 0x86cb4` into case 8's tail, then __asan_allocas_unpoison(V, sp1 - 96), the base back from the
    cell at sp1 + 128. *)
Lemma c113_ret_printf : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (eq (entry_st (wz C113_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C113_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C113_RA4) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C113_RA4, C113_RA5, e_aunpoison.
  zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96, then `j 0x86ef4`, the join (the handle in s10, s2 kept). *)
Lemma c113_ret_unpoison : forall (sp1 usp f V : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs
    (eq (MS (mkR (wz C113_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                 s5 s6 s7 (wz (sp1 - 96)) s9 hd s11 t3 t4 t5 t6)
            F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR (wz C113_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 hd s11 t3 t4 t5 t6) F (wz C113_RA5) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF S0 SPH.
  unfold hframe in HF. unfold C113_RA5, loopP_join.
  zstep. zstep. apply evt_done. reflexivity.
Qed.
