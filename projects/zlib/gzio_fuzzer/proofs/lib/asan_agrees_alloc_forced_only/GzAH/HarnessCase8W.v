(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase8W — the machine stretches of the switch's case 8, gzgets(file, cell, sz), on gzio_fuzzer's
    PATCHED ASan harness

    Plain evt lemmas, no runtime state, from the case's target (0x869e8).  The code is case 3's (GzAH/HarnessCase3W)
    at other addresses, the same registers (s8 keeps the harness's sp, s5 the VLA's data), and no exit branch; the
    handle kept in the frame's cell at sp1 + 80 while s10 holds the VLA's base:
    - [c8_spill]: `sd s10,80(s1)`, the handle into the frame's cell at sp1 + 80.
    - [c8_dec_0] / [c8_dec_e]: the size [sz], 8 with no byte left (`beqz s2`), else the input's next byte (its inline
      shadow check first, the slow path for a partial granule); s9 := sz, to 0x86c44.
    - [c8_vla]: the VLA from 0x86c44, as case 3's: the cell's size [S = sz + 1], one probe store at sp1 - 4192,
      sp := the VLA's base [V = sp1 - 160 - vla_R S], s5 := its data [V + 32], the call
      __asan_alloca_poison(V + 32, S).
    - [c8_store_call]: after the poison, `sd s10,128(s1)` (the frame's last-VLA cell := V), the handle back from
      sp1 + 80 into s10, gzgets(file, V + 32, sz).
    - [c8_ret_gets]: after gzgets (its result dropped), __asan_allocas_unpoison(V, sp1 - 96).
    - [c8_ret_unpoison]: after the unpoison, sp := sp1 - 96 and the join (`j 0x86ef4`). *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessDefsP HarnessWalkS HarnessVlaK HarnessCase3W.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The return addresses of the case's three calls. *)
Definition C8_RA1 : Z := 0x86c9c.   (* after __asan_alloca_poison *)
Definition C8_RA2 : Z := 0x86cb4.   (* after gzgets *)
Definition C8_RA3 : Z := 0x86cc0.   (* after __asan_allocas_unpoison *)
Definition HW_GZGETS : Z := 0xa48c4.   (* gzgets *)

(** The case's target: `sd s10,80(s1)`, the handle into the frame's cell at sp1 + 80. *)
Lemma c8_spill : forall (sp1 usp f dp k b : Z) (d' : list Z) (hd : word) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m0 : mem,
      ms = byte_case_st 0x869ec sp1 usp f dp k b d' hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m0
      /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0 /\ hframe m0 sp1 f j0 j1 (le8 hd))
    (byte_case_st 0x869e8 sp1 usp f dp k b d' hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH.
  unfold hframe in HF. unfold byte_case_st, case_st.
  pose proof (munch_refl [(sp1 + 80, sp1 + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  lstep.
  pose proof (hspill_frame _ sp1 f hd j0 j1 HF) as (HF0 & _).
  apply evt_done. eexists. split; [reflexivity |]. split; [exact MU |]. split; [exact WM |]. split; [exact MI | exact HF0].
Qed.

(** The state at 0x86c44, where the two size paths meet: s9 gzgets' length [sz], s2 the input left, s7 its address,
    s3 the frame's shadow, the handle [hd] still in s10 (its copy at sp1 + 80). *)
Definition c8_mid_st (sp1 usp f k dp' rlen sz : Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') s8 (wz sz) hd (wz 2147450880)
          t3 t4 t5 t6) F (wz 0x86c44) fc None m (seg_rom asegs).

(** No byte left: `beqz s2` to `li s9,8`. *)
Lemma c8_dec_0 : forall (sp1 usp f dp k b : Z) (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt asegs (eq (c8_mid_st sp1 usp f k (dp + 1) 0 8 hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (zlen [b])) (wz dp)
                   t3 t4 t5 t6 F fc m))
    (byte_case_st 0x869ec sp1 usp f dp k b [] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. unfold byte_case_st, case_st, c8_mid_st.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. apply evt_done. reflexivity.
Qed.

(** A byte [e] at [dp + 1]: its inline shadow check (shadow 0, or a partial granule whose count is above the byte's
    offset, which the slow path accepts), then s9 := e, s7 := dp + 2, s2 := the input left. *)
Lemma c8_dec_e : forall (lo usp sp1 f dp k b e : Z) (d2 : list Z) (bsh : byte)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt asegs (fun ms => exists a0' a1' : word,
      ms = c8_mid_st sp1 usp f k (dp + 2) (zlen d2) e hd ra gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6 a7
             (wz (zlen (b :: e :: d2))) (wz dp) t3 t4 t5 t6 F fc m)
    (byte_case_st 0x869ec sp1 usp f dp k b (e :: d2) hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold byte_case_st, case_st, c8_mid_st.
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; rewrite ?EB.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
  all: apply evt_done; do 2 eexists; reflexivity.
Qed.

(** The VLA from 0x86c44, for gzgets' length [sz] (0 to 255) and a cell of [S = sz + 1] bytes: s8 := sp1 - 96, its
    base [sp1 - 160 - vla_R S] 32-aligned, one probe store at sp1 - 4192, then
    __asan_alloca_poison(sp1 - 128 - vla_R S, S) with sp at the base. *)
Lemma c8_vla : forall (sp1 usp lo f k dp' rlen sz S : Z)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 0 <= sz <= 255 ->
  S = sz + 1 -> stk asegs m lo (sp1 - 96) -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (jp : list byte) (a2' : word),
      ms = entry_st (wz C8_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 - 128 - vla_R S))
             (wz S) a2' a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k)
             (wz (sp1 - 128 - vla_R S)) (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz sz) (wz (sp1 - 160 - vla_R S))
             (wz 2147450880) t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 - 4192)
      /\ rw_cells asegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c8_mid_st sp1 usp f k dp' rlen sz hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HSZ HS1 ST MI. subst S.
  unfold c8_mid_st, entry_st, C8_RA1, e_apoison.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 - 4192, sp1 - 96)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  replace (sp1 - 96 + -4096) with (sp1 + -4192) in FR, ST by lia.
  do 13 zs1.
  match goal with |- context [Z.land ?x 2032] => change (Z.land x 2032) with (vla_sz_expr (sz + 1)) end.
  rewrite (vla_sz_eq (sz + 1)) by lia.
  assert (RB : 32 <= vla_R (sz + 1) <= 256 /\ vla_R (sz + 1) mod 32 = 0) by (unfold vla_R; Z.div_mod_to_equations; lia).
  zstep.
  rewrite (land_m32 (sp1 + -96 + - (vla_R (sz + 1) + 64))) by lia.
  replace (32 * ((sp1 + -96 + - (vla_R (sz + 1) + 64)) / 32)) with (sp1 - 160 - vla_R (sz + 1))
    by (Z.div_mod_to_equations; lia).
  zs1. zs1. lstep. zstep. ifF_s.
  do 4 zs1.
  replace (sp1 - 160 - vla_R (sz + 1) + 32) with (sp1 - 128 - vla_R (sz + 1)) by lia.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact FR].
Qed.

(** After __asan_alloca_poison: `sd s10,128(s1)` (the last-VLA cell := the base [V]), `ld s10,80(s1)` (the handle
    back from the frame's cell at sp1 + 80), then gzgets(file, V + 32, sz). *)
Lemma c8_store_call : forall (sp1 usp f V A vb sz : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 80) [C8 hd] -> rw_cells asegs m (sp1 + 128) [C8 (wz vb)] ->
  mem_inv asegs m -> 0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C8_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz A) (wz sz) a3 a4 a5 a6 a7
             s2 s3 s4 (wz A) s6 s7 (wz (sp1 - 96)) (wz sz) hd s11 t3 t4 t5 t6 F fc HW_GZGETS m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f j0 j1 j2
      /\ rw_cells asegs m' (sp1 + 80) [C8 hd])
    (MS (mkR (wz C8_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz A) s6 s7
             (wz (sp1 - 96)) (wz sz) (wz V) s11 t3 t4 t5 t6) F (wz C8_RA1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF H80 HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C8_RA1, C8_RA2, HW_GZGETS.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  lstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV|]. split; [exact HF | exact H80].
Qed.

(** After gzgets: the base back from the cell at sp1 + 128 (gzgets' result dropped), then
    __asan_allocas_unpoison(V, sp1 - 96). *)
Lemma c8_ret_gets : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (eq (entry_st (wz C8_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C8_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C8_RA2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C8_RA2, C8_RA3, e_aunpoison.
  zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96 (from s8), then the join (`j 0x86ef4`). *)
Lemma c8_ret_unpoison : forall (sp1 usp f V : Z) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs
    (eq (MS (mkR (wz C8_RA3) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
                 s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6)
            F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR (wz C8_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
             s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C8_RA3) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF S0 SPH.
  unfold hframe in HF. unfold C8_RA3, loopP_join.
  zstep. zstep. apply evt_done. reflexivity.
Qed.
