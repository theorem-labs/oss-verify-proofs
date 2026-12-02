(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase114W — the machine stretches of the switch's case 11/4, gzprintf(file, cell), on gzio_fuzzer's
    PATCHED ASan harness

    Plain evt lemmas, no runtime state, from 0x86714 (GzAH/HarnessCase11W's [c11_sel_st], the selector 4).  The
    cell is case 1's VLA with the size in s10 and the data in s9; no NUL store (the memset's zero stays last), and a
    loop makes each '%' among the cell's first [S - 1] bytes a '!' before gzprintf takes the cell as its format.
    g14a keeps the handle in the frame's cell at sp1 + 80 (hframe's [j2]: `sd s10,80(s1)` after the dispatch,
    `ld s10,80(s1)` after the memcpy); the loop's shadow checks load the shadow base from the frame's cell at sp1 + 72
    (s11 holds [S - 1] there); after gzprintf the code jumps into case 19's tail (`j 0x86ee0`: the unpoison, s11
    back from sp1 + 72, the join).
    - [c114_sel]: the dispatch from 0x86714 to the sub-operation's target 0x86f10.
    - [c114_spill]: `sd s10,80(s1)`, the handle into the frame's cell at sp1 + 80.
    - [c114_dec_0] / [c114_dec_e]: the cell's size [S], 8 with no byte left, else the next byte's low nibble plus 1
      (its inline shadow check first), in s10, to 0x86fc8.
    - [c114_vla], [c114_store_memset]: case 1's [c1_vla] and [c1_store_memset] with s9 / s10 swapped.
    - [c114_memcpy]: after the memset, s11 := S - 1, s5 := its zero extension, then __asan_memcpy(V + 32, input,
      len). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode.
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

(** The return addresses of the sub-operation's five calls (the unpoison is case 19's call, at 0x86ee8). *)
Definition C114_RA1 : Z := 0x8701c.   (* after __asan_alloca_poison *)
Definition C114_RA2 : Z := 0x87030.   (* after __asan_memset *)
Definition C114_RA3 : Z := 0x87054.   (* after __asan_memcpy *)
Definition C114_RA4 : Z := 0x870cc.   (* after gzprintf *)
Definition C114_RA5 : Z := 0x86eec.   (* after __asan_allocas_unpoison (case 19's tail) *)

(** The state at [pc] after the dispatch (0x86f10, before the handle's store; 0x86f14, after it): a0 = 4, a1 = 3,
    s2 the input left, s7 its address, s3 the frame's shadow, the handle [hd] in s10. *)
Definition c114_sel4_st (pc : Z) (sp1 usp f k dp rlen : Z) (hd : word)
    (ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 4) (wz 3) a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz (dp + 2)) (wz dp) s9 hd (wz 2147450880)
          t3 t4 t5 t6) (bvmap_set 15 (wz D_ONE) F) (wz pc) fc None m (seg_rom asegs).

(** The dispatch for the selector 4: `blt 1,a0`, `beq a0,2` not taken, `bne a0,3` to 0x86f10. *)
Lemma c114_sel : forall (sp1 usp f k dp rlen e : Z)
    (hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 4 ->
  evt asegs (eq (c114_sel4_st 0x86f10 sp1 usp f k dp rlen hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 F
                   fc m))
    (c11_sel_st sp1 usp f k dp rlen e hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM. unfold c11_sel_st, c114_sel4_st. rewrite HM.
  zstep. if_true. zs1. zstep. if_false. zs1. zstep. if_true.
  apply evt_done. reflexivity.
Qed.

(** The sub-operation's target: `sd s10,80(s1)`, the handle into the frame's cell at sp1 + 80. *)
Lemma c114_spill : forall (sp1 usp f k dp rlen : Z) (hd : word) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m0 : mem,
      ms = c114_sel4_st 0x86f14 sp1 usp f k dp rlen hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 F fc m0
      /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0 /\ hframe m0 sp1 f j0 j1 (le8 hd))
    (c114_sel4_st 0x86f10 sp1 usp f k dp rlen hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH.
  unfold hframe in HF. unfold c114_sel4_st.
  pose proof (munch_refl [(sp1 + 80, sp1 + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  lstep.
  pose proof (hspill_frame _ sp1 f hd j0 j1 HF) as (HF0 & _).
  apply evt_done. eexists. split; [reflexivity |]. split; [exact MU |]. split; [exact WM |]. split; [exact MI | exact HF0].
Qed.

(** The state at 0x86fc8, where the two size paths meet: s10 the cell's size [S], s2 the input left, s7 its address,
    s3 the frame's shadow; the handle [hd] is in the frame's cell at sp1 + 80. *)
Definition c114_mid_st (sp1 usp f k dp' rlen S : Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') s8 s9 (wz S) (wz 2147450880)
          t3 t4 t5 t6) F (wz 0x86fc8) fc None m (seg_rom asegs).

(** No byte left after the selector: `beqz s2` to `li s10,8`. *)
Lemma c114_dec_0 : forall (sp1 usp f k dp : Z)
    (hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  evt asegs (eq (c114_mid_st sp1 usp f k (dp + 2) 0 8 hd ra gp tp t0 t1 t2 (wz 4) (wz 3) a2 a3 a4 a5 a6 a7 s5 (wz dp) s9
                   t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m))
    (c114_sel4_st 0x86f14 sp1 usp f k dp 0 hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s5 s9 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. unfold c114_sel4_st, c114_mid_st.
  zstep. if_true. zs1.
  apply evt_done. reflexivity.
Qed.

(** A byte [e2] at [dp + 2]: its inline shadow check, then s10 := (e2 & 15) + 1, s2 := the input left. *)
Lemma c114_dec_e : forall (lo usp sp1 f dp k b e e2 : Z) (d2 : list Z) (bsh : byte)
    (hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e :: e2 :: d2) <= lo -> 0x7fff7f800000 <= lo ->
  lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at asegs m (shad (dp + 2)) [bsh] -> sh_ok bsh (dp + 2) ->
  evt asegs (fun ms => exists a0' a1' : word,
      ms = c114_mid_st sp1 usp f k (dp + 3) (zlen d2) (Z.land e2 15 + 1) hd ra gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5 a6
             a7 (wz (zlen (b :: e :: e2 :: d2))) (wz dp) s9 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m)
    (c114_sel4_st 0x86f14 sp1 usp f k dp (zlen (e2 :: d2)) hd ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7
       (wz (zlen (b :: e :: e2 :: d2))) s9 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold c114_sel4_st, c114_mid_st.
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
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; rewrite ?EB; zstep; zstep; zstep.
  all: replace (zlen (b :: e :: e2 :: d2) + -3) with (zlen d2) by lia.
  all: apply evt_done; do 2 eexists; reflexivity.
Qed.

(** The VLA from 0x86fc8 (case 1's [c1_vla], the size in s10, the data in s9). *)
Lemma c114_vla : forall (sp1 usp lo f k dp' rlen S : Z)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 ->
  stk asegs m lo (sp1 - 96) -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz C114_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1)
             (wz (sp1 - 128 - vla_R S)) (wz S) a2 a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k)
             (wz (sp1 - 160 - vla_R S)) (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz (sp1 - 128 - vla_R S)) (wz S)
             (wz 2147450880) t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 - 4192)
      /\ rw_cells asegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c114_mid_st sp1 usp f k dp' rlen S hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 s9 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HS ST MI.
  unfold c114_mid_st, entry_st, C114_RA1, e_apoison.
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
Lemma c114_store_memset : forall (sp1 usp f V A vb S : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 128) [C8 (wz vb)] -> mem_inv asegs m ->
  0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C114_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6 a7
             s2 s3 s4 (wz V) s6 s7 (wz (sp1 - 96)) (wz A) (wz S) s11 t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f j0 j1 j2)
    (MS (mkR (wz C114_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz V) s6 s7
             (wz (sp1 - 96)) (wz A) (wz S) s11 t3 t4 t5 t6) F (wz C114_RA1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C114_RA1, C114_RA2, e_asan_memset.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After the memset: s11 := S - 1, s5 := its zero extension, then __asan_memcpy(V + 32, input, len), [rlen] in
    s2. *)
Lemma c114_memcpy : forall (sp1 usp V A S rlen dp' : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 16 -> 0 <= rlen < 2 ^ 31 ->
  evt asegs (eq (entry_st (wz C114_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz dp')
                   (wz (if S <=? rlen then S - 1 else rlen)) a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz (S - 1)) s6 (wz dp')
                   (wz (sp1 - 96)) (wz A) (wz S) (wz (S - 1)) t3 t4 t5 t6 F fc e_asan_memcpy m))
    (MS (mkR (wz C114_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4 s5 s6
             (wz dp') (wz (sp1 - 96)) (wz A) (wz S) s11 t3 t4 t5 t6) F (wz C114_RA2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HS HR.
  unfold entry_st, C114_RA2, C114_RA3, e_asan_memcpy.
  zs1. zs1. zs1.
  rewrite ?(land_w32 (S + -1)). rewrite (Z.mod_small (S + -1) 4294967296) by lia.
  replace (S + -1) with (S - 1) by lia.
  zs1. zstep.
  destruct (Z.leb_spec S rlen) as [L|L].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    zs1. zs1. zs1. zs1. apply evt_done. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
    zs1. zs1. zs1. apply evt_done. reflexivity.
Qed.

(** The cell after the loop's first [i] rounds: '%' made '!' below [i] (plain GzH/HarnessPct's [pct_upto]). *)
Definition pct_uptoA (i : nat) (l : list Z) : list Z := no_percent (firstn i l) ++ skipn i l.

Lemma pct_uptoA_0 : forall l, pct_uptoA 0 l = l.
Proof. reflexivity. Qed.

Lemma pct_uptoA_cons : forall i y l, pct_uptoA (S i) (y :: l) = (if y =? 37 then 33 else y) :: pct_uptoA i l.
Proof. reflexivity. Qed.

Lemma pct_uptoA_length : forall i l, length (pct_uptoA i l) = length l.
Proof.
  induction i as [|i IH]; intros [|y l]; try reflexivity.
  rewrite pct_uptoA_cons. cbn [length]. rewrite IH. reflexivity.
Qed.

Lemma pct_uptoA_nth : forall i l, (i < length l)%nat -> nth_error (pct_uptoA i l) i = Some (nth i l 0).
Proof.
  induction i as [|i IH]; intros [|y l] H; cbn [length] in H; try lia; [reflexivity|].
  rewrite pct_uptoA_cons. cbn [nth_error nth]. apply IH. lia.
Qed.

Lemma pct_uptoA_S : forall i l, (i < length l)%nat ->
  pct_uptoA (S i) l = upd (pct_uptoA i l) i (if nth i l 0 =? 37 then 33 else nth i l 0).
Proof.
  induction i as [|i IH]; intros [|y l] H; cbn [length] in H; try lia; [reflexivity|].
  rewrite !pct_uptoA_cons. cbn [upd nth]. f_equal. apply IH. lia.
Qed.

Lemma upd_nth_sameA : forall {X} (l : list X) i x, nth_error l i = Some x -> upd l i x = l.
Proof.
  intros X l. induction l as [|y l IH]; intros [|i] x H; cbn [nth_error] in H; try discriminate.
  - injection H as ->. reflexivity.
  - cbn [upd]. f_equal. apply IH. exact H.
Qed.

Lemma map_updA : forall {X Y} (f : X -> Y) (l : list X) i x, map f (upd l i x) = upd (map f l) i (f x).
Proof.
  intros X Y f l. induction l as [|y l IH]; intros [|i] x; cbn [upd map]; try reflexivity.
  f_equal. apply IH.
Qed.

(** A shadow byte of the stack (at or above 0x7fff7f800000) lies below it, outside any range from there up. *)
Lemma shad_below : forall A x, 0x7fff7f800000 <= A -> 0 <= x < 2 ^ 47 -> shad x < A.
Proof. intros A x HA Hx. unfold shad, SHB. Z.div_mod_to_equations. lia. Qed.

(** The loop at 0x87064: from round [i] with a0 = a1 = A + i and s5 = n - i, each round checks the byte's shadow
    (zero, or a partial granule above its offset; the shadow base loaded from the frame's cell at sp1 + 72, as s11
    holds [S - 1]), loads it, and if it is '%' checks the shadow again and stores '!'; the loop leaves at 0x870c0
    with every '%' among the cell's first [n] bytes made '!', its writes inside [A, A + n). *)
Lemma c114_loop : forall (j i n : nat) (P : machine_state -> Prop) (m0 m : mem) (A sp1 : Z) (l : list Z)
    (ra sp gp tp t0 t1 t2 s0v a2 a3 a4 a5 a6 a7 s2v s3v s4v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  (i + S j = n)%nat -> (n <= length l)%nat -> Forall (fun c => 0 <= c < 256) l ->
  0x7fff7f800000 <= A -> A + Z.of_nat n < 2 ^ 47 ->
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 -> A + Z.of_nat n <= sp1 + 72 -> rw_cells asegs m0 (sp1 + 72) [C8 (wz 2147450880)] ->
  u8arr asegs m A (gz_bytes (pct_uptoA i l)) -> mem_inv asegs m -> munch [(A, A + Z.of_nat n)] m0 m ->
  wmono asegs m0 m ->
  (forall k, 0 <= k < Z.of_nat n -> exists bsh, bytes_at asegs m0 (shad (A + k)) [bsh] /\ sh_ok bsh (A + k)) ->
  (forall (m' : mem) (a2' a3' a4' : word), u8arr asegs m' A (gz_bytes (pct_uptoA n l)) -> mem_inv asegs m' ->
     munch [(A, A + Z.of_nat n)] m0 m' -> wmono asegs m0 m' ->
     evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v (wz sp1) (wz (A + Z.of_nat n)) (wz (A + Z.of_nat n)) a2' a3' a4' a5
                          a6 a7 s2v s3v s4v (wz 0) s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz 0x870c0) fc None m' (seg_rom asegs))) ->
  evt asegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v (wz sp1) (wz (A + Z.of_nat i)) (wz (A + Z.of_nat i)) a2 a3 a4 a5 a6 a7
                       s2v s3v s4v (wz (Z.of_nat n - Z.of_nat i)) s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz 0x87064) fc None m (seg_rom asegs)).
Proof.
  induction j as [|j IH]; intros i n P m0 m A sp1 l ra sp gp tp t0 t1 t2 s0v a2 a3 a4 a5 a6 a7 s2v s3v s4v s6v s7v s8v
    s9v s10v s11v t3 t4 t5 t6 F fc HN HL LR AL AH S0 SPH A80 HF0 U MI MU WM SHD K.
  (* the frame's shadow-base cell at sp1 + 72: above the cell, so the loop's stores keep it *)
  all: assert (HF80 : rw_cells asegs m (sp1 + 72) [C8 (wz 2147450880)])
         by (apply (rw_cells_agree_nw asegs m0 m _ _ HF0); intros x Hx; cbn [cells_size csize Nat.add] in Hx;
             apply MU; cbn [outside]; split; [lia | exact I]).
  all: assert (Hi : (i < length l)%nat) by lia.
  all: assert (BR : 0 <= nth i l 0 < 256) by (rewrite Forall_forall in LR; apply LR; apply nth_In; lia).
  all: assert (NTH : nth_error (gz_bytes (pct_uptoA i l)) (Z.to_nat (Z.of_nat i)) = Some (Z_to_bv 8 (nth i l 0)))
         by (rewrite Nat2Z.id; unfold gz_bytes; rewrite nth_error_map, pct_uptoA_nth by exact Hi; reflexivity).
  all: pose proof (u8arr_read asegs m A _ (Z.of_nat i) _ (wa (A + Z.of_nat i)) U NTH ltac:(lia) eq_refl) as RD.
  all: assert (LEN : length (gz_bytes (pct_uptoA i l)) = length l)
         by (unfold gz_bytes; rewrite length_map, pct_uptoA_length; reflexivity).
  all: destruct (SHD (Z.of_nat i) ltac:(lia)) as (bsh & SH0 & SHOK).
  all: pose proof (shad_below A (A + Z.of_nat i) AL ltac:(lia)) as SHL.
  all: assert (SH : bytes_at asegs m (shad (A + Z.of_nat i)) [bsh])
         by (apply (bytes_at_agree asegs m0 m _ _ SH0); intros x Hx; apply MU; cbn [outside length] in Hx |- *;
             split; [lia | exact I]).
  all: clear SH0.
  all: assert (E3 : (A + Z.of_nat i) ≫ 3 = (A + Z.of_nat i) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  all: unfold shad, SHB in SH.
  all: assert (SR : ro_cells asegs m ((A + Z.of_nat i) / 8 + 2147450880) [C1 bsh])
         by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SH]).
  all: assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  all: assert (EL : Z.land (A + Z.of_nat i) 7 = (A + Z.of_nat i) mod 8)
         by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  all: pose proof (Z.mod_pos_bound (A + Z.of_nat i) 8 ltac:(lia)) as RB8.
  all: assert (EB : bv_unsigned (Z_to_bv 8 (nth i l 0)) = nth i l 0)
         by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  (* the shadow check, its base loaded from the frame *)
  all: zs1. all: lstep. all: zs1. all: rewrite E3. all: zstep. all: rewrite (sxb_small bsh) by lia. all: zstep.
  all: destruct SHOK as [H0 | (H1 & H2)]; [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  (* the byte, '%' or not *)
  all: zstep. all: rewrite ?EB. all: zs1. all: zstep.
  all: let K1 := fresh "K1" in if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia; rewrite ?EB in K1.
  all: lazymatch goal with
    | K1 : _ <> 37 |- _ =>
      assert (PS : pct_uptoA (S i) l = pct_uptoA i l)
        by (rewrite pct_uptoA_S by exact Hi; replace (nth i l 0 =? 37) with false by (symmetry; apply Z.eqb_neq; exact K1);
            apply upd_nth_sameA; apply pct_uptoA_nth; exact Hi);
      rewrite <- PS in U; clear PS RD NTH
    | K1 : _ = 37 |- _ =>
      zstep; rewrite (sxb_small bsh) by lia; zstep;
      first [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep];
      zs1;
      pose proof (u8arr_store_ok asegs m A _ (Z.of_nat i) (wa (A + Z.of_nat i)) U ltac:(rewrite LEN; lia) eq_refl)
        as SOK;
      zstep;
      change (write_to_mem m (wz (A + Z.of_nat i)) (le1 (wz 33)))
        with (write_to_mem m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))]);
      pose proof (u8arr_write asegs m A _ (Z.of_nat i) (Z_to_bv 8 (bv_unsigned (wz 33))) U ltac:(rewrite LEN; lia))
        as U1;
      pose proof (munch_write [(A, A + Z.of_nat n)] m0 m (A + Z.of_nat i) [Z_to_bv 8 (bv_unsigned (wz 33))] MU
                    ltac:(lia) ltac:(cbn [length]; lia) ltac:(cbn [inside]; left; cbn [length]; lia)) as MU1;
      pose proof (wmono_write asegs m0 m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))] WM) as WM1;
      pose proof (mem_inv_store asegs m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))] MI SOK) as MI1;
      assert (PS : upd (gz_bytes (pct_uptoA i l)) (Z.to_nat (Z.of_nat i)) (Z_to_bv 8 (bv_unsigned (wz 33)))
                   = gz_bytes (pct_uptoA (S i) l))
        by (rewrite Nat2Z.id, pct_uptoA_S by exact Hi; rewrite K1; cbn [Z.eqb Pos.eqb];
            unfold gz_bytes; rewrite map_updA; reflexivity);
      rewrite PS in U1;
      clear U MU WM MI SOK RD NTH PS SR SH;
      set (m1 := write_to_mem m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))]) in *;
      clearbody m1
    end.
  (* a0++, s5--, a1++, then the test of s5 *)
  all: zs1. all: zs1. all: zs1. all: zstep.
  all: replace (A + Z.of_nat i + 1) with (A + Z.of_nat (S i)) by lia.
  all: replace (Z.of_nat n - Z.of_nat i + -1) with (Z.of_nat n - Z.of_nat (S i)) by lia.
  all: let K2 := fresh "K2" in if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  all: try (exfalso; lia).
  (* the last round: the exit; another round: the loop's next *)
  all: first
    [ replace (Z.of_nat n - Z.of_nat (S i)) with 0 by lia; zstep; assert (EN : n = S i) by lia; rewrite <- EN in *;
      eapply K; eassumption
    | eapply (IH (S i) n P m0); try eassumption; lia ].
Qed.

(** After the memcpy: the handle back from the frame's cell at sp1 + 80 into s10, the '%' loop over the cell's first
    [S - 1] bytes ([c114_loop]; none for [S = 1]), then gzprintf(file, A), the cell as the format, the handle from
    s10. *)
Lemma c114_fmt : forall (sp1 usp f V A S rlen dp' : Z) (hd : word) (j0 j1 j2 : list byte) (l : list Z) (m : mem)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 t3 t4 t5 t6 : word) F fc,
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 80) [C8 hd] -> mem_inv asegs m -> 0 <= sp1 ->
  sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 -> 0x7fff7f800000 <= A -> A + S <= sp1 -> length l = Z.to_nat S ->
  Forall (fun c => 0 <= c < 256) l -> u8arr asegs m A (gz_bytes l) ->
  (forall k, 0 <= k < S - 1 -> exists bsh, bytes_at asegs m (shad (A + k)) [bsh] /\ sh_ok bsh (A + k)) ->
  evt asegs (fun ms => exists (m' : mem) (a2' a3' a4' : word),
      ms = entry_st (wz C114_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz A) a2' a3' a4' a5 a6 a7 (wz rlen)
             s3 s4 (wz 0) s6 (wz dp') (wz (sp1 - 96)) (wz A) hd (wz (S - 1)) t3 t4 t5 t6 F fc HW_GZPRINTF m'
      /\ u8arr asegs m' A (gz_bytes (pct_uptoA (Z.to_nat (S - 1)) l)) /\ mem_inv asegs m'
      /\ munch [(A, A + (S - 1))] m m' /\ wmono asegs m m' /\ hframe m' sp1 f j0 j1 j2)
    (MS (mkR (wz C114_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4
             (wz (S - 1)) s6 (wz dp') (wz (sp1 - 96)) (wz A) (wz S) (wz (S - 1)) t3 t4 t5 t6)
        F (wz C114_RA3) fc None m (seg_rom asegs)).
Proof.
  intros until fc. intros HF H80 MI S0 SPH HS AL AH LL LR U SHD.
  unfold C114_RA3.
  pose proof (munch_refl [(A, A + (S - 1))] m) as MU. pose proof (wmono_refl asegs m) as WM.
  (* the frame keeps: it lies above the cell *)
  assert (HFK : forall m', munch [(A, A + (S - 1))] m m' -> hframe m' sp1 f j0 j1 j2).
  { intros m' MU'. unfold hframe in HF |- *. apply (rw_cells_agree_nw asegs m m' sp1 _ HF). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. apply MU'. cbn [outside]. split; [lia | exact I]. }
  (* the frame's shadow-base cell at sp1 + 72, which the loop reads *)
  assert (HF80 : rw_cells asegs m (sp1 + 72) [C8 (wz 2147450880)]).
  { pose proof HF as H. unfold hframe in H.
    pose proof (proj1 (rw_cells_app m sp1 [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f);
                  C8 (wz f)] [C8 (wz 2147450880); CB 8 j2; CB 32 j1; C8 (wz f)]) H) as [_ H2].
    pose proof (proj1 (rw_cells_app m _ [C8 (wz 2147450880)] [CB 8 j2; CB 32 j1; C8 (wz f)]) H2) as [H3 _].
    cbn [cells_size csize Nat.add] in H3. replace (sp1 + Z.of_nat 72) with (sp1 + 72) in H3 by lia. exact H3. }
  zstep. zstep.
  pose proof HF as HF'. unfold hframe in HF'.
  destruct (Z.eq_dec S 1) as [E1 | E1].
  - (* one byte: no loop *)
    subst S. let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
    zs1. zs1. zstep.
    apply evt_done. do 4 eexists. split; [unfold entry_st, HW_GZPRINTF; reflexivity |].
    rewrite pct_uptoA_0. split; [exact U |]. split; [exact MI |]. split; [exact MU |]. split; [exact WM | exact HF].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    zs1. zs1.
    assert (EN : Z.of_nat (Z.to_nat (S - 1)) = S - 1) by lia.
    replace (wz A) with (wz (A + Z.of_nat 0)) by (f_equal; lia).
    replace (wz (S - 1)) with (wz (Z.of_nat (Z.to_nat (S - 1)) - Z.of_nat 0)) by (f_equal; lia).
    eapply (c114_loop (Z.to_nat (S - 1) - 1) 0 (Z.to_nat (S - 1)) _ m m A sp1 l); try eassumption; try lia.
    + rewrite EN. exact MU.
    + rewrite EN. intros k Hk. exact (SHD k Hk).
    + intros m' a2' a3' a4' U' MI' MU' WM'. rewrite EN in MU'.
      pose proof (HFK m' MU') as HF1. pose proof HF1 as HF1'. unfold hframe in HF1'.
      rewrite EN. replace (A + (S - 1)) with (A + S - 1) by lia.
      zs1. zs1. zstep.
      apply evt_done. do 4 eexists. split; [unfold entry_st, HW_GZPRINTF; reflexivity |].
      split; [exact U' |]. split; [exact MI' |]. split; [replace (A + S - 1) with (A + (S - 1)) by lia; exact MU' |].
      split; [exact WM' | exact HF1].
Qed.

(** After gzprintf: `j 0x86ee0` into case 19's tail, then __asan_allocas_unpoison(V, sp1 - 96), the base back from
    the cell at sp1 + 128. *)
Lemma c114_ret_printf : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (eq (entry_st (wz C114_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C114_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C114_RA4) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C114_RA4, C114_RA5, e_aunpoison.
  zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison (case 19's return address 0x86eec): sp := sp1 - 96, s11 := the shadow base from the frame's
    cell at sp1 + 72, the join (the handle in s10, s2 kept). *)
Lemma c114_ret_unpoison : forall (sp1 usp f V : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs
    (eq (MS (mkR (wz C114_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                 s7 (wz (sp1 - 96)) s9 hd (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR (wz C114_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 hd s11 t3 t4 t5 t6) F (wz C114_RA5) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF S0 SPH.
  unfold hframe in HF. unfold C114_RA5, loopP_join.
  zstep. lstep. apply evt_done. reflexivity.
Qed.
