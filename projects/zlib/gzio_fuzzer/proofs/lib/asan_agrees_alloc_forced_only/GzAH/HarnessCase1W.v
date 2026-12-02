(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase1W — the machine stretches of the switch's case 1, gzputs(file, cell), on gzio_fuzzer's PATCHED
    ASan harness

    Plain evt lemmas, no runtime state, from the case's target (0x8692c).  g14a keeps the handle in the frame's cell
    at sp1 + 80 (hframe's [j2]) while s10 holds the cell's data:
    - [c1_dec_0] / [c1_dec_e]: the cell's size [S], 8 with no byte left (`beqz s2`), else the input's next byte's low
      nibble plus 1 (its inline shadow check first), in s9, to 0x86b60.
    - [c1_spill]: at 0x86b60, where the two size paths meet, `sd s10,80(s1)`: the handle into the frame's cell at
      sp1 + 80.
    - [c1_vla]: the VLA from 0x86b64: 96 bytes on the stack for any [S] of 1 to 16 (the mask is 0xf0), one probe
      store 4096 bytes down, sp := the VLA's base [V = sp1 - 192], s10 := its data [V + 32], the call
      __asan_alloca_poison(V + 32, S).
    - [c1_store_memset]: after the poison, `sd s5,128(s1)` (the frame's last-VLA cell := V), then
      __asan_memset(V + 32, 0, S) (harness patch 03).
    - [c1_memcpy]: after the memset, __asan_memcpy(V + 32, input, len), [len] the input left if it is shorter than
      [S], else [S - 1].
    - [c1_nul_call]: after the memcpy, the cell's last byte := 0 (its inline shadow check), then gzputs(file, V + 32)
      with the handle from sp1 + 80.
    - [c1_ret_puts]: after gzputs, __asan_allocas_unpoison(V, sp1 - 96), the result kept in s5.
    - [c1_ret_unpoison]: after the unpoison, sp := sp1 - 96, the handle back from sp1 + 80 into s10; a negative result
      goes to the exit with -1 in s9, any other to the join. *)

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

(** The return addresses of the case's five calls. *)
Definition C1_RA1 : Z := 0x86bb8.   (* after __asan_alloca_poison *)
Definition C1_RA2 : Z := 0x86bcc.   (* after __asan_memset *)
Definition C1_RA3 : Z := 0x86be8.   (* after __asan_memcpy *)
Definition C1_RA4 : Z := 0x86c0c.   (* after gzputs *)
Definition C1_RA5 : Z := 0x86c20.   (* after __asan_allocas_unpoison *)
Definition HW_GZPUTS : Z := 0x89f70.   (* gzputs *)

(** The state at [pc], where the two size paths meet (0x86b60, before the handle's store) or just after that store
    (0x86b64): s9 the cell's size [S], s2 the input left, s7 its address, s3 the frame's shadow, the handle [hd] in
    s10. *)
Definition c1_at_st (pc : Z) (sp1 usp f k dp' rlen S : Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') s8 (wz S) hd (wz 2147450880)
          t3 t4 t5 t6) F (wz pc) fc None m (seg_rom asegs).

Definition c1_mid_st := c1_at_st 0x86b64.

(** No byte left: `beqz s2` to `li s9,8`. *)
Lemma c1_dec_0 : forall (sp1 usp f dp k b : Z) (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt asegs (eq (c1_at_st 0x86b60 sp1 usp f k (dp + 1) 0 8 hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz (zlen [b]))
                   (wz dp) t3 t4 t5 t6 F fc m))
    (byte_case_st 0x8692c sp1 usp f dp k b [] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. unfold byte_case_st, case_st, c1_at_st.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. apply evt_done. reflexivity.
Qed.

(** A byte [e] at [dp + 1]: its inline shadow check (as case 3's), then s9 := (e & 15) + 1, s2 := the input left. *)
Lemma c1_dec_e : forall (lo usp sp1 f dp k b e : Z) (d2 : list Z) (bsh : byte)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt asegs (fun ms => exists a0' a1' : word,
      ms = c1_at_st 0x86b60 sp1 usp f k (dp + 2) (zlen d2) (Z.land e 15 + 1) hd ra gp tp t0 t1 t2 a0' a1' a2 a3 a4 a5
             a6 a7 (wz (zlen (b :: e :: d2))) (wz dp) t3 t4 t5 t6 F fc m)
    (byte_case_st 0x8692c sp1 usp f dp k b (e :: d2) hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold byte_case_st, case_st, c1_at_st.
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
  all: zstep; zstep; zstep; rewrite ?EB; zstep; zstep; zstep.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
  all: apply evt_done; do 2 eexists; reflexivity.
Qed.

(** Where the size paths meet: `sd s10,80(s1)`, the handle into the frame's cell at sp1 + 80. *)
Lemma c1_spill : forall (sp1 usp f k dp' rlen S : Z) (hd : word) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m0 : mem,
      ms = c1_mid_st sp1 usp f k dp' rlen S hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m0
      /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0 /\ hframe m0 sp1 f j0 j1 (le8 hd))
    (c1_at_st 0x86b60 sp1 usp f k dp' rlen S hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH.
  unfold hframe in HF. unfold c1_mid_st, c1_at_st.
  pose proof (munch_refl [(sp1 + 80, sp1 + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  lstep.
  pose proof (hspill_frame _ sp1 f hd j0 j1 HF) as (HF0 & _).
  apply evt_done. eexists. split; [reflexivity |]. split; [exact MU |]. split; [exact WM |]. split; [exact MI | exact HF0].
Qed.

(** The VLA's size on the stack as case 1 computes it (`li a0,32; sub a0,a0,s9; ...; and a0,a0,240`): 96 for any cell
    of 1 to 16 bytes ([vla_R S + 64], [vla_R S] = 32); the stepper's 64-bit wraps are [Z.land _ (2 ^ 64 - 1)]. *)
Definition c1_sz_expr (S : Z) : Z :=
  Z.land (Z.land (Z.land (Z.land (Z.b2z (Z.land (32 + - S + -32) 18446744073709551615 <? 1) + -1) 18446744073709551615)
                  (32 + - S) + S + 79) 18446744073709551615) 240.

Lemma c1_sz_eq : forall S, 1 <= S <= 16 -> c1_sz_expr S = vla_R S + 64.
Proof.
  intros S HS.
  assert (H : S = 1 \/ S = 2 \/ S = 3 \/ S = 4 \/ S = 5 \/ S = 6 \/ S = 7 \/ S = 8 \/ S = 9 \/ S = 10 \/ S = 11
              \/ S = 12 \/ S = 13 \/ S = 14 \/ S = 15 \/ S = 16) by lia.
  repeat destruct H as [-> | H]; [vm_compute; reflexivity ..|]. subst S. vm_compute. reflexivity.
Qed.

(** The VLA from 0x86b64, for a cell of [S] bytes (1 to 16): its base [sp1 - 160 - vla_R S] (sp1 - 192), one probe
    store at sp1 - 4192, then __asan_alloca_poison(sp1 - 128 - vla_R S, S) with sp at the base; s8 := sp1 - 96,
    s5 := the base, s10 := the data. *)
Lemma c1_vla : forall (sp1 usp lo f k dp' rlen S : Z)
    (hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 ->
  stk asegs m lo (sp1 - 96) -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz C1_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 - 128 - vla_R S))
             (wz S) a2 a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (sp1 - 160 - vla_R S)) (wz JT_P)
             (wz dp') (wz (sp1 - 96)) (wz S) (wz (sp1 - 128 - vla_R S)) (wz 2147450880) t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 - 4192)
      /\ rw_cells asegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c1_mid_st sp1 usp f k dp' rlen S hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HS ST MI.
  unfold c1_mid_st, c1_at_st, entry_st, C1_RA1, e_apoison.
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

(** After __asan_alloca_poison: `sd s5,128(s1)` (the last-VLA cell := the base [V]), then __asan_memset(V + 32, 0, S)
    (harness patch 03). *)
Lemma c1_store_memset : forall (sp1 usp f V A vb S : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 128) [C8 (wz vb)] -> mem_inv asegs m ->
  0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C1_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6 a7
             s2 s3 s4 (wz V) s6 s7 (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f j0 j1 j2)
    (MS (mkR (wz C1_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz V) s6 s7
             (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6) F (wz C1_RA1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C1_RA1, C1_RA2, e_asan_memset.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After the memset: s5 := S - 1, then __asan_memcpy(V + 32, input, len) with [len] the input left [rlen] (s2) if
    it is shorter than [S], else [S - 1] (GzioDecode's [vla_peek]). *)
Lemma c1_memcpy : forall (sp1 usp V A S rlen dp' : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 16 -> 0 <= rlen < 2 ^ 31 ->
  evt asegs (eq (entry_st (wz C1_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz dp')
                   (wz (if S <=? rlen then S - 1 else rlen)) a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz (S - 1)) s6 (wz dp')
                   (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6 F fc e_asan_memcpy m))
    (MS (mkR (wz C1_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4 s5 s6 (wz dp')
             (wz (sp1 - 96)) (wz S) (wz A) s11 t3 t4 t5 t6) F (wz C1_RA2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HS HR.
  unfold entry_st, C1_RA2, C1_RA3, e_asan_memcpy.
  zs1. zs1. zstep.
  destruct (Z.leb_spec S rlen) as [L|L].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    zs1. zs1. zs1. zs1. apply evt_done. replace (S + -1) with (S - 1) by lia. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
    zs1. zs1. zs1. apply evt_done. replace (S + -1) with (S - 1) by lia. reflexivity.
Qed.

(** After the memcpy: the cell's last byte [A + S - 1] := 0 (its inline shadow check, with the shadow base in s11:
    shadow 0, or a partial granule above the byte's offset), then gzputs(file, A) with the handle from sp1 + 80. *)
Lemma c1_nul_call : forall (sp1 usp f V A S : Z) (hd : word) (j0 j1 j2 : list byte) (bsh bz : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 80) [C8 hd] -> mem_inv asegs m -> 0 <= sp1 ->
  sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 -> 0x7fff7f800000 <= A -> A + S <= sp1 ->
  bytes_at asegs m (shad (A + S - 1)) [bsh] -> sh_ok bsh (A + S - 1) ->
  rw_cells asegs m (A + S - 1) [C1 bz] ->
  evt asegs (fun ms => exists (m' : mem) (a2' : word),
      ms = entry_st (wz C1_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz A) a2' a3 a4 a5 a6 a7
             s2 s3 s4 (wz (S - 1)) s6 s7 (wz (sp1 - 96)) (wz S) (wz A) (wz 2147450880) t3 t4 t5 t6 F fc HW_GZPUTS m'
      /\ munch [(A + S - 1, A + S)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (A + S - 1) [C1 (Z_to_bv 8 0)] /\ hframe m' sp1 f j0 j1 j2)
    (MS (mkR (wz C1_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (S - 1)) s6 s7
             (wz (sp1 - 96)) (wz S) (wz A) (wz 2147450880) t3 t4 t5 t6) F (wz C1_RA3) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF H80 MI S0 SPH HS AL AH SHB0 SHOK BZ.
  unfold hframe in HF |- *. unfold entry_st, C1_RA3, C1_RA4, HW_GZPUTS.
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
  all: lstep; zstep; zstep; zstep.
  all: apply evt_done; refine (ex_intro _ _ (ex_intro _ _ (conj eq_refl (conj MU (conj WM (conj MI (conj BZ HF))))))).
Qed.

(** After gzputs: the base back from the cell at sp1 + 128, the result kept in s5, then
    __asan_allocas_unpoison(V, sp1 - 96). *)
Lemma c1_ret_puts : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (eq (entry_st (wz C1_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 a0 s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C1_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C1_RA4) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C1_RA4, C1_RA5, e_aunpoison.
  zstep. zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96; a negative result (s5) goes to the exit (`li s9,-1; ld s10,80(s1)` at
    0x87434), any other to the join (`ld s10,80(s1); j 0x86ef4`): the handle back in s10 either way. *)
Lemma c1_ret_unpoison : forall (sp1 usp f V rr : Z) (hd : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 80) [C8 hd] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt asegs
    (eq (if rr <? 0
         then MS (mkR (wz C1_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 (wz (sp1 - 96)) (wz (-1)) hd s11 t3 t4 t5 t6)
                 F (wz loopP_exit) fc None m (seg_rom asegs)
         else MS (mkR (wz C1_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 (wz (sp1 - 96)) s9 hd s11 t3 t4 t5 t6)
                 F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR (wz C1_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz rr) s6 s7
             (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C1_RA5) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF H80 S0 SPH RR.
  unfold hframe in HF. unfold C1_RA5, loopP_exit, loopP_join.
  zstep. zstep.
  destruct (Z.ltb_spec0 rr 0) as [N|N].
  - let K := fresh "K" in
    if_cases K; zify_cond K; rewrite ?signed_wz, ?land_w64 in K by lia;
      [clear K | exfalso; Z.div_mod_to_equations; lia].
    zstep. zstep. zstep. apply evt_done. reflexivity.
  - let K := fresh "K" in
    if_cases K; zify_cond K; rewrite ?signed_wz, ?land_w64 in K by lia;
      [exfalso; Z.div_mod_to_equations; lia | clear K].
    zstep. zstep. apply evt_done. reflexivity.
Qed.
