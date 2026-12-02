(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessCase1W — the machine stretches of the switch's case 1, gzputs(file, cell), on gzio_fuzzer's PATCHED
    ASan+UBSan harness (the both image)

    Plain evt lemmas, no runtime state, from the case's target (0x86c00).  The both image's registers: s10 the cell's
    size [S], s9 the saved sp, s5 the VLA's base (then S - 1, then gzputs' result), s6 its data; s2 (the fake
    frame's shadow), s4, s7 are not written, the handle and the shadow base are read from the frame's cells at
    sp1 + 72 and sp1 + 80.
    - [c1_dec_0] / [c1_dec_e]: the cell's size [S], 8 with no byte left (`beqz s3`), else the input's next byte's low
      nibble plus 1 (the UBSan pointer check on the byte's address WALKED and not taken, its inline shadow check),
      in s10, to 0x86e3c.
    - [c1_vla]: the VLA from 0x86e3c: 96 bytes on the stack for any [S] of 1 to 16 (the mask is 0xf0), one probe
      store 4096 bytes down, sp := the VLA's base [V = sp1 - 192], s6 := its data [V + 32], the call
      __asan_alloca_poison(V + 32, S).
    - [c1_store_memset]: after the poison, `sd s5,128(s1)` (the frame's last-VLA cell := V), then
      __asan_memset(V + 32, 0, S) (harness patch 03).
    - [c1_memcpy]: after the memset, __asan_memcpy(V + 32, input, len), [len] the input left if it is shorter than
      [S], else [S - 1].
    - [c1_nul_call]: after the memcpy, the UBSan pointer check on [A + (S - 1)] (`not a0,s6; bltu a0,s5` to the trap
      at 0x877b8: WALKED, not taken since the cell lies below sp1), the cell's last byte := 0 (its inline shadow
      check with the shadow base from the frame), then gzputs(file, V + 32) with the handle from the frame.
    - [c1_ret_puts]: after gzputs, __asan_allocas_unpoison(V, sp1 - 96), the result kept in s5.
    - [c1_ret_unpoison]: after the unpoison, sp := sp1 - 96; a negative result goes to 0x8763c (`li s10,-1`, then the
      exit), any other to the join. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessProP HarnessDefsP HarnessWalkS HarnessVlaK HarnessCase3W.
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
Definition C1_RA1 : Z := 0x86e90.   (* after __asan_alloca_poison *)
Definition C1_RA2 : Z := 0x86ea4.   (* after __asan_memset *)
Definition C1_RA3 : Z := 0x86ec0.   (* after __asan_memcpy *)
Definition C1_RA4 : Z := 0x86ef0.   (* after gzputs *)
Definition C1_RA5 : Z := 0x86f04.   (* after __asan_allocas_unpoison *)
Definition HW_GZPUTS : Z := 0x99768.   (* gzputs *)

(** The state at 0x86e3c, where the two size paths meet: s10 the cell's size [S], s3 the input left, s8 its address;
    s2 is the fake frame's shadow (never written by the loop), s5 / s6 / s9 are the dispatch's leftovers (s9 the
    saved sp, s5 the VLA's base and s6 its data next). *)
Definition c1_mid_st (sp1 usp f k dp' rlen S : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz dp') s9 (wz S) s11
          t3 t4 t5 t6) F (wz 0x86e3c) fc None m (seg_rom bsegs).

(** No byte left: `beqz s3` to `li s10,8`. *)
Lemma c1_dec_0 : forall (sp1 usp f dp k b : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (eq (c1_mid_st sp1 usp f k (dp + 1) 0 8 ra gp tp t0 t1 t2 a0 a1 a2 (wz 2147450880) a4 a5 a6 a7
                   (wz (zlen [b])) s6v (wz dp) s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86c00 sp1 usp f dp k b [] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. unfold byte_case_st, case_st, c1_mid_st.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. apply evt_done. reflexivity.
Qed.

(** A byte [e] at [dp + 1]: the UBSan pointer check on [dp + 1] (walked, not taken), its inline shadow check (as
    case 3's), then s10 := (e & 15) + 1. *)
Lemma c1_dec_e : forall (lo usp sp1 f dp k b e : Z) (d2 : list Z) (bsh : byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt bsegs (fun ms => exists a0' a1' : word,
      ms = c1_mid_st sp1 usp f k (dp + 2) (zlen d2) (Z.land e 15 + 1) ra gp tp t0 t1 t2 a0' a1' a2 (wz 2147450880) a4 a5
             a6 a7 (wz (zlen (b :: e :: d2))) s6v (wz dp) s11v t3 t4 t5 t6 F fc m)
    (byte_case_st 0x86c00 sp1 usp f dp k b (e :: d2) ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc
       m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold byte_case_st, case_st, c1_mid_st.
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m ((dp + 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells bsegs m (dp + 1) [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; rewrite ?EB; zstep; zstep; zstep.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
  all: apply evt_done; do 2 eexists; reflexivity.
Qed.

(** The VLA's size on the stack as case 1 computes it (`li a0,32; sub a0,a0,s10; ...; and a0,a0,240`): 96 for any
    cell of 1 to 16 bytes ([vla_R S + 64], [vla_R S] = 32). *)
Definition c1_sz_expr (S : Z) : Z :=
  Z.land ((Z.land ((Z.b2z ((32 + - S + -32) mod 18446744073709551616 <? 1) + -1) mod 18446744073709551616)
                  (32 + - S) + S + 79) mod 18446744073709551616) 240.

Lemma c1_sz_eq : forall S, 1 <= S <= 16 -> c1_sz_expr S = vla_R S + 64.
Proof.
  intros S HS.
  assert (H : S = 1 \/ S = 2 \/ S = 3 \/ S = 4 \/ S = 5 \/ S = 6 \/ S = 7 \/ S = 8 \/ S = 9 \/ S = 10 \/ S = 11
              \/ S = 12 \/ S = 13 \/ S = 14 \/ S = 15 \/ S = 16) by lia.
  repeat destruct H as [-> | H]; [vm_compute; reflexivity ..|]. subst S. vm_compute. reflexivity.
Qed.

(** The VLA from 0x86e3c, for a cell of [S] bytes (1 to 16): its base [sp1 - 160 - vla_R S] (sp1 - 192), one probe
    store at sp1 - 4192, then __asan_alloca_poison(sp1 - 128 - vla_R S, S) with sp at the base; s9 := sp1 - 96,
    s5 := the base, s6 := the data. *)
Lemma c1_vla : forall (sp1 usp lo f k dp' rlen S : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 ->
  stk bsegs m lo (sp1 - 96) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz C1_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 - 128 - vla_R S))
             (wz S) a2 a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (sp1 - 160 - vla_R S))
             (wz (sp1 - 128 - vla_R S)) (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz S) s11 t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp1 - 4192)
      /\ rw_cells bsegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c1_mid_st sp1 usp f k dp' rlen S ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HS ST MI.
  unfold c1_mid_st, entry_st, C1_RA1, e_apoison.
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

(** After __asan_alloca_poison: `sd s5,128(s1)` (the last-VLA cell := the base [V]), then __asan_memset(V + 32, 0, S)
    (harness patch 03). *)
Lemma c1_store_memset : forall (sp1 usp f V A vb S : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] -> mem_inv bsegs m ->
  0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz C1_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6 a7
             s2 s3 s4 (wz V) (wz A) s7 s8 (wz (sp1 - 96)) (wz S) s11 t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f hd w8 j0 j16 j1)
    (MS (mkR (wz C1_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz V) (wz A) s7 s8
             (wz (sp1 - 96)) (wz S) s11 t3 t4 t5 t6) F (wz C1_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C1_RA1, C1_RA2, e_asan_memset.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After the memset: s5 := S - 1, then __asan_memcpy(V + 32, input, len) with [len] the input left [rlen] if it is
    shorter than [S], else [S - 1] (GzioDecode's [vla_peek]). *)
Lemma c1_memcpy : forall (sp1 usp V A S rlen dp' : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 16 -> 0 <= rlen < 2 ^ 31 ->
  evt bsegs (eq (entry_st (wz C1_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz dp')
                   (wz (if S <=? rlen then S - 1 else rlen)) a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz (S - 1)) (wz A) s7
                   (wz dp') (wz (sp1 - 96)) (wz S) s11 t3 t4 t5 t6 F fc e_asan_memcpy m))
    (MS (mkR (wz C1_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4 s5 (wz A) s7
             (wz dp') (wz (sp1 - 96)) (wz S) s11 t3 t4 t5 t6) F (wz C1_RA2) fc None m (seg_rom bsegs)).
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

(** After the memcpy: the UBSan pointer check on the cell's last byte [A + (S - 1)] (`not a0,s6; ld a2,80(s1);
    bltu a0,s5` to the trap: not taken), then that byte := 0 (its inline shadow check with the shadow base just read
    from the frame: shadow 0, or a partial granule above the byte's offset), then gzputs(file, A) with the handle
    from the frame. *)
Lemma c1_nul_call : forall (sp1 usp f V A S : Z) (hd w8 : word) (j0 j16 j1 : list byte) (bsh bz : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  1 <= S <= 16 -> 0x7fff7f800000 <= A -> A + S <= sp1 ->
  bytes_at bsegs m (shad (A + S - 1)) [bsh] -> sh_ok bsh (A + S - 1) ->
  rw_cells bsegs m (A + S - 1) [C1 bz] ->
  evt bsegs (fun ms => exists (m' : mem) (a2' : word),
      ms = entry_st (wz C1_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz A) a2' a3 a4 a5 a6 a7
             s2 s3 s4 (wz (S - 1)) (wz A) s7 s8 (wz (sp1 - 96)) (wz S) s11 t3 t4 t5 t6 F fc HW_GZPUTS m'
      /\ munch [(A + S - 1, A + S)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (A + S - 1) [C1 (Z_to_bv 8 0)] /\ hframe m' sp1 f hd w8 j0 j16 j1)
    (MS (mkR (wz C1_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (S - 1)) (wz A) s7
             s8 (wz (sp1 - 96)) (wz S) s11 t3 t4 t5 t6) F (wz C1_RA3) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF MI S0 SPH HS AL AH SHB0 SHOK BZ.
  unfold hframe in HF |- *. unfold entry_st, C1_RA3, C1_RA4, HW_GZPUTS.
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
  (* `not a0,s6; ld a2,80(s1); bltu a0,s5,877f8`: ~A is not below S - 1 *)
  zstep. lstep. zstep. rewrite EX. ifF_s.
  zs1. replace (A + (S - 1)) with (A + S - 1) by lia.
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: lstep; lstep; zstep; zstep.
  all: apply evt_done; refine (ex_intro _ _ (ex_intro _ _ (conj eq_refl (conj MU (conj WM (conj MI (conj BZ HF))))))).
Qed.

(** After gzputs: the base back from the cell at sp1 + 128, the result kept in s5, then
    __asan_allocas_unpoison(V, sp1 - 96) (the saved sp from s9). *)
Lemma c1_ret_puts : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (eq (entry_st (wz C1_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 a0 s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C1_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C1_RA4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C1_RA4, C1_RA5, e_aunpoison.
  zstep. zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96 (from s9); a negative result (s5) goes to 0x8763c (`li s10,-1`, then the
    exit), any other to the join (`j 0x874a8`); no frame cell is read on the both image. *)
Lemma c1_ret_unpoison : forall (sp1 usp V rr : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 -> - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt bsegs
    (eq (if rr <? 0
         then MS (mkR (wz C1_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 s8 (wz (sp1 - 96)) (wz (-1)) s11 t3 t4 t5 t6)
                 F (wz loopP_exit) fc None m (seg_rom bsegs)
         else MS (mkR (wz C1_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6)
                 F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR (wz C1_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz rr) s6 s7 s8
             (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C1_RA5) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros S0 SPH RR.
  unfold C1_RA5, loopP_exit, loopP_join.
  zstep. zstep.
  destruct (Z.ltb_spec0 rr 0) as [N|N].
  - let K := fresh "K" in
    if_cases K; zify_cond K; rewrite ?signed_wz, ?land_w64 in K by lia;
      [clear K | exfalso; Z.div_mod_to_equations; lia].
    zstep. apply evt_done. reflexivity.
  - let K := fresh "K" in
    if_cases K; zify_cond K; rewrite ?signed_wz, ?land_w64 in K by lia;
      [exfalso; Z.div_mod_to_equations; lia | clear K].
    zstep. apply evt_done. reflexivity.
Qed.
