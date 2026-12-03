(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessCase3W — the machine stretches of the switch's case 3, gzread(file, cell, sz), on gzio_fuzzer's
    PATCHED ASan+UBSan harness (the both image)

    Plain evt lemmas, no runtime state, from the case's target (0x86ba8).  The both image's registers (g14a): s10
    the length [sz], s9 the saved sp, s6 the VLA's base, s5 its data and then gzread's result; s3 (the fake frame's
    shadow), s4, s7 are not written, and the handle is read from the frame's cell at sp1 + 72.
    - [c3_dec_0] / [c3_dec_e]: the size [sz], 8 with no byte left (`beqz s2`), else the input's next byte (the UBSan
      pointer check `li a0,-1; beq s8,a0` to the trap at 0x877b8 WALKED and not taken, its inline shadow check, the
      slow path for a partial granule); s10 := sz, to 0x86da0.
    - [c3_vla]: the VLA from 0x86da0: s9 := sp1 - 96, the cell's size [S = sz + 1] (g14a has no zero test; the
      model's [vsz1 sz] bytes are the cell's prefix), its size on the stack ([vla_R]: rounded up to 32, the mask 2032,
      [vla_sz_eq]) and two 32-byte redzones, below sp1 - 96; one probe store 4096 bytes down (`sd zero,0(sp)`, the
      loop's one round), sp := the VLA's base [V = sp1 - 160 - vla_R S] (s6), s5 := its data [V + 32], the call
      __asan_alloca_poison(V + 32, S).
    - [c3_store_call]: after the poison, `sd s6,128(s1)` (the frame's last-VLA cell := V), gzread(file, V + 32, sz)
      with the handle from the frame.
    - [c3_ret_read]: after gzread (`j 0x86ef0`), __asan_allocas_unpoison(V, sp1 - 96), the result kept in s5.
    - [c3_ret_unpoison]: after the unpoison, sp := sp1 - 96; a negative result goes to 0x8763c (`li s10,-1`, then
      the exit), any other to the join (`j 0x874a8`). *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessDefsP HarnessWalkS HarnessVlaK.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The stepper leaves closed arithmetic on literals unevaluated; [zfold] evaluates it (HarnessProP). *)
Ltac zground t :=
  lazymatch t with
  | Z0 => idtac
  | Zpos ?p => is_ground p
  | Zneg ?p => is_ground p
  | Z.add ?a ?b => zground a; zground b
  | Z.sub ?a ?b => zground a; zground b
  | Z.mul ?a ?b => zground a; zground b
  | Z.opp ?a => zground a
  | Z.modulo ?a ?b => zground a; zground b
  | Z.land ?a ?b => zground a; zground b
  | Z.lor ?a ?b => zground a; zground b
  | Z.b2z (Z.ltb ?a ?b) => zground a; zground b
  | Z.b2z (Z.eqb ?a ?b) => zground a; zground b
  end.
Ltac zfold1 t := zground t; let v := eval vm_compute in t in change t with v.
Ltac zfold :=
  repeat match goal with
  | |- context [Z.b2z ?c] => zfold1 (Z.b2z c)
  | |- context [Z.land ?a ?b] => zfold1 (Z.land a b)
  | |- context [Z.modulo ?a ?b] => zfold1 (Z.modulo a b)
  | |- context [Z.opp ?a] => lazymatch a with Zpos _ => zfold1 (Z.opp a) | _ => fail end
  | |- context [Z.add ?a ?b] => zfold1 (Z.add a b)
  end.
Ltac zs1 := zstep; zfold.

(** The return addresses of the case's three calls (g14a; the last one is on the case's tail 0x86ef0 .. 0x86f0c,
    which gzread's return reaches by `j 0x86ef0`). *)
Definition C3_RA1 : Z := 0x86df8.   (* after __asan_alloca_poison *)
Definition C3_RA2 : Z := 0x86e0c.   (* after gzread *)
Definition C3_RA3 : Z := 0x86f04.   (* after __asan_allocas_unpoison *)
Definition HW_GZREAD : Z := 0x8a780.   (* gzread *)

(** The state at 0x86da0, where the two size paths meet: s10 gzread's length [sz], s2 the input left, s8 its
    address; s3 is the fake frame's shadow (never written by the loop), s5 / s6 / s9 are the dispatch's leftovers
    (s9 the saved sp next, s6 the VLA's base and s5 its data). *)
Definition c3_mid_st (sp1 usp f k dp' rlen sz : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz dp') s9 (wz sz) s11
          t3 t4 t5 t6) F (wz 0x86da0) fc None m (seg_rom bsegs).

(** No byte left: `beqz s2` to `li s10,8`. *)
Lemma c3_dec_0 : forall (sp1 usp f dp k b : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  evt bsegs (eq (c3_mid_st sp1 usp f k (dp + 1) 0 8 ra gp tp t0 t1 t2 a0 a1 a2 (wz 2147450880) a4 a5 a6 a7
                   (wz (zlen [b])) s6v (wz dp) s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86ba8 sp1 usp f dp k b [] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. unfold byte_case_st, case_st, c3_mid_st.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. apply evt_done. reflexivity.
Qed.

(** A byte [e] at [dp + 1]: the UBSan pointer check on [dp + 1] (walked, not taken), its inline shadow check
    (shadow 0, or a partial granule whose count is above the byte's offset, which the slow path accepts), then
    s10 := e, s8 := dp + 2, s2 := the input left, to 0x86da0. *)
Lemma c3_dec_e : forall (lo usp sp1 f dp k b e : Z) (d2 : list Z) (bsh : byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt bsegs (fun ms => exists a0' a1' : word,
      ms = c3_mid_st sp1 usp f k (dp + 2) (zlen d2) e ra gp tp t0 t1 t2 a0' a1' a2 (wz 2147450880) a4 a5 a6 a7
             (wz (zlen (b :: e :: d2))) s6v (wz dp) s11v t3 t4 t5 t6 F fc m)
    (byte_case_st 0x86ba8 sp1 usp f dp k b (e :: d2) ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc
       m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold byte_case_st, case_st, c3_mid_st.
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
  (* `li a0,-1; beq s8,a0,877b8`: dp + 1 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; rewrite ?EB.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
  all: apply evt_done; do 2 eexists; reflexivity.
Qed.

(** The VLA from 0x86da0, for gzread's length [sz] (0 to 255) and a cell of [S = sz + 1] bytes (g14a: `mv s9,sp;
    add a1,s10,1; li a0,32`, then the size masked with 2032): s9 := sp1 - 96, its base [sp1 - 160 - vla_R S]
    32-aligned (s6), one probe store at sp1 - 4192, then __asan_alloca_poison(sp1 - 128 - vla_R S, S) with sp at the
    base (s5 the data). *)
Lemma c3_vla : forall (sp1 usp lo f k dp' rlen sz S : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 0 <= sz <= 255 ->
  S = sz + 1 -> stk bsegs m lo (sp1 - 96) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (jp : list byte) (a2' : word),
      ms = entry_st (wz C3_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (sp1 - 128 - vla_R S))
             (wz S) a2' a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k)
             (wz (sp1 - 128 - vla_R S)) (wz (sp1 - 160 - vla_R S)) (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz sz)
             s11 t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp1 - 4192)
      /\ rw_cells bsegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c3_mid_st sp1 usp f k dp' rlen sz ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HSZ HS1 ST MI. subst S.
  unfold c3_mid_st, entry_st, C3_RA1, e_apoison.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 - 4192, sp1 - 96)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB bsegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  replace (sp1 - 96 + -4096) with (sp1 + -4192) in FR, ST by lia.
  do 13 zs1.
  rewrite ?land_w64.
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

(** After __asan_alloca_poison: `sd s6,128(s1)` (the last-VLA cell := the base [V]), `ld a0,72(s1)` (the handle
    from the frame), then gzread(file, V + 32, sz). *)
Lemma c3_store_call : forall (sp1 usp f V A vb sz : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] -> mem_inv bsegs m ->
  0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz C3_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz A) (wz sz) a3 a4 a5 a6 a7
             s2 s3 s4 (wz A) (wz V) s7 s8 (wz (sp1 - 96)) (wz sz) s11 t3 t4 t5 t6 F fc HW_GZREAD m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f hd w8 j0 j16 j1)
    (MS (mkR (wz C3_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz A)
             (wz V) s7 s8 (wz (sp1 - 96)) (wz sz) s11 t3 t4 t5 t6) F (wz C3_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C3_RA1, C3_RA2, HW_GZREAD.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  lstep. lstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After gzread (`j 0x86ef0`, the case's tail): the base back from the cell at sp1 + 128, the result kept
    in s5, then __asan_allocas_unpoison(V, sp1 - 96) (the saved sp from s9). *)
Lemma c3_ret_read : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (eq (entry_st (wz C3_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 a0 s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C3_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C3_RA2) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C3_RA2, C3_RA3, e_aunpoison.
  zstep. zstep. zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96 (from s9); a negative result (s5) goes to 0x8763c (`li s10,-1`, then the
    exit), any other to the join (`j 0x874a8`); no frame cell is read on the both image. *)
Lemma c3_ret_unpoison : forall (sp1 usp V rr : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 -> - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt bsegs
    (eq (if rr <? 0
         then MS (mkR (wz C3_RA3) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 s8 (wz (sp1 - 96)) (wz (-1)) s11 t3 t4 t5 t6)
                 F (wz loopP_exit) fc None m (seg_rom bsegs)
         else MS (mkR (wz C3_RA3) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6)
                 F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR (wz C3_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz rr)
             s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C3_RA3) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros S0 SPH RR.
  unfold C3_RA3, loopP_exit, loopP_join.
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
