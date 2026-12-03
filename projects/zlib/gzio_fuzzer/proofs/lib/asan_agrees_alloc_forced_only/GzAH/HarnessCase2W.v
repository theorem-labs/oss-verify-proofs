(* SPDX-License-Identifier: MIT *)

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
Definition C2_RA1 : Z := 0x86dc0.   (* after __asan_alloca_poison *)
Definition C2_RA2 : Z := 0x86dd4.   (* after __asan_memset *)
Definition C2_RA3 : Z := 0x86df0.   (* after __asan_memcpy *)
Definition C2_RA4 : Z := 0x86e24.   (* after gzfwrite *)
Definition C2_RA5 : Z := 0x86e38.   (* after __asan_allocas_unpoison *)
Definition HW_GZFWRITE : Z := 0x89650.   (* gzfwrite *)

(** The state at 0x868a0, after s9 := 8 and the handle's store: the case's registers. *)
Definition c2_dec_st (sp1 usp f dp k : Z) (b : Z) (d' : list Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem) :=
  byte_case_st 0x868a0 sp1 usp f dp k b d' hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz 8) t3 t4 t5 t6 F fc m.

(** The state at 0x86d5c, where the size paths meet: a3 the size [sz], s9 the count [nit], s2 the input left, s7 its
    address, s3 the frame's shadow, the handle [hd] in s10 (its copy at sp1 + 80). *)
Definition c2_mid_st (sp1 usp f k dp' rlen sz nit : Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 (wz sz) a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') s8 (wz nit) hd (wz 2147450880)
          t3 t4 t5 t6) F (wz 0x86d5c) fc None m (seg_rom asegs).

(** From the case's target: s9 := 8, then `sd s10,80(s1)`: the handle into the frame's cell at sp1 + 80 (read back
    before gzfwrite). *)
Lemma c2_spill : forall (sp1 usp f dp k b : Z) (d' : list Z) (hd : word) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m0 : mem,
      ms = c2_dec_st sp1 usp f dp k b d' hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m0
      /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0 /\ hframe m0 sp1 f j0 j1 (le8 hd))
    (byte_case_st 0x86898 sp1 usp f dp k b d' hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH.
  unfold hframe in HF. unfold c2_dec_st, byte_case_st, case_st.
  pose proof (munch_refl [(sp1 + 80, sp1 + 88)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. lstep.
  pose proof (hspill_frame _ sp1 f hd j0 j1 HF) as (HF0 & _).
  apply evt_done. eexists. split; [reflexivity |]. split; [exact MU |]. split; [exact WM |]. split; [exact MI | exact HF0].
Qed.

(** No byte left: `beqz s2` to `li a3,8`. *)
Lemma c2_dec_0 : forall (sp1 usp f dp k b : Z) (hd : word) (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word)
    F fc (m : mem),
  evt asegs (eq (c2_mid_st sp1 usp f k (dp + 1) 0 8 8 hd ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 (wz (zlen [b])) (wz dp)
                   t3 t4 t5 t6 F fc m))
    (c2_dec_st sp1 usp f dp k b [] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. unfold c2_dec_st, byte_case_st, case_st, c2_mid_st.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** One byte [e] at [dp + 1], the last: its inline shadow check (as case 1's), a3 := (e & 15) + 1, then `bne s5,2`
    falls through: s2 := 0, nitems 8. *)
Lemma c2_dec_1 : forall (lo usp sp1 f dp k b e : Z) (bsh : byte) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen [b; e] <= lo -> 0x7fff7f800000 <= lo -> lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt asegs (fun ms => exists a0' a1' a2' : word,
      ms = c2_mid_st sp1 usp f k (dp + 2) 0 (Z.land e 15 + 1) 8 hd ra gp tp t0 t1 t2 a0' a1' a2' a4 a5 a6 a7
             (wz (zlen [b; e])) (wz dp) t3 t4 t5 t6 F fc m)
    (c2_dec_st sp1 usp f dp k b [e] hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold c2_dec_st, byte_case_st, case_st, c2_mid_st.
  change (zlen [e]) with 1. change (zlen [b; e]) with 2. change (zlen [b; e]) with 2 in DLO.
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
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; rewrite ?EB; zstep; zstep; zstep; zstep; zstep.
  all: if_false.
  all: zstep; zstep.
  all: rewrite ?EB; apply evt_done; do 3 eexists; reflexivity.
Qed.

(** Two bytes [e], [e2] at [dp + 1], [dp + 2]: the first as in [c2_dec_1], then `bne s5,2` to 0x86d38: the second's
    inline shadow check, s9 := (e2 & 15) + 1, s2 := the input left after both. *)
Lemma c2_dec_2 : forall (lo usp sp1 f dp k b e e2 : Z) (d2 : list Z) (bsh bsh2 : byte) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e :: e2 :: d2) <= lo -> 0x7fff7f800000 <= lo ->
  lo < 2 ^ 47 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  bytes_at asegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at asegs m (shad (dp + 2)) [bsh2] -> sh_ok bsh2 (dp + 2) ->
  evt asegs (fun ms => exists a0' a1' a2' : word,
      ms = c2_mid_st sp1 usp f k (dp + 3) (zlen d2) (Z.land e 15 + 1) (Z.land e2 15 + 1) hd ra gp tp t0 t1 t2 a0' a1'
             a2' a4 a5 a6 a7 (wz (zlen (b :: e :: e2 :: d2))) (wz dp) t3 t4 t5 t6 F fc m)
    (c2_dec_st sp1 usp f dp k b (e :: e2 :: d2) hd ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros RE RE2 DP DLO LOS LOH BY SHB0 SHOK BY2 SHB2 SHOK2.
  unfold c2_dec_st, byte_case_st, case_st, c2_mid_st.
  assert (ZL : zlen (b :: e :: e2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: e2 :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E32 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0, SHB2.
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]).
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]).
  assert (SR2 : ro_cells asegs m ((dp + 2) / 8 + 2147450880) [C1 bsh2])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB2]).
  assert (DR2 : ro_cells asegs m (dp + 2) [C1 (Z_to_bv 8 e2)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY2]).
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (EB2 : bv_unsigned (Z_to_bv 8 e2) = e2) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (BB2 : bv_unsigned bsh2 < 8) by (destruct SHOK2 as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL2 : Z.land (dp + 2) 7 = (dp + 2) mod 8)
    by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB82.
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; rewrite ?EB; zstep; zstep; zstep; zstep; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  all: zstep; rewrite E32; zstep; zstep; rewrite (sxb_small bsh2) by lia; zstep.
  all: destruct SHOK2 as [H02 | (H12 & H22)];
    [rewrite H02; if_false | ifT; zstep; rewrite EL2; zstep; ifF_s; zstep].
  all: zstep; rewrite ?EB2; zstep; zstep; zstep; zstep.
  all: replace (zlen (b :: e :: e2 :: d2) + -3) with (zlen d2) by lia.
  all: rewrite ?EB, ?EB2; apply evt_done; do 3 eexists; reflexivity.
Qed.

Lemma c2_pre : forall (sp1 usp f k dp' rlen sz nit : Z) (hd : word) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists (m' : mem) (j0a : list byte),
      ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 (wz sz) a4 a5 a6 a7
                   (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz nit) hd
                   (wz 2147450880) t3 t4 t5 t6) F (wz 0x86d64) fc None m' (seg_rom asegs)
      /\ munch [(sp1 + 24, sp1 + 32)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' sp1 [CB 24 j0a; C8 (wz sz); C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f);
                                C8 (wz f); C8 (wz 2147450880); CB 8 j2; CB 32 j1; C8 (wz f)])
    (c2_mid_st sp1 usp f k dp' rlen sz nit hd ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s5 s8 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SPH.
  unfold hframe in HF. unfold c2_mid_st.
  apply (rw_cells_split_CB asegs _ _ [] 32 _ _ [24; 8]%nat) in HF; [| reflexivity]. cbn [mk_CB_cells app] in HF.
  pose proof (munch_refl [(sp1 + 24, sp1 + 32)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zs1. lstep.
  apply evt_done. do 2 eexists. split; [reflexivity |]. split; [exact MU |]. split; [exact WM |].
  split; [exact MI | exact HF].
Qed.

(** The VLA's size on the stack as case 2 computes it: HarnessVlaK's [vla_sz_expr] masked with 0xff0 (`lui a0,0x1;
    addw a2,a0,-16`); the stepper's 64-bit wraps are [Z.land _ (2 ^ 64 - 1)]. *)
Definition vla_sz2_expr (S : Z) : Z :=
  Z.land
    (Z.land (Z.land (Z.land (Z.b2z (Z.land (32 + - Z.land S 31 + -32) 18446744073709551615 <? 1) + -1) 18446744073709551615)
             (Z.land (32 + - Z.land S 31) 18446744073709551615) + S + 79) 18446744073709551615)
    4080.

Lemma land_mff0 : forall x, 0 <= x < 2 ^ 12 -> Z.land x 4080 = 16 * (x / 16).
Proof.
  intros x Hx. change 4080 with (Z.ldiff (Z.ones 12) (Z.ones 4)).
  rewrite Z.ldiff_land, Z.land_assoc, Z.land_ones by lia. rewrite Z.mod_small by lia.
  rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  change (2 ^ 4) with 16. lia.
Qed.

Lemma vla_sz2_eq : forall S, 0 <= S <= 3000 -> vla_sz2_expr S = vla_R S + 64.
Proof.
  intros S HS. unfold vla_sz2_expr, vla_R. rewrite ?land_m64. change 18446744073709551616 with (2 ^ 64).
  assert (E31 : Z.land S 31 = S mod 32) by (change 31 with (Z.ones 5); rewrite Z.land_ones by lia; reflexivity).
  rewrite E31.
  pose proof (Z.mod_pos_bound S 32 ltac:(lia)) as RB.
  pose proof (Z.div_mod S 32 ltac:(lia)) as DM.
  set (r := S mod 32) in *. set (q := S / 32) in *.
  destruct (Z.eq_dec r 0) as [E0|E0].
  - assert (X0 : (32 + - r + -32) mod 2 ^ 64 = 0) by (rewrite E0; reflexivity).
    rewrite X0. change (Z.b2z (0 <? 1) + -1) with 0. rewrite Z.mod_0_l, Z.land_0_l by lia.
    rewrite (Z.mod_small (0 + S + 79)) by lia. rewrite land_mff0 by lia.
    rewrite E0 in DM. Z.div_mod_to_equations. lia.
  - assert (X1 : (32 + - r + -32) mod 2 ^ 64 = 2 ^ 64 - r).
    { replace (32 + - r + -32) with ((2 ^ 64 - r) + (-1) * 2 ^ 64) by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite X1. rewrite (proj2 (Z.ltb_ge (2 ^ 64 - r) 1)) by lia. change (Z.b2z false + -1) with (-1).
    assert (X2 : (-1) mod 2 ^ 64 = Z.ones 64) by reflexivity. rewrite X2.
    rewrite (Z.mod_small (32 + - r)) by lia. rewrite (Z.land_comm (Z.ones 64)), Z.land_ones by lia.
    rewrite (Z.mod_small (32 + - r)) by lia.
    rewrite (Z.mod_small (32 + - r + S + 79)) by lia. rewrite land_mff0 by lia.
    Z.div_mod_to_equations. lia.
Qed.

(** The VLA from 0x86d64 (after [c2_pre]), for a cell of [S = sz * nit] bytes (1 to 256): its base
    [V = sp1 - 160 - vla_R S], one probe store at sp1 - 4192, then __asan_alloca_poison(V + 32, S) with sp at the
    base; s5 := the data, s10 := the base, s11 := [S]. *)
Lemma c2_vla : forall (sp1 usp lo f k dp' rlen sz nit : Z) (hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s5 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= sz <= 16 -> 1 <= nit <= 16 ->
  stk asegs m lo (sp1 - 96) -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz C2_RA1) (wz (sp1 - 160 - vla_R (sz * nit))) gp tp t0 t1 t2 (wz usp) (wz sp1)
             (wz (sp1 - 128 - vla_R (sz * nit))) (wz (sz * nit)) (wz 4080) (wz sz) a4 a5 a6 a7
             (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (sp1 - 128 - vla_R (sz * nit))) (wz JT_P) (wz dp')
             (wz (sp1 - 96)) (wz nit) (wz (sp1 - 160 - vla_R (sz * nit))) (wz (sz * nit)) t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp1 - 4192)
      /\ rw_cells asegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 (wz sz) a4 a5 a6 a7
             (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz nit) hd
             (wz 2147450880) t3 t4 t5 t6) F (wz 0x86d64) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros S32 LO LOS SPH HSZ HNI ST MI.
  unfold entry_st, C2_RA1, e_apoison.
  assert (HS : 1 <= sz * nit <= 256) by nia.
  pose proof (vla_R_facts (sz * nit) ltac:(lia)) as (RB1 & RB2).
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(sp1 - 4192, sp1 - 96)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  carve_frame 4096%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 4096 _ [] [8; 4088]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  replace (sp1 - 96 + -4096) with (sp1 + -4192) in FR, ST by lia.
  zs1. replace (nit * sz) with (sz * nit) by lia.
  do 14 zs1.
  match goal with |- context [Z.land ?x 4080] => change (Z.land x 4080) with (vla_sz2_expr (sz * nit)) end.
  rewrite (vla_sz2_eq (sz * nit)) by lia.
  rewrite ?(land_m64 (sp1 + -96 + - (vla_R (sz * nit) + 64))). rewrite (Z.mod_small (sp1 + -96 + - (vla_R (sz * nit) + 64))) by lia.
  rewrite (land_m32 (sp1 + -96 + - (vla_R (sz * nit) + 64))) by lia.
  replace (32 * ((sp1 + -96 + - (vla_R (sz * nit) + 64)) / 32)) with (sp1 - 160 - vla_R (sz * nit))
    by (Z.div_mod_to_equations; lia).
  zs1. lstep. zstep. ifF_s.
  do 5 zs1.
  replace (sp1 - 160 - vla_R (sz * nit) + 32) with (sp1 - 128 - vla_R (sz * nit)) by lia.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST| exact FR].
Qed.

Lemma c2_frame_cells : forall (m : mem) (sp1 f : Z) (w : word) (j0a j1 j2 : list byte),
  rw_cells asegs m sp1 [CB 24 j0a; C8 w; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f);
                        C8 (wz 2147450880); CB 8 j2; CB 32 j1; C8 (wz f)] ->
  hframe m sp1 f (j0a ++ le8 w) j1 j2 /\ rw_cells asegs m (sp1 + 24) [C8 w].
Proof.
  intros m sp1 f w j0a j1 j2 H. split.
  - unfold hframe. pose proof H as ((WF & BY) & WR).
    cbn [cells_wf cell_wf] in WF. destruct WF as (L0 & _ & _ & _ & _ & _ & _ & _ & L2 & L1 & _).
    refine (conj (conj _ _) WR).
    + cbn [cells_wf cell_wf]. rewrite length_app, L0, length_le8.
      repeat split; try exact L2; try exact L1; try exact I.
    + cbn [cells_bytes cbytes] in BY |- *. rewrite <- app_assoc. exact BY.
  - pose proof (proj1 (rw_cells_app m sp1 [CB 24 j0a] _) H) as [_ H2].
    pose proof (proj1 (rw_cells_app m _ [C8 w] _) H2) as [H3 _].
    cbn [cells_size csize] in H3. replace (sp1 + Z.of_nat 24) with (sp1 + 24) in H3 by lia. exact H3.
Qed.

(** After __asan_alloca_poison: `sd s10,128(s1)` (the last-VLA cell := the base [V]), then
    __asan_memset(V + 32, 0, S) (harness patch 03). *)
Lemma c2_store_memset : forall (sp1 usp f V A vb S : Z) (w24 : word) (j0 j1 j2 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 128) [C8 (wz vb)] -> rw_cells asegs m (sp1 + 24) [C8 w24] ->
  mem_inv asegs m -> 0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C2_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6 a7
             s2 s3 s4 (wz A) s6 s7 (wz (sp1 - 96)) s9 (wz V) (wz S) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f j0 j1 j2
      /\ rw_cells asegs m' (sp1 + 24) [C8 w24])
    (MS (mkR (wz C2_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz A) s6 s7
             (wz (sp1 - 96)) s9 (wz V) (wz S) t3 t4 t5 t6) F (wz C2_RA1) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF HV HZ MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C2_RA1, C2_RA2, e_asan_memset.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV|]. split; [exact HF | exact HZ].
Qed.

(** After the memset: s10 := S - 1, then __asan_memcpy(V + 32, input, len) with [len] the input left [rlen] (s2) if
    it is shorter than [S], else [S - 1] (GzioDecode's [vla_peek]). *)
Lemma c2_memcpy : forall (sp1 usp V A S rlen dp' : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s9 s10 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 256 -> 0 <= rlen < 2 ^ 31 ->
  evt asegs (eq (entry_st (wz C2_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz dp')
                   (wz (if S <=? rlen then S - 1 else rlen)) a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz A) s6 (wz dp')
                   (wz (sp1 - 96)) s9 (wz (S - 1)) (wz S) t3 t4 t5 t6 F fc e_asan_memcpy m))
    (MS (mkR (wz C2_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz A) s6
             (wz dp') (wz (sp1 - 96)) s9 s10 (wz S) t3 t4 t5 t6) F (wz C2_RA2) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HS HR.
  unfold entry_st, C2_RA2, C2_RA3, e_asan_memcpy.
  zs1. zs1. zstep.
  destruct (Z.leb_spec S rlen) as [L|L].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    zs1. zs1. zs1. zs1. apply evt_done. replace (S + -1) with (S - 1) by lia. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
    zs1. zs1. zs1. apply evt_done. replace (S + -1) with (S - 1) by lia. reflexivity.
Qed.

Lemma c2_nul_call : forall (sp1 usp f V A S sz nit : Z) (hd : word) (j0 j1 j2 : list byte) (bsh bz : byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f j0 j1 j2 -> rw_cells asegs m (sp1 + 24) [C8 (wz sz)] -> rw_cells asegs m (sp1 + 80) [C8 hd] ->
  mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 256 -> 0x7fff7f800000 <= A -> A + S <= sp1 ->
  bytes_at asegs m (shad (A + S - 1)) [bsh] -> sh_ok bsh (A + S - 1) ->
  rw_cells asegs m (A + S - 1) [C1 bz] ->
  evt asegs (fun ms => exists m' : mem,
      ms = entry_st (wz C2_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz sz) (wz nit) hd a4 a5 a6 a7
             s2 s3 s4 (wz A) s6 s7 (wz (sp1 - 96)) (wz nit) hd (wz 2147450880) t3 t4 t5 t6 F fc HW_GZFWRITE m'
      /\ munch [(A + S - 1, A + S)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (A + S - 1) [C1 (Z_to_bv 8 0)] /\ hframe m' sp1 f j0 j1 j2
      /\ rw_cells asegs m' (sp1 + 24) [C8 (wz sz)])
    (MS (mkR (wz C2_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz A) s6 s7
             (wz (sp1 - 96)) (wz nit) (wz (S - 1)) (wz S) t3 t4 t5 t6) F (wz C2_RA3) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HF HZ H80 MI S0 SPH HS AL AH SHB0 SHOK BZ.
  unfold hframe in HF |- *. unfold entry_st, C2_RA3, C2_RA4, HW_GZFWRITE.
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
  zstep. rewrite E3. lstep. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: lstep; zstep; lstep; zstep; lstep; zstep; zstep.
  all: apply evt_done; refine (ex_intro _ _ (conj eq_refl (conj MU (conj WM (conj MI (conj BZ (conj HF HZ))))))).
Qed.

(** After gzfwrite: the base back from the cell at sp1 + 128, the result kept in s5, then
    __asan_allocas_unpoison(V, sp1 - 96). *)
Lemma c2_ret_fwrite : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs (eq (entry_st (wz C2_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 a0 s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C2_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
             (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C2_RA4) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C2_RA4, C2_RA5, e_aunpoison.
  zstep. zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96; a result of 0 goes to the exit with -1 in s9, any other to the join
    (`j 0x86ef4`, s2 kept). *)
Lemma c2_ret_unpoison : forall (sp1 usp V rr : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 -> - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt asegs
    (eq (if rr =? 0
         then MS (mkR (wz C2_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 (wz (sp1 - 96)) (wz (-1)) s10 s11 t3 t4 t5 t6)
                 F (wz loopP_exit) fc None m (seg_rom asegs)
         else MS (mkR (wz C2_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
                      (wz rr) s6 s7 (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6)
                 F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR (wz C2_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz rr) s6 s7
             (wz (sp1 - 96)) s9 s10 s11 t3 t4 t5 t6) F (wz C2_RA5) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros S0 SPH RR.
  unfold C2_RA5, loopP_exit, loopP_join.
  zstep. zstep.
  destruct (Z.eqb_spec rr 0) as [E|N].
  - subst rr. if_true. zstep. apply evt_done. reflexivity.
  - let K := fresh "K" in
    if_cases K; zify_cond K; rewrite ?land_w64 in K; [exfalso; Z.div_mod_to_equations; lia | clear K].
    zstep. apply evt_done. reflexivity.
Qed.
