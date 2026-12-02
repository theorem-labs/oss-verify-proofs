(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessCase114W — the machine stretches of the switch's case 11/4, gzprintf(file, cell), on gzio_fuzzer's
    PATCHED ASan+UBSan harness (the both image)

    Plain evt lemmas, no runtime state, from 0x86994 (GzBH/HarnessCase11W's [c11_sel_st], the selector 4).  The
    cell is case 1's VLA with the size in s11, the base in s5 and the data in s10 (as 11/3's); no NUL store (the
    memset's zero stays last), and a loop makes each '%' among the cell's first [S - 1] bytes a '!' before gzprintf
    takes the cell as its format.  On the both image the loop counts UP in a1 against s5 = S - 1 (asan counted s5
    down), keeps the shadow base in a7 (loaded once from the frame's cell at sp1 + 80, before the loop) and ~A in
    a2, and each round starts with the UBSan pointer check `bltu a2,a1` (to the trap at 0x877b8: WALKED, not taken).
    The handle is read from the frame before the call.
    - [c114_dec_0] / [c114_dec_e]: the cell's size [S], 8 with no byte left, else the next byte's low nibble plus 1
      (the UBSan pointer check on its address walked, its inline shadow check), in s11, to 0x872b0.
    - [c114_vla], [c114_store_memset]: case 1's [c1_vla] and [c1_store_memset] with 11/3's registers.
    - [c114_memcpy]: after the memset, s6 := S - 1, s5 := its zero extension, then __asan_memcpy(V + 32, input,
      len).
    - [c114_loop], [c114_fmt]: the '%' loop and gzprintf(file, A).
    - [c114_ret_printf], [c114_ret_unpoison]: the shared tail at 0x871e0 (case 19's on the g14a image). *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode.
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

(** The return addresses of the sub-operation's five calls (the last is case 19's: the tail at 0x871e0 is shared). *)
Definition C114_RA1 : Z := 0x87304.   (* after __asan_alloca_poison *)
Definition C114_RA2 : Z := 0x87318.   (* after __asan_memset *)
Definition C114_RA3 : Z := 0x8733c.   (* after __asan_memcpy *)
Definition C114_RA4 : Z := 0x873bc.   (* after gzprintf *)
Definition C114_RA5 : Z := 0x871ec.   (* after __asan_allocas_unpoison *)

(** The state at 0x872b0, where the two size paths meet: s11 the cell's size [S], s3 the input left, s8 its address;
    s2 is the fake frame's shadow, s5 / s6 / s9 / s10 leftovers. *)
Definition c114_mid_st (sp1 usp f k dp' rlen S : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s10 t3 t4 t5 t6 : word) F fc (m : mem) : machine_state :=
  MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
          (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k) s5 s6 (wz JT_P) (wz dp') s9 s10 (wz S)
          t3 t4 t5 t6) F (wz 0x872b0) fc None m (seg_rom bsegs).

(** No byte left after the selector: `beqz s3` to `li s11,8`. *)
Lemma c114_dec_0 : forall (sp1 usp f k dp e : Z)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 4 ->
  evt bsegs (eq (c114_mid_st sp1 usp f k (dp + 2) 0 8 ra gp tp t0 t1 t2 (wz 4) (wz 3) a2 (wz 2147450880) a4 a5 a6 a7
                   s5 s6 (wz dp) s10 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m))
    (c11_sel_st sp1 usp f k dp 0 e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s5 s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM. unfold c11_sel_st, c114_mid_st. rewrite HM.
  zstep. if_true. zs1. zstep. if_false. zs1. zstep. if_true. zstep. if_true. zs1.
  apply evt_done. reflexivity.
Qed.

(** A byte [e2] at [dp + 2]: the UBSan pointer check on [dp + 2] (walked, not taken), its inline shadow check, then
    s11 := (e2 & 15) + 1. *)
Lemma c114_dec_e : forall (lo usp sp1 f dp k b e e2 : Z) (d2 : list Z) (bsh : byte)
    (ra gp tp t0 t1 t2 a2 a4 a5 a6 a7 s6 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  e mod 5 = 4 -> 0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e :: e2 :: d2) <= lo -> 0x7fff7f800000 <= lo ->
  lo < 2 ^ 47 ->
  bytes_at bsegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at bsegs m (shad (dp + 2)) [bsh] -> sh_ok bsh (dp + 2) ->
  evt bsegs (fun ms => exists a0' a1' : word,
      ms = c114_mid_st sp1 usp f k (dp + 3) (zlen d2) (Z.land e2 15 + 1) ra gp tp t0 t1 t2 a0' a1' a2 (wz 2147450880)
             a4 a5 a6 a7 (wz (zlen (b :: e :: e2 :: d2))) s6 (wz dp) s10 t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc m)
    (c11_sel_st sp1 usp f k dp (zlen (e2 :: d2)) e ra gp tp t0 t1 t2 a2 a4 a5 a6 a7
       (wz (zlen (b :: e :: e2 :: d2))) s6 s10 s11 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HM RE DP DLO LOS LOH BY SHB0 SHOK.
  unfold c11_sel_st, c114_mid_st. rewrite HM.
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
  zstep. if_true. zs1. zstep. if_false. zs1. zstep. if_true. zstep.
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

(** The VLA from 0x872b0 (case 1's [c1_vla]; s9 := sp1 - 96, s5 := the base, s10 := the data). *)
Lemma c114_vla : forall (sp1 usp lo f k dp' rlen S : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s10 t3 t4 t5 t6 : word) F fc (m : mem),
  sp1 mod 32 = 0 -> lo + 4192 <= sp1 -> 0x7fff7f800000 <= lo -> sp1 + 136 <= 2 ^ 47 -> 1 <= S <= 16 ->
  stk bsegs m lo (sp1 - 96) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (jp : list byte),
      ms = entry_st (wz C114_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1)
             (wz (sp1 - 128 - vla_R S)) (wz S) a2 a3 a4 a5 a6 a7 (wz rlen) (wz (f ≫ 3 + 2147450880)) (wz k)
             (wz (sp1 - 160 - vla_R S)) s6 (wz JT_P) (wz dp') (wz (sp1 - 96)) (wz (sp1 - 128 - vla_R S)) (wz S)
             t3 t4 t5 t6 F fc e_apoison m'
      /\ munch [(sp1 - 4192, sp1 - 96)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m' /\ stk bsegs m' lo (sp1 - 4192)
      /\ rw_cells bsegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp])
    (c114_mid_st sp1 usp f k dp' rlen S ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s9 s10 t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros S32 LO LOS SPH HS ST MI.
  unfold c114_mid_st, entry_st, C114_RA1, e_apoison.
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
Lemma c114_store_memset : forall (sp1 usp f V A vb S : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] -> mem_inv bsegs m ->
  0 <= V -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (fun ms => exists m' : mem,
      ms = entry_st (wz C114_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz 0) (wz S) a3 a4 a5 a6 a7
             s2 s3 s4 (wz V) s6 s7 s8 (wz (sp1 - 96)) (wz A) (wz S) t3 t4 t5 t6 F fc e_asan_memset m'
      /\ munch [(sp1 + 128, sp1 + 136)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' (sp1 + 128) [C8 (wz V)] /\ hframe m' sp1 f hd w8 j0 j16 j1)
    (MS (mkR (wz C114_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz V) s6 s7 s8
             (wz (sp1 - 96)) (wz A) (wz S) t3 t4 t5 t6) F (wz C114_RA1) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HF HV MI V0 S0 SPH.
  unfold hframe in HF |- *. unfold entry_st, C114_RA1, C114_RA2, e_asan_memset.
  pose proof (munch_refl [(sp1 + 128, sp1 + 136)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  lstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HV| exact HF].
Qed.

(** After the memset: s6 := S - 1, s5 := its zero extension, then __asan_memcpy(V + 32, input, len). *)
Lemma c114_memcpy : forall (sp1 usp V A S rlen dp' : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s9 t3 t4 t5 t6 : word) F fc (m : mem),
  1 <= S <= 16 -> 0 <= rlen < 2 ^ 31 ->
  evt bsegs (eq (entry_st (wz C114_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz dp')
                   (wz (if S <=? rlen then S - 1 else rlen)) a3 a4 a5 a6 a7 (wz rlen) s3 s4 (wz (S - 1)) (wz (S - 1)) s7
                   (wz dp') s9 (wz A) (wz S) t3 t4 t5 t6 F fc e_asan_memcpy m))
    (MS (mkR (wz C114_RA2) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4 s5 s6 s7
             (wz dp') s9 (wz A) (wz S) t3 t4 t5 t6) F (wz C114_RA2) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HS HR.
  unfold entry_st, C114_RA2, C114_RA3, e_asan_memcpy.
  zs1. zs1. zs1.
  replace (Z.land (S + -1) 4294967295) with (S - 1)
    by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones, Z.mod_small by lia; lia).
  (* g14a's stepper: the 32-bit wrap as [mod 2 ^ 32] *)
  rewrite ?(Z.mod_small (S + -1) 4294967296) by lia.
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

(** The loop at 0x87354: from round [i] with a1 = i, a0 = a3 = A + i, a2 = ~A, a7 the shadow base and s5 = n, each
    round checks the pointer (UBSan: `bltu a2,a1` to the trap, not taken: ~A is far above i), checks the byte's
    shadow (zero, or a partial granule above its offset), loads it, and if it is '%' checks the shadow again and
    stores '!'; the loop leaves to 0x873b0 with every '%' among the cell's first [n] bytes made '!', its writes
    inside [A, A + n). *)
Lemma c114_loop : forall (j i n : nat) (P : machine_state -> Prop) (m0 m : mem) (A : Z) (l : list Z)
    (ra sp gp tp t0 t1 t2 s0v s1v a4 a5 a6 s2v s3v s4v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  (i + S j = n)%nat -> (n <= length l)%nat -> Forall (fun c => 0 <= c < 256) l ->
  0x7fff7f800000 <= A -> A + Z.of_nat n < 2 ^ 47 ->
  u8arr bsegs m A (gz_bytes (pct_uptoA i l)) -> mem_inv bsegs m -> munch [(A, A + Z.of_nat n)] m0 m ->
  wmono bsegs m0 m ->
  (forall k, 0 <= k < Z.of_nat n -> exists bsh, bytes_at bsegs m0 (shad (A + k)) [bsh] /\ sh_ok bsh (A + k)) ->
  (forall (m' : mem) (a4' a5' a6' : word), u8arr bsegs m' A (gz_bytes (pct_uptoA n l)) -> mem_inv bsegs m' ->
     munch [(A, A + Z.of_nat n)] m0 m' -> wmono bsegs m0 m' ->
     evt bsegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz (A + Z.of_nat n)) (wz (Z.of_nat n))
                          (wz (18446744073709551615 - A)) (wz (A + Z.of_nat n)) a4' a5' a6' (wz 2147450880)
                          s3v s2v s4v (wz (Z.of_nat n)) s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                     F (wz 0x873b0) fc None m' (seg_rom bsegs))) ->
  evt bsegs P (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz (A + Z.of_nat i)) (wz (Z.of_nat i))
                       (wz (18446744073709551615 - A)) (wz (A + Z.of_nat i)) a4 a5 a6 (wz 2147450880)
                       s3v s2v s4v (wz (Z.of_nat n)) s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
                  F (wz 0x87354) fc None m (seg_rom bsegs)).
Proof.
  induction j as [|j IH]; intros i n P m0 m A l ra sp gp tp t0 t1 t2 s0v s1v a4 a5 a6 s2v s3v s4v s6v s7v s8v
    s9v s10v s11v t3 t4 t5 t6 F fc HN HL LR AL AH U MI MU WM SHD K.
  all: assert (Hi : (i < length l)%nat) by lia.
  all: assert (BR : 0 <= nth i l 0 < 256) by (rewrite Forall_forall in LR; apply LR; apply nth_In; lia).
  all: assert (NTH : nth_error (gz_bytes (pct_uptoA i l)) (Z.to_nat (Z.of_nat i)) = Some (Z_to_bv 8 (nth i l 0)))
         by (rewrite Nat2Z.id; unfold gz_bytes; rewrite nth_error_map, pct_uptoA_nth by exact Hi; reflexivity).
  all: pose proof (u8arr_read bsegs m A _ (Z.of_nat i) _ (wa (A + Z.of_nat i)) U NTH ltac:(lia) eq_refl) as RD.
  all: assert (LEN : length (gz_bytes (pct_uptoA i l)) = length l)
         by (unfold gz_bytes; rewrite length_map, pct_uptoA_length; reflexivity).
  all: destruct (SHD (Z.of_nat i) ltac:(lia)) as (bsh & SH0 & SHOK).
  all: pose proof (shad_below A (A + Z.of_nat i) AL ltac:(lia)) as SHL.
  all: assert (SH : bytes_at bsegs m (shad (A + Z.of_nat i)) [bsh])
         by (apply (bytes_at_agree bsegs m0 m _ _ SH0); intros x Hx; apply MU; cbn [outside length] in Hx |- *;
             split; [lia | exact I]).
  all: clear SH0.
  all: assert (E3 : (A + Z.of_nat i) ≫ 3 = (A + Z.of_nat i) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  all: unfold shad, SHB in SH.
  all: assert (SR : ro_cells bsegs m ((A + Z.of_nat i) / 8 + 2147450880) [C1 bsh])
         by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SH]).
  all: assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  all: assert (EL : Z.land (A + Z.of_nat i) 7 = (A + Z.of_nat i) mod 8)
         by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  all: pose proof (Z.mod_pos_bound (A + Z.of_nat i) 8 ltac:(lia)) as RB8.
  all: assert (EB : bv_unsigned (Z_to_bv 8 (nth i l 0)) = nth i l 0)
         by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  (* the UBSan pointer check `bltu a2,a1,877f8`: ~A is not below i *)
  all: zstep. all: ifF_s.
  (* the shadow check, its base in a7 *)
  all: zstep. all: rewrite E3. all: zstep. all: zstep. all: rewrite (sxb_small bsh) by lia. all: zstep.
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
      pose proof (u8arr_store_ok bsegs m A _ (Z.of_nat i) (wa (A + Z.of_nat i)) U ltac:(rewrite LEN; lia) eq_refl)
        as SOK;
      zstep;
      change (write_to_mem m (wz (A + Z.of_nat i)) (le1 (wz 33)))
        with (write_to_mem m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))]);
      pose proof (u8arr_write bsegs m A _ (Z.of_nat i) (Z_to_bv 8 (bv_unsigned (wz 33))) U ltac:(rewrite LEN; lia))
        as U1;
      pose proof (munch_write [(A, A + Z.of_nat n)] m0 m (A + Z.of_nat i) [Z_to_bv 8 (bv_unsigned (wz 33))] MU
                    ltac:(lia) ltac:(cbn [length]; lia) ltac:(cbn [inside]; left; cbn [length]; lia)) as MU1;
      pose proof (wmono_write bsegs m0 m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))] WM) as WM1;
      pose proof (mem_inv_store bsegs m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))] MI SOK) as MI1;
      assert (PS : upd (gz_bytes (pct_uptoA i l)) (Z.to_nat (Z.of_nat i)) (Z_to_bv 8 (bv_unsigned (wz 33)))
                   = gz_bytes (pct_uptoA (S i) l))
        by (rewrite Nat2Z.id, pct_uptoA_S by exact Hi; rewrite K1; cbn [Z.eqb Pos.eqb];
            unfold gz_bytes; rewrite map_updA; reflexivity);
      rewrite PS in U1;
      clear U MU WM MI SOK RD NTH PS SR SH;
      set (m1 := write_to_mem m (wa (A + Z.of_nat i)) [Z_to_bv 8 (bv_unsigned (wz 33))]) in *;
      clearbody m1
    end.
  (* a1++, a0++, a3++, then the test against s5 *)
  all: zs1. all: zs1. all: zs1. all: zstep.
  all: replace (A + Z.of_nat i + 1) with (A + Z.of_nat (S i)) by lia.
  all: replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
  all: let K2 := fresh "K2" in if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  all: try (exfalso; lia).
  (* the last round: `j 0x873b0`, the exit; another round: the loop's next *)
  all: first
    [ zstep; assert (EN : n = S i) by lia; rewrite <- EN in *; eapply K; eassumption
    | eapply (IH (S i) n P m0); try eassumption; lia ].
Qed.

(** After the memcpy: the shadow base into a7 (from the frame's cell at sp1 + 80), the '%' loop over the cell's first
    [S - 1] bytes ([c114_loop]; none for [S = 1]), then gzprintf(file, A), the cell as the format, the handle from
    the frame's cell at sp1 + 72. *)
Lemma c114_fmt : forall (sp1 usp f V A S rlen dp' : Z) (hd w8 : word) (j0 j16 j1 : list byte) (l : list Z) (m : mem)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 t3 t4 t5 t6 : word) F fc,
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  1 <= S <= 16 -> 0x7fff7f800000 <= A -> A + S <= sp1 -> length l = Z.to_nat S ->
  Forall (fun c => 0 <= c < 256) l -> u8arr bsegs m A (gz_bytes l) ->
  (forall k, 0 <= k < S - 1 -> exists bsh, bytes_at bsegs m (shad (A + k)) [bsh] /\ sh_ok bsh (A + k)) ->
  evt bsegs (fun ms => exists (m' : mem) (a2' a3' a4' a5' a6' : word),
      ms = entry_st (wz C114_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz A) a2' a3' a4' a5' a6'
             (wz 2147450880) (wz rlen) s3 s4 (wz (S - 1)) (wz (S - 1)) s7 (wz dp') (wz (sp1 - 96)) (wz A) (wz S)
             t3 t4 t5 t6 F fc HW_GZPRINTF m'
      /\ u8arr bsegs m' A (gz_bytes (pct_uptoA (Z.to_nat (S - 1)) l)) /\ mem_inv bsegs m'
      /\ munch [(A, A + (S - 1))] m m' /\ wmono bsegs m m' /\ hframe m' sp1 f hd w8 j0 j16 j1)
    (MS (mkR (wz C114_RA3) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 (wz rlen) s3 s4
             (wz (S - 1)) (wz (S - 1)) s7 (wz dp') (wz (sp1 - 96)) (wz A) (wz S) t3 t4 t5 t6)
        F (wz C114_RA3) fc None m (seg_rom bsegs)).
Proof.
  intros until fc. intros HF MI S0 SPH HS AL AH LL LR U SHD.
  unfold C114_RA3.
  pose proof (munch_refl [(A, A + (S - 1))] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  (* the frame keeps: it lies above the cell *)
  assert (HFK : forall m', munch [(A, A + (S - 1))] m m' -> hframe m' sp1 f hd w8 j0 j16 j1).
  { intros m' MU'. unfold hframe in HF |- *. apply (rw_cells_agree_nw bsegs m m' sp1 _ HF). intros x Hx.
    cbn [cells_size csize Nat.add] in Hx. apply MU'. cbn [outside]. split; [lia | exact I]. }
  assert (EX : Z.lxor A 18446744073709551615 = 18446744073709551615 - A) by (apply lxor_ones64; lia).
  pose proof HF as HF'. unfold hframe in HF'.
  (* `ld a7,80(s1); beqz s6,873d8` *)
  lstep. zstep.
  destruct (Z.eq_dec S 1) as [E1 | E1].
  - (* one byte: no loop *)
    subst S. let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
    lstep. zstep. zstep.
    apply evt_done. do 6 eexists. split; [unfold entry_st, HW_GZPRINTF; reflexivity |].
    rewrite pct_uptoA_0. split; [exact U |]. split; [exact MI |]. split; [exact MU |]. split; [exact WM | exact HF].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    (* `li a1,0; not a2,s10; mv a3,s10; mv a0,s10` *)
    zs1. zstep. rewrite EX. zstep. zstep.
    assert (EN : Z.of_nat (Z.to_nat (S - 1)) = S - 1) by lia.
    replace (wz A) with (wz (A + Z.of_nat 0)) by (f_equal; lia).
    replace (wz (S - 1)) with (wz (Z.of_nat (Z.to_nat (S - 1)))) by (f_equal; lia).
    eapply (c114_loop (Z.to_nat (S - 1) - 1) 0 (Z.to_nat (S - 1)) _ m m A l); try eassumption; try lia.
    + rewrite EN. exact MU.
    + rewrite EN. intros k Hk. exact (SHD k Hk).
    + intros m' a4' a5' a6' U' MI' MU' WM'. rewrite EN in MU'.
      pose proof (HFK m' MU') as HF1. pose proof HF1 as HF1'. unfold hframe in HF1'.
      rewrite EN. replace (A + Z.of_nat 0) with A by lia.
      (* `ld a0,72(s1); mv a1,s10; jal gzprintf` *)
      lstep. zstep. zstep.
      apply evt_done. do 6 eexists. split; [unfold entry_st, HW_GZPRINTF; reflexivity |].
      split; [exact U' |]. split; [exact MI' |]. split; [exact MU' |].
      split; [exact WM' | exact HF1].
Qed.

(** After gzprintf (`j 0x871e0`, case 19's tail): __asan_allocas_unpoison(V, sp1 - 96), the base back from the cell at
    sp1 + 128. *)
Lemma c114_ret_printf : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells bsegs m (sp1 + 128) [C8 (wz V)] -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs (eq (entry_st (wz C114_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz V) (wz (sp1 - 96)) a2 a3 a4 a5 a6
                   a7 s2 s3 s4 s5 s6 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6 F fc e_aunpoison m))
    (MS (mkR (wz C114_RA4) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C114_RA4) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros HV S0 SPH.
  unfold entry_st, C114_RA4, C114_RA5, e_aunpoison.
  zstep. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

(** After the unpoison: sp := sp1 - 96 (from s9), then the join (`j 0x874a8`); no frame cell is read on the both
    image. *)
Lemma c114_ret_unpoison : forall (sp1 usp V : Z)
    (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs
    (eq (MS (mkR (wz C114_RA5) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                 s7 s8 (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6)
            F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR (wz C114_RA5) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
             (wz (sp1 - 96)) s10 s11 t3 t4 t5 t6) F (wz C114_RA5) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros S0 SPH.
  unfold C114_RA5, loopP_join.
  zstep. zstep. apply evt_done. reflexivity.
Qed.
