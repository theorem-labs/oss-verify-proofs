(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_fw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 219 of its 256 lines of code are new or changed and 739 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDPA/DPA_Slide.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit X_atexit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

(** a shadow check's address computation (srli, add, lb/lbu), and the not-taken report branch *)
Local Ltac ck3 := zstep; zstep; zstep.
Local Ltac sl := zstep; if_false.

(** [A.Z_fwA_sloop.st16]: the sh of an element whose index the walk knows *)
Local Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok asegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write asegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

(** slide_hash's entry in gzio_fuzzer-asan, and the loops' heads and exits *)
Definition ZA_SLIDE_HASH : Z := 0x91fa0.
Definition ZA_SLIDE_STACK : Z := 16.
Definition SLH_L1 : Z := 0x9200c.
Definition SLH_L1X : Z := 0x9205c.
Definition SLH_L2 : Z := 0x92088.
Definition SLH_L2X : Z := 0x920d8.

(** [A.Z_fwA_sloop.shm_machA] with w_size in a register (sub, not addi): sltu / sub / addi -1 / and is [shm] *)
Lemma slh_shm_mach : forall v, 0 <= v < 65536 ->
  Z.land ((Z.b2z (v <? 32768) + -1) mod 18446744073709551616) ((v - 32768) mod 18446744073709551616) = shm 32768 v.
Proof.
  intros v Hv. rewrite shm_small by lia. destruct (Z.leb_spec 32768 v) as [C|C].
  - rewrite (Z.mod_small (v - 32768)) by lia. replace (v <? 32768) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change ((0 + -1) mod 18446744073709551616) with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. rewrite Z.mod_small by lia. lia.
  - replace ((v - 32768) mod 18446744073709551616) with (v - 32768 + 18446744073709551616) by (Z.div_mod_to_equations; lia).
    replace (v <? 32768) with true by (symmetry; apply Z.ltb_lt; lia).
    cbn [Z.b2z]. change ((1 + -1) mod 18446744073709551616) with 0. apply Z.land_0_l.
Qed.

Section Stmt.
Variable RT : rt_sig.

Definition slide_hash_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (d : deflate_state) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(lo, bv_unsigned sp); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536); (dl_As L + 5960, dl_As L + 5964)] m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ DST haI asegs m' L (slide_hash d).

Definition slide_hash_stmtA : Prop :=
  forall (Σ : rts RT) (L : dlay) (d : deflate_state) (lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST haI asegs m L d -> mem_inv asegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunks L) -> In c (rt_live RT Σ)) ->
  stk asegs m lo (bv_unsigned sp) -> lo + ZA_SLIDE_STACK <= bv_unsigned sp -> bv_unsigned sp + 16 <= USTACK_TOP ->
  ds_w_size d = 32768 -> ds_hash_size d = 32768 ->
  (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_head d) i < 65536) ->
  (forall i, 0 <= i < 32768 -> 0 <= arr_get (ds_prev d) i < 65536) ->
  a0 = wz (dl_As L) ->
  evt asegs (slide_hash_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L d lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_SLIDE_HASH) fc None m (seg_rom asegs)).
End Stmt.

Section LOOPS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (lo spz Ap Ah : Z) (me : mem).
Hypothesis AM : forall m', munch [(lo, spz); (Ap, Ap + 65536); (Ah, Ah + 65536)] me m' -> wmono asegs me m' -> ART RT Σ m'.

(** The head loop (a1 = a5 = the element, a4 = the count, a3 = w_size, a2 = the shadow base) *)
Lemma slh_loop1 : forall (n : nat) (k : Z) (a : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> In (Ah, 65536) (rt_live RT Σ) -> 0 < Ah -> Ah mod 16 = 0 -> Ah + 65536 <= 2^47 ->
  munch [(lo, spz); (Ap, Ap + 65536); (Ah, Ah + 65536)] me m -> wmono asegs me m ->
  u8arr asegs m Ah (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a6' a7' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz (Ah - 2)) (wz SHB) (wz 32768) (wz 0) (wz (Ah - 2)) a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz SLH_L1X) fc None m' (seg_rom asegs)
      /\ munch [(Ah, Ah + 65536)] m m' /\ wmono asegs m m'
      /\ munch [(lo, spz); (Ap, Ap + 65536); (Ah, Ah + 65536)] me m' /\ wmono asegs me m' /\ mem_inv asegs m'
      /\ u8arr asegs m' Ah (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz (Ah + 2 * (k - 1))) (wz SHB) (wz 32768) (wz k) (wz (Ah + 2 * (k - 1))) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz SLH_L1) fc None m (seg_rom asegs)).
Proof using AF AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle INh Ph Rh Th MU WM ARR LEN RNG MI. unfold SLH_L1.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(Ah, Ah + 65536)] m) as MU0. pose proof (wmono_refl asegs m) as WM0.
  pose proof (af_live_range RT AF Σ m _ _ (AM m MU WM) INh) as (_ & Bh & Kh).
  pose proof (af_sp0_range RT AF Σ m (AM m MU WM)) as SPR. pose proof (af_sp0_win RT AF Σ m (AM m MU WM)) as SPW.
  unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  zstep. zstep. zstep. zstep. if_false.
  ld16 ARR a 32768 Ah (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. zstep.
  rewrite (slh_shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 Ah (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* not the last entry: on down *)
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (Ah + 2 * (k - 1) + -2)) with (wz (Ah + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact INh| lia| lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y6 & y7 & m2 & -> & MU2 & WM2 & REST). exists y6, y7, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  - (* the last entry: out *)
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (Ah + 2 * (k - 1) + -2)) with (wz (Ah - 2)) by (f_equal; lia). replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    zstep. apply evt_done. unfold SLH_L1X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.

Lemma slh_loop2 : forall (n : nat) (k : Z) (a : arr)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  k = Z.of_nat (S n) -> k <= 32768 -> In (Ap, 65536) (rt_live RT Σ) -> 0 < Ap -> Ap mod 16 = 0 -> Ap + 65536 <= 2^47 ->
  munch [(lo, spz); (Ap, Ap + 65536); (Ah, Ah + 65536)] me m -> wmono asegs me m ->
  u8arr asegs m Ap (u16s (av16 a 32768)) -> arr_len a = 32768 -> (forall i, 0 <= i < 32768 -> 0 <= arr_get a i < 65536) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a6' a7' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz (Ap - 2)) (wz SHB) (wz 32768) (wz (Ap - 2)) (wz 0) a6' a7'
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (wz SLH_L2X) fc None m' (seg_rom asegs)
      /\ munch [(Ap, Ap + 65536)] m m' /\ wmono asegs m m'
      /\ munch [(lo, spz); (Ap, Ap + 65536); (Ah, Ah + 65536)] me m' /\ wmono asegs me m' /\ mem_inv asegs m'
      /\ u8arr asegs m' Ap (u16s (av16 (slide_hash_loop (Z.to_nat k) a k 32768) 32768)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (wz (Ap + 2 * (k - 1))) (wz SHB) (wz 32768) (wz (Ap + 2 * (k - 1))) (wz k) a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz SLH_L2) fc None m (seg_rom asegs)).
Proof using AF AM.
  intros n. induction n as [n IH] using lt_wf_ind.
  intros until m. intros Hk Kle INp Pp Rp Tp MU WM ARR LEN RNG MI. unfold SLH_L2.
  assert (K1 : 1 <= k) by lia.
  pose proof (av16_zlength a 32768 ltac:(lia)) as L16. pose proof (RNG (k - 1) ltac:(lia)) as Rv.
  pose proof (munch_refl [(Ap, Ap + 65536)] m) as MU0. pose proof (wmono_refl asegs m) as WM0.
  pose proof (af_live_range RT AF Σ m _ _ (AM m MU WM) INp) as (_ & Bp & Kp).
  pose proof (af_sp0_range RT AF Σ m (AM m MU WM)) as SPR. pose proof (af_sp0_win RT AF Σ m (AM m MU WM)) as SPW.
  unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  zstep. zstep. zstep. zstep. if_false.
  ld16 ARR a 32768 Ap (k - 1) ltac:(exact Rv).
  zs. zstep. zstep. zstep. zstep. zstep.
  rewrite (slh_shm_mach (arr_get a (k - 1))) by exact Rv.
  pose proof (shm_range 32768 (arr_get a (k - 1))) as Rsh.
  st16 ARR a 32768 Ap (k - 1) (shm 32768 (arr_get a (k - 1))) ltac:(reflexivity).
  zstep. rewrite (slide_hash_loop_step k a 32768) by exact K1. cbv zeta.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - (* not the last entry: on down *)
    replace (k - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (wz (Ap + 2 * (k - 1) + -2)) with (wz (Ap + 2 * (k - 1 - 1))) by (f_equal; lia).
    replace (wz (k + -1)) with (wz (k - 1)) by (f_equal; lia).
    eapply evt_mono; [eapply (IH (n - 1)%nat ltac:(lia) (k - 1) _); [lia| lia| exact INp| lia| lia| lia| exact MU| exact WM| exact ARR| rewrite arr_len_set; exact LEN| | assumption]|].
    { intros i Hi. rewrite arr_get_set. destruct (_ && _); [exact Rsh| apply RNG; exact Hi]. }
    cbv beta. intros ms' (y5 & y6 & m2 & -> & MU2 & WM2 & REST). exists y5, y6, m2.
    split; [reflexivity|]. split; [eapply munch_trans; [exact MU0| exact MU2]|]. split; [eapply wmono_trans; [exact WM0| exact WM2]| exact REST].
  - (* the last entry: out *)
    replace (k - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (wz (Ap + 2 * (k - 1) + -2)) with (wz (Ap - 2)) by (f_equal; lia). replace (wz (k + -1)) with (wz 0) by (f_equal; lia).
    zstep. apply evt_done. unfold SLH_L2X. do 3 eexists.
    split; [reflexivity|]. split; [exact MU0|]. split; [exact WM0|]. split; [exact MU|]. split; [exact WM|]. split; [assumption| exact ARR].
Qed.

End LOOPS.

Section SLD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma slide_hash_specA : slide_hash_stmtA RT.
Proof using AF.
  unfold slide_hash_stmtA. intros until m. intros ST MI CC HA LOW LV STK LO TOP WS HS RH RP ->. unfold ZA_SLIDE_HASH, ZA_SLIDE_STACK in *.
  pose proof (munch_refl [(lo, bv_unsigned sp); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536); (dl_As L + 5960, dl_As L + 5964)] m) as MUf.
  open_DST ST. lay_openA LAY.
  pose proof (ln_head _ LENS) as Whl. pose proof (ln_prev _ LENS) as Wpl.
  pose proof (la_sh _ _ LAY) as SEPsh. pose proof (la_sp _ _ LAY) as SEPsp. pose proof (la_ph _ _ LAY) as SEPph.
  pose proof (la_wh _ _ LAY) as SEPwh. pose proof (la_wp _ _ LAY) as SEPwp. pose proof (la_hb _ _ LAY) as SEPhb. pose proof (la_pb _ _ LAY) as SEPpb.
  pose proof (la_Sh _ _ LAY) as SEPSh. pose proof (la_Sp _ _ LAY) as SEPSp.
  unfold apart in SEPsh, SEPsp, SEPph, SEPwh, SEPwp, SEPhb, SEPpb, SEPSh, SEPSp.
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  assert (INp : In (dl_Ap L, 65536) (rt_live RT Σ)) by (apply LV; do 2 right; left; reflexivity).
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ HA INs) as (Ps & Bs & Ks).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(left; reflexivity))) as (_ & Bb & _).
  pose proof (af_live_range RT AF Σ m _ _ HA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_live_range RT AF Σ m _ _ HA INh) as (Ph & Bh & Kh). pose proof (af_live_range RT AF Σ m _ _ HA INp) as (Pp & Bp & Kp).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR. pose proof (af_sp0_win RT AF Σ m HA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  assert (AM : forall m', munch [(lo, bv_unsigned sp); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|]. apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INp Hx)|].
    apply wclient_cons; [intros x Hx; right; right; left; exact (in_live_of _ _ _ _ INh Hx)| apply wclient_nil]. }
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  open_A GA. open_D GD. open_u16 Ghead. open_u16 Gprev.
  carve_frame 16%nat STK.
  zstep. zstep. zstep. zstep. clear G1. zstep. clear G2.
  (* w_size's shadow; hash_size's shadow and w_size; head's shadow *)
  zstep. ck3. sl.
  zstep. ck3. zstep. sl.
  zstep. ck3. sl.
  rewrite WS, ?zx32_wz in * by lia.
  (* hash_size, head; the top element *)
  zs. zstep. zstep. zstep. zstep. zstep.
  rewrite HS, ?zx32_wz in * by lia.
  replace (wz (dl_Ah L + 32768 ≪ 1 + -2)) with (wz (dl_Ah L + 2 * (32768 - 1))) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  (* the head loop *)
  eapply evt_cut;
    [ eapply (slh_loop1 RT AF Σ lo (bv_unsigned sp) (dl_Ap L) (dl_Ah L) m AM (Z.to_nat 32767) 32768 (ds_head d));
      [lia| lia| exact INh| exact (proj1 Rh)| exact (proj1 (proj2 Rh))| exact (proj2 (proj2 Rh))| exact MU| exact WM| exact Ghead| exact Whl| exact RH| assumption] |].
  cbv beta; intros ms1 (w6 & w7 & m1 & -> & MUh & WMh & MU1 & WM1 & MI1 & HEAD1). unfold SLH_L1X.
  clear MU WM Ghead.
  lazymatch type of MUh with munch _ ?ma ?mc => transport_after_call_fast asegs ma mc MUh WMh end.
  pose proof (av16_zlength (slide_hash_loop (Z.to_nat 32768) (ds_head d) 32768 32768) 32768 ltac:(lia)) as L16h1.
  (* prev's shadow; prev; the top element *)
  zstep. ck3. sl.
  zstep. zstep. zstep. zstep. zstep. zstep.
  replace (wz (dl_Ap L + 65534)) with (wz (dl_Ap L + 2 * (32768 - 1))) by (f_equal; lia).
  (* the prev loop *)
  eapply evt_cut;
    [ eapply (slh_loop2 RT AF Σ lo (bv_unsigned sp) (dl_Ap L) (dl_Ah L) m AM (Z.to_nat 32767) 32768 (ds_prev d));
      [lia| lia| exact INp| exact (proj1 Rp)| exact (proj1 (proj2 Rp))| exact (proj2 (proj2 Rp))| exact MU1| exact WM1| exact Gprev| exact Wpl| exact RP| assumption] |].
  cbv beta; intros ms2 (u5 & u6 & m2 & -> & MUp & WMp & MU2 & WM2 & MI2 & PREV2). unfold SLH_L2X.
  clear MUh WMh MU1 WM1 Gprev.
  lazymatch type of MUp with munch _ ?ma ?mc => transport_after_call_fast asegs ma mc MUp WMp end.
  zstep. zstep. zstep. ck3. sl. zstep.
  assert (MU2' : munch [(lo, bv_unsigned sp); (dl_Ap L, dl_Ap L + 65536); (dl_Ah L, dl_Ah L + 65536); (dl_As L + 5960, dl_As L + 5964)] m m2).
  { eapply munch_weaken; [| exact MU2]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. tauto. }
  clear MU2 MUp WMp.
  pose proof (fun (_ : unit) => PREV2) as KPREV. pose proof (fun (_ : unit) => HEAD1) as KHEAD. pose proof (munch_refl [(dl_As L + 5960, dl_As L + 5964)] m2) as MUs. pose proof (wmono_refl asegs m2) as WMs. zs.
  (* return *)
  zstep. zstep. release_frame FR STK (bv_unsigned sp). zstep.
  apply evt_done. unfold slide_hash_postA. do 16 eexists.
  split; [reflexivity|]. split; [exact MU2'|]. split; [exact WM2|]. split; [assumption|]. split; [exact STK|].
  tr_groupsA MUf.
  unfold slide_hash. cbv zeta. rewrite HS, WS. dsred.
  constructor;
    [ exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; rewrite WS, HS; exact GA
    | exact GB | exact GC | exists hD0, hD1, hD2, hD3; eexists; unfold dsD_cells; dsred; close_cells GD
    | exact Glt | exact Gdt | exact Gbt | exact Gblc | exact Gheap | exact Gdep | exact Gwin
    | unfold dprev, u16arr; dsred; eapply u8arr_transport with (W := [(dl_As L + 5960, dl_As L + 5964)]); [exact (KPREV tt)| exact MUs| exact WMs| rewrite u16s_length, av16_length; cbn [disjoint_from]; split; [replace (Z.of_nat (2 * Z.to_nat 32768)) with 65536 by (vm_compute; reflexivity); clear - SEPsp; lia| exact I]]
    | unfold dhead, u16arr; dsred; eapply u8arr_transport with (W := [(dl_As L + 5960, dl_As L + 5964)]); [exact (KHEAD tt)| exact MUs| exact WMs| rewrite u16s_length, av16_length; cbn [disjoint_from]; split; [replace (Z.of_nat (2 * Z.to_nat 32768)) with 65536 by (vm_compute; reflexivity); clear - SEPsh; lia| exact I]]
    | exact Gpend
    | destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
      constructor; dsred; rewrite ?slide_hash_loop_len; first [assumption| lia]
    | exact LAY ].
Qed.
End SLD.
