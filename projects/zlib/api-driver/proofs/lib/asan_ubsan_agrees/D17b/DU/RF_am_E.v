(*                        for        (claim                   ): the UBSan (       ) twin of the r2 plain text
   D17b/DP/RF_am_E.v, made by                      (names only: D17b.DP -> D17b.DU, AddrP -> AddrU, DPImg -> DUImg). *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]



 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import F_malloc_free MallocTree MallocModel_B F_ntf_A F_ntf_B MallocKit_B MallocKit_B3 F_am_A F_am_K F_am_E.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import STree Malloc MallocCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import RMallocRep RMallocTree RMallocKit_B RMallocKit_B3 RF_ntf_A RF_am_A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** memcpy for registers in [Z_to_bv 64 _] form *)
Section CANSEC1. Context {rc : runConstT}.
Lemma rmemcpy_callZ3 : forall ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (D S n : Z) (src junk : list byte),
  bytes_at psegs m S src -> length src = Z.to_nat n ->
  rw_cells psegs m D [CB (Z.to_nat n) junk] ->
  0 <= D -> D + n <= 2^64 -> 0 <= S -> S + n <= 2^64 -> 0 < n ->
  (S + n <= D \/ D + n <= S) ->
  mem_inv psegs m ->
  evt psegs (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [(D, D + n)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' D [CB (Z.to_nat n) src])
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrU.f_memcpy) fc None m (seg_rom psegs)).
Proof.
  intros until junk. intros SRC LEN DST D0 D1 S0 S1 N0 SEP MI.
  assert (ED : bv_unsigned (Z_to_bv 64 D) = D) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  assert (EN : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  eapply evt_mono.
  { eapply (memcpy_spec ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 S) (Z_to_bv 64 n)); rewrite ?ED, ?ES, ?EN;
      [exact SRC | exact LEN | exact DST | exact SEP | exact MI]. }
  intros ms' P. unfold memcpy_post in P. rewrite !ED, !EN in P.
  destruct P as (v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & v8 & v9 & v10 & v11 & v12 & v13 & m' & -> & MU & WM & MI' & DST' & _).
  do 15 eexists. split; [reflexivity|]. auto.
Qed.

Lemma ru64s_read : forall m A ws (i : Z) w a,
  bytes_at psegs m A (u64s ws) -> nth_error ws (Z.to_nat i) = Some w -> 0 <= i -> a = wa (A + 8 * i) ->
  ov_read_bytes psegs m a 8 = Some (le8 w).
Proof.
  intros m A ws i w a Hb Hn Hi ->.
  destruct (u64s_split _ _ _ Hn) as (pre & post & E & Hlen & Eu & Hlu).
  replace (8 * i)%Z with (Z.of_nat (8 * Z.to_nat i))%Z by lia.
  rewrite (bytes_at_ov_read psegs m A (u64s ws) (8 * Z.to_nat i) 8 Hb).
  2:{ rewrite Eu, !length_app, length_le8, Hlu. lia. }
  rewrite Eu, skipn_app, skipn_all2, Hlu, Nat.sub_diag by lia. rewrite skipn_O, app_nil_l.
  rewrite firstn_app, firstn_all2 by (rewrite length_le8; lia).
  rewrite length_le8, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

(** splitting / joining chunk facts at a cell boundary *)
Lemma rrw_cells_app_split : forall m A cs1 cs2,
  rw_cells psegs m A (cs1 ++ cs2) -> rw_cells psegs m A cs1 /\ rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2.
Proof.
  intros m A cs1 cs2 H. split; [eapply rw_cells_prefix; exact H|].
  destruct H as [[WF B] W].
  apply cells_wf_app in WF. destruct WF as [WF1 WF2].
  rewrite cells_bytes_app in B. apply bytes_at_app in B. destruct B as [_ B2]. rewrite cells_bytes_length in B2 by exact WF1.
  split; [split; [exact WF2 | exact B2] |].
  rewrite cells_size_app in W. eapply wr_at_sub; [exact W | lia | lia].
Qed.

Lemma rrw_cells_app_join : forall m A cs1 cs2,
  rw_cells psegs m A cs1 -> rw_cells psegs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells psegs m A (cs1 ++ cs2).
Proof.
  intros m A cs1 cs2 [[WF1 B1] W1] [[WF2 B2] W2]. split; [split|].
  - apply cells_wf_app. split; assumption.
  - rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite cells_bytes_length by exact WF1. exact B2.
  - rewrite cells_size_app. destruct W1 as (H0 & H1 & X1). destruct W2 as (H2 & H3 & X2). split; [lia|]. split; [lia|].
    intros i Hi. destruct (Z.lt_ge_cases i (Z.of_nat (cells_size cs1))).
    + apply X1. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply X2. lia.
Qed.

(**             (   , for       ): one auxv pair the AT_RANDOM scan passes over (key not 25, not 0), proved ONCE: the loop
    head __malloc_alloc_meta+0x84 [add a2,a0,s1 ; ld a1,0(a2) ; beq a1,s4 (not taken) ; bnez a1 (taken)] and +0x80
    [addi s1,s1,16], back to +0x84. [ram_entry] applies it per pair; every premise at a call site is a fact proved once per
    kernel branch (AV0, AVN) or a literal check closed by reflexivity. *)
Lemma ram_skip : forall (Q : machine_state -> Prop) (A : Z) (ws : list word) (i key n : Z)
    (ra sp gp tp t0 t1 t2 s0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (m : word -> option byte),
  bytes_at psegs m A (u64s ws) -> nth_error ws (Z.to_nat i) = Some (wz key) -> 0 < A -> A + 8 * n <= 2^64 ->
  ((0 <=? i) && (i + 2 <=? n))%bool = true ->
  bv_eqb (wz key) (Z_to_bv 64 25) = false -> negb (bv_eqb (wz key) (Z_to_bv 64 0)) = true ->
  (forall a1' a2' : word,
     evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (8 * i + 16)) (wz A) a1' a2' a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 25)
                          s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x84))) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (8 * i)) (wz A) a1 a2 a3 a4 a5 a6 a7 s2 s3 (Z_to_bv 64 25)
                       s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x84))) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros HB HN A0 AN IB E25 E0 K.
  apply andb_prop in IB. destruct IB as [IB1 IB2]. apply Z.leb_le in IB1. apply Z.leb_le in IB2.
  assert (I0 : 0 <= i) by lia. assert (AB : A + 8 * i + 8 <= 2^64) by lia. assert (SB : 8 * i + 16 < 2^64) by lia.
  clear IB1 IB2 AN.
  st1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
    pose proof (ru64s_read mX _ _ i (wz key) (wa (_ + 8 * i)) HB HN I0 eq_refl) as RD end.
  st1. try clear RD.
  st1. rewrite E25. cbv iota.
  st1. rewrite E0. cbv iota.
  st1.
  apply K.
Qed.

(** apply [ram_skip] at the scan's loop head (AV0 : 0 < av and AVN : av + 8 * n <= 2^64 in the context), and give the goal back
    in the step tactics' register-tree form *)
Ltac skip_pair i key HB :=
  lazymatch goal with AV0 : 0 < _, AVN : _ + 8 * _ <= 2^64 |- _ =>
    eapply (ram_skip _ _ _ i key); [exact HB| reflexivity| exact AV0| exact AVN| reflexivity| reflexivity| reflexivity|];
    intros ? ?; unfold mkR end.

Definition ram_entry_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (st : mstate) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists x1 t0 t1 t2 s1x s4x a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m' junk,
    ms' = MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 4096) s1x a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 RMLOCK) s4x s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0xb4))) fc None m' (seg_rom psegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (RCTX, RCTX + 16)]%Z m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ rw_cells psegs m' (bv_unsigned sp + -64) (ram_frame junk s4 s3 s2 s1 s0 ra)
    /\ stk psegs m' lo (bv_unsigned sp + -64)
    /\ rmrep (am_init_st st) m'.

(**             (   , for       ): the already-initialised branch of [ram_entry_k1] / [ram_entry_k0] (init_done = 1),
    from the [bnez] target __malloc_alloc_meta+0xa4 to the post at +0xb4; it does not depend on the auxv list, so both
    kernel branches apply this one lemma. The proof is the branch's text unchanged *)
Lemma ram_initd : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate) (m1 : word -> option byte) (junk8 : list byte),
  rmrep st m -> mem_inv psegs m1 ->
  ATOP <= bv_unsigned sp -> ATOP <= lo -> lo <= bv_unsigned sp + -64 ->
  c_init_done (ctx st) = 1 -> 0 <= bv_unsigned sp < 2^64 ->
  rw_cells psegs m1 RPAGE_SIZE [C8 (wz 4096)] ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp); (RCTX, RCTX + 16)] m m1 -> wmono psegs m m1 ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 ->
  stk psegs m1 lo (bv_unsigned sp + -64) ->
  rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 junk8; C8 CAN; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 AddrU.d___libc) s1 (wz 1)
               a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX - 8)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0xa4))) fc None m1 (seg_rom psegs)).
Proof.
  intros until junk8. intros MR MI AB LO LOLE I1 SPR PGS MU WM MUh ST FR.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts.
  st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1.
  apply evt_done. unfold ram_entry_post, RCTX, RSSP_GUARD, RMLOCK. do 20 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FR|]. split; [exact ST|].
  unfold am_init_st. rewrite I1. cbn [Z.eqb Pos.eqb].
  eapply rmrep_transport_high; [exact MR| exact MUh| exact WM|]. intros l h [E|[]]; inversion E; subst; atop_facts; lia.
Qed.

(**             (   , for       ): [ram_entry]'s two kernel branches (rauxv_ok's r = true: the CONFIG_RSEQ auxv list), a closed lemma each so that each
    Qed checks one branch; the proof is the branch text of [ram_entry] unchanged *)
(**             (   , for       ): the init path of [ram_entry_k1] from the auxv scan's start (__malloc_alloc_meta+0x84,
    s1 = 0): its premises are the walk's facts at that point; the proof is the branch's remaining text unchanged *)
Lemma ram_scan_k1 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate) (m1 : word -> option byte) (av : Z) (vs : list Z) (rnd : Z),
  rmrep st m -> mem_inv psegs m1 ->
  rw_cells psegs m1 RAUXV_CELL [C8 (wz av)] ->
  bytes_at psegs m1 av (u64s (rauxv_list vs true rnd)) -> bytes_at psegs m1 (rnd + 8) (le8 (wz SECRET)) ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp <= av -> av + 8 * Z.of_nat (length (rauxv_list vs true rnd)) <= 2^64 ->
  bv_unsigned sp <= rnd + 8 -> rnd + 16 <= 2^64 -> 0 <= rnd < 2^64 ->
  ATOP <= lo -> lo <= bv_unsigned sp + -64 ->
  c_init_done (ctx st) = 0 -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 -> 0 <= bv_unsigned sp < 2^64 ->
  rregions_wf st ->
  rw_cells psegs m1 RCTX
    [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
     C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st))); C8 (wz (c_avail_meta_count (ctx st)));
     C8 (wz (c_avail_meta_area_count (ctx st))); C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
     C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))] ->
  rw_cells psegs m1 RPAGE_SIZE [C8 (wz 4096)] -> rw_cells psegs m1 RGOT_SSP [C8 (Z_to_bv 64 RSSP_GUARD)] ->
  rw_cells psegs m1 RSSP_GUARD [C8 CAN] ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp); (RCTX, RCTX + 16)] m m1 -> wmono psegs m m1 ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 ->
  stk psegs m1 lo (bv_unsigned sp + -64) ->
  rw_cells psegs m1 (bv_unsigned sp + -64)
    [C8 (Z_to_bv 64 ((bv_unsigned sp + -64) * 1103515245)); C8 CAN; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 AddrU.d___libc) (Z_to_bv 64 0) (wz av)
               (Z_to_bv 64 ((bv_unsigned sp + -64) * 1103515245)) (Z_to_bv 64 (bv_unsigned sp + -64)) a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX - 8)) (Z_to_bv 64 25) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x84))) fc None m1 (seg_rom psegs)).
Proof.
  intros until rnd. intros MR MI AVC AVL RND AB BAV AVH BR RH XR LO LOLE I0 SEC0 SECR SPR WF C1 PGS G4 G5 MU WM MUh ST FR.
  try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
  pose proof sec_range as SECR'.
  unfold RAUXV_CELL in AVC.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts.
  assert (AV0 : 0 < av) by (atop_facts; lia).
  assert (AVN : av + 8 * (ltac:(lazymatch type of AVH with _ + 8 * Z.of_nat ?k <= _ => let z := eval vm_compute in (Z.of_nat k) in exact z end)) <= 2^64)
    by (vm_compute Z.of_nat in AVH; exact AVH).
    skip_pair 0 33 AVL.
    skip_pair 2 40 AVL. skip_pair 4 41 AVL. skip_pair 6 42 AVL. skip_pair 8 43 AVL.
    skip_pair 10 44 AVL. skip_pair 12 45 AVL. skip_pair 14 46 AVL. skip_pair 16 47 AVL.
    skip_pair 18 51 AVL. skip_pair 20 16 AVL. skip_pair 22 6 AVL. skip_pair 24 17 AVL.
    skip_pair 26 3 AVL. skip_pair 28 4 AVL. skip_pair 30 5 AVL. skip_pair 32 7 AVL. (* AT_HWCAP pair (image             10 auxv pairs) *) skip_pair 34 8 AVL. skip_pair 36 9 AVL. skip_pair 38 11 AVL. skip_pair 40 12 AVL.
    skip_pair 42 13 AVL. skip_pair 44 14 AVL. skip_pair 46 23 AVL.
  (* pair 8: AT_RANDOM: add a2,a0,s1 ; ld a1,0(a2) ; beq a1,s4 (taken) *)
  st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 48 (wz 25) (wa (_ + 8 * 48)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 25) (Z_to_bv 64 25)) with true. cbv iota.
  (*                                                        *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 49 (wz rnd) (wa (_ + 8 * 49)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD. st1. st1. st1.
  (* split the frame around the 8-byte [secret] local at sp-64 *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch type of FR with rw_cells _ _ _ (?c1 :: ?rest) =>
        destruct (rrw_cells_app_split mX _ [c1] rest FR) as [FRm FRc];
        cbn [cells_size csize Nat.add] in FRc;
        replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) in FRc by lia;
        apply (rw_cells_merge psegs mX _ [] [c1] []) in FRm; cbn [cells_size csize Nat.add cells_bytes cbytes app] in FRm;
        rewrite app_nil_r in FRm; clear FR
      end end.
  (* jal memcpy *)
  st1.
    call rmemcpy_callZ3.
    1:{ exact RND. } 1:{ reflexivity. } 1:{ exact FRm. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ lazymatch goal with H : mem_inv psegs ?mX |- mem_inv psegs ?mX => exact H end. }
    lazymatch goal with H : rw_cells psegs ?mX (bv_unsigned sp + -64) [CB _ (le8 (wz SECRET))] |- _ => rename H into DST end.
  (*                                    *)
  st1. st1.
    (* [comment removed for export] *)
    (* AT_EXECFN and the CONFIG_RSEQ pair follow AT_RANDOM. *)
    skip_pair 50 31 AVL. skip_pair 52 27 AVL. skip_pair 54 28 AVL.
  (* pair 9: the terminator: add a2,a0,s1 ; ld a1,0(a2) ; beq (no) ; bnez (no) *)
  st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 56 (wz 0) (wa (_ + 8 * 56)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 0) (Z_to_bv 64 25)) with false. cbv iota.
    st1. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    (* [comment removed for export] *)
    lazymatch type of DST with rw_cells _ ?mX _ _ =>
      assert (DST8 : rw_cells psegs mX (bv_unsigned sp + -64) [C8 (wz SECRET)])
        by (destruct DST as [[_ B] W]; cbn [cells_bytes cbytes app] in B; rewrite app_nil_r in B;
            split; [split; [cbn; tauto| cbn [cells_bytes cbytes app]; rewrite app_nil_r; exact B]| exact W]);
      clear DST end.
    st1.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRX : rmrep st mX) by (eapply rmrep_transport_high; [exact MR| exact MUh| exact WM|]; intros l h [E|[]]; inversion E; subst; atop_facts; lia);
      pose proof (munch_refl [(RCTX, RCTX + 16)]%Z mX) as MUc; pose proof (wmono_refl psegs mX) as WMc end.
    clear MUh. unfold RCTX in MUc.
    (* [comment removed for export] *)
    st1. st1.
    set (stI := upd_ctx (fun c => set_init_done 1 (set_secret 0 c)) st).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRI : rmrep stI mX) end.
    { eapply (rmrep_ctx_frameW st stI _ _ _ MRX MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - left. unfold rctx_head_cells, rsecw, RCTX. cbn [ctx stI upd_ctx s_ctx set_init_done set_secret c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
              c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        change (pw stI ?q) with (pw st q). unfold wz at 2. rewrite Z.mul_1_r.
        lazymatch goal with H : rw_cells psegs ?mX AddrU.d___malloc_context _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia. }
    clear MUc WMc MRX.
    (* [comment removed for export] *)
    st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch goal with Hm : rw_cells psegs mX (bv_unsigned sp + -64) ?csm, Hc : rw_cells psegs mX (bv_unsigned sp + -56) ?csc |- _ =>
        pose proof (rrw_cells_app_join mX _ csm csc Hm ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) by lia; exact Hc)) as J2;
        cbn [app] in J2; clear Hm Hc;
        lazymatch type of J2 with rw_cells _ _ _ (?c1 :: ?rest) =>
          apply (rw_cells_merge psegs mX _ [] [c1] rest) in J2; cbn [cells_size csize Nat.add cells_bytes cbytes app] in J2; rewrite app_nil_r in J2 end
      end end.
    apply evt_done. unfold ram_entry_post, RCTX, RSSP_GUARD, RMLOCK. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact J2|]. split; [exact ST|].
    unfold am_init_st. rewrite I0, SEC0. cbn [Z.eqb]. exact MRI.
Qed.

(**             (   , for       ): the init path of [ram_entry_k1] from __malloc_alloc_meta+0x44 (after the [bnez]
    on init_done, not taken): its premises are the walk's facts at that point; the proof is the branch's next nine steps
    unchanged, then [ram_scan_k1] *)
Lemma ram_init_k1 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate) (m1 : word -> option byte) (av : Z) (vs : list Z) (rnd : Z) (junk8 : list byte),
  rmrep st m -> mem_inv psegs m1 ->
  rw_cells psegs m1 RAUXV_CELL [C8 (wz av)] ->
  bytes_at psegs m1 av (u64s (rauxv_list vs true rnd)) -> bytes_at psegs m1 (rnd + 8) (le8 (wz SECRET)) ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp <= av -> av + 8 * Z.of_nat (length (rauxv_list vs true rnd)) <= 2^64 ->
  bv_unsigned sp <= rnd + 8 -> rnd + 16 <= 2^64 -> 0 <= rnd < 2^64 ->
  ATOP <= lo -> lo <= bv_unsigned sp + -64 ->
  c_init_done (ctx st) = 0 -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 -> 0 <= bv_unsigned sp < 2^64 ->
  rregions_wf st ->
  rw_cells psegs m1 RCTX
    [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
     C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st))); C8 (wz (c_avail_meta_count (ctx st)));
     C8 (wz (c_avail_meta_area_count (ctx st))); C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
     C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))] ->
  rw_cells psegs m1 RPAGE_SIZE [C8 (wz 4096)] -> rw_cells psegs m1 RGOT_SSP [C8 (Z_to_bv 64 RSSP_GUARD)] ->
  rw_cells psegs m1 RSSP_GUARD [C8 CAN] ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp); (RCTX, RCTX + 16)] m m1 -> wmono psegs m m1 ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 ->
  stk psegs m1 lo (bv_unsigned sp + -64) ->
  rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 junk8; C8 CAN; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 AddrU.d___libc) s1 (wz 0)
               a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX - 8)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x44))) fc None m1 (seg_rom psegs)).
Proof.
  intros until junk8. intros MR MI AVC AVL RND AB BAV AVH BR RH XR LO LOLE I0 SEC0 SECR SPR WF C1 PGS G4 G5 MU WM MUh ST FR.
  try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
  pose proof sec_range as SECR'.
  unfold RAUXV_CELL in AVC.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts.
  assert (AV0 : 0 < av) by (atop_facts; lia).
  assert (AVN : av + 8 * (ltac:(lazymatch type of AVH with _ + 8 * Z.of_nat ?k <= _ => let z := eval vm_compute in (Z.of_nat k) in exact z end)) <= 2^64)
    by (vm_compute Z.of_nat in AVH; exact AVH).
  (* li s1,0 ; lui a1 ; mv a2,sp ; ld a0,8(s0) ; addiw a1,a1,-403 ; mul a1,a2,a1 ; sd a1,0(sp) ; li s4,25 ;         *)
  st1. st1. st1. st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    (*             (   ): the rest of the init path, from the scan's start, is the closed lemma ram_scan_k1 *)
    eapply (ram_scan_k1 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo st _ av vs rnd);
      eassumption.
Qed.

Lemma ram_entry_k1 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate) (av : Z) (vs : list Z) (rnd : Z),
  rmrep st m -> mem_inv psegs m -> rw_cells psegs m RAUXV_CELL [C8 (wz av)] ->
  bytes_at psegs m av (u64s (rauxv_list vs true rnd)) -> bytes_at psegs m (rnd + 8) (le8 (wz SECRET)) ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp <= av -> av + 8 * Z.of_nat (length (rauxv_list vs true rnd)) <= 2^64 ->
  bv_unsigned sp <= rnd + 8 -> rnd + 16 <= 2^64 -> 0 <= rnd < 2^64 ->
  stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  (c_init_done (ctx st) = 0 \/ c_init_done (ctx st) = 1) -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f___malloc_alloc_meta) fc None m (seg_rom psegs)).
Proof.
  intros until rnd. intros MR MI AVC AVL RND AB BAV AVH BR RH XR ST LO LOLE INIT SEC0 SECR.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof MR as (WF & (C1 & _) & (_ & _ & PGS & G4 & G5) & _). unfold rctx_head_cells, rsecw in C1.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts. unfold wz in G4.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (RCTX, RCTX + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM. unfold RCTX in MU.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MUh.
  try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
    assert (AV0 : 0 < av) by (atop_facts; lia).
    assert (AVN : av + 8 * (ltac:(lazymatch type of AVH with _ + 8 * Z.of_nat ?k <= _ => let z := eval vm_compute in (Z.of_nat k) in exact z end)) <= 2^64)
      by (vm_compute Z.of_nat in AVH; exact AVH).
    pose proof sec_range as SECR'.
    unfold RAUXV_CELL in AVC.
  (* addi sp,-64 ; sd ra,56 ; sd s0,48 ; sd s1,40 ; sd s2,32 ; sd s3,24 ; sd s4,16 *)
  st1. carve_frame 64%nat ST. st1. st1. st1. st1. st1. st1.
  (* auipc a0 ; ld s2,1940(a0) ; ld a0,0(s2) ; auipc a1 ; sd a0,8(sp) ; addi s3,a1,-968 *)
  st1. st1. st1. st1. st1. st1.
  (* lw a0,16(s3) ; auipc a1 ; addi s0,a1,-1096 *)
  st1. rewrite sx32_wz by lia. st1. st1.
  (*               *)
  st1.
    lazymatch goal with H : rw_cells psegs _ (bv_unsigned sp + -64) (CB 8 ?j :: _) |- _ => set (junk8 := j) in H; clearbody junk8 end.
    destruct INIT as [I0|I1].
    2:{ (*             (   ): the initialised branch is the closed lemma ram_initd *)
        rewrite I1. change (negb (bv_eqb (wz 1) (Z_to_bv 64 0))) with true. cbv iota.
        eapply (ram_initd ra sp gp tp t0 t1 t2 s0 s1 a0 _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo st _ junk8);
          eassumption. }
  (* ---- the init path ---- *)
  rewrite I0. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    (*             (   ): the init path, from __malloc_alloc_meta+0x44, is the closed lemma ram_init_k1 *)
    eapply (ram_init_k1 ra sp gp tp t0 t1 t2 s0 s1 a0 _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo st _ av vs rnd junk8);
      eassumption.
Qed.

(**             (   , for       ): [ram_entry]'s two kernel branches (rauxv_ok's r = false), a closed lemma each so that each
    Qed checks one branch; the proof is the branch text of [ram_entry] unchanged *)
(**             (   , for       ): the init path of [ram_entry_k0] from the auxv scan's start (__malloc_alloc_meta+0x84,
    s1 = 0): its premises are the walk's facts at that point; the proof is the branch's remaining text unchanged *)
Lemma ram_scan_k0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate) (m1 : word -> option byte) (av : Z) (vs : list Z) (rnd : Z),
  rmrep st m -> mem_inv psegs m1 ->
  rw_cells psegs m1 RAUXV_CELL [C8 (wz av)] ->
  bytes_at psegs m1 av (u64s (rauxv_list vs false rnd)) -> bytes_at psegs m1 (rnd + 8) (le8 (wz SECRET)) ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp <= av -> av + 8 * Z.of_nat (length (rauxv_list vs false rnd)) <= 2^64 ->
  bv_unsigned sp <= rnd + 8 -> rnd + 16 <= 2^64 -> 0 <= rnd < 2^64 ->
  ATOP <= lo -> lo <= bv_unsigned sp + -64 ->
  c_init_done (ctx st) = 0 -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 -> 0 <= bv_unsigned sp < 2^64 ->
  rregions_wf st ->
  rw_cells psegs m1 RCTX
    [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
     C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st))); C8 (wz (c_avail_meta_count (ctx st)));
     C8 (wz (c_avail_meta_area_count (ctx st))); C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
     C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))] ->
  rw_cells psegs m1 RPAGE_SIZE [C8 (wz 4096)] -> rw_cells psegs m1 RGOT_SSP [C8 (Z_to_bv 64 RSSP_GUARD)] ->
  rw_cells psegs m1 RSSP_GUARD [C8 CAN] ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp); (RCTX, RCTX + 16)] m m1 -> wmono psegs m m1 ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 ->
  stk psegs m1 lo (bv_unsigned sp + -64) ->
  rw_cells psegs m1 (bv_unsigned sp + -64)
    [C8 (Z_to_bv 64 ((bv_unsigned sp + -64) * 1103515245)); C8 CAN; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 AddrU.d___libc) (Z_to_bv 64 0) (wz av)
               (Z_to_bv 64 ((bv_unsigned sp + -64) * 1103515245)) (Z_to_bv 64 (bv_unsigned sp + -64)) a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX - 8)) (Z_to_bv 64 25) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x84))) fc None m1 (seg_rom psegs)).
Proof.
  intros until rnd. intros MR MI AVC AVL RND AB BAV AVH BR RH XR LO LOLE I0 SEC0 SECR SPR WF C1 PGS G4 G5 MU WM MUh ST FR.
  try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
  pose proof sec_range as SECR'.
  unfold RAUXV_CELL in AVC.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts.
  assert (AV0 : 0 < av) by (atop_facts; lia).
  assert (AVN : av + 8 * (ltac:(lazymatch type of AVH with _ + 8 * Z.of_nat ?k <= _ => let z := eval vm_compute in (Z.of_nat k) in exact z end)) <= 2^64)
    by (vm_compute Z.of_nat in AVH; exact AVH).
    skip_pair 0 33 AVL.
    skip_pair 2 40 AVL. skip_pair 4 41 AVL. skip_pair 6 42 AVL. skip_pair 8 43 AVL.
    skip_pair 10 44 AVL. skip_pair 12 45 AVL. skip_pair 14 46 AVL. skip_pair 16 47 AVL.
    skip_pair 18 51 AVL. skip_pair 20 16 AVL. skip_pair 22 6 AVL. skip_pair 24 17 AVL.
    skip_pair 26 3 AVL. skip_pair 28 4 AVL. skip_pair 30 5 AVL. skip_pair 32 7 AVL.
    skip_pair 34 8 AVL. skip_pair 36 9 AVL. skip_pair 38 11 AVL. skip_pair 40 12 AVL.
    skip_pair 42 13 AVL. skip_pair 44 14 AVL. skip_pair 46 23 AVL.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 48 (wz 25) (wa (_ + 8 * 48)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 25) (Z_to_bv 64 25)) with true. cbv iota.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 49 (wz rnd) (wa (_ + 8 * 49)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD. st1. st1. st1.
    (* [comment removed for export] *)
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch type of FR with rw_cells _ _ _ (?c1 :: ?rest) =>
        destruct (rrw_cells_app_split mX _ [c1] rest FR) as [FRm FRc];
        cbn [cells_size csize Nat.add] in FRc;
        replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) in FRc by lia;
        apply (rw_cells_merge psegs mX _ [] [c1] []) in FRm; cbn [cells_size csize Nat.add cells_bytes cbytes app] in FRm;
        rewrite app_nil_r in FRm; clear FR
      end end.
    (* [comment removed for export] *)
    st1.
    call rmemcpy_callZ3.
    1:{ exact RND. } 1:{ reflexivity. } 1:{ exact FRm. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
    1:{ lazymatch goal with H : mem_inv psegs ?mX |- mem_inv psegs ?mX => exact H end. }
    lazymatch goal with H : rw_cells psegs ?mX (bv_unsigned sp + -64) [CB _ (le8 (wz SECRET))] |- _ => rename H into DST end.
    (* [comment removed for export] *)
    st1. st1.
    (* [comment removed for export] *)
    (* AT_EXECFN follows AT_RANDOM; this kernel lays no CONFIG_RSEQ pair. *)
    skip_pair 50 31 AVL.
    st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      pose proof (ru64s_read mX _ _ 52 (wz 0) (wa (_ + 8 * 52)) AVL eq_refl ltac:(lia) eq_refl) as RD end.
    st1. try clear RD.
    st1. change (bv_eqb (wz 0) (Z_to_bv 64 25)) with false. cbv iota.
    st1. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
  (*                                                                           *)
  lazymatch type of DST with rw_cells _ ?mX _ _ =>
      assert (DST8 : rw_cells psegs mX (bv_unsigned sp + -64) [C8 (wz SECRET)])
        by (destruct DST as [[_ B] W]; cbn [cells_bytes cbytes app] in B; rewrite app_nil_r in B;
            split; [split; [cbn; tauto| cbn [cells_bytes cbytes app]; rewrite app_nil_r; exact B]| exact W]);
      clear DST end.
    st1.
  (* li a1,1 *)
  st1.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      assert (MRX : rmrep st mX) by (eapply rmrep_transport_high; [exact MR| exact MUh| exact WM|]; intros l h [E|[]]; inversion E; subst; atop_facts; lia);
      pose proof (munch_refl [(RCTX, RCTX + 16)]%Z mX) as MUc; pose proof (wmono_refl psegs mX) as WMc end.
    clear MUh. unfold RCTX in MUc.
  (* sd a0,8(s3) ; sw a1,16(s3) *)
  st1. st1.
    set (stI := upd_ctx (fun c => set_init_done 1 (set_secret 0 c)) st).
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) => assert (MRI : rmrep stI mX) end.
    { eapply (rmrep_ctx_frameW st stI _ _ _ MRX MUc WMc); try reflexivity.
      - intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - left. unfold rctx_head_cells, rsecw, RCTX. cbn [ctx stI upd_ctx s_ctx set_init_done set_secret c_secret c_init_done c_mmap_counter c_free_meta_head c_avail_meta
              c_avail_meta_count c_avail_meta_area_count c_meta_alloc_shift c_meta_area_head c_meta_area_tail c_avail_meta_areas].
        change (pw stI ?q) with (pw st q). unfold wz at 2. rewrite Z.mul_1_r.
        lazymatch goal with H : rw_cells psegs ?mX AddrU.d___malloc_context _ |- _ => exact H end.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia.
      - right. split; [reflexivity|]. intros lo' hi' [E|[]]; inversion E; subst; unfold RCTX; lia. }
    clear MUc WMc MRX.
  (*                                                       *)
  st1. st1. st1. change (bv_ltu (Z_to_bv 64 4096) (wz 4096)) with false. cbv iota. st1.
  (* reassemble the frame *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mX _) =>
      lazymatch goal with Hm : rw_cells psegs mX (bv_unsigned sp + -64) ?csm, Hc : rw_cells psegs mX (bv_unsigned sp + -56) ?csc |- _ =>
        pose proof (rrw_cells_app_join mX _ csm csc Hm ltac:(cbn [cells_size csize Nat.add]; replace (bv_unsigned sp + -64 + Z.of_nat 8) with (bv_unsigned sp + -56) by lia; exact Hc)) as J2;
        cbn [app] in J2; clear Hm Hc;
        lazymatch type of J2 with rw_cells _ _ _ (?c1 :: ?rest) =>
          apply (rw_cells_merge psegs mX _ [] [c1] rest) in J2; cbn [cells_size csize Nat.add cells_bytes cbytes app] in J2; rewrite app_nil_r in J2 end
      end end.
    apply evt_done. unfold ram_entry_post, RCTX, RSSP_GUARD, RMLOCK. do 20 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact J2|]. split; [exact ST|].
    unfold am_init_st. rewrite I0, SEC0. cbn [Z.eqb]. exact MRI.
Qed.

(**             (   , for       ): the init path of [ram_entry_k0] from __malloc_alloc_meta+0x44 (after the [bnez]
    on init_done, not taken): its premises are the walk's facts at that point; the proof is the branch's next nine steps
    unchanged, then [ram_scan_k0] *)
Lemma ram_init_k0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate) (m1 : word -> option byte) (av : Z) (vs : list Z) (rnd : Z) (junk8 : list byte),
  rmrep st m -> mem_inv psegs m1 ->
  rw_cells psegs m1 RAUXV_CELL [C8 (wz av)] ->
  bytes_at psegs m1 av (u64s (rauxv_list vs false rnd)) -> bytes_at psegs m1 (rnd + 8) (le8 (wz SECRET)) ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp <= av -> av + 8 * Z.of_nat (length (rauxv_list vs false rnd)) <= 2^64 ->
  bv_unsigned sp <= rnd + 8 -> rnd + 16 <= 2^64 -> 0 <= rnd < 2^64 ->
  ATOP <= lo -> lo <= bv_unsigned sp + -64 ->
  c_init_done (ctx st) = 0 -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 -> 0 <= bv_unsigned sp < 2^64 ->
  rregions_wf st ->
  rw_cells psegs m1 RCTX
    [C8 (wz (SECRET * c_init_done (ctx st))); C4 (wz (c_init_done (ctx st))); C4 (wz (c_mmap_counter (ctx st)));
     C8 (pw st (c_free_meta_head (ctx st))); C8 (pw st (c_avail_meta (ctx st))); C8 (wz (c_avail_meta_count (ctx st)));
     C8 (wz (c_avail_meta_area_count (ctx st))); C8 (wz (c_meta_alloc_shift (ctx st))); C8 (pw st (c_meta_area_head (ctx st)));
     C8 (pw st (c_meta_area_tail (ctx st))); C8 (pw st (c_avail_meta_areas (ctx st)))] ->
  rw_cells psegs m1 RPAGE_SIZE [C8 (wz 4096)] -> rw_cells psegs m1 RGOT_SSP [C8 (Z_to_bv 64 RSSP_GUARD)] ->
  rw_cells psegs m1 RSSP_GUARD [C8 CAN] ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp); (RCTX, RCTX + 16)] m m1 -> wmono psegs m m1 ->
  munch [(bv_unsigned sp + -64, bv_unsigned sp)] m m1 ->
  stk psegs m1 lo (bv_unsigned sp + -64) ->
  rw_cells psegs m1 (bv_unsigned sp + -64) [CB 8 junk8; C8 CAN; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 AddrU.d___libc) s1 (wz 0)
               a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 RSSP_GUARD) (Z_to_bv 64 (RCTX - 8)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrU.f___malloc_alloc_meta + 0x44))) fc None m1 (seg_rom psegs)).
Proof.
  intros until junk8. intros MR MI AVC AVL RND AB BAV AVH BR RH XR LO LOLE I0 SEC0 SECR SPR WF C1 PGS G4 G5 MU WM MUh ST FR.
  try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
  pose proof sec_range as SECR'.
  unfold RAUXV_CELL in AVC.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts.
  assert (AV0 : 0 < av) by (atop_facts; lia).
  assert (AVN : av + 8 * (ltac:(lazymatch type of AVH with _ + 8 * Z.of_nat ?k <= _ => let z := eval vm_compute in (Z.of_nat k) in exact z end)) <= 2^64)
    by (vm_compute Z.of_nat in AVH; exact AVH).
    (* [comment removed for export] *)
    st1. st1. st1. st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    (*             (   ): the rest of the init path, from the scan's start, is the closed lemma ram_scan_k0 *)
    eapply (ram_scan_k0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo st _ av vs rnd);
      eassumption.
Qed.

Lemma ram_entry_k0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate) (av : Z) (vs : list Z) (rnd : Z),
  rmrep st m -> mem_inv psegs m -> rw_cells psegs m RAUXV_CELL [C8 (wz av)] ->
  bytes_at psegs m av (u64s (rauxv_list vs false rnd)) -> bytes_at psegs m (rnd + 8) (le8 (wz SECRET)) ->
  ATOP <= bv_unsigned sp -> bv_unsigned sp <= av -> av + 8 * Z.of_nat (length (rauxv_list vs false rnd)) <= 2^64 ->
  bv_unsigned sp <= rnd + 8 -> rnd + 16 <= 2^64 -> 0 <= rnd < 2^64 ->
  stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  (c_init_done (ctx st) = 0 \/ c_init_done (ctx st) = 1) -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f___malloc_alloc_meta) fc None m (seg_rom psegs)).
Proof.
  intros until rnd. intros MR MI AVC AVL RND AB BAV AVH BR RH XR ST LO LOLE INIT SEC0 SECR.
  pose proof (bv_unsigned_in_range _ sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof MR as (WF & (C1 & _) & (_ & _ & PGS & G4 & G5) & _). unfold rctx_head_cells, rsecw in C1.
  unfold RCTX, RGOT_SSP, RSSP_GUARD, RPAGE_SIZE in *. atop_facts. unfold wz in G4.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (RCTX, RCTX + 16)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM. unfold RCTX in MU.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m) as MUh.
  try (unfold rauxv_list in AVH; rewrite length_map in AVH; cbn [length app] in AVH).
    assert (AV0 : 0 < av) by (atop_facts; lia).
    assert (AVN : av + 8 * (ltac:(lazymatch type of AVH with _ + 8 * Z.of_nat ?k <= _ => let z := eval vm_compute in (Z.of_nat k) in exact z end)) <= 2^64)
      by (vm_compute Z.of_nat in AVH; exact AVH).
    pose proof sec_range as SECR'.
    unfold RAUXV_CELL in AVC.
    (* [comment removed for export] *)
    st1. carve_frame 64%nat ST. st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    st1. st1. st1. st1. st1. st1.
    (* [comment removed for export] *)
    st1. rewrite sx32_wz by lia. st1. st1.
    (* [comment removed for export] *)
    st1.
    lazymatch goal with H : rw_cells psegs _ (bv_unsigned sp + -64) (CB 8 ?j :: _) |- _ => set (junk8 := j) in H; clearbody junk8 end.
    destruct INIT as [I0|I1].
    2:{ (*             (   ): the initialised branch is the closed lemma ram_initd *)
        rewrite I1. change (negb (bv_eqb (wz 1) (Z_to_bv 64 0))) with true. cbv iota.
        eapply (ram_initd ra sp gp tp t0 t1 t2 s0 s1 a0 _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo st _ junk8);
          eassumption. }
    (* [comment removed for export] *)
    rewrite I0. change (negb (bv_eqb (wz 0) (Z_to_bv 64 0))) with false. cbv iota.
    (*             (   ): the init path, from __malloc_alloc_meta+0x44, is the closed lemma ram_init_k0 *)
    eapply (ram_init_k0 ra sp gp tp t0 t1 t2 s0 s1 a0 _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo st _ av vs rnd junk8);
      eassumption.
Qed.

Lemma ram_entry : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc
    (m : word -> option byte) (lo : Z) (st : mstate),
  rmrep st m -> mem_inv psegs m -> rauxv_ok m (bv_unsigned sp) ->
  stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  (c_init_done (ctx st) = 0 \/ c_init_done (ctx st) = 1) -> s_secret st = 0 -> 0 <= c_secret (ctx st) < 2^64 ->
  evt psegs (ram_entry_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f___malloc_alloc_meta) fc None m (seg_rom psegs)).
Proof.
  intros until st. intros MR MI AUX ST LO LOLE INIT SEC0 SECR.
  destruct AUX as (av & vs & r & rnd & AVC & AVL & RND & AB & BAV & AVH & BR & RH & XR).
  destruct r; [eapply ram_entry_k1| eapply ram_entry_k0]; eassumption.
Qed.
End CANSEC1.
