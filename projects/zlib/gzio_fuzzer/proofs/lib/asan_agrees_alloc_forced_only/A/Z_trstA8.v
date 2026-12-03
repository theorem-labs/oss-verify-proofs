(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_st8.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 151 of its 214 lines of code are new or changed and 106 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Z_trstA8.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel TreeModel RefSendTree3 RefSendTree4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_trkit ZA_trrod ZA_tremit Z_trcbA1 Z_trcbA4 Z_trcbA5 Z_trstA1 Z_trstA3 Z_trstA6 Z_trstA7.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shzo ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation cbW L lo sp := [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] (only parsing).

Lemma tree_readable : forall (W : list ivl) (m : mem) (L : dlay) (s : deflate_state) (t : tree_id),
  dlt asegs m L s -> ddt asegs m L s -> dbt asegs m L s -> disjoint_from W (dl_As L + 212) 2692 ->
  ct_readable W m (dl_As L + toff t) (tree_fc s t) (tree_dl s t) (tsize t).
Proof.
  intros W m L s t Glt Gdt Gbt D. destruct t; cbn [toff tree_fc tree_dl tsize].
  - eapply ct_readable_rw; [exact Glt| lia| lia|]. revert D. clear. induction W as [|[a b] W IH]; cbn [disjoint_from]; [tauto|]. intros [D1 D2]. split; [lia| apply IH; exact D2].
  - eapply ct_readable_rw; [exact Gdt| lia| lia|]. revert D. clear. induction W as [|[a b] W IH]; cbn [disjoint_from]; [tauto|]. intros [D1 D2]. split; [lia| apply IH; exact D2].
  - eapply ct_readable_rw; [exact Gbt| lia| lia|]. revert D. clear. induction W as [|[a b] W IH]; cbn [disjoint_from]; [tauto|]. intros [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

Definition send_tree_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : fcsr0)
    (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch (cbW L lo sp) m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ DST haI asegs m' L (send_tree s t mc).

Section STS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma send_tree_specA : forall (Σ : rts RT) (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : fcsr0) (m : mem),
  DST haI asegs m L s -> mem_inv asegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunks L) -> In c (rt_live RT Σ)) ->
  stk asegs m lo (bv_unsigned sp) -> lo + 160 <= bv_unsigned sp -> bv_unsigned sp <= USTACK_TOP ->
  0 <= mc -> mc + 1 < tsize t ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc s) i < 65536) ->
  (forall i, 0 <= i <= mc -> 0 <= arr_get (tree_dl s t) i <= 15) -> (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl s t) i < 65536) ->
  BINV 65536 s -> send_tree_safe 65536 s t mc ->
  a0 = wz (dl_As L) -> a1 = wz (dl_As L + toff t) -> a2 = wz mc ->
  evt asegs (send_tree_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s t mc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_SEND_TREE) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. intros ST MI CC XA LOW LV STK LO TOP Rmc RmcN RBf RTl RTn BI SAFE -> -> ->. unfold ZA_SEND_TREE.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (munch_refl (cbW L lo sp) m) as MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUs.
  open_DST ST. lay_openA LAY. pose proof (ln_pend _ LENS) as LNP.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ XA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ XA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m XA) as SPR. pose proof (af_sp0_win RT AF Σ m XA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (AM : forall m', munch (cbW L lo sp) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo XA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INb); lia| apply wclient_nil]. }
  assert (SUB : sub_fp (Wem L) (cbW L lo sp)) by (intros xx Hxx; cbn [outside] in *; intuition lia).
  assert (RDT : ct_readable (cbW L lo sp) m (dl_As L + toff t) (tree_fc s t) (tree_dl s t) (tsize t)) by (apply tree_readable; [exact Glt| exact Gdt| exact Gbt| cbn [disjoint_from]; lia]).
  assert (RDB : ct_readable (cbW L lo sp) m (dl_As L + 2748) (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39) by (apply (tree_readable _ m L s TB); [exact Glt| exact Gdt| exact Gbt| cbn [disjoint_from]; lia]).
  assert (RtN : tsize t <= 573 /\ 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ toff t mod 4 = 0) by (destruct t; cbn [tsize toff]; repeat split; try lia; reflexivity).
  pose proof (RTn 0 ltac:(lia)) as Rnl0.
  unfold send_tree_safe, RefSendTree4.OK, RefSendTree3.cnts0, Len in SAFE. replace (mc + 1 - 0) with (mc + 1) in SAFE by lia.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -160)) = bv_unsigned sp + -160) by (apply unsigned_lit; lia).
  carve_frame 160%nat STK.

  do 14 zstep.
  zstep. br_cases Kmc; [exfalso; lia|].
  zstep. zstep. zstep. clear G1. zstep. clear G2.
  zstep.
  ck3. sl.
  lazymatch goal with MIc : mem_inv asegs ?mc |- evt _ _ (MS _ _ _ _ _ ?mc _) => destruct (RDT mc MU WM MIc 0 ltac:(lia)) as [_ RDl0] end.
  replace (dl_As L + toff t + 4 * 0 + 2) with (dl_As L + toff t + 2) in RDl0 by lia.
  zstep. zstep. zs. rewrite (zx16_small (arr_get (tree_dl s t) 0)) by lia. clear RDl0.
  zs2. zstep. zstep. zstep. zstep.
  zstep. br_cases K0.
  -
    rewrite (proj2 (Z.eqb_eq _ _) K0) in SAFE. cbn [fst snd] in SAFE. rewrite K0 in SAFE.
    rewrite K0. change (Z.b2z (0 <? 0)) with 0.
    zstep.
    zstep. zstep. zstep. zs. zs2. zstep. zs. zstep. zstep. zstep. zstep. zs. zstep. zs. zstep. zs. zstep. zs. zstep. zs2. zstep. zstep. zstep.
    destruct (Z.to_nat (mc + 1)) as [|f] eqn:En; [lia|].
    remember (send_tree_loop (S f) s t mc 0 (-1) 0 0 138 3) as R eqn:ER.
    mv_group dsA_munch GA MUs. mv_group dsD_munch GD MUs. mv_group dpend_munch Gpend MUs.
    pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH. clear GA GD Gpend MUs.
    assert (HBB : bv_unsigned (wz (ds_bi_buf s)) mod 2^16 = ds_bi_buf s mod 2^16) by apply lo16_unsigned_wz.
    assert (EX0 : upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) = s) by apply upd4_self.
    destruct (proj1 (rw_cells_app _ _ [_] _) FR) as [F0 F1]. destruct (proj1 (rw_cells_app _ _ [_; _; _; _; _; _] _) F1) as [FRS FS]. clear FR F1.
    match type of FRS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -152) in FRS by (cbn; lia) end.
    match type of FS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -104) in FS by (cbn; lia) end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc1 _) =>
      assert (AM1 : forall m', munch (Wem L) mc1 m' -> wmono asegs mc1 m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (ast_loop RT AF Σ L LAY INs INb f s t (tree_fc s t) (tree_dl s t) (ds_bl_tree_fc s) (ds_bl_tree_dl s) (dl_As L + toff t) (tsize t) mc R mc1
                      (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 0 (-1) 0 0 138 3 (wz (ds_bi_buf s)))
    end.
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. }
    1:{ rewrite ESP. lazymatch goal with |- rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -152) by lia end. unfold ast_slots. exact FRS. }
    1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. }
    1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| exact SUB]. }
    1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ exact RmcN. } 1:{ lia. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| exact SUB]. }
    1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact RBf. } 1:{ exact RTl. } 1:{ exact RTn. } 1:{ lia. } 1:{ symmetry; exact K0. } 1:{ lia. }
    1:{ exact RBV. } 1:{ lia. } 1:{ lia. } 1:{ left; reflexivity. } 1:{ left; reflexivity. } 1:{ lia. }
    1:{ right; right; reflexivity. }
    1:{ rewrite EX0. exact ER. } 1:{ rewrite EX0. exact SAFE. }
    clear AM1.
    match goal with E : R = upd4 s ?pb ?pd ?bb ?bv |- _ =>
      assert (EQF : send_tree s t mc = upd4 s pb pd bb bv);
      [ unfold send_tree, Len; rewrite (proj2 (Z.eqb_eq _ _) K0), K0, En; rewrite <- ER; exact E |] end.
    match goal with H : EM ?mm _ _ _ _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof H as EMf end. pose proof EMf as (_ & _ & _ & LNF).
    match goal with HB : bv_unsigned ?wb mod _ = ?bb mod _ |- _ => lazymatch type of EMf with EM _ _ _ _ _ wb _ =>
      destruct (EM_to_groups _ _ _ _ _ _ _ bb _ EMf (le2_wz_mod _ _ HB) eq_refl) as (HA & HD & HP) end end.
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono asegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport asegs _ _ _ _ _ F0) in MUc as F0'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport asegs _ _ _ _ _ FRS) in MUc as FRS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport asegs _ _ _ _ _ FS) in MUc as FS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (stk_transport_disjoint asegs _ _ _ _ _ STK) in MUc as STK'; [| exact WMc| cbn [disjoint_from]; lia];
      pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF;
      clear F0 FRS FS STK MUc WMc
    end.
    unfold astR. do 13 zstep. zstep.
    release_frame F0' STK' (bv_unsigned sp - 152).
    lazymatch type of FRS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 152) in FRS' by lia end.
    release_frame FRS' STK' (bv_unsigned sp - 104).
    lazymatch type of FS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 104) in FS' by lia end.
    release_frame FS' STK' (bv_unsigned sp).
    zstep.
    apply evt_done. unfold send_tree_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [exact STK'|].
    rewrite EQF. tr_groupsA MUF.
    cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY. close_lens_sbF LENS.
  -
    rewrite (proj2 (Z.eqb_neq _ _) K0) in SAFE. cbn [fst snd] in SAFE.
    rewrite (proj2 (Z.ltb_lt 0 _)) by lia. change (Z.b2z true) with 1.
    zstep. zstep.
    zstep. zstep. zstep. zs. zs2. zstep. zs. zstep. zstep. zstep. zstep. zs. zstep. zs. zstep. zs. zstep. zs. zstep. zs2. zstep. zstep. zstep.
    destruct (Z.to_nat (mc + 1)) as [|f] eqn:En; [lia|].
    remember (send_tree_loop (S f) s t mc 0 (-1) (arr_get (tree_dl s t) 0) 0 7 4) as R eqn:ER.
    mv_group dsA_munch GA MUs. mv_group dsD_munch GD MUs. mv_group dpend_munch Gpend MUs.
    pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH. clear GA GD Gpend MUs.
    assert (HBB : bv_unsigned (wz (ds_bi_buf s)) mod 2^16 = ds_bi_buf s mod 2^16) by apply lo16_unsigned_wz.
    assert (EX0 : upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) = s) by apply upd4_self.
    destruct (proj1 (rw_cells_app _ _ [_] _) FR) as [F0 F1]. destruct (proj1 (rw_cells_app _ _ [_; _; _; _; _; _] _) F1) as [FRS FS]. clear FR F1.
    match type of FRS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -152) in FRS by (cbn; lia) end.
    match type of FS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -104) in FS by (cbn; lia) end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc1 _) =>
      assert (AM1 : forall m', munch (Wem L) mc1 m' -> wmono asegs mc1 m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (ast_loop RT AF Σ L LAY INs INb f s t (tree_fc s t) (tree_dl s t) (ds_bl_tree_fc s) (ds_bl_tree_dl s) (dl_As L + toff t) (tsize t) mc R mc1
                      (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 0 (-1) (arr_get (tree_dl s t) 0) 0 7 4 (wz (ds_bi_buf s)))
    end.
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. }
    1:{ rewrite ESP. lazymatch goal with |- rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -152) by lia end. unfold ast_slots. exact FRS. }
    1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. lia. }
    1:{ eapply ct_readable_rebase; [exact RDT| exact MU| exact WM| exact SUB]. }
    1:{ reflexivity. } 1:{ lia. } 1:{ lia. } 1:{ exact RmcN. } 1:{ lia. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| exact SUB]. }
    1:{ reflexivity. } 1:{ reflexivity. } 1:{ exact RBf. } 1:{ exact RTl. } 1:{ exact RTn. } 1:{ lia. } 1:{ reflexivity. } 1:{ lia. }
    1:{ exact RBV. } 1:{ lia. } 1:{ lia. } 1:{ right; right; reflexivity. } 1:{ right; reflexivity. } 1:{ lia. }
    1:{ left; reflexivity. }
    1:{ rewrite EX0. exact ER. } 1:{ rewrite EX0. exact SAFE. }
    clear AM1.
    match goal with E : R = upd4 s ?pb ?pd ?bb ?bv |- _ =>
      assert (EQF : send_tree s t mc = upd4 s pb pd bb bv);
      [ unfold send_tree, Len; rewrite (proj2 (Z.eqb_neq _ _) K0), En; rewrite <- ER; exact E |] end.
    match goal with H : EM ?mm _ _ _ _ _ _ |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof H as EMf end. pose proof EMf as (_ & _ & _ & LNF).
    match goal with HB : bv_unsigned ?wb mod _ = ?bb mod _ |- _ => lazymatch type of EMf with EM _ _ _ _ _ wb _ =>
      destruct (EM_to_groups _ _ _ _ _ _ _ bb _ EMf (le2_wz_mod _ _ HB) eq_refl) as (HA & HD & HP) end end.
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono asegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport asegs _ _ _ _ _ F0) in MUc as F0'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport asegs _ _ _ _ _ FRS) in MUc as FRS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport asegs _ _ _ _ _ FS) in MUc as FS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (stk_transport_disjoint asegs _ _ _ _ _ STK) in MUc as STK'; [| exact WMc| cbn [disjoint_from]; lia];
      pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF;
      clear F0 FRS FS STK MUc WMc
    end.
    unfold astR. do 13 zstep. zstep.
    release_frame F0' STK' (bv_unsigned sp - 152).
    lazymatch type of FRS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 152) in FRS' by lia end.
    release_frame FRS' STK' (bv_unsigned sp - 104).
    lazymatch type of FS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 104) in FS' by lia end.
    release_frame FS' STK' (bv_unsigned sp).
    zstep.
    apply evt_done. unfold send_tree_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [exact STK'|].
    rewrite EQF. tr_groupsA MUF.
    cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY. close_lens_sbF LENS.
Qed.
End STS.
