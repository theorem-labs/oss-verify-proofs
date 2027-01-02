(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees TreesTab SendModel BitsModel BitsModel2 FillWinModel TrSmallModel CompressModel TreeModel RefSendTree3 RefSendTree4.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import ZA_kit Zp_dimgA ZAp_trkit ZA_trrod ZAp_tremit Zp_bkit Zp_bkit2 Zp_trcbA1 Zp_trcbA4 Zp_trcbA5 Zp_trstA1 Zp_trstA3 Zp_trstA6 Zp_trstA7.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZGp_drep ZGp_dkit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base_lean | solve_load_image | solve_load_shzo | solve_load_base ].
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib.Tac.simpl_arr_sizes ::=
  try match goal with |- context [length (u32s _)] => rewrite !u32s_length end;
  try match goal with |- context [length (u64s _)] => rewrite !u64s_length end;
  try match goal with |- context [length (upd _ _ _)] => rewrite !upd_length end.

Local Notation wz := (Z_to_bv 64).
Local Notation cbW L lo sp := [(lo, bv_unsigned sp); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + dl_lb L * 4)] (only parsing).

Lemma tree_readable : forall (W : list ivl) (m : mem) (L : dlay) (s : deflate_state) (t : tree_id),
  dlt bsegs m L s -> ddt bsegs m L s -> dbt bsegs m L s -> disjoint_from W (dl_As L + 212) 2692 ->
  ct_readable W m (dl_As L + toff t) (tree_fc s t) (tree_dl s t) (tsize t).
Proof.
  intros W m L s t Glt Gdt Gbt D. destruct t; cbn [toff tree_fc tree_dl tsize].
  - eapply ct_readable_rw; [exact Glt| lia| lia|]. revert D. clear. induction W as [|[a b] W IH]; cbn [disjoint_from]; [tauto|]. intros [D1 D2]. split; [lia| apply IH; exact D2].
  - eapply ct_readable_rw; [exact Gdt| lia| lia|]. revert D. clear. induction W as [|[a b] W IH]; cbn [disjoint_from]; [tauto|]. intros [D1 D2]. split; [lia| apply IH; exact D2].
  - eapply ct_readable_rw; [exact Gbt| lia| lia|]. revert D. clear. induction W as [|[a b] W IH]; cbn [disjoint_from]; [tauto|]. intros [D1 D2]. split; [lia| apply IH; exact D2].
Qed.

Definition send_tree_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch (cbW L lo sp) m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ DST haI bsegs m' L (send_tree s t mc).

Ltac st_p2a := zstep; zstep; zstep; zs; zs2.
Ltac st_p2b L := zstep; al8 (dl_As L); zs; zstep; zs.
Ltac st_p2c := zstep; zstep; zstep; zstep; zstep; zs; zstep; zs.
Ltac st_p2d := zstep; zs; zstep; zs; zstep; zs.
Ltac st_p2e := zstep; zstep; zstep; zstep.

Local Ltac tr_g1 MUf :=
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      match goal with
      | H : dsA ?sg ma ?L ?s |- _ => apply (dsA_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsB ?I ?sg ma ?L ?s |- _ => apply (dsB_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsBi ?I ?sg ma ?L ?s |- _ => apply (dsBi_munch I sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsC ?sg ma ?L ?s |- _ => apply (dsC_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dsD ?sg ma ?L ?s |- _ => apply (dsD_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dlt ?sg ma ?L ?s |- _ => apply (dlt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : ddt ?sg ma ?L ?s |- _ => apply (ddt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dbt ?sg ma ?L ?s |- _ => apply (dbt_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dblc ?sg ma ?L ?s |- _ => apply (dblc_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dheap ?sg ma ?L ?s |- _ => apply (dheap_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : ddep ?sg ma ?L ?s |- _ => apply (ddep_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dwin ?sg ma ?L ?s |- _ => apply (dwin_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dprev ?sg ma ?L ?s |- _ => apply (dprev_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dhead ?sg ma ?L ?s |- _ => apply (dhead_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dpend ?sg ma ?L ?s |- _ => apply (dpend_munch sg ma mb L s W) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dzs ?I ?sg ma ?L ?c |- _ => apply (dzs_munch I sg ma mb L W c) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      | H : dzq ?I ?sg ma ?L ?z |- _ => apply (dzq_munch I sg ma mb L W z) in H; [ | exact MUf | cbn [disjoint_from]; gsepF ]
      end
  end.
Local Ltac tr_g3 MUf := do 3 (try tr_g1 MUf).

Section STS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma send_tree_specA : forall (Σ : rts RT) (L : dlay) (s : deflate_state) (t : tree_id) (mc lo : Z)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem),
  DST haI bsegs m L s -> mem_inv bsegs m -> client_consts m ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> (forall c, In c (dchunks L) -> In c (rt_live RT Σ)) ->
  stk bsegs m lo (bv_unsigned sp) -> lo + 192 <= bv_unsigned sp -> bv_unsigned sp <= USTACK_TOP ->
  0 <= mc -> mc + 1 < tsize t ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_fc s) i < 32768) ->
  (forall i, 0 <= i <= mc -> 0 <= arr_get (tree_dl s t) i <= 15) -> (forall i, 0 <= i < tsize t -> 0 <= arr_get (tree_dl s t) i < 65536) ->
  BINV (DS_PEND L) s -> send_tree_safe (dl_lb L * 4) s t mc ->
  a0 = wz (dl_As L) -> a1 = wz (dl_As L + toff t) -> a2 = wz mc ->
  evt bsegs (send_tree_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L s t mc lo m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz ZA_SEND_TREE) fc None m (seg_rom bsegs)).
Proof using AF.
  intros until m. intros ST MI CC XA LOW LV STK LO TOP Rmc RmcN RBf RTl RTn BI SAFE -> -> ->. unfold ZA_SEND_TREE.
  pose proof BI as (RBV & RBB & RPD).
  pose proof (munch_refl (cbW L lo sp) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (munch_refl [(lo, bv_unsigned sp)] m) as MUs.
  open_DST ST. lay_openA LAY. pose proof (ln_pend _ _ LENS) as LNP.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, (dl_lb L * 4)) (rt_live RT Σ)) by (apply LV; left; reflexivity).
  pose proof (af_live_range RT AF Σ m _ _ XA INs) as (Ps & Bs & Ks). pose proof (af_live_range RT AF Σ m _ _ XA INb) as (Pb & Bb & Kb).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(right; left; reflexivity))) as (_ & Bh & _).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(do 2 right; left; reflexivity))) as (_ & Bp & _).
  pose proof (af_live_range RT AF Σ m _ _ XA (LV _ ltac:(do 3 right; left; reflexivity))) as (_ & Bw & _).
  pose proof (af_sp0_range RT AF Σ m XA) as SPR. pose proof (af_sp0_win RT AF Σ m XA) as SPW. unfold USTACK_TOP, STACK_WIN, SEGTOP_A in *.
  pose proof (la_sb _ _ LAY) as SEPb. unfold apart in SEPb.
  assert (AM : forall m', munch (cbW L lo sp) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. eapply (ART_of_munch RT AF Σ m m' _ lo XA LOW MU' WM').
    apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INs); lia|].
    apply wclient_cons; [intros x Hx; right; right; left; apply (in_live_of _ _ _ _ INb); lia| apply wclient_nil]. }
  assert (SUB : sub_fp (Wem L) (cbW L lo sp)) by first [ solve [ sub_fp_by_cover ] | intros xx Hxx; cbn [outside] in *; intuition lia ].
  assert (RDT : ct_readable (cbW L lo sp) m (dl_As L + toff t) (tree_fc s t) (tree_dl s t) (tsize t)) by (apply tree_readable; [exact Glt| exact Gdt| exact Gbt| cbn [disjoint_from]; lia]).
  assert (RDB : ct_readable (cbW L lo sp) m (dl_As L + 2748) (ds_bl_tree_fc s) (ds_bl_tree_dl s) 39) by (apply (tree_readable _ m L s TB); [exact Glt| exact Gdt| exact Gbt| cbn [disjoint_from]; lia]).
  assert (RtN : tsize t <= 573 /\ 212 <= toff t /\ toff t + 4 * tsize t <= 2904 /\ toff t mod 4 = 0) by (destruct t; cbn [tsize toff]; repeat split; try lia; reflexivity).
  pose proof (RTn 0 ltac:(lia)) as Rnl0.
  unfold send_tree_safe, RefSendTree4.OK, RefSendTree3.cnts0, Len in SAFE. replace (mc + 1 - 0) with (mc + 1) in SAFE by lia.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (ESP : bv_unsigned (wz (bv_unsigned sp + -192)) = bv_unsigned sp + -192) by (apply unsigned_lit; lia).
  carve_frame 192%nat STK.

  do 7 zstep. do 7 zstep. zstep. zstep.
  zstep. gTi.
  zstep. zstep. gTi.
  zstep. zstep. clear G1. zstep. clear G2.
  zstep. zstep.
  ck3. first [ gTi | zstep; if_true ].
  lazymatch goal with MIc : mem_inv bsegs ?mc |- evt _ _ (MS _ _ _ _ _ ?mc _) => destruct (RDT mc MU WM MIc 0 ltac:(lia)) as [_ RDl0] end.
  replace (dl_As L + toff t + 4 * 0 + 2) with (dl_As L + toff t + 2) in RDl0 by lia.
  zstep. zstep. zs. rewrite (zx16_small (arr_get (tree_dl s t) 0)) by lia. clear RDl0.
  zstep. zs. zs2. zstep. zstep. zstep.
  zstep. br_cases K0.
  -
    rewrite (proj2 (Z.eqb_eq _ _) K0) in SAFE. cbn [fst snd] in SAFE. rewrite K0 in SAFE.
    rewrite K0. change (Z.b2z (0 <? 0)) with 0.
    zstep.
    st_p2a. st_p2b L. st_p2c. st_p2d. st_p2e. try change (0 + 3) with 3.
    destruct (Z.to_nat (mc + 1)) as [|f] eqn:En; [lia|].
    remember (send_tree_loop (S f) s t mc 0 (-1) 0 0 138 3) as R eqn:ER.
    mv_group dsA_munch GA MUs. mv_group dsD_munch GD MUs. mv_group dpend_munch Gpend MUs.
    pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH. clear GA GD Gpend MUs.
    assert (HBB : bv_unsigned (wz (ds_bi_buf s)) mod 2^16 = ds_bi_buf s mod 2^16) by apply lo16_unsigned_wz.
    assert (EX0 : upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) = s) by apply upd4_self.
    destruct (proj1 (rw_cells_app _ _ [_; _; _; _; _; _; _; _; _; _; _] _) FR) as [FRS FS]. clear FR.
    match type of FRS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -192) in FRS by (cbn; lia) end.
    match type of FS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -104) in FS by (cbn; lia) end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc1 _) =>
      assert (AM1 : forall m', munch (Wem L) mc1 m' -> wmono bsegs mc1 m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (ast_loop RT AF Σ L LAY INs INb f s t (tree_fc s t) (tree_dl s t) (ds_bl_tree_fc s) (ds_bl_tree_dl s) (dl_As L + toff t) (tsize t) mc R mc1
                      (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 0 (-1) 0 0 138 3 (wz (ds_bi_buf s)))
    end.
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. }
    1:{ rewrite ESP. unfold ast_slots. exact FRS. }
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
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono bsegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MUc as FRS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport bsegs _ _ _ _ _ FS) in MUc as FS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (stk_transport_disjoint bsegs _ _ _ _ _ STK) in MUc as STK'; [| exact WMc| cbn [disjoint_from]; lia];
      pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF;
      clear FRS FS STK MUc WMc
    end.
    unfold astR. do 13 zstep. zstep.
    release_frame FRS' STK' (bv_unsigned sp - 104).
    lazymatch type of FS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 104) in FS' by lia end.
    release_frame FS' STK' (bv_unsigned sp).
    zstep.
    apply evt_done. unfold send_tree_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [exact STK'|].
    rewrite EQF. tr_g3 MUF. tr_g3 MUF. tr_g3 MUF. tr_g3 MUF. tr_g3 MUF. tr_groupsA MUF.
    cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY. close_lens_sbF LENS.
  -
    rewrite (proj2 (Z.eqb_neq _ _) K0) in SAFE. cbn [fst snd] in SAFE.
    rewrite (proj2 (Z.ltb_lt 0 _)) by lia. change (Z.b2z true) with 1.
    zstep. zstep.
    st_p2a. st_p2b L. st_p2c. st_p2d. st_p2e. try change (1 + 3) with 4.
    destruct (Z.to_nat (mc + 1)) as [|f] eqn:En; [lia|].
    remember (send_tree_loop (S f) s t mc 0 (-1) (arr_get (tree_dl s t) 0) 0 7 4) as R eqn:ER.
    mv_group dsA_munch GA MUs. mv_group dsD_munch GD MUs. mv_group dpend_munch Gpend MUs.
    pose proof (EM_of_groups _ _ _ GA GD Gpend LNP) as EMH. clear GA GD Gpend MUs.
    assert (HBB : bv_unsigned (wz (ds_bi_buf s)) mod 2^16 = ds_bi_buf s mod 2^16) by apply lo16_unsigned_wz.
    assert (EX0 : upd4 s (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) = s) by apply upd4_self.
    destruct (proj1 (rw_cells_app _ _ [_; _; _; _; _; _; _; _; _; _; _] _) FR) as [FRS FS]. clear FR.
    match type of FRS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -192) in FRS by (cbn; lia) end.
    match type of FS with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp + -104) in FS by (cbn; lia) end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc1 _) =>
      assert (AM1 : forall m', munch (Wem L) mc1 m' -> wmono bsegs mc1 m' -> ART RT Σ m')
        by (intros m' MU' WM'; apply AM; [eapply munch_trans; [exact MU| eapply munch_weaken; [exact SUB| exact MU']]| eapply wmono_trans; [exact WM| exact WM']]);
      callA (ast_loop RT AF Σ L LAY INs INb f s t (tree_fc s t) (tree_dl s t) (ds_bl_tree_fc s) (ds_bl_tree_dl s) (dl_As L + toff t) (tsize t) mc R mc1
                      (ds_pending_buf s) (ds_pending s) (ds_bi_buf s) (ds_bi_valid s) 0 (-1) (arr_get (tree_dl s t) 0) 0 7 4 (wz (ds_bi_buf s)))
    end.
    1:{ exact EMH. } 1:{ exact HBB. } 1:{ eassumption. } 1:{ apply munch_refl. } 1:{ apply wmono_refl. } 1:{ exact AM1. }
    1:{ rewrite ESP. unfold ast_slots. exact FRS. }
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
    match goal with MUc : munch _ ?ma ?mb, WMc : wmono bsegs ?ma ?mb |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      apply (rw_cells_transport bsegs _ _ _ _ _ FRS) in MUc as FRS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (rw_cells_transport bsegs _ _ _ _ _ FS) in MUc as FS'; [| exact WMc| cbn [disjoint_from cells_size csize Nat.add]; lia];
      apply (stk_transport_disjoint bsegs _ _ _ _ _ STK) in MUc as STK'; [| exact WMc| cbn [disjoint_from]; lia];
      pose proof (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ SUB MUc)) as MUF; pose proof (wmono_trans _ _ _ _ WM WMc) as WMF;
      clear FRS FS STK MUc WMc
    end.
    unfold astR. do 13 zstep. zstep.
    release_frame FRS' STK' (bv_unsigned sp - 104).
    lazymatch type of FS' with rw_cells _ _ ?a _ => replace a with (bv_unsigned sp - 104) in FS' by lia end.
    release_frame FS' STK' (bv_unsigned sp).
    zstep.
    apply evt_done. unfold send_tree_postA. do 15 eexists. eexists.
    split; [reflexivity|]. split; [exact MUF|]. split; [exact WMF|]. split; [eassumption|]. split; [exact STK'|].
    rewrite EQF. tr_g3 MUF. tr_g3 MUF. tr_g3 MUF. tr_g3 MUF. tr_g3 MUF. tr_groupsA MUF.
    cb_closeA HA HD HP GB GC Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead LENS LAY. close_lens_sbF LENS.
Qed.
End STS.
