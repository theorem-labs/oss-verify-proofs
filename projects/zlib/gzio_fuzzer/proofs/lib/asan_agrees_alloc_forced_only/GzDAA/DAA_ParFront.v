(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_asan_malloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 185 of its 200 lines of code are new or changed and 615 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_ParFront.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit Zg_dresetGA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel DAA_ParDefs DAA_ParStmt DAA_ParKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz | solve_load_shlit ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
(** a compare's [Z.land x (2^64 - 1)] as [x mod 2^64] *)
Local Ltac land64 K :=
  try (change 18446744073709551615 with (Z.ones 64) in K; rewrite ?Z.land_ones in K by lia; try change (Z.ones 64) with 18446744073709551615 in K).

Section PF.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (lo sp : Z) (gp tp : word) (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem) (d : deflate_state).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis ENV : denvA RT Σ me L sp lo.
Hypothesis DR : DREP haI asegs me L d.

(** what the entry leaves: only the frame written *)
Definition WPF (j0 : list byte) (m' : mem) : Prop :=
  munch [(lo, sp)] me m' /\ wmono asegs me m' /\ mem_inv asegs m' /\ stk asegs m' lo (sp + -96)
  /\ rw_cells asegs m' (sp + -96) (FRP j0 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).

Lemma parA_front : forall (Q : machine_state -> Prop) (level strategy : Z) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0),
  (ds_status d = 42 \/ ds_status d = 57 \/ ds_status d = 113 \/ ds_status d = 666) ->
  - 2^31 <= level < 2^31 -> - 2^31 <= strategy < 2^31 ->
  0 <= ds_level d <= 9 -> 0 <= ds_strategy d < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  (~ dp_valid level strategy -> forall (j0 : list byte) (m' : mem)
       (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31 : word),
     WPF j0 m' ->
     evt asegs Q (MS (parE sp gp tp s10 s11 (-2) x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x28 x29 x30 x31)
                     F (wz PA_EPI) fc None m' (seg_rom asegs))) ->
  (dp_valid level strategy -> dparams_flushes d (dp_level level) strategy = false -> forall (j0 : list byte) (m' : mem)
       (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 : word),
     WPF j0 m' ->
     evt asegs Q (MS (parR L sp gp tp s10 s11 (dp_level level) strategy x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31)
                     F (wz PA_LV) fc None m' (seg_rom asegs))) ->
  (dp_valid level strategy -> dparams_flushes d (dp_level level) strategy = true -> forall (j0 : list byte) (m' : mem)
       (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x23 x24 x25 x28 x29 x30 x31 : word),
     WPF j0 m' ->
     evt asegs Q (MS (parR L sp gp tp s10 s11 (dp_level level) strategy x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 (wz (dl_S L)) x23 x24 x25 x28 x29 x30 x31)
                     F (wz PA_FL) fc None m' (seg_rom asegs))) ->
  evt asegs Q (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz level) (wz strategy) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (wz ZA_DEFLATEPARAMS) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL ENV DR.
  intros until fc. intros HST RLI RSI RLV RSG RLF KBAD KLV KFL.
  unfold parE, parR, PA_EPI, PA_LV, PA_FL in KBAD, KLV, KFL. unfold ZA_DEFLATEPARAMS.
  pose proof ENV as ENV0. destruct ENV as [HA0 MI STK LOW0 TOP0 AL0 SP00 LV0 FRM0 ZSH FRS0 LB0].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  assert (EU96 : bv_unsigned (wz (sp + -96)) = sp + -96) by (apply unsigned_lit; unfold USTACK_TOP in *; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV0; do 4 right; left; reflexivity).
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  assert (AM : forall m', munch [(lo, sp)] me m' -> wmono asegs me m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ me m' [(lo, sp)] lo HA0 LOW0 MU' WM'). apply wclient_cons; [| apply wclient_nil].
    intros x Hx. left. unfold USTACK_TOP in *. lia. }
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (st_A _ _ _ _ _ _ ST) as GA. open_A GA.
  pose proof (af_client_consts RT AF Σ me HA0) as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in G1, G2.
  assert (RST : - 2^31 <= ds_status d < 2^31) by lia.
  assert (RLV' : - 2^31 <= ds_level d < 2^31) by lia. assert (RSG' : - 2^31 <= ds_strategy d < 2^31) by lia. assert (RLF' : - 2^31 <= ds_last_flush d < 2^31) by lia.
  carve_frame 96%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 96 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  (* the frame *)
  do 12 zstep. name_mem mF.
  lazymatch type of FR with rw_cells _ _ _ (CB 8 ?x :: _) => set (fj := x) in FR end.
  assert (WPF0 : WPF fj mF).
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK|]. unfold FRP. exact FR. }
  (* deflateStateCheck *)
  zstep. zstep. zstep. brF.
  zstep. zstep. clear G1. zstep.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  zstep. ck3. sl. zstep. zstep. brF.
  ck3. sl. zstep. zstep. brT.
  zstep. ck3. sl. zs.
  (* 0x8d2e0: the shadow of strm->state again, the -1 mapping, then the parameter checks *)
  assert (C2E0 : forall (y1 y5 y6 y7 y8 y9 y13 y15 y17 y18 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word),
    evt asegs Q (MS (mkR y1 (wz (sp + -96)) gp tp y5 y6 y7 y8 y9 (wz (-2)) (wz level) (wz strategy) y13 (wz (dl_S L + 56)) y15
                     (wz (Z.shiftr (dl_S L + 56) 3 + SHB)) y17 y18 (wz (dl_S L)) (wz SHB) y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
                F (wz 0x8e060) fc None mF (seg_rom asegs))).
  { intros y1 y5 y6 y7 y8 y9 y13 y15 y17 y18 y21 y22 y23 y24 y25 y28 y29 y30 y31.
    (* 0x8d2f4: the parameter checks on lv (the level after the mapping) *)
    assert (C2F4 : forall (lv : Z) (u1 u5 u6 u7 u8 u9 u13 u15 u16 u17 u18 u21 u22 u23 u24 u25 u28 u29 u30 u31 : word), lv = dp_level level ->
      evt asegs Q (MS (mkR u1 (wz (sp + -96)) gp tp u5 u6 u7 u8 u9 (wz (-2)) (wz lv) (wz strategy) u13 (wz (dl_S L + 56)) u15
                       u16 u17 u18 (wz (dl_S L)) (wz SHB) u21 u22 u23 u24 u25 s10 s11 u28 u29 u30 u31)
                  F (wz 0x8e074) fc None mF (seg_rom asegs))).
    { intros lv u1 u5 u6 u7 u8 u9 u13 u15 u16 u17 u18 u21 u22 u23 u24 u25 u28 u29 u30 u31 Elv.
      assert (RLV2 : - 2^31 <= lv < 2^31) by (rewrite Elv; unfold dp_level; destruct (level =? Z_DEFAULT_COMPRESSION); lia).
      zstep. zstep. if_cases K7; zify_cond K7; land64 K7.
      - (* strategy outside 0..4: Z_STREAM_ERROR *)
        assert (NV : ~ dp_valid level strategy).
        { unfold dp_valid, Z_FIXED. intros [_ HS']. clear - K7 HS' RSI. Z.div_mod_to_equations. lia. }
        apply (KBAD NV fj mF). exact WPF0.
      - zstep. zstep. if_cases K8; zify_cond K8; land64 K8.
        + (* level outside 0..9: Z_STREAM_ERROR *)
          assert (NV : ~ dp_valid level strategy).
          { unfold dp_valid. rewrite <- Elv. intros [HL' _]. clear - K8 HL' RLV2. Z.div_mod_to_equations. lia. }
          apply (KBAD NV fj mF). exact WPF0.
        + assert (RS1 : 0 <= strategy <= 4) by (clear - K7 RSI; Z.div_mod_to_equations; lia).
          assert (RL9 : 0 <= lv <= 9) by (clear - K8 RLV2; Z.div_mod_to_equations; lia).
          assert (HV : dp_valid level strategy) by (unfold dp_valid, Z_FIXED; rewrite <- Elv; lia).
          specialize (KLV HV). specialize (KFL HV). rewrite <- Elv in KLV, KFL. clear K7 K8 KBAD.
          pose proof (cfuncA_range (ds_level d)) as RCA1. pose proof (cfuncA_range lv) as RCA2.
          (* the state, its strategy and level fields *)
          zstep. zstep. zstep. zstep. zstep. sl. zs. zstep. zstep.
          (* 0x8d388: the function or the strategy changes: flush unless last_flush = -2 *)
          assert (C388 : (strategy <> ds_strategy d \/ cfuncA (ds_level d) <> cfuncA lv) ->
            forall (z1 z5 z6 z7 z10 z13 z14 z15 z16 z17 z23 z24 z25 z28 z29 z30 z31 : word),
            evt asegs Q (MS (mkR z1 (wz (sp + -96)) gp tp z5 z6 z7 (wz (dl_As L + 200)) (wz (dl_As L)) z10 (wz lv) (wz strategy) z13 z14 z15
                             z16 z17 (wz (dl_As L + 196)) (wz (dl_S L)) (wz SHB)
                             (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3)) z23 z24 z25 s10 s11 z28 z29 z30 z31)
                        F (wz 0x8e108) fc None mF (seg_rom asegs))).
          { intros HCH z1 z5 z6 z7 z10 z13 z14 z15 z16 z17 z23 z24 z25 z28 z29 z30 z31.
            zstep. ck3. sl. zs. zstep. zstep. if_cases KLF; zify_cond KLF; land64 KLF; rewrite ?signed_wz, ?unsigned_lit in KLF by lia.
            - (* last_flush <> -2: deflate(Z_BLOCK) first *)
              assert (FL1 : dparams_flushes d lv strategy = true).
              { unfold dparams_flushes. replace (ds_last_flush d =? -2) with false by (symmetry; apply Z.eqb_neq; first [lia | clear - KLF RLF'; Z.div_mod_to_equations; lia]). cbn [negb andb].
                rewrite <- cfuncA_eqb. destruct HCH as [NE|NE].
                + replace (strategy =? ds_strategy d) with false by (symmetry; apply Z.eqb_neq; exact NE). reflexivity.
                + replace (cfuncA (ds_level d) =? cfuncA lv) with false by (symmetry; apply Z.eqb_neq; exact NE). rewrite Bool.orb_true_r. reflexivity. }
              apply (KFL FL1 fj mF). exact WPF0.
            - (* last_flush = -2: no flush *)
              assert (FL0 : dparams_flushes d lv strategy = false).
              { unfold dparams_flushes. replace (ds_last_flush d =? -2) with true by (symmetry; apply Z.eqb_eq; first [lia | clear - KLF RLF'; Z.div_mod_to_equations; lia]).
                rewrite Bool.andb_false_r. reflexivity. }
              apply (KLV FL0 fj mF). exact WPF0. }
          zstep. if_cases KST; zify_cond KST; land64 KST; rewrite ?signed_wz, ?unsigned_lit in KST by lia.
          * (* the strategy changes *) apply C388. left. lia.
          * (* the same strategy: compare configuration_table[s->level].func with [level]'s *)
            assert (ARTF : ART RT Σ mF) by exact (AM mF MU WM).
            assert (LIBF : LIB_A mF)
              by (apply (LIB_A_of_munch me mF [(lo, sp)]); [exact LB0| exact MU|]; intros x Hx; pose proof (LIB_FP_range x Hx) as Rx; unfold SEGTOP_A in Rx; cbn [outside]; lia).
            pose proof (LIB_A_configuration_table mF LIBF) as CFG.
            assert (ZT : zsh asegs mF 810432 20).
            { apply (zsh_of_acc mF 810432 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
              apply (af_acc_static RT AF Σ mF 810432 160 ARTF); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia]. }
            pose proof (cfgA_func mF (ds_level d) CFG ltac:(lia)) as CF1. pose proof (cfgA_func mF lv CFG ltac:(lia)) as CF2. unfold PA_CFG in CF1, CF2.
            clear LIBF CFG.
            zstep. zstep. sl. zs.
            zstep. zstep. rewrite ?(Z.shiftl_mul_pow2 (ds_level d) 4) by lia. try change (2^4) with 16. zstep. zstep. zstep.
            ck3. sl.
            zstep. rewrite ?(Z.shiftl_mul_pow2 lv 4) by lia. try change (2^4) with 16. zstep. zstep.
            ck3. sl.
            lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
              pose proof (ro_cells_read_at asegs mm (810432 + ds_level d * 16 + 8) [C8 (wz (cfuncA (ds_level d)))] 0%nat (C8 (wz (cfuncA (ds_level d)))) 8
                            (wz (810432 + ds_level d * 16 + 8)) CF1 eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR1;
              pose proof (ro_cells_read_at asegs mm (810432 + lv * 16 + 8) [C8 (wz (cfuncA lv))] 0%nat (C8 (wz (cfuncA lv))) 8
                            (wz (810432 + lv * 16 + 8)) CF2 eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR2 end.
            zstep. zstep.
            zstep. if_cases KFN; zify_cond KFN; land64 KFN; rewrite ?unsigned_lit in KFN by lia.
            -- (* the same function: no flush *)
              assert (FL0 : dparams_flushes d lv strategy = false).
              { unfold dparams_flushes. rewrite <- cfuncA_eqb.
                replace (strategy =? ds_strategy d) with true by (symmetry; apply Z.eqb_eq; lia).
                replace (cfuncA (ds_level d) =? cfuncA lv) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity. }
              apply (KLV FL0 fj mF). exact WPF0.
            -- apply C388. right. lia. }
    zstep. sl. zstep. zstep. if_cases K6; zify_cond K6; land64 K6.
    - (* level <> -1 *)
      assert (NE1 : level <> -1) by (clear - K6 RLI; Z.div_mod_to_equations; lia).
      apply (C2F4 level). unfold dp_level.
      replace (level =? Z_DEFAULT_COMPRESSION) with false; [reflexivity|]. symmetry. apply Z.eqb_neq. unfold Z_DEFAULT_COMPRESSION. exact NE1.
    - (* level = -1: 6 *)
      assert (E1 : level = -1) by (clear - K6 RLI; Z.div_mod_to_equations; lia).
      zstep. apply (C2F4 6). rewrite E1. reflexivity. }
  (* deflateStateCheck's status test: 42 and 666 by compares, 57 and 113 through the bitmask of 57..113 *)
  zstep. zstep. zstep.
  destruct HST as [E|[E|[E|E]]]; rewrite E in *.
  - (* INIT_STATE (42) *)
    closed_br. zstep. zstep. closed_br. zstep. zstep. closed_br. zstep. apply C2E0.
  - (* GZIP_STATE (57) *)
    closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. apply C2E0.
  - (* BUSY_STATE (113) *)
    closed_br. zstep. zstep. zstep. zstep. zstep. closed_br. apply C2E0.
  - (* FINISH_STATE (666) *)
    closed_br. zstep. zstep. closed_br. apply C2E0.
Qed.
End PF.
