(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_asan_malloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 174 of its 197 lines of code are new or changed and 607 lines of the source are left out. *)





From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_adler32 ZG_dinit_kit.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Z_dresetA.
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
Local Ltac OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation wz := (Z_to_bv 64).

Definition drA_saved (s3 s2 s1 s0 ra : word) : list cell := [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition dr_W (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ah L, dl_Ah L + 2 * DS_NHEAD)].

Lemma ro_cells_sub : forall (m : mem) A cs pre mid post, ro_cells asegs m A cs -> cs = pre ++ mid ++ post ->
  ro_cells asegs m (A + Z.of_nat (cells_size pre)) mid.
Proof.
  intros m A cs pre mid post H ->. unfold ro_cells, cells_at in H |- *.
  rewrite cells_wf_app, cells_bytes_app, bytes_at_app in H. destruct H as ((W1 & W2) & (B1 & B2)).
  rewrite (cells_bytes_length pre W1) in B2.
  rewrite cells_wf_app in W2. rewrite cells_bytes_app, bytes_at_app in B2. destruct W2 as [W2 _]. destruct B2 as [B2 _].
  split; [exact W2| exact B2].
Qed.

Lemma cfgA_row_tbl : forall (m : mem) l, ro_cells asegs m 0xbaf60 LIBC_configuration_table -> 0 <= l <= 9 ->
  ro_cells asegs m (0xbaf60 + l * 16) [C2 (wz (cfg_good l)); C2 (wz (cfg_lazy l)); C2 (wz (cfg_nice l)); C2 (wz (cfg_chain l))].
Proof.
  intros m l T H. unfold cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  assert (C : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]; cbn [configuration_table Z.mul Z.add Pos.mul Pos.add].
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 0 LIBC_configuration_table) _ (skipn 4 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 5 LIBC_configuration_table) _ (skipn 9 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 10 LIBC_configuration_table) _ (skipn 14 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 15 LIBC_configuration_table) _ (skipn 19 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 20 LIBC_configuration_table) _ (skipn 24 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 25 LIBC_configuration_table) _ (skipn 29 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 30 LIBC_configuration_table) _ (skipn 34 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 35 LIBC_configuration_table) _ (skipn 39 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 40 LIBC_configuration_table) _ (skipn 44 LIBC_configuration_table) T _); reflexivity.
  - refine (ro_cells_sub m 0xbaf60 _ (firstn 45 LIBC_configuration_table) _ (skipn 49 LIBC_configuration_table) T _); reflexivity.
Qed.

Section DR.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.

Section W.
Variables (Σ : rts RT) (L : dlay) (X : deflate_state) (lo sp : Z).
Variables (gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 240 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).

Hypothesis DR_ELX : ds_level X = 6.
Hypothesis DR_EWX : ds_w_size X = 32768.
Hypothesis DR_EHX : ds_hash_size X = 32768.

Lemma DR_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma DR_INh : In (dl_Ah L, 65536) (rt_live RT Σ). Proof using LV. apply LV. right. left. reflexivity. Qed.

Lemma dr_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  evt asegs (fun ms => exists (m1 : mem) (x11 : word),
      ms = MS (mkR (wz 0x861dc) (wz (sp + -48)) gp tp t0 t1 t2 (wz (dl_S L)) (wz SHB) (wz (dl_S L)) x11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz ZA_DRESETKEEP) fc None m1 (seg_rom asegs)
      /\ munch [(lo, sp)] me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -48)
      /\ stk asegs m1 (sp + -48) (sp + -40)  
      /\ rw_cells asegs m1 (sp + -40) (drA_saved s3 s2 s1 s0 ra))
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz S) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DRESET) fc None me (seg_rom asegs)).
Proof using LO LOS SPH LAY.
  intros until fc. intros STK MI CC. unfold ZA_DRESET, ZA_DRESETKEEP, drA_saved. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia). assert (EU32 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 48%nat STK.
  apply (rw_cells_split_CB asegs _ _ [] 48 _ [] [8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 6 zstep. zstep. zstep. clear G1. zstep. zstep. zstep.
  apply evt_done. eexists _, _.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|].
  apply (proj1 (rw_cells_app _ _ [CB 8 (firstn 8 junk)] _)) in FR. destruct FR as [F0 FR].
  split; [pose proof (stk_of_rw_cells asegs _ _ _ F0) as G0; cbn in G0; replace (sp + -40) with (sp + -48 + 8) by lia; exact G0|].
  cbn in FR; replace (sp + -48 + Z.of_nat (cells_size [CB 8 (firstn 8 junk)])) with (sp + -40) in FR by (cbn; lia); exact FR.
Qed.

Definition drR (x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (sp + -48)) gp tp x5 x6 x7 x8 (wz SHB) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31.

Lemma dr_w2 : forall (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F fc (me1 : mem) (h1 h2 h3 h4 h5 : list byte),
  mem_inv asegs me1 -> (forall m', munch [(dl_As L, dl_As L + 212); (dl_Ah L + 65534, dl_Ah L + 65536)] me1 m' -> wmono asegs me1 m' -> ART RT Σ m') ->
  stk asegs me1 lo (sp + -48) -> zsh asegs me1 S 14 -> rw_cells asegs me1 (S + 56) [C8 (wz (dl_As L))] ->
  rw_cells asegs me1 (dl_As L) (dsA_cells L X h1 h2 h3 h4 h5) -> dhead asegs me1 L X ->
  evt asegs (fun ms => exists (m2 : mem) (x13' : word),
      ms = MS (drR (wz 0x862a4) x5 x6 x7 (wz (dl_As L + 5928)) (wz (dl_Ah L)) (wz 0) (wz 65534) x13' x14 x15 x16 x17 (wz (dl_As L)) (wz 0) x28 x29 x30 x31)
              F (wz e_asan_memset) fc None m2 (seg_rom asegs)
      /\ munch [(dl_As L, dl_As L + 212); (dl_Ah L + 65534, dl_Ah L + 65536)] me1 m2 /\ wmono asegs me1 m2 /\ mem_inv asegs m2 /\ stk asegs m2 lo (sp + -48)
      /\ rw_cells asegs m2 (dl_As L) (dsA_cells L (set_window_size X 65536) h1 h2 h3 h4 h5)
      /\ u8arr asegs m2 (dl_Ah L) (firstn (Z.to_nat 65534) (u16s (av16 (ds_head X) 32768)))
      /\ rw_cells asegs m2 (dl_Ah L + 65534) [C2 (wz 0)])
    (MS (drR (wz 0x861dc) x5 x6 x7 (wz S) (wz 0) x11 x12 x13 x14 x15 x16 x17 s2 s3 x28 x29 x30 x31) F (wz 0x861dc) fc None me1 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV DR_EWX DR_EHX.
  intros until h5. intros MI AM STK ZSH SST GA Ghead. pose proof DR_INs as INs. pose proof DR_INh as INh. unfold drR, e_asan_memset. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_sh _ _ LAY) as SEP2. pose proof (la_Sh _ _ LAY) as SEP3. pose proof (la_zs _ _ LAY) as SEP4.
  pose proof (la_zh _ _ LAY) as SEP5. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP4, SEP5, SEP9.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU32 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ah L + 65534, dl_Ah L + 65536)] me1) as MU. pose proof (wmono_refl asegs me1) as WM.
  unfold dsA_cells in GA. rewrite DR_EWX, DR_EHX in GA.

  unfold dhead, u16arr in Ghead. pose proof (av16_zlength (ds_head X) 32768 ltac:(lia)) as LH.
  destruct (u8arr_split3 asegs me1 (dl_Ah L) _ (Z.to_nat 65534) 2 Ghead ltac:(lia)) as (H1 & H2 & _). clear Ghead.
  replace (dl_Ah L + Z.of_nat (Z.to_nat 65534)) with (dl_Ah L + 65534) in H2 by lia.
  apply P.Z_dinit_kit.box in H1.
  zhide.
  zstep. brF.
  zstep. ck3. sl. zstep.
  zstep. ck3. sl. zstep. ck3. sl. zs.
  zstep. zstep. zs.
  ck3. sl. zstep. zstep. zstep. zstep. zs. sl.
  zstep. zs. zstep. zstep. zstep. zstep.
  ck3. sl. zstep. zs.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eexists _, _.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|].
  split; [unfold dsA_cells; dsred; rewrite DR_EWX, DR_EHX; close_cells GA|].
  split; [| exact H2]. apply P.Z_dinit_kit.unbox in H1. apply (u8arr_agree asegs me1 _ _ _ H1). rewrite length_firstn, Nat.min_l by lia.
  apply (agree_iv_of_munch _ me1 _ _ _ MU); [lia| lia| cbn [disjoint_from]; lia].
Qed.


Lemma dr_w3 : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ra : word) F fc (me3 : mem) (h1 h2 h3 h4 h5 hd0 hd1 hd2 hd3 hd4 : list byte),
  mem_inv asegs me3 -> (forall m', munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3 m' -> wmono asegs me3 m' -> ART RT Σ m') ->
  rw_cells asegs me3 (sp + -40) (drA_saved s3 s2 s1 s0 ra) -> stk asegs me3 lo (sp + -48) ->
  stk asegs me3 (sp + -48) (sp + -40) ->  
  rw_cells asegs me3 (dl_As L) (dsA_cells L (set_window_size X 65536) h1 h2 h3 h4 h5) ->
  rw_cells asegs me3 (dl_As L + 5881) (dsD_cells L X hd0 hd1 hd2 hd3 hd4) ->
  ro_cells asegs me3 0xbaf60 LIBC_configuration_table -> zsh asegs me3 0xbafc0 2 ->
  evt asegs (fun ms => exists (m4 : mem) (x11' x12' x13' x14' : word),
      ms = MS (mkR ra (wz sp) gp tp x5 x6 x7 s0 s1 (wz 0) x11' x12' x13' x14' x15 x16 x17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
              F (ret_pc ra) fc None m4 (seg_rom asegs)
      /\ munch [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3 m4 /\ wmono asegs me3 m4 /\ mem_inv asegs m4 /\ stk asegs m4 lo sp
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m4 (dl_As L) (dsA_cells L (set_matches (LM X) 0) k1 k2 k3 k4 k5))
      /\ (exists hd4', rw_cells asegs m4 (dl_As L + 5881) (dsD_cells L (set_matches (LM X) 0) hd0 hd1 hd2 hd3 hd4')))
    (MS (drR (wz 0x862a4) x5 x6 x7 (wz (dl_As L + 5928)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (dl_As L)) (wz 0) x28 x29 x30 x31) F (wz 0x862a4) fc None me3 (seg_rom asegs)).
Proof using AF AXF LO LOS SPH LAY BEL LV DR_ELX DR_EWX DR_EHX.
  intros until hd4. intros MI AM FR STK GAP GA GD CFG ZT. pose proof DR_INs as INs. unfold drR, drA_saved in *. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in HAs. unfold ZA_SEGTOP in HAs.
  assert (EU48 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5928, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] me3) as MU. pose proof (wmono_refl asegs me3) as WM.

  assert (SEPzt : dl_As L + 5968 <= shad 765888 \/ shad 765888 + 2 <= dl_As L).
  { pose proof (xf_live_hi RT AXF Σ me3 (dl_As L) 5968 (AM me3 MU WM) INs) as XH. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in XH. unfold shad, SHB. lia. }
  pose proof (cfgA_row_tbl me3 (ds_level X) CFG ltac:(rewrite DR_ELX; lia)) as ROW.
  pose proof (cfg_ranges (ds_level X)) as RTB.
  unfold dsA_cells in GA. unfold dsD_cells in GD. cbn [ds_level ds_w_size ds_hash_size set_window_size] in GA. rewrite DR_EWX, DR_EHX in GA.
  zhide.
  
  zstep. ck3. sl. zs.
  ck3. sl. zs.
  zstep. ck3. zstep. sl. zs.
  zstep. zstep. zstep. zstep. rewrite (Z.shiftl_mul_pow2 (ds_level X) 4) by lia. change (2^4) with 16. zstep.
  ck3. sl.
  zstep. ck3.
  zstep. sl. rewrite ?zx16_small by lia. zs.
  ck3. sl. zstep. ck3.

  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ro_cells_read_at asegs mm (765792 + ds_level X * 16) [C2 (wz (cfg_good (ds_level X))); C2 (wz (cfg_lazy (ds_level X))); C2 (wz (cfg_nice (ds_level X))); C2 (wz (cfg_chain (ds_level X)))]
                  0%nat (C2 (wz (cfg_good (ds_level X)))) 2 (wz (765792 + ds_level X * 16)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR0 end.
  zstep. clear HR0. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zstep. ck3. zstep. sl. rewrite ?zx16_small by lia. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zstep. zstep. zs. ck3. sl. zs.
  zstep. ck3. sl. zs.
  zstep. ck3. sl. zs.
  do 5 zstep. pose proof (stk_merge asegs _ _ _ _ STK GAP ltac:(lia)) as STK2. clear STK GAP. release_frame FR STK2 sp. zstep. zstep.
  apply evt_done. eexists. do 4 eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact STK2|].
  split.
  - do 5 eexists. unfold dsA_cells, LM, clear_hash. dsred. rewrite DR_EWX, DR_EHX. unfold MIN_MATCH.
    close_cells GA.
  - eexists. unfold dsD_cells, LM, clear_hash. dsred. close_cells GD.
Qed.

End W.
End DR.
