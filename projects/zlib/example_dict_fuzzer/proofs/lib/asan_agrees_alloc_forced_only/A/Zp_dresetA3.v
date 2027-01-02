(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Zp_drep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate RefDeflateInitLib FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Zp_dinit_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZGp_drep ZA_kit Zp_dimgA ZGp_dkit ZAp_env Zp_trees_iface Z_adler32 ZGp_dinit_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zp_dresetA.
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
Ltac shz_sc ::= first [ reflexivity | lia8 ].
Local Ltac OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.

Ltac pick_inside :=
  lazymatch goal with
  | |- _ \/ _ => first [ left; pick_inside | right; pick_inside ]
  | |- _ /\ _ => split; lia
  | |- False => fail
  end.
Local Ltac footprint_after_store_with segs m a bs n Hn Ha Hl ::=
  repeat match goal with
  | MU : munch ?Wq ?mq m |- _ =>
      first [ apply (munch_write_n Wq mq m a bs n Hn Ha Hl) in MU; [ | cbn [inside]; pick_inside ]
            | fail 100 "store outside the declared footprint:" a ]
  | WMo : wmono segs ?mq m |- _ => apply (wmono_write segs mq m (wa a) bs) in WMo
  | STq : stk segs m ?loq ?hiq |- _ =>
      first [ apply (stk_write_n segs m loq hiq a bs n Hn Ha Hl) in STq
            | fail 100 "cannot transport stk hypothesis" STq ]
  end.
Local Notation wz := (Z_to_bv 64).

Definition drA_saved (s3 s2 s1 s0 ra : word) : list cell := [C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition dr_W (L : dlay) (lo sp : Z) : list (Z * Z) := [(lo, sp); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Ah L, dl_Ah L + 2 * (DS_NHEAD L))].

Ltac st16 ARR a n A idx v EQ :=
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

Lemma land_shl32_shr31A : forall h, 0 <= h < 2^32 -> Z.shiftr (Z.land (Z.shiftl h 32) 18446744073709551615) 31 = 2 * h.
Proof.
  intros h Hh.
  rewrite Z.shiftl_mul_pow2 by lia.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 64) with 18446744073709551616.
  rewrite Z.mod_small by nia.
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 31) with 2147483648.
  replace (h * 4294967296) with ((2 * h) * 2147483648) by ring.
  rewrite Z.div_mul by lia. reflexivity.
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

Hypothesis DR_EWX : ds_w_size X = dl_ws L.
Hypothesis DR_EHX : ds_hash_size X = dl_hs L.

Lemma DR_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma DR_INh : In (dl_Ah L, 2 * dl_hs L) (rt_live RT Σ). Proof using LV. apply LV. right. left. reflexivity. Qed.

Lemma dr_w1 : forall (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) F fc,
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me ->
  evt asegs (fun ms => exists (m1 : mem) (x11 : word),
      ms = MS (mkR (wz 0x86548) (wz (sp + -48)) gp tp t0 t1 t2 (wz (dl_S L)) (wz SHB) (wz (dl_S L)) x11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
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
  mem_inv asegs me1 -> (forall m', munch [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * dl_hs L - 2), dl_Ah L + 2 * dl_hs L)] me1 m' -> wmono asegs me1 m' -> ART RT Σ m') ->
  stk asegs me1 lo (sp + -48) -> zsh asegs me1 S 14 -> rw_cells asegs me1 (S + 56) [C8 (wz (dl_As L))] ->
  rw_cells asegs me1 (dl_As L) (dsA_cells L X h1 h2 h3 h4 h5) -> dhead asegs me1 L X -> dl_hs L <= arr_len (ds_head X) ->
  evt asegs (fun ms => exists (m2 : mem) (x13' : word),
      ms = MS (drR (wz 0x86610) x5 x6 x7 (wz (dl_As L + 5928)) (wz (dl_Ah L)) (wz 0) (wz (2 * dl_hs L - 2)) x13' x14 x15 x16 x17 (wz (dl_As L)) (wz 0) x28 x29 x30 x31)
              F (wz e_asan_memset) fc None m2 (seg_rom asegs)
      /\ munch [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * dl_hs L - 2), dl_Ah L + 2 * dl_hs L)] me1 m2 /\ wmono asegs me1 m2 /\ mem_inv asegs m2 /\ stk asegs m2 lo (sp + -48)
      /\ rw_cells asegs m2 (dl_As L) (dsA_cells L (set_window_size X (2 * dl_ws L)) h1 h2 h3 h4 h5)
      /\ u8arr asegs m2 (dl_Ah L) (firstn (Z.to_nat (2 * dl_hs L - 2)) (u16s (av16 (arr_set (ds_head X) (dl_hs L - 1) 0) (dl_hs L))))
      /\ u8arr asegs m2 (dl_Ah L + (2 * dl_hs L - 2)) (le2 (wz 0)))
    (MS (drR (wz 0x86548) x5 x6 x7 (wz S) (wz 0) x11 x12 x13 x14 x15 x16 x17 s2 s3 x28 x29 x30 x31) F (wz 0x86548) fc None me1 (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV DR_EWX DR_EHX.
  intros until h5. intros MI AM STK ZSH SST GA Ghead HLEN. pose proof DR_INs as INs. pose proof DR_INh as INh. unfold drR, e_asan_memset. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_sh _ _ LAY) as SEP2. pose proof (la_Sh _ _ LAY) as SEP3. pose proof (la_zs _ _ LAY) as SEP4.
  pose proof (la_zh _ _ LAY) as SEP5. pose proof (la_zS _ _ LAY) as SEP9. unfold apart, sh_apart in SEP1, SEP2, SEP3, SEP4, SEP5, SEP9.
  pose proof (la_ws _ _ LAY) as WS. pose proof (la_hs _ _ LAY) as HS. pose proof (la_al _ _ LAY) as AL.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU32 : bv_unsigned (wz (sp + -48)) = sp + -48) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ah L + (2 * dl_hs L - 2), dl_Ah L + 2 * dl_hs L)] me1) as MU. pose proof (wmono_refl asegs me1) as WM.
  unfold dsA_cells in GA. rewrite DR_EWX, DR_EHX in GA.
  unfold dhead, u16arr in Ghead. pose proof (av16_zlength (ds_head X) (dl_hs L) ltac:(lia)) as L16.
  zhide.
  zstep. brF.
  zstep. ck3. sl. zstep.
  zstep. ck3. sl. zstep. ck3. sl. zs.
  zstep. zstep. zs.
  ck3. sl. zstep. zstep. zstep. zstep. zs. sl.
  zstep. zs. zstep. zstep. zstep. zstep.
  rewrite (land_shl32_shr31A (dl_hs L + -1)) by lia.
  ck3. sl. zstep.
  zs.
  st16 Ghead (ds_head X) (dl_hs L) (dl_Ah L) (dl_hs L + -1) 0 ltac:(reflexivity).
  zstep. zstep. zstep. zstep. zstep. zstep.
  assert (EA2 : Z.shiftl (Z.land (dl_hs L + -1) 4294967295) 1 = 2 * dl_hs L - 2).
  { change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. rewrite Z.mod_small by lia. rewrite Z.shiftl_mul_pow2 by lia. lia. }
  rewrite EA2. clear EA2.
  assert (EW : Z.shiftl (dl_ws L) 1 = 2 * dl_ws L) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  destruct (u8arr_split3 asegs _ (dl_Ah L) _ (Z.to_nat (2 * dl_hs L - 2)) 2 Ghead ltac:(rewrite u16s_length, av16_length; lia)) as (HD1 & HD2 & _).
  replace (dl_Ah L + Z.of_nat (Z.to_nat (2 * dl_hs L - 2))) with (dl_Ah L + (2 * dl_hs L - 2)) in HD2 by lia.
  apply u8arr_of_rw_cells in HD2.
  rewrite Zp_dinit_kit.u16s_av16_last in HD2 by lia.
  replace (dl_hs L - 1) with (dl_hs L + -1) in HD2 by lia.
  rewrite arr_get_set_same in HD2 by lia.
  apply evt_done. eexists _, _.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|].
  split; [unfold dsA_cells; dsred; rewrite DR_EWX, DR_EHX; rewrite <- EW; close_cells GA|].
  split; [exact HD1| exact HD2].
Qed.
End W.
End DR.
