(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2027-01: the faster step tactics of Lib/WalkMem.v are loaded; comments that say nothing
   about the proof are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms RefInflateSafeD RefInflateSafeS2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit Z_dimgA Z_iimgA Z_infl_defsA Z_infl_proA Z_infl_proA2.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.WalkMem.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Notation wz := (Z_to_bv 64).

Definition IPRO_D : Z := 0x9c1d4.

Definition mode_td (md : Z) : Z := if md =? TYPE then TYPEDO else md.

Section IPRO3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ipro_wC : forall (usp spb Fr lo : Z) (L : ilay) (s : inflate_state) (c : icall) (p1 p2 p3 : list byte) (dt resv : word) (j472 : list byte)
    (gp tp t0 t1 t2 x12 x13 a5 a6 a7 s3 s4 s6 s10 s11 t3 t4 t5 t6 : word) (Σ : rts RT) F fc (m : mem),
  let S := il_S L in let As := il_As L in
  0x7fff7f800000 <= lo -> lo <= spb -> spb + 656 < 2^47 -> 0 <= usp < 2^63 -> 0 < Fr -> Fr + 64 <= lo ->
  ilay_okA haII L s -> S + 112 <= lo -> As + 7176 <= lo -> 0 < il_NI L + ic_next_in c < 2^47 -> 0 < il_NO L + ic_next_out c < 2^47 ->
  HEAD <= is_mode s <= SYNC ->
  mem_inv asegs m -> ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (As, 7176) (rt_live RT Σ) ->
  rw_cells asegs m S (izs_call_cells haII L c p1 p2 dt p3 resv) -> zsh asegs m S 14 -> rw_cells asegs m As (isA_cells haII L s) ->
  rw_cells asegs m (spb + 472) [CB 8 j472] ->
  evt asegs (fun ms => exists (m' : mem) (x11' x12' x13' : word),
      ms = MS (mkR (wz (As + 8)) (wz spb) gp tp (wz (il_NO L + ic_next_out c)) (wz (Z.shiftr S 3 + SHB)) (wz (il_NI L + ic_next_in c)) (wz usp) (wz spb) (wz Fr) x11' x12' x13' (wz As) (wz (S + 24)) (wz (Z.shiftr (S + 24) 3 + SHB)) (wz (S + 8)) (wz S) s3 s4 (wz SHB) s6 (wz (-2)) (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 (wz (Z.shiftr (As + 8) 3 + SHB)) t6)
             F (wz IPRO_D) fc None m' (seg_rom asegs)
      /\ munch [(As + 8, As + 12); (spb + 472, spb + 480)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' S (izs_call_cells haII L c p1 p2 dt p3 resv) /\ zsh asegs m' S 14
      /\ rw_cells asegs m' As (isA_cells haII L (iset_mode s (mode_td (is_mode s))))
      /\ rw_cells asegs m' (spb + 472) [C8 (wz 16209)])
    (MS (mkR (wz IPRO_RA1) (wz spb) gp tp t0 t1 t2 (wz usp) (wz spb) (wz Fr) (wz (-15)) x12 x13 (wz (-13)) a5 a6 a7 (wz S) s3 s4 (wz SHB) s6 (wz (-2)) (wz (shad Fr)) (wz Fr) s10 s11 t3 t4 t5 t6)
        F (wz IPRO_B) fc None m (seg_rom asegs)).
Proof using AF.
  intros until m. cbv zeta. intros LOS LOB SPH USP F0 FLO LAY SLO AsLO NIR NOR MR MI HA LOW IN CELLS ZS GA SL.
  unfold IPRO_RA1, IPRO_B, IPRO_D in *. unfold HEAD, SYNC in MR.
  pose proof (ilayA_ranges haII L s LAY) as ((As0 & As16 & AsH) & (S0 & S8 & SH & STOP) & _). cbn [ii_top haII] in STOP. unfold ZA_SEGTOP in STOP.
  pose proof LAY as (_ & _ & AP & SHA & SHS & _). unfold apart, sh_apart in AP, SHA, SHS.
  pose proof (shad_range (il_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EUB : bv_unsigned (wz spb) = spb) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (il_S L)) = il_S L) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (il_As L)) = il_As L) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(il_As L + 8, il_As L + 12); (spb + 472, spb + 480)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(il_As L + 8, il_As L + 12); (spb + 472, spb + 480)] m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM').
    apply wclient_cons; [intros x Hx; right; right; left; exists (il_As L), 7176; split; [exact IN| lia]|].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  unfold izs_call_cells, izs_priv_cells in CELLS. cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO] in CELLS. unfold ZA_ZCALLOC, ZA_ZCFREE in CELLS.
  unfold isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.

  xsteps_to 0x9c080. zstep. zstep. if_true. zstep. zstep. if_true.
  xsteps_to 0x9c0a4. zstep. zstep. if_true. zstep. zstep. if_true.

  xsteps_to 0x9c0c8. zstep. zstep. if_true. zstep. zstep. ifT.
  xsteps_to 0x9c0e8. zstep. zstep. if_true. zstep. zstep. ifT.

  xsteps_to 0x9c10c. zstep. zstep. if_true. zstep. rewrite (sx32_wz (is_mode s)) by lia. zstep. zstep. zstep.
  try rewrite (land_ones64 (is_mode s)) by lia. rewrite (swrap32_sub (is_mode s) 16180 _ eq_refl) by lia.
  zstep. zstep. br_true.

  xsteps_to 0x9c140. zstep. zstep. if_true. zstep. zstep. ifT.
  xsteps_to 0x9c160. zstep. zstep. if_true. zstep. zstep. zstep. ifT.

  zstep. zstep. if_true. zstep. xsteps_to 0x9c198. zstep. zstep. if_true. zstep. rewrite (sx32_wz (is_mode s)) by lia.
  zstep. zstep. zstep. lstep.
  zstep. br_cases K.
  -
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|]. split; [| exact SL].
    unfold mode_td. replace (is_mode s =? TYPE) with false by (symmetry; apply Z.eqb_neq; unfold TYPE; exact K).
    unfold isA_cells. ired. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
  -
    zstep. zstep. if_true. lstep. zstep. lstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|].
    split; [unfold izs_call_cells, izs_priv_cells; cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact CELLS|].
    split; [exact ZS|]. split; [| exact SL].
    unfold mode_td. replace (is_mode s =? TYPE) with true by (symmetry; apply Z.eqb_eq; unfold TYPE; lia).
    unfold isA_cells, TYPEDO. ired. cbn [Z_irep.win_addr ZG_irep.cp_addr]. exact GA.
Qed.
End IPRO3.
