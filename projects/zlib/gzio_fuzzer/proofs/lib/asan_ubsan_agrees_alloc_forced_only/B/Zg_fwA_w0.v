(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/I_amemsetw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 82 of its 99 lines of code are new or changed and 515 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/Zg_fwA_w0.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* reloc_lits: moved to the unpatched link (both) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_fw_model Z_fw_slide Z_fw_read.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_defl_iface Z_fwA_defs Z_bkit Z_fwA_w0.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Section W.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (d : deflate_state) (inp : list Z) (nout lo sp : Z).
Variables (gp tp : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) nout lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis FW : fw_wf 32768 32768 d.

Lemma W_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Lemma fwA_w0g : forall (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (zp1 zp2 zp3 : list byte) (zresv : word),
  stk bsegs me lo sp -> mem_inv bsegs me -> client_consts me -> ART RT Σ me ->
  DST haI bsegs me L d -> rw_cells bsegs me S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh bsegs me S 14 ->
  evt bsegs (fun ms => exists (m1 : mem) (j72 : list byte) (v8 v16 v24 : word),
      ms = MS (fwR L sp gp tp (wz (dl_As L + 172)) (wz 32768) t1 t2 (wz 65274) (wz (ds_lookahead d + ds_strstart d)) (wz (ds_strstart d)) (wz 32768)
                  (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (P.Z_fw_model.fw_more0 d)) (wz (dl_As L + 96)) (wz (dl_As L))
                  (wz (Z.shiftr (dl_As L + 120) 3)) (wz (Z.shiftr (dl_As L + 112) 3)) s5 (wz (Z.shiftr (dl_As L + 5932) 3)) t3 t4 t5 t6)
              F (wz (if P.Z_fw_model.slide_cond d then FW_SLIDE else FW_READ)) fc None m1 (seg_rom bsegs)
      /\ munch [(lo, sp)] me m1 /\ wmono bsegs me m1 /\ mem_inv bsegs m1 /\ stk bsegs m1 lo (sp + -288)
      /\ rw_cells bsegs m1 (sp + -288) (fwA_slots L v8 v16 v24 (CB 8 j72) ++ fwA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ DST haI bsegs m1 L d /\ rw_cells bsegs m1 S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) /\ zsh bsegs m1 S 14)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_FILL_WINDOW) fc None me (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LOW LV FW.
  intros until zresv. intros STK MI CC HA ST ZS ZSH. unfold ZA_FILL_WINDOW, fwR, fwA_slots, fwA_saved. subst S.
  pose proof FW as FW0. destruct FW as [Wws _ Wwl Wwsz _ _ Whs _ _ _ _ Wins Wlook Wsl Wms _ Whw _ Wai _ _ _ _ _ _ _ _ _].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof W_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (AM : forall m', munch [(lo, sp)] me m' -> wmono bsegs me m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ me m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl bsegs me) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  pose proof ST as ST0. open_DST ST. open_A GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 288%nat STK.
  apply (rw_cells_split_CB bsegs _ _ [] 288 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
  zhide.
  do 14 zstep. zs.

  zstep. al8 (dl_As L). gF.
  zstep. zstep. clear G1. zstep. zs.

  zstep. zstep. zstep. zs. zstep. zs. zstep. zstep. if_false.
  zstep. zs. rewrite Wws.

  xsteps_to 0x9c9fc%Z.

  zstep. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep. if_false.
  zstep. zstep. zs. zstep. if_false.
  zstep. zstep. zs. zstep. if_false.
  zstep. zs. rewrite Wws. zstep. zstep. zs. zstep. zs. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DST haI bsegs mm L d) by (apply (DST_agree haI bsegs me mm L d ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MU| ..]; cbn [disjoint_from]; lia) end.

  unfold P.Z_fw_model.slide_cond, P.Z_fw_model.fw_more0, FW_SLIDE, FW_READ.
  replace (ds_window_size d - (ds_lookahead d + ds_strstart d)) with (ds_window_size d - ds_lookahead d - ds_strstart d) by lia.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (65274 <=? ds_strstart d) with false by (symmetry; apply Z.leb_gt; lia). cbv iota.
    apply evt_done. do 5 eexists. split; [reflexivity|]. (* 1.4: no j0 witness, sp+0 holds v8 *)
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [cbn [app]; cbv zeta; exact FR|]. split; [exact ST1|]. split; assumption.
  - replace (65274 <=? ds_strstart d) with true by (symmetry; apply Z.leb_le; lia). cbv iota.
    apply evt_done. do 5 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [cbn [app]; cbv zeta; exact FR|]. split; [exact ST1|]. split; assumption.
Qed.
End W.
