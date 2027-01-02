(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/openssl/bndiv/proofs/lib/B/R_asan_malloc.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 77 of its 91 lines of code are new or changed and 339 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_stoA_pro.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_defl_iface ZG_dinit_kit Zg_defl_ifaceA Zg_stoA_defs.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Ltac ck3 := zstep; zstep; zstep.
Ltac sl := zstep; if_false.

Section PRO.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (d : deflate_state) (flush lo sp : Z).
Variables (gp tp : word) (me : mem).
Let S := dl_S L.
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis WS : ds_w_size d = 32768.
Hypothesis PBS : ds_pending_buf_size d = 65536.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm d) < 2^31.
Hypothesis HFL : 0 <= flush <= 5.

Lemma W_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.

Lemma stoA_pro : forall (ra t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0) (zp1 zp2 zp3 : list byte) (zresv : word),
  stk asegs me lo sp -> mem_inv asegs me -> client_consts me -> ART RT Σ me ->
  DST haI asegs me L d -> rw_cells asegs me S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) -> zsh asegs me S 14 ->
  evt asegs (fun ms => exists (m1 : mem) (j176 j208 j216 j224 j232 y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word),
      ms = MS (stoRA L flush sp gp tp y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31) F (wz STA_HEAD) fc None m1 (seg_rom asegs)
      /\ munch [(lo, sp)] me m1 /\ wmono asegs me m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp + -320)
      /\ rw_cells asegs m1 (sp + -320) (stoA_slots L flush (cs_avail_in (ds_strm d)) j176 j208 j216 j224 j232 ++ stoA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)
      /\ DST haI asegs m1 L d /\ rw_cells asegs m1 S (zs_call_cells haI L (ds_strm d) zp1 zp2 zp3 zresv) /\ zsh asegs m1 S 14)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz ZA_DEFLATE_STORED) fc None me (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LOW LV WS PBS RAI HFL.
  intros until zresv. intros STK MI CC HA ST ZS ZSH. pose proof W_INs as INs. unfold ZA_DEFLATE_STORED, stoRA, stoA_slots, stoA_saved, STA_HEAD. subst S.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (la_Ss _ _ LAY) as SEP1. pose proof (la_zs _ _ LAY) as SEP4. unfold apart, sh_apart in SEP1, SEP4.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  assert (AM : forall m', munch [(lo, sp)] me m' -> wmono asegs me m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ me m' _ lo HA LOW MU' WM'). apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  pose proof (munch_refl [(lo, sp)] me) as MU. pose proof (wmono_refl asegs me) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS |- *. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS |- *.
  pose proof ST as ST0. open_DST ST. open_A GA.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  carve_frame 320%nat STK.
  assert (LEN : length junk = 320%nat) by exact (proj1 (proj1 (proj1 FR))).
  apply (rw_cells_split_CB asegs _ _ [] 320 _ [] [8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.

  lazymatch type of FR with rw_cells _ _ _ (_ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: CB 8 ?a :: _ :: _ :: CB 8 ?b :: CB 8 ?c :: _) =>
    destruct (le8_of_bytes a ltac:(rewrite length_firstn, ?length_skipn, LEN; reflexivity)) as (z176 & _ & E176);
    destruct (le8_of_bytes b ltac:(rewrite length_firstn, ?length_skipn, LEN; reflexivity)) as (z232 & _ & E232);
    destruct (le8_of_bytes c ltac:(rewrite length_firstn, ?length_skipn, LEN; reflexivity)) as (z224 & _ & E224) end.
  zhide.
  do 14 zstep.
  zstep. zstep. clear G1. zstep.
  xsteps_to 0x924c4%Z.
  rewrite PBS, WS. rewrite zx32_wz by lia. if_false.
  xsteps_to 0x924c4%Z.
  rewrite ?sx32_wz in FR by lia.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (ST1 : DST haI asegs mm L d) by (apply (DST_agree haI asegs me mm L d ST0); eapply (ag_blocks_munch haI); [exact LAY| exact MU| ..]; cbn [disjoint_from]; lia) end.
  apply evt_done. exists m, (wz z176), (wz 0), (wz 0), (wz z224), (wz z232). do 21 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split.
  { cbn [app]. eapply rw_cells_recastG; [exact FR| cbn; repeat split; reflexivity| cbn [cells_bytes cbytes app]; rewrite E176, E224, E232; reflexivity]. }
  split; [exact ST1|]. split; assumption.
Qed.
End PRO.
