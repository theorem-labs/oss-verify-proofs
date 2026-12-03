(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dinit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 66 of its 82 lines of code are new or changed and 1721 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_defl_armsA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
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
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.

Section ARMSG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Lemma defl_buferrG : forall Σ c (Q : machine_state -> Prop) (X : deflate_state) (pc : Z) F (fc : fcsr0)
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word) (spc : list cell) (m : mem),
  (pc = 0x8e9b8 /\ y12 = wz (dl_S L)) \/ (pc = 0x8ede4 /\ y13 = wz (dl_S L)) \/ (pc = 0x8ea64 /\ y13 = wz (dl_S L)) ->
  DI Σ c X spc m -> cells_size spc = 232%nat ->
  DKE RT Σ0 L rest0 lo r me Σ c Q (wz (-5)) (fst (err_return X Z_BUF_ERROR)) ->
  evt asegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 (wz SHB) y19 y20 y21
                   y22 (wz (dl_S L + 56)) y24 y25 y26 y27 y28 y29 y30 y31) F (wz pc) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros HPC DI0 SZ HK.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. unfold apart, sh_apart in SEPSs, SEPzS.
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_S L, dl_S L + 112)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  destruct (errmsgA_facts RT AF Σ m HA LB) as (GOTE & TABE & ZT). unfold LIBC_z_errmsg in TABE.
  pose proof (unbox _ ROOM) as RM0.
  assert (FIN : forall mE, munch [(dl_S L, dl_S L + 112)] m mE -> munch (deflA_W L rest0 lo r) m mE -> wmono asegs m mE -> mem_inv asegs mE ->
            stk asegs mE lo (sp + -336) -> zsh asegs mE (dl_S L) 14 ->
            rw_cells asegs mE (dl_S L) (zs_call_cells haI L (cset_msg (ds_strm X) (MSG_ERR Z_BUF_ERROR)) zp1 zp2 zp3 zresv) ->
            DI Σ c (fst (err_return X Z_BUF_ERROR)) spc mE).
  { intros mE MUg' MU' WM' MI' STK' ZSH' ZS'.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X spc m mE _ spc DI0 MU' WM' MI'); [exact STK'| exact ZSH'| | | |].
    - split; [exists zp1, zp2, zp3, zresv; unfold err_return; cbn [fst]; dsred; exact ZS'|].
      apply DST_set_strm; [intros HB; exact HB|].
      apply (DST_agree haI asegs m mE L X ST). eapply (ag_blocks_munch haI); [exact LAY| exact MUg'| | | | |]; cbn [disjoint_from]; slia.
    - unfold err_return. cbn [fst]. dsred. apply (dout_agree asegs m mE L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mE _ _ MUg'); [lia| lia| cbn [disjoint_from]; slia].
    - unfold err_return. cbn [fst]. dsred. exact ROOM.
    - apply (rw_cells_agree asegs m mE _ _ FR). pose proof (rw_cells_bound asegs m _ _ FR) as B. rewrite cells_size_app, SZ in B |- *.
      change (cells_size (deflA_saved r)) with 104%nat in B |- *.
      apply (agree_iv_of_munch _ m mE _ _ MUg'); [lia| lia| cbn [disjoint_from]; lia]. }
  clear FR. zhide.
  destruct HPC as [[-> ->]|[[-> ->]|[-> ->]]].
  all: zstep; zstep; zstep; ck3; slT; zstep; ck3; slT.
  all: zstep; zs; name_mem mE; zstep; zstep.
  all: eapply HK; [| exact SZ].
  all: apply FIN; [exact MUg| exact MU| exact WM| assumption| exact STK| assumption|].
  all: unfold Z_BUF_ERROR, MSG_ERR; cbn [Z.ltb Z.compare Pos.compare Pos.compare_cont orb Z.sub Z.opp Z.add Z.pos_sub Pos.pred_double].
  all: unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_errmsg di_zcalloc di_zcfree haI nth Z.to_nat Pos.to_nat Pos.iter_op Nat.add Z.ltb]; unfold ZA_ZCALLOC, ZA_ZCFREE; dsred; close_cells ZS.
Qed.

End ARMSG.
