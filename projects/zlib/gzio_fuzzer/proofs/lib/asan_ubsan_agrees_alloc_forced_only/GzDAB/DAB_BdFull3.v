(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 104 of its 120 lines of code are new or changed and 344 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_BdFull3.v of this fuzz target, with its module paths changed. *)
(** * GzDAB.DAB_BdFull3: Z_FULL_FLUSH after CLEAR_HASH on gzio's both image, the B twin of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_BdFull3.v

    From 0xa0844 ([DAB_BdFull2.DKMSRG], back from the memset): slid = 0 (0xa0858); if lookahead is 0, strstart =
    block_start = insert = 0 (the stores at 0xa0898, 0xa08b4 and 0xa08c8); then the call of flush_pending at 0xa08dc
    ([B.Zg_defl_blocksA.DKFP3G]).  Both arms reload a2, s4 and s6 from the frame (0xa0874 / 0xa08cc). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA ZA_env Z_trees_iface Z_defl_iface Z_bkit Zg_defl_ifaceA Z_defl_kitA Zg_defl_kitA Zg_defl_armsA Zg_defl_pendA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_defl_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZG_dinit_kit Zg_defl_blocksA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_BdFull2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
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

Local Ltac ck3b := zstep; zstep; zstep.

Local Ltac pick_inside :=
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

Section BDFULL3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

(** 0xa0844 .. 0xa08dc: slid = 0, the lookahead test, the three resets, the call of flush_pending *)
Lemma defl_clh3G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  0 <= ds_lookahead X < 2^31 ->
  DKFP3G RT Σ0 L flush rest0 lo r me Σ c Q
    (if Z.eqb (ds_lookahead X) 0 then set_insert (set_block_start (set_strstart X 0) 0) 0 else X) ->
  DKMSRG RT Σ0 L flush rest0 lo r me Σ c Q X.
Proof using CTX AF.
  intros Σ c Q X RLA KFP. unfold DKMSRG. intros F fc. intros until m. intros DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU256 : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (RLA' : - 2^31 <= ds_lookahead X < 2^31) by lia.
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5932, dl_As L + 5936); (dl_As L + 5960, dl_As L + 5964)] m) as MUg.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  open_DST ST. open_A GA. open_D GD.
  pose proof (unbox _ ROOM) as RM0.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  (* add a0,s2,28 (s + 5960); its shadow check; sw zero,0(a0): slid = 0 (the junk cell of the D group) *)
  zstep. ck3b. sl. zs.
  (* add a0,s3,180; lookahead's shadow check; lw a0,0(a0); ld a2,144(sp); ld s4,64(sp); ld s6,56(sp) *)
  zstep. ck3b. sl.
  zs. zstep. zstep. zstep.
  (* bnez a0,0xa08d8 *)
  zstep.
  if_cases KL; zify_cond KL; rewrite ?unsigned_lit in KL by lia.
  - (* lookahead <> 0: straight to flush_pending (0xa08d8 mv a0,a2; jal); only the slid cell was written *)
    zstep. zstep.
    name_mem mB.
    replace (ds_lookahead X =? 0) with false in KFP by (symmetry; apply Z.eqb_neq; lia). cbv beta iota in KFP.
    unfold DKFP3G in KFP. eapply KFP.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; exact ZS|].
      tr_groupsA MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; close_cells GA| exact GB| exact GC
                   | exists hD0, hD1, hD2, hD3; eexists; unfold dsD_cells; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
    + apply (dout_agree bsegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
  - (* lookahead = 0: strstart = 0, block_start = 0, insert = 0 (insert through s2 = s + 5932) *)
    zstep. ck3b. sl. zs.
    zstep. ck3b. slT. zs.
    ck3b. sl. zs.
    zstep. zstep. zstep. zstep. zstep.
    name_mem mB.
    replace (ds_lookahead X =? 0) with true in KFP by (symmetry; apply Z.eqb_eq; lia). cbv beta iota in KFP.
    unfold DKFP3G in KFP. eapply KFP.
    apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mB _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
    + split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      tr_groupsA MUg.
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC
                   | exists hD0, hD1, hD2, hD3; eexists; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY0].
    + dsred. apply (dout_agree bsegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUg); [lia| lia| cbn [disjoint_from]; slia].
    + dsred. exact ROOM.
    + unfold spF, deflA_saved. cbn [app]. exact FR.
Qed.
End BDFULL3.
