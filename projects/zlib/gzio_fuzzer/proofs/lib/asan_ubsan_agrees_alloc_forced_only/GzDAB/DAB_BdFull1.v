(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_infl_a_lenlens.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 116 of its 134 lines of code are new or changed and 1579 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_BdFull1.v of this fuzz target, with its module paths changed. *)
(** * GzDAB.DAB_BdFull1: Z_FULL_FLUSH's CLEAR_HASH up to its __asan_memset call on gzio's both image, the B twin of
    projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzDAA/DAA_BdFull1.v

    From 0xa07b8 (G's [B.Z_defl_kitA.DKG] at that pc, after the empty stored block): head[hash_size - 1] = NIL (the
    2-byte store at 0xa0838), then the call memset(head, 0, (hash_size - 1) * 2) at 0xa0840 ([DKMSG]).  The state at
    the call is [set_head X (arr_set (ds_head X) 32767 0)], [DeflateLz.clear_hash]'s first step.  B adds the UBSan
    checks of the store's address (head + 65534 does not wrap, is not null, head is not null, the address is even),
    each decided from the layout. *)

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

Local Ltac st16b ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bsegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Section BDFULL1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

(** the state at CLEAR_HASH's memset call (0xa0840, back at 0xa0844): memset(head, 0, 65534); s2 = s + 5932 *)
Definition DKMSG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y9 y13 y14 y15 y16 y17 y25 y26 y27 y28 y29 y30 y31 : word)
         (j0 j128 : list byte) (m : mem),
    DI Σ c X (spF L flush j0 j128) m ->
    evt bsegs Q (MS (mkR (wz 0xa0804) (wz (bv_unsigned (r_sp r) + -256)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L + 40)) y9 (wz (dl_Ah L))
                         (wz 0) (wz 65534) y13 y14 y15 y16 y17 (wz (dl_As L + 5932))
                         (wz (dl_As L)) (wz (dl_S L + 32)) (wz SHB) (wz (gsh (dl_S L + 32))) (wz (dl_As L + 8)) (wz (gsh (dl_As L + 8))) y25 y26 y27 y28 y29 y30 y31)
                    F (wz e_asan_memset) fc None m (seg_rom bsegs)).

Lemma defl_clh1G : forall Σ c (Q : machine_state -> Prop) (X : deflate_state),
  ds_hash_size X = 32768 ->
  DKMSG Σ c Q (set_head X (arr_set (ds_head X) 32767 0)) ->
  forall x10, DKG RT Σ0 L flush rest0 lo r me 0xa0778 Σ c Q x10 (wz (dl_S L + 32)) (wz (gsh (dl_S L + 32))) X.
Proof using CTX inp AF.
  intros Σ c Q X EHX KMS x10. unfold DKG. intros F fc. intros until j128. intros m DI0.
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
  pose proof (la_Sh _ _ LAY) as QSh. pose proof (la_zh _ _ LAY) as Qzh. pose proof (la_sh _ _ LAY) as Qsh. pose proof (la_wh _ _ LAY) as Qwh.
  unfold apart, sh_apart in QSh, Qzh, Qsh, Qwh.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LVf; right; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl bsegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (unbox _ ROOM) as RM0.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA.
  pose proof (ln_head _ LENS) as Lhead. try rewrite EHX in GA.
  unfold spF, deflA_saved in FR. cbn [app] in FR.
  zhide.
  (* add a0,s3,120; the head field's shadow check (beqz taken) *)
  zstep. ck3b. slT.
  (* add a1,s3,132; the hash_size field's shadow check; ld a0,120(s3) (head); bnez a2 *)
  zstep. ck3b. zstep. sl.
  (* lw a1,0(a1); add a1,a1,-1; sll a1,a1,32; srl a2,a1,31; add a1,a0,a2 *)
  zstep. zstep. zstep. zstep. zstep.
  (* UBSan: head + 65534 does not wrap; is not 0 against head not 0; head not 0; the address is even *)
  gF.
  zstep. zstep. zstep. gX.
  gF.
  zstep. al2 (dl_Ah L + 65534). gF.
  (* the slot's shadow check *)
  ck3b. sl.
  (* lui a3,1; addw s2,a3,1836; add s2,s3,s2 *)
  zstep. zstep. zstep.
  (* sh zero,0(a1): head[hash_size - 1] = NIL *)
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_Ah L, dl_Ah L + 65536)] mm) as MUh end.
  open_u16 Ghead.
  st16b Ghead (ds_head X) 32768 (dl_Ah L) 32767 0 ltac:(reflexivity).
  (* li a1,0; jal __asan_memset *)
  zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Ghead3 : dhead bsegs mm L (set_head X (arr_set (ds_head X) 32767 0))) by (unfold dhead, u16arr; dsred; exact Ghead) end.
  clear Ghead.
  tr_groupsA MUh.
  name_mem mC.
  assert (DI2 : DI Σ c (set_head X (arr_set (ds_head X) 32767 0)) (spF L flush j0 j128) mC).
  { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c X _ m mC _ _ DI0 MU WM); [assumption| assumption| assumption| | | |].
    - split; [exists zp1, zp2, zp3, zresv; dsred; exact ZS|].
      constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead3| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY1].
    - dsred. apply (dout_agree bsegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUh); [lia| lia| cbn [disjoint_from]; slia].
    - dsred. exact ROOM.
    - unfold spF, deflA_saved. cbn [app]. exact FR. }
  unfold DKMSG in KMS. eapply KMS. all: first [exact DI2 | exact (wz 0)].
Qed.
End BDFULL1.
