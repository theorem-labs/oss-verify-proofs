(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RF_alloc_slot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 257 of its 284 lines of code are new or changed and 11400 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_RlFbD.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSafeW LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require DeflateOverlay RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_slowA_defs Z_slowA_pass ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_HfKit DAA_RlDefs DAA_RlKit.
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
Ltac slT := zstep; if_true.
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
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

(** the call of _tr_flush_block 0x946ec *)
Definition fbdR1 (L : dlay) (sp : Z) (gp tp : word) (bufv blen : Z) (x5 x6 x14 x15 x16 x17 y18 x29 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz RA_FBD_RA) (wz (sp + -256)) gp tp x5 x6 (wz SHB) (wz (Z.shiftr (s + 152) 3 + SHB)) (wz (s + 160)) (wz s) (wz bufv) (wz blen) (wz 0) x14 x15 x16 x17 y18
      (wz 3) (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s)
      (wz (s + 5888)) x29 (wz (Z.shiftr (s + 180) 3 + SHB)) x31.

(** back from _tr_flush_block at 0x946f0 *)
Definition fbdR1r (L : dlay) (sp : Z) (gp tp : word) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 y18 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR (wz RA_FBD_RA) (wz (sp + -256)) gp tp x5 x6 x7 (wz (Z.shiftr (s + 152) 3 + SHB)) (wz (s + 160)) x10 x11 x12 x13 x14 x15 x16 x17 y18
      (wz 3) (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s)
      x28 x29 x30 x31.

(** 0x94780 (s11 = the length), and the join 0x94854 when it is 0 *)
Definition fbdR2 (L : dlay) (sp : Z) (gp tp : word) (flen pend : Z) (x1 y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp y5 y6 y7 (wz (Z.shiftr (s + 40) 3 + SHB)) (wz s) (wz pend) y11 (wz SHB) y12 y14 y15 y16 y17 (wz (s + 40))
      (wz (dl_S L + 32)) (wz flen) (wz (s + 180)) (wz (Z.shiftr s 3 + SHB)) (wz (s + 172)) (wz (dl_S L)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB))
      (wz (s + 212)) (wz s) y28 y29 y30 y31.

(** the call of __asan_memcpy 0x947c4, and back from it at 0x947c8 *)
Definition fbdRM (L : dlay) (sp : Z) (gp tp : word) (flen : Z) (x1 y5 y6 y7 y10 y11 y12 x13 y14 y15 y16 y17 y28 y29 y30 y31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp y5 y6 y7 (wz (Z.shiftr (s + 40) 3 + SHB)) (wz s) y10 y11 y12 x13 y14 y15 y16 y17 (wz (s + 40))
      (wz (dl_S L + 32)) (wz flen) (wz SHB) (wz (Z.shiftr s 3 + SHB)) (wz (s + 32)) (wz (dl_S L)) (wz (Z.shiftr (dl_S L + 32) 3 + SHB))
      (wz (Z.shiftr (s + 32) 3 + SHB)) (wz s) y28 y29 y30 y31.

Section FD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVR L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma RD_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma RD_INb : In (dl_Ab L, 65536) (rt_live RT Σ). Proof using LV. apply LV. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleA_slots, slowA_saved in FRL; cbn [app] in FRL.

Variable X : deflate_state.
Hypothesis FOK : flush_ok X 0.
Hypothesis LBS : ds_lit_bufsize X = 16384.
Hypothesis WSX : ds_w_size X = 32768.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis ROOMF : (length (cs_out_rev (ds_strm (flush_block_only X 0))) <= length rest0)%nat.
Let X1 := P.Z_slow_model.fbo1 X 0.
Let X2 := P.Z_slow_model.fbo2 X 0.
Let d1 := P.Z_slow_model.fbo3 X 0.
Let flen := fp_len d1.
Let bufv : Z := match DeflateOverlay.fb_buf X with Some off => dl_Aw L + off | None => 0 end.

(** 0x944d8 .. 0x946ec: buf, len, last = 0, the call of _tr_flush_block *)
Lemma rfbD_w1 : forall (mb : mem) (j0 j120 : list byte) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 j120 ->
  evt asegs (fun ms => exists y18 : word,
      ms = MS (fbdR1 L sp gp tp bufv (DeflateOverlay.fb_len X) x5 x6 x14 x15 x16 x17 y18 x29 x31) F (wz ZA_TR_FLUSH_BLOCK) fc None m (seg_rom asegs))
    (MS (rleRT L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x29 x31) F (wz RA_FBD) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF.
  intros until zresv. intros AM W. winv_intro W. unfold fbdR1, rleRT, RA_FBD, RA_FBD_RA, ZA_TR_FLUSH_BLOCK in *.
  destruct (P.Z_slow_model.fbo_buf_ok X 0 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (P.Z_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RD_INs as INs. pose proof RD_INb as INb.
  unfold slow_W in MU, AM |- *.
  assert (RBS : - 2^63 <= ds_block_start X < 2^63) by lia.
  open_DST ST. open_A GA.
  zstep. zstep. zstep. sl. zstep.
  eapply (evt_cut asegs (fun ms' => exists y12 y18 : word, ms' =
     MS (mkR x1 (wz (sp + -256)) gp tp x5 x6 (wz SHB) (wz (Z.shiftr (dl_As L + 152) 3 + SHB)) (wz (dl_As L + 160))
             (wz (ds_block_start X)) (wz bufv) y12 x13 x14 x15 x16 x17 y18
             (wz 3) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 180)) (wz (dl_As L + 5900)) (wz (dl_As L + 172)) (wz (dl_As L + 96)) (wz (dl_As L + 152))
             (wz (dl_As L + 212)) (wz (dl_As L)) (wz (dl_As L + 5888)) x29 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) x31)
        F (wz 0x95584) fc None m (seg_rom asegs))).
  { zstep. if_cases KB; zify_cond KB; rewrite ?signed_wz, ?unsigned_lit in KB by lia.
    -
      assert (NEG : ds_block_start X < 0)
        by (clear - KB RBS; change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia; Z.div_mod_to_equations; lia).
      zstep.
      replace (wz 0) with (wz bufv) at 1 by (subst bufv; rewrite (EBN NEG); reflexivity).
      zstep. sl.
      apply evt_done. do 2 eexists. reflexivity.
    - assert (POS : 0 <= ds_block_start X)
        by (clear - KB RBS; change 18446744073709551615 with (Z.ones 64) in KB; rewrite Z.land_ones in KB by lia; Z.div_mod_to_equations; lia).
      zstep. zstep. sl. zstep. zstep. zstep. zstep.
      replace (wz (dl_Aw L + Z.land (ds_block_start X) 4294967295)) with (wz bufv)
        by (subst bufv; rewrite (EBP POS); change 4294967295 with (Z.ones 32); rewrite Z.land_ones, Z.mod_small by lia; reflexivity).
      zstep. slT.
      apply evt_done. do 2 eexists. reflexivity. }
  intros ms' (y12 & y18 & ->).
  zs. zstep. zstep. zstep. zstep.
  first
  [ lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) => lazymatch R with context [wz (?pre + - ?e)] =>
      replace (wz (pre + - e)) with (wz (DeflateOverlay.fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; change 4294967295 with (Z.ones 32); change 18446744073709551615 with (Z.ones 64);
            rewrite ?Z.land_ones by lia; Z.div_mod_to_equations; lia) end end
  | lazymatch goal with |- evt _ _ (MS ?R _ _ _ _ _ _) => lazymatch R with context [wz (?pre - ?e)] =>
      replace (wz (pre - e)) with (wz (DeflateOverlay.fb_len X))
        by (apply Z_to_bv_eqm; rewrite ELEN; change 4294967295 with (Z.ones 32); change 18446744073709551615 with (Z.ones 64);
            rewrite ?Z.land_ones by lia; Z.div_mod_to_equations; lia) end end ].
  apply evt_done. eexists. reflexivity.
Qed.

(** 0x946f0 .. 0x9477c: back from _tr_flush_block; block_start = strstart; flush_pending's start, its
    _tr_flush_bits call, the length in s11 *)
Lemma rfbD_w2 : forall (mb : mem) (j0 j120 : list byte) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 y18 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X1 m zp1 zp2 zp3 zresv j0 j120 ->
  evt asegs (fun ms => exists (m2 : mem) (y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F' : bvmap 5 word) (fc' : fcsr0),
      ms = MS (fbdR2 L sp gp tp flen (cs_avail_out (ds_strm X1)) (wz RA_BITD_RA) y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31) F' (wz 0x95628) fc' None m2 (seg_rom asegs)
      /\ WI mb d1 m2 zp1 zp2 zp3 zresv j0 j120)
    (MS (fbdR1r L sp gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 y18 x28 x29 x30 x31) F (wz RA_FBD_RA) fc None m (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF.
  intros until zresv. intros AM W. winv_intro W. unfold fbdR1r, fbdR2, RA_FBD_RA, RA_BITD_RA in *.
  destruct (P.Z_slow_model.fbo_buf_ok X 0 FOK WSX) as (BOK & ELEN & EBP & EBN).
  destruct (P.Z_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  rewrite WSX in Rss, Rla.
  destruct (P.Z_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO. fold X2 in BI9.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RD_INs as INs. pose proof RD_INb as INb.
  assert (EU : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear OUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. pose proof (la_Sb _ _ LAY) as QSb. pose proof (la_zb _ _ LAY) as Qzb.
  unfold apart, sh_apart in Qzs, QSs, QzS, QSb, Qzb.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf1.
  open_DST ST. open_A GA.

  zstep. sl.
  zstep. zstep. sl.
  zs.
  zstep. zs.
  zstep. zstep. sl.
  zstep.
  zstep. ck3. sl.
  zstep. zstep. zstep. zstep.
  tr_groupsA MUf1. clear MUf1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => assert (ST2 : DST haI asegs mm L X2) end.
  { subst X2. unfold P.Z_slow_model.fbo2. fold X1.
    constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0]. }
  clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend.
  call (TRFB Σ L X2 lo).
  1:{ exact ST2. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOW. } 1:{ exact LV. }
  1:{ rewrite EU. assumption. } 1:{ rewrite EU. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU. unfold USTACK_TOP. lia. }
  1:{ exact BI9. } 1:{ exact PB10. } 1:{ reflexivity. }
  change (tr_flush_bits X2) with d1 in POST. rewrite EU in PC. name_mem mC.
  pose proof POST as STd. open_DST POST. open_A GA.

  zstep. ck3. sl.
  zstep. zstep. zstep. zstep. zstep.
  rd_lo4 GA 40%nat. zs.
  sl.
  zs.
  assert (EL : flen = if cs_avail_out (ds_strm X1) <? ds_pending d1 then cs_avail_out (ds_strm X1) else ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. reflexivity. }
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia).
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - eapply (evt_cut asegs (fun ms' => ms' = _ /\ flen = ds_pending d1)).
    { apply evt_done. split; [reflexivity|]. rewrite EL.
      destruct (cs_avail_out (ds_strm X1) <? ds_pending d1) eqn:HB; [apply Z.ltb_lt in HB; lia | reflexivity]. }
    intros ms' [-> HF]. rewrite HF. clear EL.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (OUT2 : dout asegs mm L rest0 (ds_strm X1))
      by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]) end.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|].
  split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|].
  split; [exact STd|].
  split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact ZS|].
  split; [rewrite ES; exact OUT2| rewrite ES; exact ROOM].
  - eapply (evt_cut asegs (fun ms' => ms' = _ /\ flen = cs_avail_out (ds_strm X1))).
    { zstep. apply evt_done. split; [reflexivity|]. rewrite EL.
      destruct (cs_avail_out (ds_strm X1) <? ds_pending d1) eqn:HB; [reflexivity | apply Z.ltb_ge in HB; cbn; lia]. }
    intros ms' [-> HF]. rewrite HF. clear EL.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (OUT2 : dout asegs mm L rest0 (ds_strm X1))
      by (eapply dout_agree; [exact (unbox _ BOUT)| exact (unbox _ ROOM)|]; eapply agree_iv_munch; [exact MUf| lia| lia| cbn [disjoint_from]; lia]) end.
  apply evt_done. do 16 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact PC|]. split; [assumption|].
  split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|].
  split; [exact STd|].
  split; [rewrite ES; unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold ZA_ZCALLOC, ZA_ZCFREE; exact ZS|].
  split; [rewrite ES; exact OUT2| rewrite ES; exact ROOM].
Qed.

(** length 0: straight to the join at 0x94854 *)
Lemma rfbD_w2z : forall (y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m2 : mem),
  flen = 0 ->
  evt asegs (eq (MS (fbdR2 L sp gp tp flen (cs_avail_out (ds_strm X1)) (wz RA_BITD_RA) y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31) F (wz RA_FBD_J) fc None m2 (seg_rom asegs)))
    (MS (fbdR2 L sp gp tp flen (cs_avail_out (ds_strm X1)) (wz RA_BITD_RA) y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31) F (wz 0x95628) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF.
  intros until m2. intros F0. unfold fbdR2, RA_FBD_J, RA_BITD_RA in *. rewrite F0. zstep. if_true. apply evt_done. reflexivity.
Qed.

(** length > 0: next_out, pending_out, len, on to __asan_memcpy (back at 0x947c8) *)
Lemma rfbD_w2m : forall (mb : mem) (j0 j120 : list byte) (y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31 : word) (F : bvmap 5 word) (fc : fcsr0) (m2 : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  0 < flen ->
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb d1 m2 zp1 zp2 zp3 zresv j0 j120 ->
  evt asegs (eq (MS (fbdRM L sp gp tp flen (wz RA_MCD_RA) y5 y6 y7 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X1)))))
                          (wz (dl_Ab L + ds_pending_out d1)) (wz flen) y12 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz e_asan_memcpy) fc None m2 (seg_rom asegs)))
    (MS (fbdR2 L sp gp tp flen (cs_avail_out (ds_strm X1)) (wz RA_BITD_RA) y5 y6 y7 y11 y12 y14 y15 y16 y17 y28 y29 y30 y31) F (wz 0x95628) fc None m2 (seg_rom asegs)).
Proof using AF TRFB LO LOS SPH LAY BEL IO LV LOW FOK LBS WSX RAO ROOMF.
  intros until zresv. intros FP AM W. winv_intro W. unfold fbdRM, fbdR2, RA_MCD_RA, RA_BITD_RA, e_asan_memcpy in *.
  destruct (P.Z_slow_model.flush_ok_fbo X 0 FOK LBS) as (FBS & BI & Rdiff & Rbs & Rss & Rla & Rwb & BI9 & PB10 & RP10 & RPO10 & RPOL & RTO).
  destruct (P.Z_slow_model.tfb_keep X 0) as (E1 & E1' & EO & EAO). pose proof (P.Z_slow_model.fbo3_strm X 0) as ES.
  fold X1 in E1, E1', EO, EAO, ES. fold d1 in ES, PB10, RP10, RPO10, RPOL, RTO.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RD_INs as INs. pose proof RD_INb as INb.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X1) /\ flen <= ds_pending d1).
  { subst flen. unfold fp_len. rewrite ES, wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X1)) (ds_pending d1)); lia. }
  assert (EU : bv_unsigned (wz (sp + -256)) = sp + -256) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  rewrite ES in ZS. unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof (u8arr_bound asegs m2 _ _ OUT) as OB. rewrite (outv_length rest0 (ds_strm d1) (unbox _ ROOM)) in OB. rewrite ES in ROOM, OUT.
  open_DST ST. open_A GA.
  assert (SK : store_ok asegs m2 (wz (sp + -264)) 8 = true).
  { replace (wz (sp + -264)) with (wa (sp + -264 + 0)) by (unfold wa; f_equal; lia).
    apply (wr_at_store_ok asegs m2 (sp + -264) 8 0 8); [| lia | lia].
    destruct STK as (Hlo' & Hhi' & H'). split; [lia|]. split; [lia|]. intros i Hi. apply (H' (sp + -264 + i)). lia. }
  zstep. brF.
  zstep. zstep. zstep. zstep. sl.
  zstep. zstep. zstep. zstep. sl.
  zstep.
  zs. zs.
  zstep. zstep.
  change 4294967295 with (Z.ones 32). rewrite ?Z.land_ones by lia. rewrite ?Z.mod_small by lia.
  apply evt_done. reflexivity.
Qed.
End FD.
