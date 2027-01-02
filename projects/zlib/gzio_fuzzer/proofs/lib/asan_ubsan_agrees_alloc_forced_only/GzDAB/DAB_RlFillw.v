(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RF_alloc_slot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 194 of its 222 lines of code are new or changed and 11399 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/GzDAB/DAB_RlFillw.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_kit Z_dimgA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import ZA_env Z_defl_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import ZG_dinit_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Z_slowA_defs Zg_defl_ifaceA Z_slowA_pass.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAB Require Import DAB_HfDefs DAB_RlDefs DAB_RlKit.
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
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Ltac sl := zstep; if_false.
Ltac brF := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
Ltac brT := let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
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

Section FW.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j0 : list byte).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVRB L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j0).
Lemma RFB_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.

(** the scan's entry [RB_SCAN], a2 = lookahead, s9 set *)
Definition ERSB (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                    F (wz RB_SCAN) fc None m (seg_rom bsegs)).

(** a site inside a trip with s9 set ([RB_LIT], ...) *)
Definition ERB9 (Q : machine_state -> Prop) (mb : mem) (pc : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word),
    WI mb X m zp1 zp2 zp3 zresv ->
    evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                    F (wz pc) fc None m (seg_rom bsegs)).

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRRB, FRMRB, rleB_slots, hufB_saved, gshB in FRL; cbn [app] in FRL.

Lemma rleB_head_lo : forall (X : deflate_state) (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) (FRMRB L flush j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  0 <= ds_lookahead X <= 258 ->
  evt bsegs (eq (MS (rleRB L sp (wz RB_FILL_RA) gp tp x5 (wz (dl_As L)) x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17
                           (wz (Z.shiftr (dl_As L + 96) 3)) x26 x29 x30 x31)
                    F (wz ZA_FILL_WINDOW) fc None m (seg_rom bsegs)))
    (MS (rleRB L sp x1 gp tp x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31) F (wz RB_HEAD) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA. unfold FRMRB, rleRB, rleB_slots, hufB_saved, gshB, RB_HEAD, RB_FILL_RA, ZA_FILL_WINDOW in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof RFB_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. sl. zs.
  zstep. zstep. zstep. brF.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Lemma rleB_head_hi : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x1 x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv -> 259 <= ds_lookahead X < 2^31 ->
  ERSB Q mb (set_match_length X 0) ->
  evt bsegs Q (MS (rleRB L sp x1 gp tp x5 x10 x11 x12 x13 x14 x15 x16 x17 x25 x26 x29 x30 x31) F (wz RB_HEAD) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W LA KS. winv_intro W.
  replace (ds_lookahead (set_match_length X 0)) with (ds_lookahead X) in KS by reflexivity.
  unfold ERSB, rleRB, gshB, RB_SCAN in KS. unfold rleRB, gshB, RB_HEAD.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RFB_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  open_DST ST. open_A GA.
  zstep. sl. zs.
  zstep. zstep. zstep. brT.
  zstep. sl. zs.
  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_match_length X 0) mm zp1 zp2 zp3 zresv) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRRB, FRMRB, rleB_slots, hufB_saved, gshB; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply KS. exact W2.
Qed.

(** Z_NO_FLUSH and lookahead still <= 258: need_more, a0 = 0 at the epilogue *)
Lemma rleB_f2ret : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) (FRMRB L flush j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  0 <= ds_lookahead X <= 258 -> flush = 0 ->
  evt bsegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -208)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz RB_EPI) fc None m (seg_rom bsegs))
    (MS (rleRBt L sp x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA F0. unfold FRMRB, rleRBt, rleB_slots, hufB_saved, gshB, RB_FILL_RA, RB_EPI in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof RFB_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. sl. zs.
  zstep. rewrite F0. zstep. brF.
  zstep. zstep. brT.
  zstep. zstep.
  apply evt_done. do 27 eexists. reflexivity.
Qed.

(** lookahead 0 and another flush: the loop's break [RB_BRK] *)
Lemma rleB_f2brk : forall (X : deflate_state) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) F fc (m : mem),
  ART RT Σ m -> DST haI bsegs m L X -> rw_cells bsegs m (sp + -208) (FRMRB L flush j0 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 -> flush <> 0 ->
  evt bsegs (eq (MS (rleRBt L sp x1 gp tp x5 x6 x7 (wz flush) x11 (wz 0) x13 x14 x15 x16 x17 x26 x28 x29 x30 x31)
                    F (wz RB_BRK) fc None m (seg_rom bsegs)))
    (MS (rleRBt L sp x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL LV HFL.
  intros until m. intros HA ST FRL LA F1. unfold FRMRB, rleRBt, rleB_slots, hufB_saved, gshB, RB_FILL_RA, RB_BRK in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof RFB_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. sl. zs. rewrite LA.
  zstep. zstep. brT.
  zstep. brT.
  apply evt_done. reflexivity.
Qed.

(** lookahead > 0 and (another flush, or > 258): t3 / t1 / t2 reloaded, match_length = 0, then the scan (>= 3) or the literal *)
Lemma rleB_f2go : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono bsegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv -> 1 <= ds_lookahead X < 2^31 -> (flush <> 0 \/ 259 <= ds_lookahead X) ->
  (3 <= ds_lookahead X -> ERSB Q mb (set_match_length X 0)) ->
  (ds_lookahead X < 3 -> ERB9 Q mb RB_LIT (set_match_length X 0)) ->
  evt bsegs Q (MS (rleRBt L sp x1 gp tp x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x28 x29 x30 x31) F (wz RB_FILL_RA) fc None m (seg_rom bsegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW HFL.
  intros until zresv. intros AM W LA GO KS KL. winv_intro W.
  replace (ds_lookahead (set_match_length X 0)) with (ds_lookahead X) in KS by reflexivity.
  unfold ERSB, ERB9, rleRB, gshB, RB_SCAN, RB_LIT in KS, KL. unfold rleRBt, gshB, RB_FILL_RA.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RFB_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  open_DST ST. open_A GA.
  zstep. sl. zs.
  zstep.
  (* 0xa3eb8: the two ways in (flush <> 0, or Z_NO_FLUSH with lookahead >= 259) join *)
  assert (C4 : forall (y10 : word),
    evt bsegs Q (MS (mkR x1 (wz (sp + -208)) gp tp x5 x6 x7 (wz (dl_As L)) (wz (dl_As L + 172)) y10 x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17
                         (wz SHB) (wz (dl_As L + 96)) (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) (wz (dl_As L + 160)) (wz (dl_As L + 180))
                         (wz (dl_As L + 5900)) (wz (dl_As L + 5888)) (wz (Z.shiftr (dl_As L + 96) 3)) x26 (wz (Z.shiftr (dl_As L + 172) 3 + SHB))
                         x28 x29 x30 x31)
                    F (wz 0xa3e78) fc None m (seg_rom bsegs))).
  { intros y10.
    zstep. brF.
    zstep. zstep. sl. zs.
    zstep. zstep. zstep.
    tr_groupsA MUf.
    fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (W2 : WI mb (set_match_length X 0) mm zp1 zp2 zp3 zresv) end.
    { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [unfold FRRB, FRMRB, rleB_slots, hufB_saved, gshB; cbn [app]; exact FRL|]. split.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
      - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
    zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    - eapply (KS ltac:(lia)). exact W2.
    - zstep. eapply (KL ltac:(lia)). exact W2. }
  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - apply C4.
  - zstep. zstep. brF. apply C4.
Qed.
End FW.
