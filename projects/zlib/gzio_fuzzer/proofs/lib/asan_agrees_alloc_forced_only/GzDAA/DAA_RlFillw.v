(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/MallocU/RF_alloc_slot.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 182 of its 207 lines of code are new or changed and 11402 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_RlFillw.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_defl_iface ZG_dinit_kit Z_slowA_defs Z_slowA_pass Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_RlDefs DAA_RlKit DAA_RlKit2.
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
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis HFL : 0 <= flush <= 5.
Local Notation WI := (WINVR L flush rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma RF_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRR, FRMR, rleA_slots, slowA_saved in FRL; cbn [app] in FRL.

Lemma rleA_head_lo : forall (X : deflate_state) (j0 j120 : list byte) (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -256) (FRMR L flush j0 j120 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  0 <= ds_lookahead X <= 258 ->
  evt asegs (eq (MS (rleRB L sp gp tp (wz RA_FILL_RA) x5 x6 (wz (dl_As L)) x11 (wz (ds_lookahead X)) x13 x14 x15 x16 x17 x31)
                    F (wz ZA_FILL_WINDOW) fc None m (seg_rom asegs)))
    (MS (rleRA L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31) F (wz RA_HEAD) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA. unfold FRMR, rleRB, rleRA, rleA_slots, slowA_saved, RA_HEAD, RA_FILL_RA, ZA_FILL_WINDOW in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. zstep. brF.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

Lemma rleA_head_hi : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 j120 -> 259 <= ds_lookahead X < 2^31 ->
  ERS L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Q mb (set_match_length X 0) j0 j120 ->
  evt asegs Q (MS (rleRA L sp gp tp x1 x5 x6 x10 x11 x12 x13 x14 x15 x16 x17 x18 x31) F (wz RA_HEAD) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W LA KS. winv_intro W.
  replace (ds_lookahead (set_match_length X 0)) with (ds_lookahead X) in KS by reflexivity.
  unfold ERS, rleRB, rleRA, RA_SCAN in KS. unfold rleRA, RA_HEAD.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  open_DST ST. open_A GA.
  zstep. zstep. if_false. zs.
  zstep. zstep. brT.
  zstep. zstep. zstep. if_false. zs.
  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_match_length X 0) mm zp1 zp2 zp3 zresv j0 j120) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
    split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply KS. exact W2.
Qed.

(** back from fill_window at 0x93ad0: the callee kept s0 .. s11 *)
Definition fillRR (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) : bvmap 5 word :=
  let s := dl_As L in
  mkR x1 (wz (sp + -256)) gp tp x5 x6 x7 (wz 259) (wz (s + 160)) x10 x11 x12 x13 x14 x15 x16 x17 (wz (Z.shiftr (s + 96) 3))
      (wz 3) (wz (Z.shiftr (s + 172) 3 + SHB)) (wz (s + 180)) (wz (s + 5900)) (wz (s + 172)) (wz (s + 96)) (wz (s + 152)) (wz (s + 212)) (wz s)
      x28 x29 x30 x31.

(** Z_NO_FLUSH and lookahead still <= 258: need_more, a0 = 0 at the epilogue *)
Lemma rleA_f2ret : forall (X : deflate_state) (j0 j120 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -256) (FRMR L flush j0 j120 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  0 <= ds_lookahead X <= 258 -> flush = 0 ->
  evt asegs (fun ms => exists (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -256)) gp tp y5 y6 y7 y8 y9 (wz 0) y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz RA_EPI) fc None m (seg_rom asegs))
    (MS (fillRR x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz RA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV.
  intros until m. intros HA ST FRL LA F0. unfold FRMR, fillRR, rleA_slots, slowA_saved, RA_FILL_RA, RA_EPI in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zs.
  zstep. zstep. zstep. rewrite F0.
  zstep. if_false.
  zstep. brT.
  zstep. zstep.
  apply evt_done. do 27 eexists. reflexivity.
Qed.

(** lookahead 0 and another flush: the loop's break, on to the tail at 0x9445c *)
Lemma rleA_f2brk : forall (X : deflate_state) (j0 j120 : list byte) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) F (fc : fcsr0) (m : mem),
  ART RT Σ m -> DST haI asegs m L X -> rw_cells asegs m (sp + -256) (FRMR L flush j0 j120 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra0) ->
  ds_lookahead X = 0 -> flush <> 0 ->
  evt asegs (eq (MS (rleRT L sp gp tp x1 x5 x6 (wz 0) (wz flush) x12 x13 x14 x15 x16 x17 x29 x31)
                    F (wz RA_BRK) fc None m (seg_rom asegs)))
    (MS (fillRR x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz RA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL LV HFL.
  intros until m. intros HA ST FRL LA F1. unfold FRMR, fillRR, rleRT, rleA_slots, slowA_saved, RA_FILL_RA, RA_BRK in *. cbn [app] in FRL |- *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zs. rewrite LA.
  zstep. zstep. zstep.
  zstep. brT.
  zstep. brT.
  apply evt_done. reflexivity.
Qed.

(** lookahead > 0 and (another flush, or > 258): match_length = 0, then the scan (>= 3) or the literal *)
Lemma rleA_f2go : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 j120 : list byte)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 j120 -> 1 <= ds_lookahead X < 2^31 -> (flush <> 0 \/ 259 <= ds_lookahead X) ->
  (3 <= ds_lookahead X -> ERS L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Q mb (set_match_length X 0) j0 j120) ->
  (ds_lookahead X < 3 -> ERB L flush rest0 lo sp gp tp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Q mb RA_LIT (set_match_length X 0) j0 j120) ->
  evt asegs Q (MS (fillRR x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31) F (wz RA_FILL_RA) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW HFL.
  intros until zresv. intros AM W LA GO KS KL. winv_intro W.
  replace (ds_lookahead (set_match_length X 0)) with (ds_lookahead X) in KS by reflexivity.
  unfold ERS, ERB, rleRB, rleRA, RA_SCAN, RA_LIT in KS, KL. unfold fillRR, RA_FILL_RA.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof RF_INs as INs.
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. unfold apart, sh_apart in Qzs, QSs.
  open_DST ST. open_A GA.
  zstep. zstep. zstep. if_false. zs.
  zstep. zstep. zstep.
  (* 0x93af4: the two ways in (flush <> 0, or Z_NO_FLUSH with lookahead >= 259) join *)
  assert (C4 : forall (y1 y5 y6 y12 y13 y14 y15 y16 y17 y29 y31 : word),
    evt asegs Q (MS (mkR y1 (wz (sp + -256)) gp tp y5 y6 (wz SHB) (wz 259) (wz (dl_As L + 160)) (wz (ds_lookahead X)) (wz flush) y12 y13 y14 y15 y16 y17
                         (wz (Z.shiftr (dl_As L + 96) 3)) (wz 3) (wz (Z.shiftr (dl_As L + 172) 3 + SHB)) (wz (dl_As L + 180)) (wz (dl_As L + 5900)) (wz (dl_As L + 172))
                         (wz (dl_As L + 96)) (wz (dl_As L + 152)) (wz (dl_As L + 212)) (wz (dl_As L))
                         (wz (dl_As L + 5888)) y29 (wz (Z.shiftr (dl_As L + 180) 3 + SHB)) y31)
                    F (wz 0x94978) fc None m (seg_rom asegs))).
  { intros y1 y5 y6 y12 y13 y14 y15 y16 y17 y29 y31.
    zstep. brF.
    zstep. zstep. if_false.
    zstep. zstep. zs. zstep. zstep. if_false. zs.
    tr_groupsA MUf.
    fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (W2 : WI mb (set_match_length X 0) mm zp1 zp2 zp3 zresv j0 j120) end.
    { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [unfold FRR, FRMR, rleA_slots, slowA_saved; cbn [app]; exact FRL|]. split.
      - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
          | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
          | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
      - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
    zstep. if_cases K3; zify_cond K3; rewrite ?unsigned_lit in K3 by lia.
    - eapply (KS ltac:(lia)). exact W2.
    - zstep. eapply (KL ltac:(lia)). exact W2. }
  zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - apply C4.
  - zstep. brF. apply C4.
Qed.
End FW.
