(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/R_qcbrec.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 242 of its 264 lines of code are new or changed and 638 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_ParLv1.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz Deflate FillWinModel RefDeflateInitLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_clx D_libiface L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA ZG_dinit_kit Z_slowA_defs Z_slowA_pass.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import D_rlkit Zg_dresetGA ZA_trkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_ParModel DAA_ParDefs DAA_ParStmt DAA_ParKit.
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
Local Ltac OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.simpl_sizes ::= simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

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

(** the table half of the level change, and the strategy *)
Definition tbl0_st (X : deflate_state) (level : Z) : deflate_state :=
  let '(good, lazy, nice, chain) := configuration_table level in
  set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X level) lazy) good) nice) chain.

Definition dp_tbl_stA (X : deflate_state) (level strategy : Z) : deflate_state := set_strategy (tbl0_st X level) strategy.

(** the same through [RefDeflateInitLib]'s projections, the form the walk stores *)
Definition tbl0_stC (X : deflate_state) (level : Z) : deflate_state :=
  set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X level) (cfg_lazy level)) (cfg_good level)) (cfg_nice level))
    (cfg_chain level).


Section LV1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Variables (Σ : rts RT) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 512 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVP L rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9).

Lemma LV1_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof. apply LV. do 4 right. left. reflexivity. Qed.

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRP', FRP in FRL.

(** 0x8d60c: s->strategy = strategy, a0 = Z_OK, to the epilogue *)
Lemma lvA_strat : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 : list byte) (strat : Z)
    (x1 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 -> 0 <= strat <= 4 ->
  (forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word) (m' : mem)
          (zq1 zq2 zq3 : list byte) (zqv : word),
     WI mb (set_strategy X strat) m' zq1 zq2 zq3 zqv j0 ->
     evt asegs Q (MS (parE sp gp tp s10 s11 0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31)
                     F (wz PA_EPI) fc None m' (seg_rom asegs))) ->
  evt asegs Q (MS (mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L + 200)) x9 x10 x11 (wz strat) x13 x14 x15 x16 x17 x18 x19 x20
                      (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) x22 x23 x24 x25 s10 s11 x28 x29 x30 x31)
                  F (wz PA_STRAT) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W RS4 KE. winv_intro W.
  unfold parE, PA_EPI in KE. unfold PA_STRAT.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof LV1_INs as INs.
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  open_DST ST. open_A GA.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. pose proof (la_Ss _ _ LAY) as QSs.
  unfold apart, sh_apart in Qsb, Qzb, QSs.
  zstep. sl. zstep. zs. zstep.
  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_strategy X strat) mm zp1 zp2 zp3 zresv j0) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [unfold FRP', FRP; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply KE. exact W2.
Qed.

(** 0x8d534: s->level = level, the four configuration_table fields, then the strategy *)
Lemma lvA_tbl : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 : list byte) (lv strat : Z)
    (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 -> 0 <= lv <= 9 -> 0 <= strat <= 4 ->
  ro_cells asegs m (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))] ->
  zsh asegs m 810432 20 ->
  (forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word) (m' : mem)
          (zq1 zq2 zq3 : list byte) (zqv : word),
     WI mb (set_strategy (tbl0_stC X lv) strat) m' zq1 zq2 zq3 zqv j0 ->
     evt asegs Q (MS (parE sp gp tp s10 s11 0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31)
                     F (wz PA_EPI) fc None m' (seg_rom asegs))) ->
  evt asegs Q (MS (mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L + 200)) (wz (dl_As L)) x10 (wz lv) (wz strat) x13 x14 x15 x16 x17
                      (wz (dl_As L + 196)) x19 (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3 + SHB)) x23 x24 x25
                      s10 s11 x28 x29 x30 x31)
                  F (wz PA_TBL) fc None m (seg_rom asegs)).
Proof using AF AXF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W RL9 RS4 ROW ZT KE. pose proof W as W0. winv_intro W.
  unfold PA_TBL.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in HAs. unfold ZA_SEGTOP in HAs.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof LV1_INs as INs.
  assert (SEPzt : dl_As L + 5968 <= shad 810432 \/ shad 810432 + 20 <= dl_As L).
  { pose proof (xf_live_hi RT AXF Σ m (dl_As L) 5968 (AM m MU WM) INs) as XH. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in XH. unfold shad, SHB. lia. }
  pose proof (cfg_ranges lv) as RTB.
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf.
  open_DST ST. open_A GA.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. pose proof (la_Ss _ _ LAY) as QSs.
  unfold apart, sh_apart in Qsb, Qzb, QSs.
  (* s->level = level *)
  zstep. sl. zs.
  zstep. rewrite ?(Z.shiftl_mul_pow2 lv 4) by lia. try change (2^4) with 16. zstep. zstep. zstep. zstep.
  (* max_lazy *)
  ck3. sl. zstep. ck3.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ro_cells_read_at asegs mm (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))]
                  2%nat (C2 (wz (cfg_lazy lv))) 2 (wz (810432 + lv * 16 + 2)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR end.
  zstep. clear HR. sl. rewrite ?zx16_small by lia. zs.
  (* good_length *)
  ck3. sl. zstep. ck3.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ro_cells_read_at asegs mm (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))]
                  0%nat (C2 (wz (cfg_good lv))) 2 (wz (810432 + lv * 16)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR end.
  zstep. clear HR. sl. rewrite ?zx16_small by lia. zs.
  (* nice_length *)
  zstep. ck3. sl. zstep. ck3.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ro_cells_read_at asegs mm (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))]
                  4%nat (C2 (wz (cfg_nice lv))) 2 (wz (810432 + lv * 16 + 4)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR end.
  zstep. clear HR. sl. rewrite ?zx16_small by lia. zs.
  (* max_chain *)
  zstep. ck3. sl. zstep. ck3.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    pose proof (ro_cells_read_at asegs mm (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))]
                  6%nat (C2 (wz (cfg_chain lv))) 2 (wz (810432 + lv * 16 + 6)) ROW eq_refl eq_refl ltac:(unfold wa; f_equal; lia)) as HR end.
  zstep. clear HR. sl. rewrite ?zx16_small by lia. zs.
  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (tbl0_stC X lv) mm zp1 zp2 zp3 zresv j0) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [unfold FRP', FRP; exact FRL|]. split.
    - constructor; [do 5 eexists; unfold dsA_cells, tbl0_stC; dsred; close_cells GA | exact GB| exact GC| exact GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| unfold tbl0_stC; P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - unfold tbl0_stC. split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply (lvA_strat Q mb (tbl0_stC X lv) j0 strat); [exact AM| exact W2| exact RS4| exact KE].
Qed.

(** 0x8d520: level and strategy back from s8 / s9, matches = 0, then the table *)
Lemma lvA_zm : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 : list byte) (lv strat : Z)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 -> 0 <= lv <= 9 -> 0 <= strat <= 4 ->
  ro_cells asegs m (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))] ->
  zsh asegs m 810432 20 ->
  (forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word) (m' : mem)
          (zq1 zq2 zq3 : list byte) (zqv : word),
     WI mb (set_strategy (tbl0_stC (set_matches X 0) lv) strat) m' zq1 zq2 zq3 zqv j0 ->
     evt asegs Q (MS (parE sp gp tp s10 s11 0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31)
                     F (wz PA_EPI) fc None m' (seg_rom asegs))) ->
  evt asegs Q (MS (mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L + 200)) (wz (dl_As L)) x10 x11 x12 x13 x14 x15 x16 x17
                      (wz (dl_As L + 196)) (wz (dl_As L + 5928)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3 + SHB))
                      (wz (Z.shiftr (dl_As L + 5928) 3 + SHB)) (wz lv) (wz strat) s10 s11 x28 x29 x30 x31)
                  F (wz PA_MSET_RA) fc None m (seg_rom asegs)).
Proof using AF AXF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W RL9 RS4 ROW ZT KE. winv_intro W.
  unfold PA_MSET_RA.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in HAs. unfold ZA_SEGTOP in HAs.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof LV1_INs as INs.
  assert (SEPzt : dl_As L + 5968 <= shad 810432 \/ shad 810432 + 20 <= dl_As L).
  { pose proof (xf_live_hi RT AXF Σ m (dl_As L) 5968 (AM m MU WM) INs) as XH. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in XH. unfold shad, SHB. lia. }
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  open_DST ST. open_D GD.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. pose proof (la_Ss _ _ LAY) as QSs.
  unfold apart, sh_apart in Qsb, Qzb, QSs.
  (* first the word at s3 + 32 (S + 5960, a junk word of the D group) is zeroed
     behind its own shadow check (addi / srli / add s4 / lb / bnez; sw zero), then a2 / a1 from s9 / s8, matches'
     check by s7 and matches = 0 (1.3.1: only the second half) *)
  zstep. zstep. zstep. zstep. sl. zs.
  zstep. zstep. zstep. sl. zs.
  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_matches X 0) mm zp1 zp2 zp3 zresv j0) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [unfold FRP', FRP; exact FRL|]. split.
    - constructor; [exact GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply (lvA_tbl Q mb (set_matches X 0) j0 lv strat); [exact AM| exact W2| exact RL9| exact RS4| exact ROW| exact ZT| exact KE].
Qed.

(** the join that slide_hash's arm reaches.  In 1.4 that arm restores a1 / a2
    itself (from s9 / s8) and jumps here, past CLEAR_HASH's s->slid store; 1.3.1's arm jumped to the start of
    [lvA_zm].  Here: matches' check by s7 and matches = 0, then the table; s8 / s9 are free. *)
Definition PA_ZJOIN : Z := 0x8e2c8.
Lemma lvA_zj : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 : list byte) (lv strat : Z)
    (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 -> 0 <= lv <= 9 -> 0 <= strat <= 4 ->
  ro_cells asegs m (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))] ->
  zsh asegs m 810432 20 ->
  (forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word) (m' : mem)
          (zq1 zq2 zq3 : list byte) (zqv : word),
     WI mb (set_strategy (tbl0_stC (set_matches X 0) lv) strat) m' zq1 zq2 zq3 zqv j0 ->
     evt asegs Q (MS (parE sp gp tp s10 s11 0 y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31)
                     F (wz PA_EPI) fc None m' (seg_rom asegs))) ->
  evt asegs Q (MS (mkR x1 (wz (sp + -96)) gp tp x5 x6 x7 (wz (dl_As L + 200)) (wz (dl_As L)) x10 (wz lv) (wz strat) x13 x14 x15 x16 x17
                      (wz (dl_As L + 196)) (wz (dl_As L + 5928)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB)) (wz (Z.shiftr (dl_As L + 196) 3 + SHB))
                      (wz (Z.shiftr (dl_As L + 5928) 3 + SHB)) x24 x25 s10 s11 x28 x29 x30 x31)
                  F (wz PA_ZJOIN) fc None m (seg_rom asegs)).
Proof using AF AXF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W RL9 RS4 ROW ZT KE. winv_intro W.
  unfold PA_ZJOIN.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  destruct (la_s _ _ LAY) as (_ & _ & _ & HAs). cbn [di_top haI] in HAs. unfold ZA_SEGTOP in HAs.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof LV1_INs as INs.
  assert (SEPzt : dl_As L + 5968 <= shad 810432 \/ shad 810432 + 20 <= dl_As L).
  { pose proof (xf_live_hi RT AXF Σ m (dl_As L) 5968 (AM m MU WM) INs) as XH. unfold K_LOW_SHADOW_lo, K_HIGH_SHADOW_hi in XH. unfold shad, SHB. lia. }
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m) as MUf.
  open_DST ST. open_D GD.
  pose proof (la_zs _ _ LAY) as Qzs. unfold sh_apart in Qzs. pose proof (la_sb _ _ LAY) as Qsb. pose proof (la_zb _ _ LAY) as Qzb. pose proof (la_Ss _ _ LAY) as QSs.
  unfold apart, sh_apart in Qsb, Qzb, QSs.
  (* matches' check by s7 and matches = 0 *)
  zstep. sl. zs.
  tr_groupsA MUf.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUf BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_matches X 0) mm zp1 zp2 zp3 zresv j0) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [unfold FRP', FRP; exact FRL|]. split.
    - constructor; [exact GA| exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY0].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply (lvA_tbl Q mb (set_matches X 0) j0 lv strat); [exact AM| exact W2| exact RL9| exact RS4| exact ROW| exact ZT| exact KE].
Qed.
End LV1.
