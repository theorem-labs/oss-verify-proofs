(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_tr_bt19.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 284 of its 313 lines of code are new or changed and 2139 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDAA/DAA_ParLv3.v of this fuzz target, with its module paths changed. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_BdFull2 DAA_ParModel DAA_ParDefs DAA_ParStmt DAA_ParKit DAA_ParLv1 DAA_ParLv2.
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

Local Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok asegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write asegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Section LV3.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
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

Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRP', FRP in FRL.

(** 0x8d4b4 .. 0x8d51c: to the memset call, head[hash_size - 1] = NIL written *)
Lemma lvA_clr1 : forall (Q : machine_state -> Prop) (mb : mem) (X : deflate_state) (j0 : list byte) (lv strat : Z)
    (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X m zp1 zp2 zp3 zresv j0 -> ds_hash_size X = 32768 ->
  (forall (y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     WI mb (set_head X (arr_set (ds_head X) 32767 0)) m' zp1 zp2 zp3 zresv j0 ->
     evt asegs Q (MS (mkR (wz PA_MSET_RA) (wz (sp + -96)) gp tp y5 y6 y7 (wz (dl_As L + 200)) (wz (dl_As L)) (wz (dl_Ah L)) (wz 0) (wz 65534)
                         y13 y14 y15 y16 y17 (wz (dl_As L + 196)) (wz (dl_As L + 5928)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB))
                         (wz (Z.shiftr (dl_As L + 196) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5928) 3 + SHB)) (wz lv) (wz strat) s10 s11 y28 y29 y30 y31)
                     F (wz e_asan_memset) fc None m' (seg_rom asegs))) ->
  evt asegs Q (MS (parC L sp gp tp s10 s11 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31) F (wz PA_CLR) fc None m (seg_rom asegs)).
Proof using AF LO LOS SPH LAY BEL IO LV LOW.
  intros until zresv. intros AM W EHX KMS. winv_intro W.
  unfold parC, PA_CLR, PA_MSET_RA in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS).
  pose proof BEL as BEL'. below_openA BEL'.
  cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zs _ _ LAY) as SEPzs. unfold apart, sh_apart in SEPSs, SEPzs.
  pose proof (la_Sh _ _ LAY) as QSh. pose proof (la_zh _ _ LAY) as Qzh. pose proof (la_sh _ _ LAY) as Qsh. pose proof (la_wh _ _ LAY) as Qwh.
  unfold apart, sh_apart in QSh, Qzh, Qsh, Qwh.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LV; do 4 right; left; reflexivity).
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σ)) by (apply LV; right; left; reflexivity).
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof (io_oh _ _ _ _ _ _ IO) as QOh. unfold apart in QOh.
  unfold slow_W in MU, AM |- *.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1]. open_A GA.
  pose proof (ln_head _ LENS) as Lhead. try rewrite EHX in GA.
  zstep. ck3. sl.
  zstep. ck3. zstep. sl.
  zstep. zstep. zs.
  zstep. zstep. zstep. zstep.
  ck3. sl.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => pose proof (munch_refl [(dl_Ah L, dl_Ah L + 65536)] mm) as MUh end.
  open_u16 Ghead.
  st16 Ghead (ds_head X) 32768 (dl_Ah L) 32767 0 ltac:(reflexivity).
  zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Ghead3 : dhead asegs mm L (set_head X (arr_set (ds_head X) 32767 0))) by (unfold dhead, u16arr; dsred; exact Ghead) end.
  clear Ghead.
  tr_groupsA MUh.
  fine_pass L inp rest0 lo sp SPH LAY BEL IO MUh BZS BOUT ROOM ZS2 OUT2.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (W2 : WI mb (set_head X (arr_set (ds_head X) 32767 0)) mm zp1 zp2 zp3 zresv j0) end.
  { split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [unfold FRP', FRP; exact FRL|]. split.
    - constructor; [exists hA1, hA2, hA3, hA4, hA5; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead3| exact Gpend| P.Z_slow_kit.close_lens_set LENS | exact LAY1].
    - split; [dsred; exact ZS2|]. split; [unfold dout; dsred; exact OUT2| dsred; exact ROOM]. }
  eapply KMS. exact W2.
Qed.
End LV3.

Section LVG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis AXF : art_xfacts RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_DPARAMS_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp_.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).

Local Notation PINVA' := (PINVA RT Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me).
Local Notation PKLV' := (PKLV RT Σ0 PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation PKE' := (PKE RT Σ0 PMc L inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Ltac walk_cps W c Hc Σ MST := to_cps RT AF W c Hc Σ MST.

(** CLEAR_HASH 0x8d4b4 *)
Definition PKCLR (T : TSet) (Σc : rts RT) (k : Z) (lv strat : Z) (X : deflate_state) : Prop :=
  forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
         (zp1 zp2 zp3 : list byte) (zresv : word) (j0 : list byte) (c : config),
    PINVA' Σc k X m zp1 zp2 zp3 zresv j0 ->
    ASTA RT Σc PMc (eq (MS (parC L sp_ gp (wz TP_A) s10 s11 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31)
                           F (wz PA_CLR) fc None m (seg_rom asegs))) c ->
    rz asegs c T.

Local Ltac pinva_open SINV :=
  pose proof SINV as (SAME & ENV & PRES & WMe & FR & ST & ZS & OUTd & ROOMd & DIN);
  pose proof (de_live _ _ _ _ _ _ ENV) as LVc; pose proof (de_low _ _ _ _ _ _ ENV) as LOWc;
  pose proof (PINVA_AM RT AF Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me SPH ONO _ _ _ _ _ _ _ _ _ SINV) as AM;
  pose proof (WINVP_refl RT Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me _ _ _ _ _ _ _ _ _ SINV) as W0.

Local Notation POW W SINV :=
  (PINVA_of_WINVP RT AF Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me LOS SPH LAY BEL IO ONO
     _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SINV W) (only parsing).

(** the table facts at any memory the invariant holds at *)
Lemma tbl_facts : forall Σc k X m zp1 zp2 zp3 zresv j0 lv, PINVA' Σc k X m zp1 zp2 zp3 zresv j0 -> 0 <= lv <= 9 ->
  ro_cells asegs m 0xc5dc0 LIBC_configuration_table /\ zsh asegs m 810432 20
  /\ ro_cells asegs m (810432 + lv * 16) [C2 (wz (cfg_good lv)); C2 (wz (cfg_lazy lv)); C2 (wz (cfg_nice lv)); C2 (wz (cfg_chain lv))].
Proof.
  intros until lv. intros SINV RL9. pose proof SINV as (_ & ENV & _).
  pose proof (LIB_A_configuration_table m (de_lib _ _ _ _ _ _ ENV)) as CFG.
  split; [exact CFG|]. split; [| exact (cfgA_row_tbl m lv CFG RL9)].
  apply (zsh_of_acc m 810432 20); [reflexivity| lia| cbn; lia|]. change (8 * Z.of_nat 20) with 160.
  apply (af_acc_static RT AF Σc m 810432 160 (de_art _ _ _ _ _ _ ENV)); [lia|]. intros i Hi. split; [apply client_static_intro; lia| lia].
Qed.

Lemma stage_clrA : forall (T : TSet) (Σc : rts RT) (k : Z) (lv strat : Z) (X : deflate_state),
  0 <= lv <= 9 -> 0 <= strat <= 4 -> ds_hash_size X = 32768 ->
  (forall Σ', PKE' T Σ' k 0 (set_strategy (tbl0_stC (set_matches (clear_hash X) 0) lv) strat)) ->
  PKCLR T Σc k lv strat X.
Proof.
  intros T Σc k lv strat X RL9 RS4 EHX KE.
  unfold PKCLR. intros until c. intros SINV Hc. pinva_open SINV.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof LO as LO'. unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  assert (EU96 : bv_unsigned (wz (sp_ + -96)) = sp_ + -96) by (apply unsigned_lit; lia).
  pose proof (de_top _ _ _ _ _ _ ENV) as TOP. unfold USTACK_TOP in TOP.
  set (Q1 := fun ms => exists (y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m1 : mem),
      ms = MS (mkR (wz PA_MSET_RA) (wz (sp_ + -96)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L + 200)) (wz (dl_As L)) (wz (dl_Ah L)) (wz 0) (wz 65534)
                   y13 y14 y15 y16 y17 (wz (dl_As L + 196)) (wz (dl_As L + 5928)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB))
                   (wz (Z.shiftr (dl_As L + 196) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5928) 3 + SHB)) (wz lv) (wz strat) s10 s11 y28 y29 y30 y31)
              F (wz e_asan_memset) fc None m1 (seg_rom asegs)
      /\ WINVP L rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m (set_head X (arr_set (ds_head X) 32767 0)) m1 zp1 zp2 zp3 zresv j0).
  pose proof (lvA_clr1 RT AF Σc L inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LVc LOWc
                Q1 m X j0 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x24 x25 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 EHX) as W.
  lazymatch type of W with ?E -> _ => assert (HE : E); [| specialize (W HE)] end.
  { intros. apply evt_done. unfold Q1. do 13 eexists. split; [reflexivity| eassumption]. }
  walk_cps W c Hc Σc MST. intros c1 Hc1. clear Hc.
  destruct (ASTA_unpack RT Σc _ _ c1 Hc1) as (ms1 & (y5 & y6 & y7 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m1 & -> & W1) & Hc1'). clear Hc1.
  pose proof (POW W1 SINV) as SINV1.
  pose proof SINV1 as (SAME1 & ENV1 & _ & _ & FR1 & ST1 & ZS1 & _ & _ & _).
  pose proof ENV1 as [HAe MIe STKe LOWe TOPe ALe _ LVf _ _ _ _].
  assert (INh : In (dl_Ah L, 65536) (rt_live RT Σc)) by (apply LVf; right; left; reflexivity).
  assert (LHX : arr_len (ds_head X) = 32768).
  { pose proof (ln_head _ (st_lens _ _ _ _ _ _ ST1)) as LN. change (arr_len (arr_set (ds_head X) 32767 0) = 32768) in LN.
    rewrite arr_len_set in LN. exact LN. }
  assert (GH : u16arr asegs m1 (dl_Ah L) (av16 (arr_set (ds_head X) 32767 0) 32768)) by exact (st_head _ _ _ _ _ _ ST1).
  destruct (head_split_last m1 (dl_Ah L) (ds_head X) LHX GH) as (WRH & HC0).
  apply (MSET Σc PMc (wz PA_MSET_RA) (wz (sp_ + -96)) gp (wz TP_A) y5 y6 y7 (wz (dl_As L + 200)) (wz (dl_As L)) (wz (dl_Ah L)) (wz 0) (wz 65534)
           y13 y14 y15 y16 y17 (wz (dl_As L + 196)) (wz (dl_As L + 5928)) (wz SHB) (wz (Z.shiftr (dl_As L + 200) 3 + SHB))
           (wz (Z.shiftr (dl_As L + 196) 3 + SHB)) (wz (Z.shiftr (dl_As L + 5928) 3 + SHB)) (wz lv) (wz strat) s10 s11 y28 y29 y30 y31 F fc m1
           (dl_Ah L) 65534 (Z_to_bv 8 0) lo FDO MST).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - lia.
  - lia.
  - exact (D_rlkit.checked_dst_live RT AF Σc m1 (wz (sp_ + -96)) (dl_Ah L) 65536 (dl_Ah L) 65534 HAe INh ltac:(lia) ltac:(lia) ltac:(lia)).
  - exact HAe.
  - exact MIe.
  - unfold call_ok. rewrite EU96. split; [exact STKe|]. split; [exact LOWe|]. unfold RT_STACK, USTACK_TOP in *.
    split; [lia|]. split; [lia|]. exact ALe.
  - exact Hc1'.
  - intros c4 Hc4. clear Hc1'.
    destruct (ASTA_unpack RT Σc _ _ c4 Hc4) as (ms4 & (m4 & RST4 & RA4 & PRES4 & BZ4) & Hc4'). clear Hc4.
    destruct RST4 as (w0 & w1 & w2 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & F4 & ->).
    rewrite EU96 in RA4, PRES4. unfold PA_MSET_RA in Hc4'. rewrite (ret_pc_even 0x8e2a8) in Hc4' by lia.
    assert (PW4 : forall a : word, (fun x => aclient (rt_live RT Σc) (rt_frames RT Σc) (sp_ + -96) x
                                           /\ ~ (dl_Ah L <= x < dl_Ah L + 65534)) (bv_unsigned a) -> m4 a = m1 a)
      by (intros a [H1 H2]; exact (PRES4 a H1 H2)).
    assert (HZ4 : u8arr asegs m4 (dl_Ah L) (repeat (Z_to_bv 8 0) (Z.to_nat 65534))).
    { split; [exact BZ4|]. rewrite repeat_length. replace (Z.of_nat (Z.to_nat 65534)) with 65534 by lia.
      destruct RA4 as (_ & _ & WM4 & _). exact (wr_at_transport asegs m1 m4 _ _ WRH WM4). }
    assert (HC4 : rw_cells asegs m4 (dl_Ah L + 65534) [C2 (wz 0)]).
    { apply (rw_cells_agree asegs m1 m4 _ _ HC0). apply (agree_iv_of_pw _ m1 m4 _ _ PW4); [lia| cbn [cells_size csize Nat.add]; lia|].
      intros x Hx. cbn [cells_size csize Nat.add] in Hx. split; [right; right; left; exists (dl_Ah L), 65536; split; [exact INh| lia]| lia]. }
    assert (KEEP : forall x, ch_keep L x -> m4 (wa x) = m1 (wa x)).
    { intros x Hx. unfold ch_keep in Hx.
      pose proof (la_sh _ _ LAY) as A1. pose proof (la_wh _ _ LAY) as A2. pose proof (la_ph _ _ LAY) as A3. pose proof (la_hb _ _ LAY) as A4.
      unfold apart in A1, A2, A3, A4.
      assert (EX : bv_unsigned (wa x) = x) by (unfold wa; apply unsigned_lit; lia).
      apply PW4. rewrite EX. split; [| lia]. right; right; left.
      destruct Hx as [Hx|[Hx|[Hx|Hx]]].
      - exists (dl_As L), 5968. split; [apply LVf; do 4 right; left; reflexivity| lia].
      - exists (dl_Aw L), 65536. split; [apply LVf; do 3 right; left; reflexivity| lia].
      - exists (dl_Ap L), 65536. split; [apply LVf; do 2 right; left; reflexivity| lia].
      - exists (dl_Ab L), 65536. split; [apply LVf; left; reflexivity| lia]. }
    pose proof (DST_CH m1 m4 L X (arr_set (ds_head X) 32767 0) ST1 LHX EHX KEEP HZ4 HC4) as DST4.
    pose proof (io_no _ _ _ _ _ _ IO) as NO0.
    pose proof (la_Sh _ _ LAY) as QSh. pose proof (io_oh _ _ _ _ _ _ IO) as QOh. unfold apart in QSh, QOh.
    assert (ZS4 : rw_cells asegs m4 (dl_S L) (zs_call_cells haI L (ds_strm (clear_hash X)) zp1 zp2 zp3 zresv)).
    { pose proof (rw_cells_bound asegs m1 _ _ ZS1) as ZB. apply (rw_cells_agree asegs m1 m4 _ _ ZS1). revert ZB.
      unfold zs_call_cells, zs_priv_cells. cbn [cells_size csize Nat.add app length Z.of_nat Pos.of_succ_nat Pos.succ]. intros ZB.
      pose proof (de_frame _ _ _ _ _ _ ENV1) as HOME.
      apply (agree_iv_of_pw _ m1 m4 _ _ PW4); [lia| lia|]. intros x Hx. split; [| lia].
      home_ac. }
    pose proof (PINVA_call RT AF Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me LOS SPH LAY BEL IO INO ONO Σc Σc k 0
                  (set_head X (arr_set (ds_head X) 32767 0)) (clear_hash X) m1 m4 zp1 zp2 zp3 zresv zp1 zp2 zp3 zresv j0 [(dl_Ah L, dl_Ah L + 65534)]
                  SINV1 RA4 ltac:(unfold za_same; repeat split; lia)
                  ltac:(intros a Ha Ho; apply PRES4; [exact Ha| cbn [outside] in Ho; lia])
                  ltac:(intros x Hx; unfold slow_W in Hx; cbn [outside] in Hx |- *; refine (conj _ I); lia)
                  ltac:(intros x Hx; cbn [outside]; refine (conj _ I); lia)
                  ltac:(intros x Hx; cbn [outside]; refine (conj _ I); lia)
                  DST4 ZS4 eq_refl) as SINV4.
    rewrite Z.add_0_r in SINV4.
    destruct (tbl_facts Σc k (clear_hash X) m4 zp1 zp2 zp3 zresv j0 lv SINV4 RL9) as (_ & ZT4 & ROW4).
    pose proof SINV4 as (_ & ENV4 & _).
    refine (KQP_close RT AF PMc MST T Σc _ c4 _ Hc4').
    apply (lvA_zm RT AF AXF Σc L inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO
             (de_live _ _ _ _ _ _ ENV4) (de_low _ _ _ _ _ _ ENV4) _ m4 (clear_hash X) j0 lv strat
             (wz PA_MSET_RA) w0 w1 w2 (wz (dl_Ah L)) d1 d2 d3 d4 d5 d6 d7 w3 w4 w5 w6 F4 fc m4 zp1 zp2 zp3 zresv
             (PINVA_AM RT AF Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me SPH ONO _ _ _ _ _ _ _ _ _ SINV4)
             (WINVP_refl RT Σ0 L inp rest0 lo sp_ ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 me _ _ _ _ _ _ _ _ _ SINV4) RL9 RS4 ROW4 ZT4).
    intros y1 y5' y6' y7' y8 y9 y11 y12 y13' y14' y15' y16' y17' y18 y19 y20 y21 y22 y23 y24 y25 y28' y29' y30' y31' m' zq1 zq2 zq3 zqv W'.
    apply evt_done. intros c5 Hc5.
    exact (KE Σc y1 y5' y6' y7' y8 y9 y11 y12 y13' y14' y15' y16' y17' y18 y19 y20 y21 y22 y23 y24 y25 y28' y29' y30' y31' F4 fc m' zq1 zq2 zq3 zqv j0 c5
              (POW W' SINV4) Hc5).
Qed.

Lemma dp_set_level_eqA : forall X lv strat, set_strategy (dparams_set_level X lv) strat = set_strategy (tbl0_stC (dp_preA X) lv) strat.
Proof.
  intros X lv strat. unfold dparams_set_level, tbl0_stC, dp_preA, cfg_good, cfg_lazy, cfg_nice, cfg_chain.
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|]; destruct (configuration_table lv) as [[[g l] n] c]; reflexivity.
Qed.

(** the level change at the level test 0x8d3a8 *)
Lemma stage_lvA : forall (T : TSet) (Σc : rts RT) (k : Z) (lv strat : Z) (X : deflate_state) (R : deflate_state * Z),
  0 <= lv <= 9 -> 0 <= strat <= 4 -> dparams_lvA lv strat R X ->
  (forall Σ', PKE' T Σ' k 0 (fst R)) ->
  PKLV' T Σc k lv strat X.
Proof.
  intros T Σc k lv strat X R RL9 RS4 (RLX & RMX & E1 & E2) KE.
  unfold PKLV. intros until c. intros SINV Hc. pinva_open SINV.
  pose proof LO as LO'. unfold ZA_DPARAMS_STACK, ZA_DEFL_STACK, RT_STACK in LO'. assert (G_LO : lo + 512 <= sp_) by lia.
  destruct (tbl_facts Σc k X m zp1 zp2 zp3 zresv j0 lv SINV RL9) as (CFG & ZT & _).
  refine (KQP_close RT AF PMc MST T Σc _ c _ Hc).
  apply (lvA_test RT AF AXF Σc L inp rest0 lo sp_ gp (wz TP_A) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 G_LO LOS SPH LAY BEL IO LVc LOWc
           _ m X j0 lv strat x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x23 x24 x25 x28 x29 x30 x31 F fc m zp1 zp2 zp3 zresv AM W0 RL9 RS4 RLX RMX CFG ZT).
  - intros NL L0 M0. exact (proj1 (E2 NL) L0 M0).
  - intros EL. unfold EPZ. intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 m' zq1 zq2 zq3 zqv W'.
    apply evt_done. intros c' Hc'. rewrite (E1 EL) in KE. cbn [fst] in KE.
    exact (KE Σc y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F fc m' zq1 zq2 zq3 zqv j0 c' (POW W' SINV) Hc').
  - intros NL. unfold EPZ. intros y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 m' zq1 zq2 zq3 zqv W'.
    apply evt_done. intros c' Hc'. destruct (E2 NL) as [_ ER]. rewrite ER in KE. cbn [fst] in KE. rewrite (dp_set_level_eqA X lv strat) in KE.
    exact (KE Σc y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F fc m' zq1 zq2 zq3 zqv j0 c' (POW W' SINV) Hc').
  - intros NL L0 M0 M1 y1 y5 y6 y7 y10 y13 y14 y15 y16 y17 y24 y25 y28 y29 y30 y31.
    apply evt_done. intros c' Hc'.
    destruct (proj1 (E2 NL) L0 M0) as (WS & HS & _ & _).
    assert (EP : dp_preA X = set_matches (clear_hash X) 0).
    { unfold dp_preA. replace (ds_level X =? 0) with true by (symmetry; apply Z.eqb_eq; exact L0).
      replace (ds_matches X =? 0) with false by (symmetry; apply Z.eqb_neq; exact M0).
      replace (ds_matches X =? 1) with false by (symmetry; apply Z.eqb_neq; exact M1). reflexivity. }
    eapply (stage_clrA T Σc k lv strat X RL9 RS4 HS); [| exact SINV| exact Hc'].
    intros Σ'. destruct (E2 NL) as [_ ER]. rewrite ER in KE. cbn [fst] in KE. rewrite (dp_set_level_eqA X lv strat), EP in KE. exact (KE Σ').
Qed.
End LVG.
