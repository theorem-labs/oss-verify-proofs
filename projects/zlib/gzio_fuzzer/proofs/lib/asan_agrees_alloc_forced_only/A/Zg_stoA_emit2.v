(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/B/I_memcpyw.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, module names and numbers changed; 172 of its 194 lines of code are new or changed and 248 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_stoA_emit2.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_dkit Zg_sto_head Zg_sto_emit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface ZA_trkit ZA_tremit Z_slowA_pass Zg_defl_ifaceA Zg_stoA_defs Zg_stoA_kit.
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
Ltac name_mem id := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) => is_var mm; rename mm into id end.
Section EM2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (Σ : rts RT) (L : dlay) (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp : Z).
Variables (gp tp : word) (ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word).
Hypothesis LO : lo + 1024 <= sp.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp + 16 <= 2^47.
Hypothesis LAY : dlay_okA haI L.
Hypothesis BEL : dlay_below L lo sp.
Hypothesis IO : dio_sep haI L (zlength inp) (Z.of_nat (length rest0)) lo sp.
Hypothesis LV : forall c, In c (dchunks L) -> In c (rt_live RT Σ).
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Local Notation WI := (WINVS L flush used0 rest0 lo sp ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Lemma E2_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X3 : deflate_state) (len left bs ss last : Z).
Hypothesis RP3 : 0 <= ds_pending X3 /\ ds_pending X3 + 1 < 2^31.
Hypothesis RPO3 : 0 <= ds_pending_out X3 /\ ds_pending_out X3 + fp_len X3 <= 65536.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X3) < 2^31.

Lemma stoA_emitA2 : forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X3 m j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv ->
  evt asegs (fun ms => exists (m' : mem),
      WI mb X3 m' j176 j208 j216 j224 j232 zp1 zp2 zp3 zresv
      /\ ((fp_len X3 = 0 /\ exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
             ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz ss) y19 y20 y21 y22 (wz bs) y24 y25 y26 y27 y28 y29 y30 y31)
                     F (wz STA_DISP) fc None m' (seg_rom asegs))
          \/ (0 < fp_len X3 /\ exists (y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
             ms = MS (mkR (wz STA_MC1_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz (dl_S L + 32)) (wz SHB)
                          (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X3))))) (wz (dl_Ab L + ds_pending_out X3)) (wz (fp_len X3))
                          y13 y14 y15 y16 y17 (wz ss) (wz (fp_len X3)) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 40)) (wz (dl_As L)) (wz bs)
                          (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (gsh (dl_S L + 32))) (wz (dl_S L)) y28 y29 y30 y31)
                     F (wz e_asan_memcpy) fc None m' (seg_rom asegs))))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 (wz last) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz ss) (wz left) (wz flush) (wz ss)
             (wz (dl_As L)) (wz bs) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_S L)) x28 x29 x30 x31)
        F (wz STA_FB1_RA) fc None m (seg_rom asegs)).
Proof using RAO RPO3 RP3 LV IO BEL LAY SPH LOS LO inp AF.
  intros until zresv. intros AM W. winv_intro W. unfold STA_FB1_RA, STA_DISP, STA_MC1_RA in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E2_INs as INs.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0. pose proof (io_os _ _ _ _ _ _ IO) as SEPos. pose proof (io_ob _ _ _ _ _ _ IO) as SEPob. pose proof (io_oS _ _ _ _ _ _ IO) as SEPoS. unfold apart in SEPos, SEPob, SEPoS.
  pose proof ST as STd. open_DST ST. open_A GA.

  zstep. ck3. slT.
  pose proof (P.Z_slow_kit.box _ ZS) as BZS. pose proof (P.Z_slow_kit.box _ OUT) as BOUT. clear ZS OUT.
  pose proof (munch_refl [(sp + -320 + 176, sp + -320 + 240)] m) as MUfS.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    destruct (fine_passiveD L inp rest0 lo sp SPH LAY BEL IO _ m mm _ _ _ _ _ MUfS ltac:(cbn [disjoint_from]; lia) ltac:(cbn [disjoint_from]; lia)
                (unbox _ BZS) (unbox _ BOUT) ROOM) as [ZS OUT];
    assert (ST3 : DST haI asegs mm L X3) by (apply (DST_agree haI asegs m mm L X3 STd); eapply (ag_blocks_munch haI); [exact LAY| exact MUfS| ..]; cbn [disjoint_from]; lia)
  end.
  clear MUfS STd BZS BOUT.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.

  zstep. zstep. zstep. zstep. zs. sl.
  zs.
  assert (FL : 0 <= fp_len X3 /\ fp_len X3 <= cs_avail_out (ds_strm X3) /\ fp_len X3 <= ds_pending X3).
  { unfold fp_len. rewrite wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia. }
  assert (EL : fp_len X3 = if cs_avail_out (ds_strm X3) <? ds_pending X3 then cs_avail_out (ds_strm X3) else ds_pending X3).
  { unfold fp_len. rewrite wrap32_id by lia. reflexivity. }
  eapply (evt_cut asegs (fun ms' => ms' = _)).
  { zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
    - replace (cs_avail_out (ds_strm X3) <? ds_pending X3) with false in EL by (symmetry; apply Z.ltb_ge; lia).
      replace (wz (ds_pending X3)) with (wz (fp_len X3)) by (f_equal; rewrite EL; reflexivity). apply evt_done. reflexivity.
    - zstep. replace (wz (cs_avail_out (ds_strm X3))) with (wz (fp_len X3)) by (f_equal; rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->. clear EL.
  assert (ZSf : forall mm, rw_cells asegs mm (dl_S L)
      [C8 (wz (dl_NI L + cs_next_in (ds_strm X3))); C4 (wz (cs_avail_in (ds_strm X3))); CB 4 zp1; C8 (wz (cs_total_in (ds_strm X3)));
       C8 (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X3))))); C4 (wz (cs_avail_out (ds_strm X3))); CB 4 zp2; C8 (wz (cs_total_out (ds_strm X3)));
       C8 (wz (msg_ptr haI (cs_msg (ds_strm X3)))); C8 (wz (dl_As L)); C8 (wz ZA_ZCALLOC); C8 (wz ZA_ZCFREE); C8 (wz 0); C4 (wz (cs_data_type (ds_strm X3))); CB 4 zp3;
       C8 (wz (cs_adler (ds_strm X3))); C8 zresv] ->
      rw_cells asegs mm (dl_S L) (zs_call_cells haI L (ds_strm X3) zp1 zp2 zp3 zresv)).
  { intros mm H. unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]. exact H. }
  zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
  {
    apply evt_done. eexists. split; [| left; split; [lia| do 25 eexists; reflexivity]].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|].
    split; [exact ST3|]. split; [apply ZSf; exact ZS|]. split; [exact OUT| exact ROOM]. }

  zstep. zstep. zstep. zstep. zstep. slT.
  zstep. ck3. slT.
  zstep. zstep. zstep. zstep.
  apply evt_done. eexists. split; [| right; split; [lia| do 12 eexists; reflexivity]].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [exact FRL|].
  split; [exact ST3|]. split; [apply ZSf; exact ZS|]. split; [exact OUT| exact ROOM].
Qed.

Lemma stoA_emitC : forall (flen : Z) (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (me2 : mem)
    (j176 j208 j216 j224 j232 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  flen = fp_len X3 -> 0 < flen -> mem_inv asegs me2 ->
  (forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -320) (FRMS L flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j176 j208 j216 j224 j232) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haI L (ds_strm X3) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L X3 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (m3 : mem) (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
      ms = MS (mkR y1 (wz (sp + -320)) gp tp y5 y6 y7 y8 (wz (dl_As L + 96)) y10 y11 y12 y13 y14 y15 y16 y17 (wz ss) y19 y20 y21 y22 (wz bs) y24 y25 y26 y27 y28 y29 y30 y31)
              F (wz STA_DISP) fc None m3 (seg_rom asegs)
      /\ munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -320) (FRMS L flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j176 j208 j216 j224 j232)
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (fp_tail X3 flen)) zp1 zp2 zp3 zresv) /\ zsh asegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (fp_tail X3 flen) k1 k2 k3 k4 k5)))
    (MS (mkR (wz STA_MC1_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz (dl_S L + 32)) (wz SHB) x10 x11 x12 x13 x14 x15 x16 x17 (wz ss) (wz flen) (wz (gsh (dl_As L + 40))) (wz (dl_As L + 40))
             (wz (dl_As L)) (wz bs) (wz (dl_As L + 32)) (wz (gsh (dl_As L + 32))) (wz (gsh (dl_S L + 32))) (wz (dl_S L)) x28 x29 x30 x31)
        F (wz STA_MC1_RA) fc None me2 (seg_rom asegs)).
Proof using RAO RPO3 RP3 LV IO BEL LAY SPH LOS LO lo rest0 inp AF.
  intros until h5. intros Eflen FP MI AM2 FRL ZS ZSH GA. unfold STA_MC1_RA, STA_DISP, FRMS, stoA_slots, stoA_saved in *. cbn [app] in FRL.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof E2_INs as INs.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm X3) /\ flen <= ds_pending X3).
  { subst flen. unfold fp_len. rewrite wrap32_id by lia. destruct (Z.ltb_spec (cs_avail_out (ds_strm X3)) (ds_pending X3)); lia. }
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold dsA_cells in GA.
  zhide.
  zs. zs. zs. zs. zs. zs. zs.
  ck3. slT. zs. zs. zs.
  zstep. zstep. sl.
  zs. zs. zs.
  zstep. slT. zs. zs. zs.
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  -
    apply evt_done. do 26 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending X3 - flen =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
  -
    zstep. zstep. zstep. zstep. zstep. slT. zstep. slT. zs. zs.
    apply evt_done. do 26 eexists. split; [reflexivity|].
    split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact FRL|].
    unfold fp_tail. cbv zeta. replace (ds_pending X3 - flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    split; [| split; [assumption|]].
    + unfold zs_call_cells, zs_priv_cells. cbn [app msg_ptr di_zcalloc di_zcfree haI]. unfold cs_emit. dsred.
      rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'. close_cells ZS.
    + do 5 eexists. unfold dsA_cells. dsred. close_cells GA.
Qed.
End EM2.
