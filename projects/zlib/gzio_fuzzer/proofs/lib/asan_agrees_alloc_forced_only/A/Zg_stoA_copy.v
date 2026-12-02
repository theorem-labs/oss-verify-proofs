(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_dkit.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 155 of its 171 lines of code are new or changed and 344 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_stoA_copy.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_slow_kit Z_dkit Zg_sto_head Zg_sto_emit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel DeflateSafe RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflSafeS BitsModel.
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
Section CP.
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
Lemma C_INs : In (dl_As L, 5968) (rt_live RT Σ). Proof using LV. apply LV. do 4 right. left. reflexivity. Qed.
Lemma C_INw : In (dl_Aw L, 65536) (rt_live RT Σ). Proof using LV. apply LV. do 3 right. left. reflexivity. Qed.
Local Ltac winv_intro W := pose proof W as (MU & WM & MI & STK & ZSH & FRL & ST & ZS & OUT & ROOM); unfold FRMS, stoA_slots, stoA_saved in FRL; cbn [app] in FRL.

Variables (mb : mem) (X4 : deflate_state) (len bs ss last : Z).
Let left := ss - bs.
Let n1 := lc_len left len.
Hypothesis RBS : 0 <= bs <= ss.
Hypothesis RSTR : ss <= 65536.
Hypothesis RLEN : 0 <= len <= 65535.
Hypothesis E4bs : ds_block_start X4 = bs.

Lemma stoA_disp : forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem)
    (zp1 zp2 zp3 : list byte) (zresv : word),
  (forall m', munch (slow_W L rest0 lo sp) mb m' -> wmono asegs mb m' -> ART RT Σ m') ->
  WI mb X4 m (wz left) (wz bs) (wz ss) (wz last) (wz len) zp1 zp2 zp3 zresv ->
  evt asegs (fun ms =>
         (left = 0 /\ len = 0 /\ exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 : word),
            ms = MS (stoRA L flush sp gp tp y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 (wz 0) y19 y21 y22 y28 y29 y30 y31) F (wz STA_LATCH) fc None m (seg_rom asegs))
      \/ (left = 0 /\ 0 < len /\ exists (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 : word),
            ms = MS (stoRA L flush sp gp tp y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 (wz len) y19 y21 y22 y28 y29 y30 y31) F (wz STA_RDO) fc None m (seg_rom asegs))
      \/ (left <> 0 /\ exists (y5 y6 y7 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 : word),
            ms = MS (mkR (wz STA_MC2_RA) (wz (sp + -320)) gp tp y5 y6 y7 (wz n1) (wz (dl_As L + 96))
                         (wz (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X4))))) (wz (dl_Aw L + bs)) (wz n1) y13 y14 y15 y16 y17 (wz len) y19 (wz flush) y21 y22
                         (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) y28 y29 y30 y31)
                    F (wz e_asan_memcpy) fc None m (seg_rom asegs)))
    (MS (mkR x1 (wz (sp + -320)) gp tp x5 x6 x7 x8 (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz ss) x19 x20 x21 x22 (wz bs) x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz STA_DISP) fc None m (seg_rom asegs)).
Proof using E4bs RLEN RSTR RBS LV BEL LAY SPH LOS LO AF.
  intros until zresv. intros AM W. winv_intro W. unfold stoRA, STA_DISP, STA_LATCH, STA_RDO, STA_MC2_RA in *.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof C_INs as INs. pose proof C_INw as INw.
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  unfold slow_W in MU, AM |- *.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS.
  open_DST ST. open_A GA. rewrite E4bs in GA.
  zstep.
  unfold bv_eqb. rewrite !unsigned_lit by lia.
  destruct (Z.eqb_spec ss bs) as [EQ|NE]; cbn [negb]; cbv iota.
  -
    assert (EL0 : left = 0) by (subst left; lia).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. if_cases K0; zify_cond K0; rewrite ?unsigned_lit in K0 by lia.
    + apply evt_done. right; left. split; [exact EL0|]. split; [lia|]. do 20 eexists. reflexivity.
    + zstep. apply evt_done. left. split; [exact EL0|]. split; [lia|]. do 20 eexists. replace len with 0 by lia. reflexivity.
  -
    assert (NL0 : left <> 0) by (subst left; lia).
    assert (RN1 : 0 <= n1 <= len /\ n1 <= left) by (subst n1 left; unfold lc_len; destruct (Z.ltb_spec len (ss - bs)); lia).
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply (evt_cut asegs (fun ms' => ms' = _)).
    { zstep. if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
      - replace (wz len) with (wz n1) at 1 by (f_equal; subst n1 left; unfold lc_len; destruct (Z.ltb_spec len (ss - bs)); lia).
        apply evt_done. reflexivity.
      - zstep. replace (wz left) with (wz n1) at 1 by (f_equal; subst n1 left; unfold lc_len; destruct (Z.ltb_spec len (ss - bs)); lia).
        apply evt_done. reflexivity. }
    intros ms' ->.
    zstep. zstep. slT.
    zstep. zstep. ck3. slT.
    ck3. slT.
    zstep. zstep. slT.
    zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. right; right. split; [exact NL0|]. do 15 eexists. reflexivity.
Qed.

Lemma stoA_copyB : forall (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (me2 : mem)
    (j224 : word) (zp1 zp2 zp3 : list byte) (zresv : word) (h1 h2 h3 h4 h5 : list byte),
  left <> 0 -> n1 <= cs_avail_out (ds_strm X4) -> 0 <= cs_avail_out (ds_strm X4) < 2^31 -> mem_inv asegs me2 ->
  (forall m', munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m' -> wmono asegs me2 m' -> ART RT Σ m') ->
  rw_cells asegs me2 (sp + -320) (FRMS L flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz left) (wz bs) (wz ss) j224 (wz len)) ->
  rw_cells asegs me2 (dl_S L) (zs_call_cells haI L (ds_strm X4) zp1 zp2 zp3 zresv) -> zsh asegs me2 (dl_S L) 14 ->
  rw_cells asegs me2 (dl_As L) (dsA_cells L X4 h1 h2 h3 h4 h5) ->
  evt asegs (fun ms => exists (m3 : mem) (y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y28 y29 y30 y31 : word),
      ms = MS (stoRA L flush sp gp tp y1 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 (wz (len - n1)) y19 y21 y22 y28 y29 y30 y31)
              F (wz (if len - n1 =? 0 then STA_LATCH else STA_RDO)) fc None m3 (seg_rom asegs)
      /\ munch [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2 m3 /\ wmono asegs me2 m3 /\ mem_inv asegs m3
      /\ rw_cells asegs m3 (sp + -320) (FRMS L flush used0 ra0 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz left) (wz bs) (wz ss) j224 (wz len))
      /\ rw_cells asegs m3 (dl_S L) (zs_call_cells haI L (ds_strm (st_lcopy X4 n1)) zp1 zp2 zp3 zresv) /\ zsh asegs m3 (dl_S L) 14
      /\ (exists k1 k2 k3 k4 k5, rw_cells asegs m3 (dl_As L) (dsA_cells L (st_lcopy X4 n1) k1 k2 k3 k4 k5)))
    (MS (mkR (wz STA_MC2_RA) (wz (sp + -320)) gp tp x5 x6 x7 (wz n1) (wz (dl_As L + 96)) x10 x11 x12 x13 x14 x15 x16 x17 (wz len) x19 (wz flush) x21 x22
             (wz (gsh (dl_As L))) (wz 65535) (wz SHB) (wz (dl_As L + 5928)) (wz (dl_As L)) x28 x29 x30 x31)
        F (wz STA_MC2_RA) fc None me2 (seg_rom asegs)).
Proof using E4bs RLEN RBS LV IO BEL LAY SPH LOS LO lo rest0 inp.
  intros until h5. intros NL0 RN RAO4 MI AM2 FRL ZS ZSH GA. unfold stoRA, STA_MC2_RA, STA_LATCH, STA_RDO, FRMS, stoA_slots, stoA_saved in *. cbn [app] in FRL.
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'.
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof C_INs as INs.
  pose proof (io_no _ _ _ _ _ _ IO) as NO0.
  pose proof (la_zs _ _ LAY) as Qzs. pose proof (la_Ss _ _ LAY) as QSs. pose proof (la_zS _ _ LAY) as QzS. unfold apart, sh_apart in Qzs, QSs, QzS.
  assert (RN1 : 0 <= n1 <= len /\ n1 <= left) by (subst n1 left; unfold lc_len; destruct (Z.ltb_spec len (ss - bs)); lia).
  assert (EU : bv_unsigned (wz (sp + -320)) = sp + -320) by (apply unsigned_lit; lia).
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212)] me2) as MU. pose proof (wmono_refl asegs me2) as WM.
  unfold zs_call_cells, zs_priv_cells in ZS. cbn [app msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold dsA_cells in GA. rewrite E4bs in GA.
  zhide.
  zstep. zstep. ck3. slT.
  zs. zs. zs. zs.
  ck3. sl.
  zs. zs. zs. zs.
  ck3. slT.
  zs. zs. zs. zs. zs. zs. zs. zs.
  assert (EB : (len - n1 =? 0) = negb (negb (len - n1 =? 0))) by (destruct (len - n1 =? 0); reflexivity).
  zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia;
    [replace (len - n1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia)| replace (len - n1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia)].
  all: apply evt_done; do 21 eexists; split; [reflexivity|].
  all: split; [exact MU|]; split; [exact WM|]; split; [assumption|]; split; [exact FRL|].
  all: unfold st_lcopy; dsred; split; [| split; [assumption|]].
  1,3: unfold zs_call_cells, zs_priv_cells; cbn [app msg_ptr di_zcalloc di_zcfree haI]; unfold cs_emit; dsred;
       rewrite ?rev_append_rev, ?length_app, ?length_rev, ?P.Z_dkit.arr_slice_length'; close_cells ZS.
  all: do 5 eexists; unfold dsA_cells; dsred; close_cells GA.
Qed.
End CP.
