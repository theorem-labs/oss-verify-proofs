(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                   md5                                  *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                 md5                                 ; global table                    (3 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (3) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 114587c32dd8c11a573e539386dd58e4 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ZBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_itab_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_itab_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_itabA_pro.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_cnt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_max.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_offs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_itabA_body.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_itabA_epi.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5A.A.ZA_itab_safe29.   (* [B14]             lext (B), as the ASan 1.4 main *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.   (* [N4a]         P4: as the W5A twin *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVF.  (* kit at zero: stack_malloc_contractF *)
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma cnt0_bytes : forall lens lofs, u16s (av16 (itm_count_k lens lofs 0) 16) = repeat z8 32.
Proof.
  intros. rewrite itm_count_k_0 by lia. unfold av16. change (zseq 16) with [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15]. cbn [map].
  rewrite !it_zero_count_spec. reflexivity.
Qed.

Lemma zsh_of_cells4 : forall (m : mem) S A, A = shad S ->
  rw_cells bsegs m A [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] -> zsh bsegs m S 4.
Proof. intros m S A -> H. unfold zsh. apply (rw_cells_bytes m) in H. exact H. Qed.

Section ITAB.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM2 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVF.stack_malloc_contractVF RT 2.
Hypothesis MSET : memset_icontractV RT e_asan_memset.
Local Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Theorem inflate_table_proofA : inflate_table_cpsA RT.
Proof.
  intros Σ PMc ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L s ty dsel lofs codes lo.
  intros FDO MST -> -> -> -> -> -> -> IST0 ENV LOR CRED BEL Rlofs Rcodes Rsum Rnext Rbits SAFE L29P ATY0 L15 T c Hc Hk.
  (* [B14]            (as g-residue's ASan 1.4 main, lext ruling (B)): it_safe29 from the contract's facts and the caller's
     LENS / CODES bounds *)
  assert (SAFE29 : ZA_itab_safe29.it_safe29 ty (is_lens s) lofs codes (is_codes s) (is_next s) (it_bits_get dsel s) (is_work s) = true).
  { pose proof (ist_arrs _ _ _ _ _ IST0) as (AL & AW & AC & _).
    apply ZA_itab_safe29.it_safe29_of_contract; try lia.
    - intros i. destruct ATY0 as (TYL & _ & _). pose proof (TYL i). lia.
    - exact L15.
    - exact L29P. }
  pose proof ENV as [ART0 MI0 ST0 LOW TOP AL16 SP0 LV FRM ZS FRR].
  pose proof (ienvA_geom RT AF _ _ _ _ _ _ ENV) as (LOS & SLO & AsLO & AwLO & TOP47).
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned). rewrite ESP in Hc.
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  pose proof (ist_lay _ _ _ _ _ IST0) as LAY. pose proof (ilayA_ranges haII _ _ LAY) as ((A0' & A16 & A47) & _).
  unfold ZA_ITAB_STACK in LOR. unfold ZA_ITAB_COST in CRED.
  pose proof (ienvA_state RT _ _ _ _ _ _ ENV) as INAs.

  assert (MID : forall (spa : Z) (m1 : mem) (a1' a2' : word) (j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j128 j136 j144 : list byte) (pad : list cell),
    usp + -272 <= spa <= usp + -256 -> spa mod 32 = 0 -> agree_on (fun y => y < spa \/ usp <= y) m m1 -> wmono bsegs m m1 ->
    mem_inv bsegs m1 -> stk bsegs m1 lo spa ->
    rw_cells bsegs m1 spa ([CB 8 j0; CB 8 j8] ++ loc_junk (mkITX L s ty dsel lofs codes lo m1 usp spa 0 gp (wz TP_A) F fc) j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112
                          ++ [CB 8 j128; CB 8 j136; CB 8 j144] ++ pad) ->
    Z.of_nat (cells_size pad) = usp + -104 - (spa + 152) ->
    rw_cells bsegs m1 (usp + -104) (itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz 0xa7cbc) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 160) a1' a2'
                                  (wz (il_As L + 160)) (wz (il_As L + (if dsel then 140 else 136))) (wz (il_As L + 808)) a6 a7
                                  s2 (wz (il_As L + (if dsel then 140 else 136))) (wz SHB) (wz (il_As L + 808)) (wz (il_As L + 168 + 2 * lofs)) (wz (ity_code ty))
                                  s8 (wz codes) s10 s11 t3 t4 t5 t6 F fc (e_stack_malloc 2) m1)) cf ->
    realizes bsegs cf T).
  2:{
    assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - AL16; Z.div_mod_to_equations; lia).
    assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m ART0).
    destruct A32 as [A32|A32].
    - pose proof (itA_wA0 usp lo ra gp (wz TP_A) t0 t1 t2 s0 s1 (wz (ity_code ty)) (wz (il_As L + 168 + 2 * lofs)) (wz codes) (wz (il_As L + 160))
                    (wz (il_As L + (if dsel then 140 else 136))) (wz (il_As L + 808)) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                    ST0 ltac:(ul) ltac:(ul) ltac:(ul) A32 CC MI0) as W.
      to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
      destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & a2' & j1 & j2 & j3 & j4 & j5 & j6 & j7 & j8 & j9 & j10 & j11 & j12 & j13 & j14 & j16 & j17 & j18 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
      apply rw_cells_app in FR1 as (FR1a & FR1b). cbn [cells_size csize Nat.add] in FR1b. replace (usp + -256 + Z.of_nat 152) with (usp + -104) in FR1b by lia.
      assert (FR1c : rw_cells bsegs m1 (usp + -256) ([CB 8 (cells_bytes [C8 (wz 0)]); CB 8 j1] ++ loc_junk (mkITX L s ty dsel lofs codes lo m1 usp (usp + -256) 0 gp (wz TP_A) F fc) j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
                       ++ [CB 8 j16; CB 8 j17; CB 8 j18] ++ [])).
      { pose proof FR1a as [[WF _] _]. cbn in WF. unfold loc_junk, it_loc. cbn [app tx_L].
        eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.rw_cells_recast; [exact FR1a| cbn; repeat split; try tauto; reflexivity| reflexivity]. }
      clear FR1a.
      apply (MID (usp + -256) m1 a1' a2' (cells_bytes [C8 (wz 0)]) j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j16 j17 j18 [] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)); try assumption.
      + apply (agree_of_munch _ _ _ _ MU1). intros y Hy. cbn [outside]. split; [lia| exact I].
      + cbn. lia.
    - pose proof (itA_wA16 usp lo ra gp (wz TP_A) t0 t1 t2 s0 s1 (wz (ity_code ty)) (wz (il_As L + 168 + 2 * lofs)) (wz codes) (wz (il_As L + 160))
                    (wz (il_As L + (if dsel then 140 else 136))) (wz (il_As L + 808)) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                    ST0 ltac:(ul) ltac:(ul) ltac:(ul) A32 CC MI0) as W.
      to_cps RT AF W c Hc Σ MST. intros cf1 Hc1.
      destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & a1' & a2' & j0 & j1 & j3 & j4 & j5 & j6 & j7 & j8 & j9 & j10 & j11 & j12 & j13 & j14 & j16 & j17 & j18 & j19 & j20 & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1'). clear Hc1.
      apply rw_cells_app in FR1 as (FR1a & FR1b). cbn [cells_size csize Nat.add] in FR1b. replace (usp + -272 + Z.of_nat 168) with (usp + -104) in FR1b by lia.
      assert (FR1c : rw_cells bsegs m1 (usp + -272) ([CB 8 j0; CB 8 j1] ++ loc_junk (mkITX L s ty dsel lofs codes lo m1 usp (usp + -272) 0 gp (wz TP_A) F fc) (cells_bytes [C8 (wz 0)]) j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
                       ++ [CB 8 j16; CB 8 j17; CB 8 j18] ++ [CB 8 j19; CB 8 j20])).
      { pose proof FR1a as [[WF _] _]. cbn in WF. unfold loc_junk, it_loc. cbn [app tx_L].
        eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.rw_cells_recast; [exact FR1a| cbn; repeat split; try tauto; reflexivity| reflexivity]. }
      clear FR1a.
      apply (MID (usp + -272) m1 a1' a2' j0 j1 (cells_bytes [C8 (wz 0)]) j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j16 j17 j18 [CB 8 j19; CB 8 j20] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia)); try assumption.
      + apply (agree_of_munch _ _ _ _ MU1). intros y Hy. cbn [outside]. split; [lia| exact I].
      + cbn. lia. }
  intros spa m1 a1' a2' j0 j8 j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 j128 j136 j144 pad SPA1 SPA2 AG1 WM1 MI1 ST1 FRC SZP SAV cf Hcf.
  assert (EUS : bv_unsigned (wz spa) = spa) by (apply unsigned_lit; ul).
  assert (ART1 : ART RT Σ m1).
  { apply (af_frame RT AF Σ m m1 spa ART0 ltac:(ul)); [| exact WM1].
    intros a Ha. apply AG1. destruct (Z_lt_le_dec (bv_unsigned a) spa) as [H|H]; [left; exact H|].
    destruct (Z_lt_le_dec (bv_unsigned a) usp) as [H'|H']; [exfalso; apply Ha; left; ul| right; exact H']. }

  eapply (cps_realizes bsegs _ _ T cf).
  { eapply (SM2 Σ PMc (wz 0xa7cbc) (wz spa) gp (wz TP_A) t0 t1 t2 (wz usp) (wz spa) (wz 160) a1' a2'
              (wz (il_As L + 160)) (wz (il_As L + (if dsel then 140 else 136))) (wz (il_As L + 808)) a6 a7
              s2 (wz (il_As L + (if dsel then 140 else 136))) (wz SHB) (wz (il_As L + 808)) (wz (il_As L + 168 + 2 * lofs)) (wz (ity_code ty))
              s8 (wz codes) s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST); try reflexivity.
    - right; left; reflexivity.
    - destruct FRM as (f & k & INf & _). unfold FRAMES_MAX, ZA_FRAMES in *. lia.
    - exact ART1.
    - exact MI1.
    - unfold call_ok. rewrite EUS. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPA2. Z.div_mod_to_equations. lia. }
  { exact Hcf. }
  intros cf2 (Σ1 & Fr & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0 & F64 & FUT & SMA).
  destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2'). clear Hc2.
  destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
  rewrite EUS in ST2, PR2.
  change (fs_size 2) with 256 in WF2, WS2, FUT. change (256 - 8) with 248 in WF2. change (256 / 8) with 32 in WS2.
  assert (INF : In (Fr, 2%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
  pose proof (af_frames_range RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FR1' & _ & FRA). change (fs_size 2) with 256 in FR1', FRA. rewrite SP1 in FR1'.
  pose proof (af_frames_align RT AF Σ1 m2 Fr 2 ART2 INF) as (_ & FSEG).
  pose proof (af_frames_hi RT AF Σ1 m2 Fr 2 ART2 INF) as FPL. change (fs_size 2) with 256 in FPL.
  pose proof (af_fshadow_apart RT AF Σ1 m2 Fr 2 ART2 INF) as (FSA & _). change (fs_size 2) with 256 in FSA.
  rewrite (shad_add Fr 256) in FSA by (clear - F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in FSA.
  rewrite LV1 in FSA, FRA.
  pose proof (shad_range Fr ltac:(ul)) as SHR. unfold K_HIGH_SHADOW_hi, SHB in SHR.
  assert (SH4 : shad (Fr + 32) = shad Fr + 4) by (rewrite (shad_add Fr 32) by (clear - F64; Z.div_mod_to_equations; lia); reflexivity).
  assert (SH12 : shad (Fr + 96) = shad Fr + 12) by (rewrite (shad_add Fr 96) by (clear - F64; Z.div_mod_to_equations; lia); reflexivity).

  set (CP := fun x => aclient (rt_live RT Σ) (rt_frames RT Σ) usp x /\ (x < lo \/ usp <= x) /\ ~ (il_As L <= x < il_As L + 7176)).
  assert (NF : forall x, CP x -> ~ (Fr <= x < Fr + 256) /\ ~ (shad Fr <= x < shad Fr + 32)).
  { intros x (Hx & _ & _). pose proof (newframe_apart RT AF Σ Σ1 m2 Fr 2 usp x ART2 FRS1 LV1 SP1 ltac:(ul) Hx) as NFx.
    change (fs_size 2) with 256 in NFx. rewrite (shad_add Fr 256) in NFx by (clear - F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32 in NFx. exact NFx. }
  assert (CP1 : agree_on CP m m1).
  { eapply agree_sub; [exact AG1|]. intros y (_ & Hy & _). ul. }
  assert (AGC2 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) (rt_frames RT Σ) spa y) -> agree_on P m1 m2).
  { intros P H. exact (agree_of_pres _ _ _ _ _ _ PR2 H). }
  assert (CP2 : agree_on CP m m2).
  { apply (agree_trans _ m m1 m2 CP1). apply AGC2. intros y (Hy & _). apply (aclient_mono _ _ _ _ _ _ _ Hy); [auto| auto| lia]. }

  assert (SZA : Z.of_nat (cells_size ([CB 8 j0; CB 8 j8] ++ loc_junk (mkITX L s ty dsel lofs codes lo m1 usp spa 0 gp (wz TP_A) F fc) j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112
                                       ++ [CB 8 j128; CB 8 j136; CB 8 j144] ++ pad)) = usp + -104 - spa).
  { replace (cells_size ([CB 8 j0; CB 8 j8] ++ loc_junk (mkITX L s ty dsel lofs codes lo m1 usp spa 0 gp (wz TP_A) F fc) j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 ++ [CB 8 j128; CB 8 j136; CB 8 j144] ++ pad))
      with (152 + cells_size pad)%nat by (rewrite !cells_size_app; unfold loc_junk, it_loc; cbn [cells_size csize Nat.add app]; reflexivity).
    rewrite Nat2Z.inj_add, SZP. lia. }
  assert (FRC2 : rw_cells bsegs m2 spa ([CB 8 j0; CB 8 j8] ++ loc_junk (mkITX L s ty dsel lofs codes lo m1 usp spa 0 gp (wz TP_A) F fc) j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 ++ [CB 8 j128; CB 8 j136; CB 8 j144] ++ pad)).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ FRC). apply AGC2. intros y Hy. left. rewrite SZA in Hy. ul. }
  assert (SAV2 : rw_cells bsegs m2 (usp + -104) (itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs m1 m2 _ _ SAV). apply AGC2. intros y Hy. unfold itA_saved in Hy. cbn [cells_size csize Nat.add] in Hy. left. ul. }
  assert (BLKlo : forall y, in_iblocks L s y -> y < lo).
  { intros y Hy. unfold in_iblocks in Hy. destruct Hy as [Hy|(NE & Hy)]; [lia| pose proof (AwLO NE); lia]. }
  assert (BLKC : forall y, in_iblocks L s y -> aclient (rt_live RT Σ) (rt_frames RT Σ) usp y).
  { intros y Hy. right; right; left. destruct (in_ichunks L s y Hy) as (p & n & Hin & Hp). exists p, n. split; [apply LV; exact Hin| lia]. }
  assert (BLK2 : agree_on (in_iblocks L s) m m2).
  { apply (agree_trans _ m m1 m2); [eapply agree_sub; [exact AG1|]; intros y Hy; left; pose proof (BLKlo y Hy); ul|].
    apply AGC2. intros y Hy. apply (aclient_mono _ _ _ _ _ _ _ (BLKC y Hy)); [auto| auto| lia]. }
  assert (IST2 : IST haII bsegs m2 L s).
  { apply (IST_agree haII bsegs m m2 L s IST0). exact (iag_blocks_of_pw haII (in_iblocks L s) m m2 L s LAY BLK2 (fun x H => H)). }

  pose proof FRC2 as FRC2'.
  apply rw_cells_app in FRC2' as (FRj0 & FRC2'). apply rw_cells_app in FRC2' as (LOC2 & FRC2'). apply rw_cells_app in FRC2' as (FR3s & PAD2).
  change ([CB 8 j128; CB 8 j136; CB 8 j144]) with ([CB 8 j128; CB 8 j136] ++ [CB 8 j144]) in FR3s. apply rw_cells_app in FR3s as (FR96 & SL112).
  unfold loc_junk, it_loc in LOC2, PAD2, FR96, SL112. cbn [cells_size csize Nat.add app tx_L] in FRj0, LOC2, PAD2, FR96, SL112.
  replace (spa + Z.of_nat 16) with (spa + 16) in LOC2 by lia.
  replace (spa + Z.of_nat 16 + Z.of_nat 112 + Z.of_nat 16) with (spa + 144) in SL112 by lia.
  replace (spa + Z.of_nat 16 + Z.of_nat 112) with (spa + 128) in FR96 by lia.
  replace (spa + Z.of_nat 16 + Z.of_nat 112 + Z.of_nat 24) with (spa + 152) in PAD2 by lia.
  destruct (wr_at_rw_CB m2 Fr 24 (wr_at_sub m2 Fr 248 Fr 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
  destruct (wr_at_rw_CB m2 (shad Fr) 32 WS2 ltac:(lia)) as (js & SHA).
  change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 32) with 32%nat in SHA.
  pose proof (itA_wB usp spa Fr jh js j144 gp (wz TP_A) w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s2
                (wz (il_As L + (if dsel then 140 else 136))) (wz (il_As L + 808)) (wz (il_As L + 168 + 2 * lofs)) (wz (ity_code ty)) s8 (wz codes) s10 s11
                w3 w4 w5 w6 F2 fc m2 ltac:(ul) F64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) HDR SHA SL112 MI2) as W.
  to_cps RT AF W cf2 Hc2' Σ1 MST. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & h0 & h1 & h2 & js2 & -> & MU3 & WM3 & MI3 & HDR3 & SH3 & SL3) & Hc3'). clear Hc3.
  assert (AG3 : agree_on (fun x => ~ (Fr <= x < Fr + 24) /\ ~ (shad Fr <= x < shad Fr + 20) /\ ~ (spa + 144 <= x < spa + 152)) m2 m3).
  { apply (agree_of_munch _ _ _ _ MU3). intros x (H1 & H2 & H3). cbn [outside]. exact (conj H1 (conj H2 (conj H3 I))). }
  assert (ART3 : ART RT Σ1 m3).
  { apply (af_frame RT AF Σ1 m2 m3 spa ART2); [rewrite SP1; ul| | exact WM3]. intros a Ha. apply AG3.
    split; [| split]; intros Hin; apply Ha; rewrite FRS1.
    - right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
    - right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
      rewrite (shad_add Fr 256) by (clear - F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. lia.
    - left. ul. }
  assert (ST3 : stk bsegs m3 lo spa) by exact (stk_wmono' m2 m3 _ _ ST2 WM3).
  assert (CP3 : agree_on CP m m3).
  { apply (agree_trans _ m m2 m3 CP2). eapply agree_sub; [exact AG3|]. intros x Hx. destruct (NF x Hx) as [N1 N2]. destruct Hx as (_ & Hx & _). ul. }

  assert (COK3 : call_ok RT Σ1 m3 (wz spa) lo).
  { unfold call_ok. rewrite EUS, SP1. split; [exact ST3|]. split; [exact LOW|]. split; [ul|]. split; [ul|]. clear - SPA2. Z.div_mod_to_equations. lia. }
  assert (ZC3 : zsh bsegs m3 (Fr + 32) 4 /\ zsh bsegs m3 (Fr + 96) 4).
  { unfold itA_sh0 in SH3.
    change ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
             C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
             C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))] ++ [CB 12 js2])
      with ([C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15))] ++ [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ++
            [C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14)); C1 (Z_to_bv 8 (-14))] ++ [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ++
            ([C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))] ++ [CB 12 js2])) in SH3.
    pose proof SH3 as SH3'.
    apply rw_cells_app in SH3' as (_ & SH3'). apply rw_cells_app in SH3' as (Z1 & SH3'). apply rw_cells_app in SH3' as (_ & SH3'). apply rw_cells_app in SH3' as (Z2 & _).
    cbn [cells_size csize Nat.add] in Z1, Z2.
    split; [eapply (zsh_of_cells4 m3 (Fr + 32)); [| exact Z1]; rewrite SH4; lia| eapply (zsh_of_cells4 m3 (Fr + 96)); [| exact Z2]; rewrite SH12; lia]. }
  destruct ZC3 as [ZC3 ZO3].
  eapply (cps_realizes bsegs _ _ T cf3).
  { apply (MSET Σ1 PMc (wz 0xa7d94) (wz spa) gp (wz TP_A) w0 w1 w2 (wz usp) (wz spa) (wz (Fr + 32)) (wz 0) (wz 32) e3 e4 e5 e6 e7
             (wz Fr) (wz (il_As L + (if dsel then 140 else 136))) (wz SHB) (wz (il_As L + 808)) (wz (il_As L + 168 + 2 * lofs)) (wz (ity_code ty))
             (wz (Fr + 32)) (wz codes) (wz (shad Fr)) (wz Fr) w3 w4 w5 w6 F2 fc m3 (Fr + 32) 32 z8 lo FDO MST
             eq_refl eq_refl eq_refl); [ul| lia| | exact ART3| exact MI3| exact COK3].
    split; [intros _; split|split].
    - change 32 with (8 * Z.of_nat 4) at 2. apply acc_of_zero_bytes; [clear - F64; Z.div_mod_to_equations; lia| lia| exact ZC3].
    - right; left. exists Fr, 2%nat. split; [exact INF| change (fs_size 2) with 256; lia].
    - intros i Hi. rewrite FRS1. right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia].
    - apply (wr_at_wmono' m2 m3 _ _ (wr_at_sub m2 Fr 248 (Fr + 32) 32 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) WM3). }
  { exact Hc3'. }
  clear Hc3'. intros cf4 Hc4. unfold icpt_post in Hc4.
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms4 & (m4 & RS4 & (ART4 & MI4 & WM4 & ST4) & PRES4 & ZB4) & Hc4'). clear Hc4.
  rewrite EUS in ST4, PRES4. rewrite FRS1, LV1 in PRES4.
  destruct RS4 as (u0 & u1 & u2 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & u3 & u4 & u5 & u6 & F4 & ->).
  replace (ret_pc (wz 0xa7d94)) with (wz PC_IT_CNT0) in Hc4' by (symmetry; unfold PC_IT_CNT0; apply ret_pc_even; [lia| reflexivity]).
  change (Z.to_nat 32) with 32%nat in ZB4.

  assert (PRx : forall x, aclient (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa x -> ~ (Fr + 32 <= x < Fr + 32 + 32) -> 0 <= x < 2 ^ 64 -> m4 (wa x) = m3 (wa x)).
  { intros x H1 H2 H3. apply PRES4; rewrite wa_unsigned by lia; [exact H1| exact H2]. }
  assert (AG4 : forall (P : Z -> Prop), (forall y, P y -> aclient (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa y /\ ~ (Fr + 32 <= y < Fr + 32 + 32)) -> agree_on P m3 m4).
  { intros P H. exact (agree_of_pres_ex _ _ _ _ _ _ _ _ PRES4 H). }
  assert (INFR : forall y, Fr <= y < Fr + 248 -> aclient (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa y).
  { intros y Hy. right; right; right; left. exists Fr, 2%nat. split; [left; reflexivity| change (fs_size 2) with 256; lia]. }
  assert (INFS : forall y, shad Fr <= y < shad Fr + 32 -> aclient (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa y).
  { intros y Hy. right; right; right; right. exists Fr, 2%nat. split; [left; reflexivity|]. change (fs_size 2) with 256.
    rewrite (shad_add Fr 256) by (clear - F64; Z.div_mod_to_equations; lia). change (256 / 8) with 32. lia. }
  assert (SEPH : Fr + 256 <= shad Fr \/ shad Fr + 32 <= Fr) by (unfold shad, SHB; clear - FPL F0; Z.div_mod_to_equations; lia).
  assert (CP4 : agree_on CP m m4).
  { apply (agree_trans _ m m3 m4 CP3). apply AG4. intros y Hy. destruct (NF y Hy) as [N1 N2]. destruct Hy as (Hy & Hy2 & _).
    split; [apply (aclient_mono _ _ _ _ _ _ _ Hy); [auto| intros e He; right; exact He| ul]| lia]. }
  assert (LOC4 : rw_cells bsegs m4 (spa + 16) (loc_junk (mkITX L s ty dsel lofs codes lo m1 usp spa 0 gp (wz TP_A) F fc) j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112)).
  { apply (rw_cells_agree_nw bsegs m3 m4); [apply (rw_cells_agree_nw bsegs m2 m3 _ _ LOC2); eapply agree_sub; [exact AG3|]| apply AG4];
      intros y Hy; unfold loc_junk, it_loc in Hy; cbn [cells_size csize Nat.add] in Hy; [ul| split; [left; ul| ul]]. }
  assert (BLK4 : agree_on (in_iblocks L s) m2 m4).
  { apply (agree_trans _ m2 m3 m4).
    - eapply agree_sub; [exact AG3|]. intros y Hy. pose proof (BLKlo y Hy).
      destruct (in_ichunks L s y Hy) as (p & n & Hin & Hp). pose proof (LV _ Hin) as Hin'. destruct (FRA p n Hin'). all: destruct (FSA p n Hin'); ul.
    - apply AG4. intros y Hy. pose proof (BLKlo y Hy). destruct (in_ichunks L s y Hy) as (p & n & Hin & Hp). pose proof (LV _ Hin) as Hin'.
      split; [right; right; left; exists p, n; split; [exact Hin'| lia]| destruct (FRA p n Hin'); lia]. }
  assert (IST4 : IST haII bsegs m4 L s).
  { apply (IST_agree haII bsegs m2 m4 L s IST2). exact (iag_blocks_of_pw haII (in_iblocks L s) m2 m4 L s LAY BLK4 (fun x H => H)). }
  assert (WF4 : wr_at bsegs m4 Fr 248) by exact (wr_at_wmono' m3 m4 _ _ (wr_at_wmono' m2 m3 _ _ WF2 WM3) WM4).
  destruct (wr_at_rw_CB m4 (Fr + 98) 30 (wr_at_sub m4 Fr 248 (Fr + 98) 30 WF4 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jo & OFJ).
  pose proof (rw_cells_split_CB bsegs m4 (Fr + 98) [] 30 jo [] [2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2; 2]%nat OFJ eq_refl) as OFJ'. cbn [app mk_CB_cells] in OFJ'. clear OFJ.
  lazymatch type of OFJ' with rw_cells _ _ _ [CB 2 ?o1; CB 2 ?o2; CB 2 ?o3; CB 2 ?o4; CB 2 ?o5; CB 2 ?o6; CB 2 ?o7; CB 2 ?o8; CB 2 ?o9; CB 2 ?o10; CB 2 ?o11; CB 2 ?o12; CB 2 ?o13; CB 2 ?o14; CB 2 ?o15] =>
    set (Q1 := o1) in OFJ'; set (Q2 := o2) in OFJ'; set (Q3 := o3) in OFJ'; set (Q4 := o4) in OFJ'; set (Q5 := o5) in OFJ'; set (Q6 := o6) in OFJ'; set (Q7 := o7) in OFJ';
    set (Q8 := o8) in OFJ'; set (Q9 := o9) in OFJ'; set (Q10 := o10) in OFJ'; set (Q11 := o11) in OFJ'; set (Q12 := o12) in OFJ'; set (Q13 := o13) in OFJ'; set (Q14 := o14) in OFJ'; set (Q15 := o15) in OFJ' end.
  assert (ZC4 : zsh bsegs m4 (Fr + 32) 4).
  { apply (zsh_agree bsegs m3 m4 _ _ ZC3). intros a Ha. rewrite SH4 in Ha. apply PRx; [apply INFS; lia| lia| ul]. }
  assert (ZO4 : zsh bsegs m4 (Fr + 96) 4).
  { apply (zsh_agree bsegs m3 m4 _ _ ZO3). intros a Ha. rewrite SH12 in Ha. apply PRx; [apply INFS; lia| lia| ul]. }
  set (X := mkITX L s ty dsel lofs codes lo m4 usp spa Fr gp (wz TP_A) F4 fc).
  assert (XO : itx_okA X).
  { subst X. constructor; cbn [tx_spa tx_lo tx_Fr tx_L tx_s tx_lofs tx_codes].
    - ul.
    - ul.
    - ul.
    - ul.
    - intros NE. split; [exact (AwLO NE)|]. exact (FRA _ _ (ienvA_win RT _ _ _ _ _ _ ENV NE)).
    - split; [unfold SHB; lia|]. split; [unfold shad, SHB; clear - FUT F0; unfold USTACK_TOP in FUT; Z.div_mod_to_equations; lia|]. split; [exact SH4| exact SH12].
    - exact (FRA _ _ INAs).
    - exact SEPH.
    - exact (FSA _ _ INAs).
    - lia.
    - exact (ist_arrs _ _ _ _ _ IST0).
    - exact LAY. }
  assert (WCX : wclient (tx_W X) (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { subst X. unfold wclient, tx_W. cbn [tx_spa tx_Fr tx_L]. rewrite LV1, FRS1. intros lo' hi' x Hin Hx.
    destruct Hin as [E|[E|[E|[E|[]]]]]; inversion E; subst lo' hi'.
    - left. ul.
    - apply (aclient_mono (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa); [apply INFR; lia| auto| auto| ul].
    - apply (aclient_mono (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa); [apply INFR; lia| auto| auto| ul].
    - right; right; left. exists (il_As L), 7176. split; [exact INAs| lia]. }
  assert (WC1X : wclient (tx_W1 X) (rt_live RT Σ1) (rt_frames RT Σ1) lo).
  { subst X. unfold wclient, tx_W1. cbn [tx_spa tx_Fr tx_L]. rewrite LV1, FRS1. intros lo' hi' x Hin Hx.
    destruct Hin as [E|[E|[E|[E|[]]]]]; inversion E; subst lo' hi'.
    - left. ul.
    - apply (aclient_mono (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa); [apply INFR; lia| auto| auto| ul].
    - apply (aclient_mono (rt_live RT Σ) ((Fr, 2%nat) :: rt_frames RT Σ) spa); [apply INFR; lia| auto| auto| ul].
    - right; right; left. exists (il_As L), 7176. split; [exact INAs| lia]. }
  assert (XR : itx_rtA RT Σ1 X).
  { constructor; subst X; cbn [tx_m0 tx_lo tx_L].
    - exact ART4.
    - rewrite SP1. exact LOW.
    - rewrite LV1. exact INAs.
    - exact WC1X.
    - exact WCX. }
  assert (CM : ITCM X (loc_junk X j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112) (ofs_junk Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15)
                 (itm_count_k (tx_lens X) (tx_lofs X) 0) (is_work (tx_s X)) (is_codes (tx_s X)) (tx_m0 X)).
  { subst X. split; cbn [tx_spa tx_Fr tx_L tx_s tx_m0 tx_lens tx_lofs].
    - exact LOC4.
    - exact OFJ'.
    - rewrite cnt0_bytes. split; [exact ZB4|]. cbn [length repeat Z.of_nat Pos.of_succ_nat Pos.succ].
      exact (wr_at_sub m4 Fr 248 (Fr + 32) 32 WF4 ltac:(lia) ltac:(lia) ltac:(lia)).
    - exact (ist_work _ _ _ _ _ IST4).
    - exact (ist_codes _ _ _ _ _ IST4).
    - exact (ist_lens _ _ _ _ _ IST4).
    - exact ZC4.
    - exact ZO4.
    - exact MI4.
    - apply munch_refl.
    - apply wmono_refl. }
  pose proof (itab_body RT AF Σ1 X j16 j24 j32 j40 j48 j56 j64 j72 j80 j88 j96 j104 j112 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 Q14 Q15
                (wz 0xa7d94) u0 u1 u2 (wz (Fr + 32)) v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 CM XO XR IST4 Rnext Rbits SAFE SAFE29 ATY0 L15) as W.
  unfold body_regs, mx_regs in W. subst X. cbn [tx_spa tx_gp tx_tp tx_usp tx_bitsA tx_Fr tx_L tx_dsel tx_lensA tx_lofs tx_ty tx_codes tx_F tx_fc tx_m0] in W.
  to_cps RT AF W cf4 Hc4' Σ1 MST. intros cf5 Hc5.
  set (X := mkITX L s ty dsel lofs codes lo m4 usp spa Fr gp (wz TP_A) F4 fc) in *.
  destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms5 & (y1 & y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y19 & y20 & y21 & y22 & y23 & y24 & y25 & y28 & y29 & y30 & y31
                                               & m5 & ret & s' & -> & ER & IST5 & MI5 & MU5 & WM5) & Hc5'). clear Hc5.
  subst X. cbn [tx_spa tx_gp tx_tp tx_usp tx_Fr tx_F tx_fc tx_m0 tx_ty tx_dsel tx_lofs tx_codes tx_s tx_L] in ER, IST5, MU5, WM5, Hc5'.
  unfold tx_W in MU5. cbn [tx_spa tx_Fr tx_L] in MU5.
  assert (ART5 : ART RT Σ1 m5).
  { apply (ART_of_munch RT AF Σ1 m4 m5 (tx_W (mkITX L s ty dsel lofs codes lo m4 usp spa Fr gp (wz TP_A) F4 fc)) lo ART4); [rewrite SP1; exact LOW| exact MU5| exact WM5| exact WCX]. }
  assert (CP5 : agree_on CP m m5).
  { apply (agree_trans _ m m4 m5 CP4). apply (agree_of_munch _ _ _ _ MU5). intros x Hx. destruct (NF x Hx) as [N1 N2]. destruct Hx as (_ & Hx2 & Hx3).
    cbn [outside]. repeat split; try exact I; ul. }

  assert (SH5 : rw_cells bsegs m5 (shad Fr) (itA_sh0 ++ [CB 12 js2])).
  { apply (rw_cells_agree_nw bsegs m4 m5); [apply (rw_cells_agree_nw bsegs m3 m4 _ _ SH3); apply AG4| apply (agree_of_munch _ _ _ _ MU5)];
      intros y Hy; unfold itA_sh0 in Hy; cbn [cells_size csize Nat.add app] in Hy.
    - split; [apply INFS; lia| lia].
    - cbn [outside]. destruct (FSA _ _ INAs). all: repeat split; try exact I; ul. }
  assert (HDR5 : rw_cells bsegs m5 Fr [C8 h0]).
  { apply (rw_cells_app m3 Fr [C8 h0] [C8 h1; C8 h2]) in HDR3 as [HDR3 _].
    apply (rw_cells_agree_nw bsegs m4 m5); [apply (rw_cells_agree_nw bsegs m3 m4 _ _ HDR3); apply AG4| apply (agree_of_munch _ _ _ _ MU5)];
      intros y Hy; cbn [cells_size csize Nat.add app] in Hy.
    - split; [apply INFR; lia| lia].
    - cbn [outside]. destruct (FRA _ _ INAs). all: repeat split; try exact I; ul. }
  pose proof (itE_1a usp spa Fr gp (wz TP_A) ltac:(ul) F64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) js2 h0
                y1 y5 y6 y7 (wz ret) y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F4 fc m5 SH5 HDR5 MI5) as W.
  unfold ITE, PC_IT_EPI in *.
  to_cps RT AF W cf5 Hc5' Σ1 MST. intros cf6 Hc6.
  destruct (ASTA_unpack RT Σ1 _ _ cf6 Hc6) as (ms6 & (m6 & x11' & -> & MU6 & WM6 & MI6 & SHF6) & Hc6'). clear Hc6.
  assert (ART6 : ART RT Σ1 m6).
  { apply (af_frame RT AF Σ1 m5 m6 spa ART5); [rewrite SP1; ul| | exact WM6]. intros a Ha. apply MU6. cbn [outside]. rewrite FRS1, LV1 in Ha.
    split; [| split; [| exact I]]; intros Hin; apply Ha; [apply INFS; lia| apply INFR; lia]. }
  assert (CP6 : agree_on CP m m6).
  { apply (agree_trans _ m m5 m6 CP5). apply (agree_of_munch _ _ _ _ MU6). intros x Hx. destruct (NF x Hx) as [N1 N2]. cbn [outside]. repeat split; try exact I; lia. }

  destruct (af_frame_release RT AF Σ1 m6 Fr 2%nat (rt_frames RT Σ) ART6 FRS1) as (Σ2 & fl & FLC & FLN & FL0 & FLB & FLP & REL).
  change (fs_size 2) with 256 in FLP. replace (Fr + 256 - 8) with (Fr + 248) in FLP by lia. rewrite LV1, FRS1 in FLN. rewrite SP1 in FLB.
  assert (FLlo : fl < lo) by ul.
  pose proof (itE_1b usp spa Fr gp (wz TP_A) ltac:(ul) F64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) fl (Z_to_bv 8 1)
                y1 y5 y6 y7 (wz ret) x11' y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 F4 fc m6 ltac:(ul) FLP FLC MI6) as W2.
  unfold ITE in W2.
  to_cps RT AF W2 cf6 Hc6' Σ1 MST. intros cf7 Hc7.
  destruct (ASTA_unpack RT Σ1 _ _ cf7 Hc7) as (ms7 & (m7 & -> & MU7 & WM7 & MI7 & FLC7) & Hc7'). clear Hc7.
  destruct (REL m7 MU7 WM7 FLC7) as (ART7 & FRS7 & LV7 & SP7 & VS7 & CR7 & AL7 & ARTM7).

  assert (CP7 : agree_on CP m m7).
  { apply (agree_trans _ m m6 m7 CP6). apply (agree_of_munch _ _ _ _ MU7). intros x Hx. cbn [outside]. split; [| exact I].
    destruct (Z.eq_dec x fl) as [->|NE]; [| lia]. exfalso. destruct Hx as (Hx & Hx2 & _).
    destruct Hx as [H|[H|[H|[H|H]]]]; [ul| apply FLN..].
    - right; left. exact H.
    - right; right; left. exact H.
    - right; right; right; left. destruct H as (f & k & Hin & Hf). exists f, k. split; [right; exact Hin| exact Hf].
    - right; right; right; right. destruct H as (f & k & Hin & Hf). exists f, k. split; [right; exact Hin| exact Hf]. }

  set (SURV := fun x => (spa <= x < spa + 16 \/ spa + 128 <= x < usp)).   (* [B14]             the junk prefix is slots 0 / 8 at 1.4 *)
  assert (AGS : agree_on SURV m3 m7).
  { apply (agree_trans _ m3 m4 m7); [apply AG4; intros y Hy; split; [left; subst SURV; cbv beta in Hy; ul| subst SURV; cbv beta in Hy; ul]|].
    apply (agree_trans _ m4 m5 m7); [apply (agree_of_munch _ _ _ _ MU5); intros y Hy; subst SURV; cbv beta in Hy; cbn [outside]; repeat split; try exact I; ul|].
    apply (agree_trans _ m5 m6 m7); [apply (agree_of_munch _ _ _ _ MU6); intros y Hy; subst SURV; cbv beta in Hy; cbn [outside]; repeat split; try exact I; ul|].
    apply (agree_of_munch _ _ _ _ MU7). intros y Hy; subst SURV; cbv beta in Hy; cbn [outside]; repeat split; try exact I; ul. }
  assert (SAV7 : rw_cells bsegs m7 (usp + -104) (itA_saved s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra)).
  { apply (rw_cells_agree_nw bsegs m3 m7); [apply (rw_cells_agree_nw bsegs m2 m3 _ _ SAV2); eapply agree_sub; [exact AG3|]| eapply agree_sub; [exact AGS|]];
      intros y Hy; unfold itA_saved in Hy; cbn [cells_size csize Nat.add] in Hy; [ul| subst SURV; cbv beta; ul]. }
  pose proof (itE_2 usp spa Fr gp (wz TP_A) ltac:(ul) F64 FPL ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul)
                y1 y5 y6 y7 (wz ret) (wz fl) y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra F4 fc m7 SAV7 MI7) as W3.
  unfold ITE in W3.
  to_cps RT AF W3 cf7 Hc7' Σ1 MST. intros cf8 Hc8. apply Hk. clear Hk.

  assert (STK7 : stk bsegs m7 lo usp).
  { assert (ST7 : stk bsegs m7 lo spa).
    { apply (stk_agree_nw bsegs m4 m7 _ _ ST4).
      apply (agree_trans _ m4 m5 m7); [apply (agree_of_munch _ _ _ _ MU5); intros y Hy; cbn [outside]; repeat split; try exact I; ul|].
      apply (agree_trans _ m5 m6 m7); [apply (agree_of_munch _ _ _ _ MU6); intros y Hy; cbn [outside]; repeat split; try exact I; ul|].
      apply (agree_of_munch _ _ _ _ MU7). intros y Hy; cbn [outside]; repeat split; try exact I; ul. }
    assert (J0 : rw_cells bsegs m7 spa [CB 8 j0; CB 8 j8]).
    { apply (rw_cells_agree_nw bsegs m3 m7); [apply (rw_cells_agree_nw bsegs m2 m3 _ _ FRj0); eapply agree_sub; [exact AG3|]| eapply agree_sub; [exact AGS|]];
        intros y Hy; cbn [cells_size csize Nat.add] in Hy; [ul| subst SURV; cbv beta; ul]. }
    assert (WL7 : wr_at bsegs m7 (spa + 16) 112).
    { pose proof (proj2 LOC2) as WL. unfold loc_junk, it_loc in WL. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in WL.
      exact (wr_at_wmono' m6 m7 _ _ (wr_at_wmono' m5 m6 _ _ (wr_at_wmono' m4 m5 _ _ (wr_at_wmono' m3 m4 _ _ (wr_at_wmono' m2 m3 _ _ WL WM3) WM4) WM5) WM6) WM7). }
    destruct (wr_at_rw_CB m7 (spa + 16) 112 WL7 ltac:(lia)) as (jj & LOC7). change (Z.to_nat 112) with 112%nat in LOC7.
    assert (F96 : rw_cells bsegs m7 (spa + 128) [CB 8 j128; CB 8 j136]).
    { apply (rw_cells_agree_nw bsegs m3 m7); [apply (rw_cells_agree_nw bsegs m2 m3 _ _ FR96); eapply agree_sub; [exact AG3|]| eapply agree_sub; [exact AGS|]];
        intros y Hy; cbn [cells_size csize Nat.add] in Hy; [ul| subst SURV; cbv beta; ul]. }
    assert (F112 : rw_cells bsegs m7 (spa + 144) [C8 (wz Fr)]).
    { apply (rw_cells_agree_nw bsegs m3 m7 _ _ SL3). eapply agree_sub; [exact AGS|]. intros y Hy; cbn [cells_size csize Nat.add] in Hy. subst SURV; cbv beta; ul. }
    assert (PAD7 : rw_cells bsegs m7 (spa + 152) pad).
    { apply (rw_cells_agree_nw bsegs m3 m7); [apply (rw_cells_agree_nw bsegs m2 m3 _ _ PAD2); eapply agree_sub; [exact AG3|]| eapply agree_sub; [exact AGS|]];
        intros y Hy; rewrite SZP in Hy; [ul| subst SURV; cbv beta; ul]. }
    pose proof (stk_release bsegs m7 lo spa _ ST7 J0 ltac:(ul)) as K1. cbn [cells_size csize Nat.add] in K1. replace (spa + Z.of_nat 16) with (spa + 16) in K1 by lia.
    pose proof (stk_release bsegs m7 lo _ _ K1 LOC7 ltac:(ul)) as K2. cbn [cells_size csize Nat.add] in K2. replace (spa + 16 + Z.of_nat 112) with (spa + 128) in K2 by lia.
    pose proof (stk_release bsegs m7 lo _ _ K2 F96 ltac:(ul)) as K3. cbn [cells_size csize Nat.add] in K3. replace (spa + 128 + Z.of_nat 16) with (spa + 144) in K3 by lia.
    pose proof (stk_release bsegs m7 lo _ _ K3 F112 ltac:(ul)) as K4. cbn [cells_size csize Nat.add] in K4. replace (spa + 144 + Z.of_nat 8) with (spa + 152) in K4 by lia.
    pose proof (stk_release bsegs m7 lo _ _ K4 PAD7 ltac:(ul)) as K5. rewrite SZP in K5. replace (spa + 152 + (usp + -104 - (spa + 152))) with (usp + -104) in K5 by lia.
    pose proof (stk_release bsegs m7 lo _ _ K5 SAV7 ltac:(ul)) as K6. unfold itA_saved in K6. cbn [cells_size csize Nat.add] in K6.
    replace (usp + -104 + Z.of_nat 104) with usp in K6 by lia. exact K6. }

  assert (IST7 : IST haII bsegs m7 L (snd (it_result ty dsel lofs codes s))).
  { rewrite ER. cbn [snd]. apply (IST_agree haII bsegs m5 m7 L s' IST5).
    pose proof (ist_lay _ _ _ _ _ IST5) as LAY5.
    assert (EWB : is_window_blk s' = is_window_blk s).
    { pose proof (it_result_eq (mkITX L s ty dsel lofs codes lo m4 usp spa Fr gp (wz TP_A) F4 fc)) as EQ. cbn [tx_ty tx_dsel tx_lofs tx_codes tx_s] in EQ.
      destruct (tx_call (mkITX L s ty dsel lofs codes lo m4 usp spa Fr gp (wz TP_A) F4 fc)) as [[[[r1 r2] r3] r4] r5] eqn:EC.
      rewrite (EQ _ _ _ _ _ eq_refl) in ER. inversion ER. unfold it_res_state, W5N.P.Z_infl_iface.it_bits_set. destruct dsel; reflexivity. }
    assert (EWBb : is_wbits s' = is_wbits s).   (* [N4a] the window's size is kept too *)
    { pose proof (it_result_eq (mkITX L s ty dsel lofs codes lo m4 usp spa Fr gp (wz TP_A) F4 fc)) as EQ. cbn [tx_ty tx_dsel tx_lofs tx_codes tx_s] in EQ.
      destruct (tx_call (mkITX L s ty dsel lofs codes lo m4 usp spa Fr gp (wz TP_A) F4 fc)) as [[[[r1 r2] r3] r4] r5] eqn:EC.
      rewrite (EQ _ _ _ _ _ eq_refl) in ER. inversion ER. unfold it_res_state, P.Z_infl_iface.it_bits_set. destruct dsel; reflexivity. }
    apply (iag_blocks_of_pw haII (in_iblocks L s) m5 m7 L s' LAY5).
    - apply (agree_trans _ m5 m6 m7).
      + apply (agree_of_munch _ _ _ _ MU6). intros y Hy. pose proof (BLKlo y Hy). destruct (in_ichunks L s y Hy) as (p & n & Hin & Hp). pose proof (LV _ Hin) as Hin'.
        cbn [outside]. destruct (FRA p n Hin'); destruct (FSA p n Hin'); repeat split; try exact I; ul.
      + apply (agree_of_munch _ _ _ _ MU7). intros y Hy. cbn [outside]. split; [| exact I].
        destruct (Z.eq_dec y fl) as [->|NE]; [| lia]. exfalso. apply FLN. right; right; left.
        destruct (in_ichunks L s fl Hy) as (p & n & Hin & Hp). exists p, n. split; [apply LV; exact Hin| lia].
    - intros x Hx. unfold in_iblocks, iwsz in *. rewrite EWB, EWBb in Hx. exact Hx. }   (* [N4a] *)
  exists Σ2. split.
  - eapply ASTA_conseq; [exact (ASTA_switch RT Σ1 Σ2 _ _ cf8 Hc8 AL7 ARTM7)|]. intros ms RS. exists (wz ret), m7. rewrite ESP. rewrite (unsigned_lit usp) by ul. split; [exact RS|].
    split; [| split].
    + split; [exact ART7|]. split; [exact MI7|]. split; [| exact STK7].
      exact (wmono_trans bsegs m m6 m7 (wmono_trans bsegs m m5 m6 (wmono_trans bsegs m m4 m5 (wmono_trans bsegs m m3 m4 (wmono_trans bsegs m m2 m3 (wmono_trans bsegs m m1 m2 WM1 WM2) WM3) WM4) WM5) WM6) WM7).
    + intros a Ha Ho. apply CP7. unfold itab_W in Ho. cbn [outside] in Ho. subst CP. cbv beta. split; [exact Ha|]. split; [lia| lia].
    + split; [| exact IST7]. rewrite ER. cbn [fst]. symmetry. apply Z_to_bv_mod64.
  - unfold za_same. rewrite LV7, FRS7, SP7, CR7, LV1, SP1, CR1. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [clear - VS1 VS7; congruence| split; [unfold ZA_ITAB_COST; lia| exact (fun mo H => ARTM7 mo (SMA mo H))]].
Qed.
End ITAB.
