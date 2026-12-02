(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_defl_pend.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 145 of its 185 lines of code are new or changed and 156 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/A/Zg_defl_pendA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_slow_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_defl_iface Z_defl_path.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate SendModel FillWinModel DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned RT_iface D_defs D_kit D_libiface D_clx L_libA I_lift X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZA_kit Z_dimgA ZG_dkit ZA_env Z_trees_iface Z_defl_iface Z_defl_kitA Zg_defl_kitA.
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

Ltac closed_br := let K := fresh "K" in if_cases K; try (exfalso; revert K; vm_compute; intros K; discriminate K); clear K.
Local Ltac lbr := match goal with |- context [if ?c then _ else _] => let K := fresh "K" in destruct c eqn:K; [ try (exfalso; vm_compute in K; discriminate K) | try (exfalso; vm_compute in K; discriminate K) ] end; cbv iota.
Ltac join_x9 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode (TNode ?A ?x1 (TNode (TNode ?B (Some _) ?C) ?x5 ?D)) None ?E) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut asegs (fun ms' => ms' = MS (TNode (TNode A x1 (TNode (TNode B (Some v) C) x5 D)) None E) F (wz pcj) fc None m rom))
  end.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1 RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_flushpend Z_slow_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Zg_defl_armsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition pendM_stG (L : dlay) (r : sregs) (X1 : deflate_state) (flen : Z) (F : bvmap 5 word) (fc : fcsr0)
    (y5 y6 y7 y8 y14 y15 y16 y17 y23 y28 y29 y30 y31 : word) (m : word -> option byte) : machine_state :=
  MS (mkR (Z_to_bv 64 0x8e8cc) (Z_to_bv 64 (bv_unsigned (r_sp r) + -336)) (r_gp r) (r_tp r) y5 y6 y7 y8 (Z_to_bv 64 flen)
          (Z_to_bv 64 (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X1))))) (Z_to_bv 64 (dl_Ab L + ds_pending_out X1)) (Z_to_bv 64 flen) (Z_to_bv 64 (dl_S L))
          y14 y15 y16 y17 (Z_to_bv 64 SHB) (Z_to_bv 64 (dl_As L + 32)) (Z_to_bv 64 (gsh (dl_As L + 32))) (Z_to_bv 64 (dl_As L + 76)) (Z_to_bv 64 (gsh (dl_As L + 40))) y23
          (Z_to_bv 64 (dl_S L + 24)) (Z_to_bv 64 (dl_As L + 40)) (Z_to_bv 64 (dl_S L + 32)) (Z_to_bv 64 (dl_As L)) y28 y29 y30 y31)
     F (Z_to_bv 64 e_asan_memcpy) fc None m (seg_rom asegs).

Ltac join_x20 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?OD None (TNode (TNode ?A ?x4 (TNode (TNode ?E (Some _) ?E') ?x12 ?B)) ?x2 ?C)) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut asegs (fun ms' => ms' = MS (TNode OD None (TNode (TNode A x4 (TNode (TNode E (Some v) E') x12 B)) x2 C)) F (Z_to_bv 64 pcj) fc None m rom))
  end.

Section PENDG.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Variables (Σ0 : rts RT) (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem).
Hypothesis CTX : defl_ctxG RT Σ0 L flush inp rest0 lo r me.
Let DI := DINVA RT Σ0 L rest0 lo r me.

Definition DKMG (Σ : rts RT) (c : Z) (Q : machine_state -> Prop) (X1 : deflate_state) (flen : Z) : Prop :=
  forall (F : bvmap 5 word) (fc : fcsr0) (y5 y6 y7 y8 y14 y15 y16 y17 y28 y29 y30 y31 : word) (j0 j120 j128 j192 j200 j208 : list byte) (m1 : mem),
    DI Σ c X1 (spP L flush j0 j120 j128 j192 j200 j208) m1 ->
    evt asegs Q (pendM_stG L r X1 flen F fc y5 y6 y7 y8 y14 y15 y16 y17 (wz (dl_S L + 56)) y28 y29 y30 y31 m1).

Lemma defl_pendG : forall Σ c (Q : machine_state -> Prop) (d : deflate_state),
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 65536 -> ds_lit_bufsize d = 16384 ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_ok (set_last_flush d flush)) ->

  (cs_avail_out (ds_strm d) = 0 -> DKE RT Σ0 L rest0 lo r me Σ c Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKE RT Σ0 L rest0 lo r me Σ c Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKB RT Σ0 L flush rest0 lo r me Σ c Q (set_last_flush d flush)) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_len (tr_flush_bits (set_last_flush d flush)) = 0 ->
   DKB RT Σ0 L flush rest0 lo r me Σ c Q (flush_pending (set_last_flush d flush))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> 0 < fp_len (tr_flush_bits (set_last_flush d flush)) ->
   DKMG Σ c Q (tr_flush_bits (set_last_flush d flush)) (fp_len (tr_flush_bits (set_last_flush d flush)))) ->
  DK1 RT Σ0 L flush rest0 lo r me Σ c Q d.
Proof using AF CTX TRFB.
  intros Σ c Q d RAO RAI RLF RP LBS FPOK KBUF KRK KB0 K0 KM.
  unfold DK1. intros F fc. intros until j224. intros m DI0.
  pose proof (ctx_geomG RT Σ0 L flush inp rest0 lo r me CTX) as (LO & SPH & LOS & LAY & BEL & IO).
  pose proof CTX as [_ SP16 _ _ _ _ _ DIN LOW SP0 LV FRM FRS INC OUC HFL CR TP]. unfold Z_NO_FLUSH, Z_FINISH, Z_BLOCK in HFL.
  pose proof DI0 as (DR & DOUT & ROOM & FR & ENV & PR & WM0 & ZSM).
  destruct ENV as [HA MI STK LOWf TOPf ALf SP0f LVf FRMf ZSH FRSf LB].
  pose proof (dlayA_ranges haI L LAY) as (Rs & Rw & Rp & Rh & Rb & RS). pose proof BEL as BEL'. below_openA BEL'. pose proof IO as IO'. io_openA IO'.
  unfold zlength in *. cbn [di_top haI] in RS. unfold ZA_SEGTOP in RS.
  set (sp := bv_unsigned (r_sp r)) in *.
  assert (EU352 : bv_unsigned (wz (sp + -336)) = sp + -336) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (dl_S L)) = dl_S L) by (apply unsigned_lit; lia). assert (EUA : bv_unsigned (wz (dl_As L)) = dl_As L) by (apply unsigned_lit; lia).
  pose proof (shad_range (dl_S L) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (la_Ss _ _ LAY) as SEPSs. pose proof (la_zS _ _ LAY) as SEPzS. pose proof (la_zs _ _ LAY) as SEPzs. pose proof (la_zb _ _ LAY) as SEPzb.
  pose proof (la_sb _ _ LAY) as SEPsb. pose proof (la_Sb _ _ LAY) as SEPSb. unfold apart, sh_apart in SEPSs, SEPzS, SEPzs, SEPzb, SEPsb, SEPSb.
  assert (INs : In (dl_As L, 5968) (rt_live RT Σ)) by (apply LVf; do 4 right; left; reflexivity).
  assert (INb : In (dl_Ab L, 65536) (rt_live RT Σ)) by (apply LVf; left; reflexivity).
  pose proof (munch_refl (deflA_W L rest0 lo r) m) as MU. unfold deflA_W, slow_W in MU. fold sp in MU. pose proof (wmono_refl asegs m) as WM.
  pose proof (dinvG_AM RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m DI0) as AM. unfold deflA_W, slow_W in AM. fold sp in AM.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 212)] m) as MUf1.
  pose proof (munch_refl [(lo, sp); (dl_As L, dl_As L + 5968); (dl_Ab L, dl_Ab L + 65536)] m) as MUf2.
  pose proof DR as [ZS ST]. open_zs ZS. cbn [msg_ptr di_zcalloc di_zcfree haI] in ZS. unfold ZA_ZCALLOC, ZA_ZCFREE in ZS.
  pose proof ST as ST0. open_DST ST. open_A GA. clear LAY0 || idtac.
  pose proof (unbox _ ROOM) as RM0.
  unfold spE, deflA_saved in FR. cbn [app] in FR. unfold ZA_DEFL_P1.
  zhide.
  zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  -
    eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q d 0x8e9b8); [left; split; reflexivity| exact DI0| reflexivity| exact (KBUF ltac:(lia))].
  - zs. zs. zstep. zs. zstep. zstep. zs. zstep. zstep. zstep. lbr. zs.
    zs. zs. name_mem mA.
    zstep. ck3. zstep. lbr. zstep.
    zs. zs. name_mem mB.
    tr_groupsA MUf1.
    remember (set_last_flush d flush) as s1 eqn:Es1.
    assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
    assert (ST1 : DST haI asegs mB L s1).
    { rewrite Es1. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY]. }
    assert (DOUT1 : dout asegs mB L rest0 (ds_strm s1)).
    { rewrite ESS. apply (dout_agree asegs m mB L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mB _ _ MUf1); [lia| lia| cbn [disjoint_from]; slia]. }
    zstep. if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    +
      assert (P0 : ds_pending d = 0) by lia.
      specialize (KRK ltac:(lia) P0). specialize (KB0 ltac:(lia) P0). clear K0 KM KBUF FPOK.
      assert (DI1 : DI Σ c s1 (spP L flush j0 j120 j128 j192 j200 j208) mB).
      { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m mB _ _ DI0 MU WM); [assumption| exact STK| assumption| | exact DOUT1| rewrite ESS; exact ROOM|].
        - split; [exists zp1, zp2, zp3, zresv; rewrite ESS; exact ZS| exact ST1].
        - unfold spP, deflA_saved. cbn [app]. exact FR. }
      zstep. zstep. if_cases KAI; zify_cond KAI; rewrite ?unsigned_lit in KAI by lia.
      *
        zstep. zstep. if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
        -- zstep. unfold DKB in KB0. specialize (KB0 ltac:(unfold rank_err, Z_FINISH; lia)). eapply KB0. exact DI1.
        -- assert (F05 : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 5) by lia.
           assert (HLF : ds_last_flush d = -2 \/ ds_last_flush d = -1 \/ ds_last_flush d = 0 \/ ds_last_flush d = 1 \/ ds_last_flush d = 2
                         \/ ds_last_flush d = 3 \/ ds_last_flush d = 4 \/ ds_last_flush d = 5) by lia.
           destruct F05 as [F0|[F0|[F0|[F0|F0]]]]; rewrite F0 in KB0, DI1, Es1, FR, KRK |- *; do 6 zstep;
             destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; do 5 zstep; zstep; if_cases KR.

           all: first [ exfalso; revert KR; vm_compute; intros KR; discriminate KR
                      | clear KR; zstep; unfold DKB in KB0; specialize (KB0 ltac:(unfold rank_err, RANK; rewrite E; cbn; lia)); eapply KB0; exact DI1
                      | clear KR; eapply (defl_buferrG RT AF Σ0 L flush inp rest0 lo r me CTX Σ c Q s1 0x8ede4); [right; left; split; reflexivity| exact DI1| reflexivity| apply KRK; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia] ].
      * zstep. unfold DKB in KB0. specialize (KB0 ltac:(unfold rank_err; lia)). eapply KB0. exact DI1.
    +
      assert (PN0 : ds_pending d <> 0) by lia.
      specialize (FPOK ltac:(lia) PN0). specialize (K0 ltac:(lia) PN0). specialize (KM ltac:(lia) PN0). clear KRK KB0 KBUF.
      destruct FPOK as [BI FPK]. rewrite Es1 in BI, FPK. change (ds_lit_bufsize (set_last_flush d flush)) with (ds_lit_bufsize d) in BI, FPK. rewrite LBS in BI, FPK.
      change (16384 * 4) with 65536 in BI, FPK. rewrite <- Es1 in BI, FPK. cbv zeta in FPK.
      pose proof (P.Z_slow_model.tr_flush_bits_strm' s1) as ES1.
      pose proof (flush_pending_eq s1) as EF. cbv zeta in EF.
      destruct FPK as (RP1 & RPB & RPO0 & RPO1 & RTO).
      remember (tr_flush_bits s1) as d1 eqn:Ed1. rewrite ESS in ES1.
      clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf1.
      zstep. zstep.
      call (TRFB Σ L s1 lo).
      1:{ exact ST1. } 1:{ assumption. } 1:{ apply (af_client_consts RT AF Σ). apply AM; assumption. } 1:{ apply AM; assumption. } 1:{ exact LOWf. } 1:{ exact LVf. }
      1:{ rewrite EU352. assumption. } 1:{ rewrite EU352. unfold ZA_TRFBITS_STACK. lia. } 1:{ rewrite EU352. unfold USTACK_TOP. lia. }
      1:{ exact BI. } 1:{ rewrite <- Ed1. exact RPB. } 1:{ reflexivity. }
      rewrite <- Ed1 in POST. rewrite EU352 in PC. name_mem mC.
      pose proof POST as ST2. open_DST POST. open_A GA.

      assert (DI2 : DI Σ c d1 (spP L flush j0 j120 j128 j192 j200 j208) mC).
      { apply (dinvG_silent RT Σ0 L flush inp rest0 lo r me AF CTX Σ c d _ m mC _ _ DI0 MU WM); [assumption| exact PC| assumption| | | |].
        - split; [exists zp1, zp2, zp3, zresv; rewrite ES1; exact ZS| exact ST2].
        - unfold dout. rewrite ES1. apply (dout_agree asegs m mC L rest0 _ DOUT RM0). apply (agree_iv_of_munch _ m mC _ _ MUf2); [lia| lia| cbn [disjoint_from]; slia].
        - rewrite ES1. exact ROOM.
        - unfold spP, deflA_saved. cbn [app]. exact FR. }
      zstep. zstep. lbr.
      zstep. zstep. rd_lo4 GA 40%nat. zs. zstep. lbr.
      zs. zstep. zstep. zstep.
      assert (EL : fp_len d1 = if cs_avail_out (ds_strm d) <? ds_pending d1 then cs_avail_out (ds_strm d) else ds_pending d1).
      { unfold fp_len. rewrite ES1, wrap32_id by lia. reflexivity. }
      remember (fp_len d1) as flen eqn:Eflen. clear Eflen.
      assert (FL : 0 <= flen /\ flen <= cs_avail_out (ds_strm d) /\ flen <= ds_pending d1) by (rewrite EL; destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
      join_x9 (wz flen) 0x8e890.
      { if_cases KJ9; zify_cond KJ9; rewrite ?unsigned_lit in KJ9 by lia.
        - assert (E : flen = ds_pending d1) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
          rewrite E. apply evt_done. reflexivity.
        - assert (E : flen = cs_avail_out (ds_strm d)) by (destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending d1)); lia).
          rewrite E. zstep. apply evt_done. reflexivity. }
      intros ms' ->. clear EL.
      zstep. if_cases KL0; zify_cond KL0; rewrite ?unsigned_lit in KL0 by lia.
      *
        assert (EX : flush_pending s1 = d1) by (rewrite EF; replace (flen =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
        zstep. zstep. if_cases KZ; zify_cond KZ; rewrite ?unsigned_lit in KZ by lia.
        -- zstep. specialize (K0 ltac:(lia)). rewrite EX in K0. unfold DKB in K0. eapply K0. exact DI2.
        -- rewrite ?bv_swrap32_id, ?unsigned_lit in KZ by lia; exfalso; lia.
      *
        zstep. zstep. zstep. lbr.
        zstep. ck3. zstep. lbr.
        zstep. zstep. zstep. zstep. rewrite ?Z.mod_small by lia.
        specialize (KM ltac:(lia)). unfold DKMG, pendM_stG in KM. rewrite ES1 in KM. eapply KM. exact DI2.
Qed.
End PENDG.
