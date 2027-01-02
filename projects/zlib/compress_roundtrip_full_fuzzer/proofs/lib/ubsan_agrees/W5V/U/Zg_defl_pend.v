(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                      md5                                  *)
(* w5u-carry (       ): U/Zg_defl_pend.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_arms OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_pend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5P.P.F_memcpy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel DeflateSafe RefDeflFastM.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import SendModel RefDeflFast1 ZIface DeflateState Trees DeflateLz DeflateBlk Deflate FillWinModel DeflateSafe RefDeflFastM.
                                                  
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation psegs := RtImage.rt_psegs.
(* kr_t_Zg_defl_pend: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac join_x18 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?Lt None (TNode ?A ?o2 (TNode (TNode (TNode TEmpty (Some _) TEmpty) ?o10 ?B) ?o6 ?C))) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut psegs (fun ms' => ms' = MS (TNode Lt None (TNode A o2 (TNode (TNode (TNode TEmpty (Some v) TEmpty) o10 B) o6 C))) F (wz pcj) fc None m rom))
  end.

Section PENDG.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma defl_pendg : forall (Q : machine_state -> Prop) (d : deflate_state)
    (y1 y5 y6 y7 y12 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  DINV L rest0 lo r me d m ->
  (flush = 0 \/ flush = 4 \/ flush = 5) ->
  0 <= cs_avail_out (ds_strm d) < 2^31 -> 0 <= cs_avail_in (ds_strm d) < 2^31 -> - 2 <= ds_last_flush d <= 5 ->
  0 <= ds_pending d <= 65536 -> ds_lit_bufsize d = 16384 -> 0 <= ds_status d < 1000 ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> fp_ok (set_last_flush d flush)) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> 0 <= ds_status (flush_pending (set_last_flush d flush)) < 1000) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> Box (length (cs_out_rev (ds_strm (flush_pending (set_last_flush d flush)))) <= length rest0)%nat) ->

  (cs_avail_out (ds_strm d) = 0 -> DKE L rest0 lo r F fc me Q (wz (-5)) (fst (err_return d Z_BUF_ERROR))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) = 0 ->
   DKL L flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d <> 0 -> cs_avail_out (ds_strm (flush_pending (set_last_flush d flush))) <> 0 ->
   DKB L flush rest0 lo r F fc me Q (flush_pending (set_last_flush d flush))) ->

  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> rank_err d flush ->
   DKE L rest0 lo r F fc me Q (wz (-5)) (fst (err_return (set_last_flush d flush) Z_BUF_ERROR))) ->
  (cs_avail_out (ds_strm d) <> 0 -> ds_pending d = 0 -> ~ rank_err d flush -> DKB L flush rest0 lo r F fc me Q (set_last_flush d flush)) ->
  evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) y12 (wz (ds_status d)) (wz (cs_avail_in (ds_strm d))) y15 y16 y17
                       (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate + 0xec)%Z)) fc None m (seg_rom usegs)).
Proof using HTFB CTX inp.
  intros until m. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI) HFL RAO RAI RLF RP LBS RSTA FPOK RST2 ROOMF KBUF KLF KB1 KRK KB0.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  pose proof DR as DR0.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA. lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold defl_frame in FR. unfold defl_W in MU.
  zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
  -
    eapply (defl_buferr L inp rest0 lo r F fc me CTX Q d (symaddr (Symbols.Ubsan.s_deflate + 0x128)%Z)); [left; reflexivity| |apply KBUF; lia].
    split; [exact DR0|]. split; [exact DOUT|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| exact MI].
  - pose proof (munch_refl [(dl_As L, dl_As L + 212)] m) as MUf. pose proof (wmono_refl usegs m) as WMf.
    zs. zs. zs. name_mem mA. zs. zs.
    tr_groups MUf WMf.
    remember (set_last_flush d flush) as s1 eqn:Es1.
    assert (ST1 : DST mA L s1).
    { rewrite Es1. constructor; [do 5 eexists; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1]. }
    assert (DOUT1 : dout mA L rest0 (ds_strm s1)).
    { rewrite Es1. dsred. apply (dout_munch _ m mA L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia. }
    if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
    +
      assert (P0 : ds_pending d = 0) by lia.
      specialize (KRK ltac:(lia) P0). specialize (KB0 ltac:(lia) P0). clear KLF KB1 KBUF FPOK ROOMF RST2.
      assert (DI1 : DINV L rest0 lo r me s1 mA).
      { split; [split; [rewrite Es1; dsred; do 4 eexists; exact ZS| exact ST1]|]. split; [exact DOUT1|]. split; [rewrite Es1; dsred; exact ROOM|].
        split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
      assert (C_C1C : forall (a12 y14 y15 y16 : word), ~ rank_err d flush ->
        evt usegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) (wz (dl_S L)) (wz (dl_S L)) (wz flush) a12 (wz (ds_status d)) y14 y15 y16 y17
                       (wz flush) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_DISP) fc None mA (seg_rom usegs))).
      { intros a12 z14 z15 z16 NR. specialize (KB0 NR). unfold DKB, deflR in KB0.
        replace (wz (ds_status d)) with (wz (ds_status s1)) by (rewrite Es1; reflexivity).
        eapply KB0. exact DI1. }
      clear KB0.
      zstep. if_cases KI; zify_cond KI; rewrite ?unsigned_lit in KI by lia.
      *
        zs. zs. zstep. if_cases KF4; zify_cond KF4; rewrite ?unsigned_lit in KF4 by lia.
        -- exfalso; unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus in KF4; lia.
        -- zs. zs. zs. zs. zs. zs. zstep. if_cases KF5; zify_cond KF5; rewrite ?unsigned_lit in KF5 by lia.
           ++ exfalso; assert (HLX : ds_last_flush d = -2 \/ ds_last_flush d = -1 \/ ds_last_flush d = 0 \/ ds_last_flush d = 1 \/ ds_last_flush d = 2
                  \/ ds_last_flush d = 3 \/ ds_last_flush d = 4 \/ ds_last_flush d = 5) by lia.
             destruct HLX as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E in KF5; vm_compute in KF5;
             first [ exact (KF5 eq_refl) | (exfalso; revert KF5; discriminate) | contradiction | (revert KF5; vm_compute; intros; congruence) ].
           ++ zs. zstep. if_cases KF6; zify_cond KF6; rewrite ?unsigned_lit in KF6 by lia.
              ** apply C_C1C. unfold rank_err, Z_FINISH. lia.
              ** assert (F05 : flush = 0 \/ flush = 5) by lia.
           assert (HLF : ds_last_flush d = -2 \/ ds_last_flush d = -1 \/ ds_last_flush d = 0 \/ ds_last_flush d = 1 \/ ds_last_flush d = 2
                         \/ ds_last_flush d = 3 \/ ds_last_flush d = 4 \/ ds_last_flush d = 5) by lia.
           destruct F05 as [F0|F0]; rewrite F0 in *;
           destruct HLF as [E|[E|[E|[E|[E|[E|[E|E]]]]]]]; rewrite E; do 7 zs; zstep; if_cases KR.

           all: first [ exfalso; revert KR; vm_compute; intros KR; discriminate KR
                      | clear KR; apply C_C1C; unfold rank_err, RANK; rewrite E; cbn; lia
                      | clear KR; eapply (defl_buferr L inp rest0 lo r F fc me CTX Q s1 (symaddr (Symbols.Ubsan.s_deflate + 0x528)%Z)); [right; right; reflexivity| exact DI1| apply KRK; unfold rank_err, RANK, Z_FINISH; rewrite E; cbn; lia] ].
      * apply C_C1C. unfold rank_err. lia.
    +
      assert (PN0 : ds_pending d <> 0) by lia.
      specialize (FPOK ltac:(lia) PN0). specialize (ROOMF ltac:(lia) PN0). specialize (RST2 ltac:(lia) PN0).
      pose proof FPOK as FPOK0. pose proof ROOMF as ROOMF0.
      specialize (KLF ltac:(lia) PN0). specialize (KB1 ltac:(lia) PN0). clear KRK KB0 KBUF.
      destruct FPOK as [BI FPK]. rewrite Es1 in BI, FPK. change (ds_lit_bufsize (set_last_flush d flush)) with (ds_lit_bufsize d) in BI, FPK. rewrite LBS in BI, FPK.
      change (16384 * 4) with 65536 in BI, FPK. rewrite <- Es1 in BI, FPK. cbv zeta in FPK.
      pose proof (tr_flush_bits_strm' s1) as ES.
      pose proof (flush_pending_eq s1) as EF. cbv zeta in EF.
      destruct FPK as (RP1 & RPB & RPO0 & RPO1 & RTO).
      clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
      assert (ESS : ds_strm s1 = ds_strm d) by (rewrite Es1; reflexivity).
      rewrite ESS in ES, DOUT1. unfold dout in DOUT1.
      assert (OL0 : (length (cs_out_rev (ds_strm d)) <= length rest0)%nat) by (exact (unbox _ ROOM)).
      pose proof (outv_length rest0 (ds_strm d) OL0) as OL. clear OL0.

      assert (C_BEC : forall (X' : deflate_state) (y1 y5 y6 y7 y10 a11 a12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
        X' = flush_pending s1 -> DINV L rest0 lo r me X' m' -> 0 <= cs_avail_out (ds_strm X') < 2^31 ->
        evt usegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 a11 a12 y13 y14 y15 y16 y17 y28 y29 y30 y31)
                        F (wz (symaddr (Symbols.Ubsan.s_deflate + 0x110)%Z)) fc None m' (seg_rom usegs))).
      { intros X' z1 z5 z6 z7 z10 a11 a12 z13 z14 z15 z16 z17 z28 z29 z30 z31 m' EX' DI' RAO'.
        pose proof DI' as DI0. destruct DI' as (DR' & _ & _ & FR' & STK' & _ & _ & MI').
        destruct DR' as [ZS' ST']. open_zs ZS'.
        destruct ST' as [GA' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]. open_A GA'.
        unfold deflR. zs. zstep. if_cases KA'; zify_cond KA'; rewrite ?unsigned_lit in KA' by lia.
        - rewrite EX' in *. eapply (KLF ltac:(lia)). exact DI0.
        - rewrite EX' in *.
          zs. zs. zs. zs. eapply (KB1 ltac:(lia)). exact DI0. }
      clear KLF KB1.
      zs. zs.
      assert (PD : DREP mA L s1) by (unfold DREP; split; [rewrite Es1; dsred; do 4 eexists; exact ZS | exact ST1]).
      assert (DOS : dout mA L rest0 (ds_strm s1)) by (rewrite ESS; exact DOUT1).
      assert (LOa : lo <= bv_unsigned (r_sp r) + -64 - 32) by lia.
      assert (BELa : dlay_below L lo (bv_unsigned (r_sp r) + -64)) by (unfold dlay_below; repeat split; lia).
      assert (ROOMs : (length (cs_out_rev (ds_strm (flush_pending s1))) <= length rest0)%nat) by (exact (unbox _ ROOMF0)).
      assert (STs : stk usegs mA lo (bv_unsigned (r_sp r) + -64)) by (destruct (stk_split _ _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia)) as [S1 _]; exact S1).
      eapply evt_cut.
      { eapply flush_pending_spec with (L:=L) (d:=s1) (rest0:=rest0) (nin:=zlength inp) (lo:=lo).
        all: try first [ exact HTFB | exact PD | exact DOS | eassumption | reflexivity
          | (rewrite unsigned_lit by lia; exact LOa) | (rewrite unsigned_lit by lia; exact BELa)
          | (rewrite unsigned_lit by lia; exact STs)
          | (rewrite Es1; exact FPOK0) | (rewrite Es1; exact (unbox _ ROOMF0)) | (rewrite Es1; apply unbox; exact ROOMF0) | (rewrite Es1; apply box in ROOMF0; exact ROOMF0)
          | (rewrite Es1; unfold set_last_flush; cbn; lia) | lia ].
        all: (match goal with |- ?G => idtac "GOALPREM" G end).
        all: fail "LEFT-PREMISE". }
      intros ms2 P2.
      destruct P2 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & STK2 & DR2 & DO2).
      rewrite ?unsigned_lit in MU2, STK2 by lia.
      lazymatch goal with |- evt _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
        replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ]) end.
      destruct (stk_split _ _ _ (bv_unsigned (r_sp r) + -64) _ STK ltac:(lia)) as [_ STh].
      assert (STh2 : stk usegs m2 (bv_unsigned (r_sp r) + -64) (bv_unsigned (r_sp r) + -56)).
      { eapply stk_transport_disjoint; [exact STh | exact MU2 | exact WM2 | cbn [disjoint_from]; repeat split; first [exact I | lia]]. }
      assert (STm : stk usegs m2 lo (bv_unsigned (r_sp r) + -56)) by (eapply stk_merge; [exact STK2 | exact STh2 | lia]).
      assert (Hsz : Z.of_nat (cells_size (defl_frame r)) = 56) by (vm_compute; reflexivity).
      assert (RW2 : rw_cells usegs m2 (bv_unsigned (r_sp r) + -56) (defl_frame r)).
      { eapply rw_cells_transport; [exact FR | exact MU2 | exact WM2 | ].
        rewrite Hsz. cbn [disjoint_from]; repeat split; first [exact I | lia]. }
      assert (MUt : munch (defl_W L rest0 lo r) me m2).
      { unfold defl_W. eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; repeat split; first [exact I | lia]. }
      assert (DI2 : DINV L rest0 lo r me (flush_pending s1) m2).
      { refine (conj DR2 (conj DO2 (conj _ (conj RW2 (conj STm (conj MUt (conj (wmono_trans usegs _ _ _ WM WM2) MI2))))))). apply box. exact ROOMs. }
      assert (FL0 : 0 <= fp_len (tr_flush_bits s1) <= cs_avail_out (ds_strm d)).
      { unfold fp_len. rewrite ES. rewrite wrap32_id by lia.
        destruct (Z.ltb_spec (cs_avail_out (ds_strm d)) (ds_pending (tr_flush_bits s1))); lia. }
      assert (RAO2 : 0 <= cs_avail_out (ds_strm (flush_pending s1)) < 2^31).
      { rewrite EF. destruct (fp_len (tr_flush_bits s1) =? 0).
        - rewrite ES. lia.
        - unfold fp_tail. destruct (ds_pending (tr_flush_bits s1) - fp_len (tr_flush_bits s1) =? 0); dsred; rewrite ?ES; lia. }
      eapply (C_BEC (flush_pending s1)); [reflexivity | exact DI2 | exact RAO2].
Qed.
End PENDG.
