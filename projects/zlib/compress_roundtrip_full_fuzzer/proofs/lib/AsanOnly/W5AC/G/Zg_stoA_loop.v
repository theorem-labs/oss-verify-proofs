(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5AR geo mover (mmap-port           ): W5A/A/Zg_stoA_loop.v md5                                  *)
(* w5a-carry (            ): A/Zg_stoA_loop.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit Core.P.Z_dview
  Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_defl_iface Core.P.Z_slow_kit
  Core.P.Z_dkit Asan.P.Zg_sto_head Asan.P.Zg_sto_emit ubsan_halts.P.Zg_sto_model Asan.P.Zg_sto_rdo Asan.P.Zg_sto_ole.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8 ubsan_halts.Z.RefDeflSafeS
  ubsan_halts.Z.BitsModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_libiface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.L_libA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_env.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_rlkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_flushpendA2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_fwA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Z_slowA_pass.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_defl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_kit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_emit2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.G.Zg_stoA_trip4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac shz_sc ::= first [ reflexivity | lia | solve [ geo_facts; lia ] ].
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  simpl_sizes_goal.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma lc_len_pos : forall {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG} X flush, so_inv X -> ds_w_size X <= 32768 -> cs_avail_in (ds_strm X) < 2^31 ->
  sb_hdr X <= cs_avail_out (ds_strm X) -> sb_broke X flush (mbG wsG lbG) = false ->
  ds_strstart X - ds_block_start X <> 0 -> 0 < lc_len (ds_strstart X - ds_block_start X) (sb_len X).
Proof.
  intros wsG hsG lbG GR X flush HV WS RAI HH HB NL.
  pose proof (sb_left_eq X HV WS) as EL. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr. pose proof (vi_ai _ HV) as Vai.
  pose proof (sb_len_range X ltac:(lia) HH) as (R1 & R2 & R3).
  assert (NZ : sb_len X <> 0).
  { intros E0. unfold sb_broke, sb_brk in HB. rewrite E0 in HB. apply Bool.orb_false_elim in HB. destruct HB as [_ HB].
    rewrite Z.eqb_refl in HB. replace (0 <? mbG wsG lbG) with true in HB by (symmetry; apply Z.ltb_lt; destruct GR as [GRw _ GRl _ _ _]; pose proof (mbG_range wsG lbG GRw GRl); lia). cbn [andb] in HB.
    apply Bool.orb_false_elim in HB. destruct HB as [HB1 HB3]. apply Bool.orb_false_elim in HB1. destruct HB1 as [HB1 HB2].
    apply Bool.negb_false_iff in HB3. apply Z.eqb_eq in HB3. rewrite EL, wrap32_mod, Z.mod_small in HB3 by lia. lia. }
  unfold lc_len. destruct (Z.ltb_spec (sb_len X) (ds_strstart X - ds_block_start X)); lia.
Qed.

Section LP.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis TSB : tr_stored_block_cpsAg RT.
Hypothesis TRFB : tr_flush_bits_stmtA RT.
Hypothesis MCPY : memcpy_icontractV RT e_asan_memcpy.
Hypothesis ADL : adler32_specA.
Variables (Σ0 : rts RT) (PMc : Model -> Prop) (L : dlay).
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
Variables (flush used0 : Z) (inp : list Z) (rest0 : list byte) (lo sp_ : Z).
Variables (gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (me : mem).
Hypothesis FDO : vmgrow_stable PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis LO : lo + ZA_STO_STACK <= sp_.
Hypothesis LOS : 0x7fff7f800000 <= lo.
Hypothesis SPH : sp_ + 16 <= 2^47.
Hypothesis LAY : dlay_okAG haG L wsG hsG lbG.
Hypothesis BEL : dlay_belowAG L wsG hsG lbG lo sp_.
Hypothesis IO : dio_sepAG haG L wsG hsG lbG (zlength inp) (Z.of_nat (length rest0)) lo sp_.
Hypothesis AL : sp_ mod 16 = 0.
Hypothesis INO : inp = [] \/ in_chunk (rt_live RT Σ0) (dl_NI L) (zlength inp) \/ in_stk RT Σ0 sp_ (dl_NI L) (zlength inp).
Hypothesis ONO : rest0 = [] \/ in_chunk (rt_live RT Σ0) (dl_NO L) (Z.of_nat (length rest0)).
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis TIEB : Forall (fun b => 0 <= b < 256) inp.

Local Notation SKS' := (SKS RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).
Local Notation KBRK' := (KBRK RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me).

Record TS (X : deflate_state) : Prop := mkTS {
  ts_ti : st_entry X;
  ts_ws : ds_w_size X = wsG;
  ts_lbs : ds_lit_bufsize X = lbG;
  ts_inp : cs_input (ds_strm X) = arr_of_list inp;
  ts_ai : cs_avail_in (ds_strm X) < 2^31;
  ts_ao : cs_avail_out (ds_strm X) < 2^31;
  ts_inl : cs_next_in (ds_strm X) + cs_avail_in (ds_strm X) <= zlength inp }.

Lemma stoA_loop : forall (f : nat) (T : TSet) (Σc : rts RT) (k : Z) (X : deflate_state),
  TS X -> cs_avail_out (ds_strm X) + 1 <= Z.of_nat f ->
  (length (cs_out_rev (ds_strm (fst (deflate_stored_loop f X flush (mbG wsG lbG))))) <= length rest0)%nat ->
  (forall Σ' k', k' <= k -> KBRK' T Σ' k' (1 - snd (deflate_stored_loop f X flush (mbG wsG lbG))) (fst (deflate_stored_loop f X flush (mbG wsG lbG)))) ->
  SKS' T Σc k STA_HEAD X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla]. pose proof (mbG_range wsG lbG GRw GRl) as MBR.
  induction f as [|f IH]; intros T Σc k X TSX FUEL RM KB.
  { exfalso. pose proof (se_ao _ (ts_ti _ TSX)). lia. }
  pose proof TSX as [TI WS LBS INP AI AO INL].
  pose proof TI as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr.
  rewrite WS in Vstr.
  rewrite sloop_S' in RM, KB.
  apply (glue_head (ALLOC := ALLOC) RT AF Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 me MST LO LOS SPH LAY BEL IO ONO HFL T Σc k X
           Vbv ltac:(clear - GRw GRh GRl GRwa GRha GRla Hao AO; lia) ltac:(clear - GRw GRh GRl GRwa GRha GRla Vai AI; lia) Vbs ltac:(clear - GRw GRh GRl GRwa GRha GRla Vstr; lia)).
  {   intros Hbr. rewrite Hbr in KB. cbv iota in KB. rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in KB. exact (KB Σc k ltac:(lia)). }
  intros Hbr. rewrite Hbr in RM, KB.
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)).
  { unfold sb_broke in Hbr. apply Bool.orb_false_elim in Hbr. destruct Hbr as [Hbr' _]. apply Z.ltb_ge in Hbr'. exact Hbr'. }
  destruct (so_trip_ok_TI X flush (mbG wsG lbG) TI ltac:(lia)) as [_ HT]. destruct (HT Hbr) as (EOK & COK & ROK & HVT). clear HT.
  pose proof (sb_left_eq X HV ltac:(lia)) as Eleft.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).

  pose proof (emit1_facts X flush TI HH) as E4. cbv zeta in E4. destruct E4 as (S4 & I4 & P4 & PO4 & BV4 & BB4 & AO4 & TO4 & OL4 & Hhr).
  pose proof S4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12). pose proof I4 as (B1 & B2 & B3 & B4 & B5).
  assert (HV4 : so_inv (st_emit1 X flush)) by (apply (so_inv_transport X _ HV S4 I4 TO4); rewrite BV4; lia).

  unfold so_copy_ok in COK. cbv zeta in COK. rewrite Eleft in COK.
  unfold so_rdo_ok in ROK. cbv zeta in ROK. rewrite Eleft in ROK. destruct ROK as [_ ROK].
  pose proof (copy_facts (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X) HV4 ltac:(lia) ltac:(rewrite A5, A6; reflexivity) ltac:(lia)) as C5. cbv zeta in C5.
  destruct C5 as (HV5 & I5 & P5 & PO5 & BV5 & BB5 & AO5 & OL5 & Hn2 & Hz & Hnz & Hbs5 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  pose proof I5 as (D1 & D2 & D3 & D4 & D5).

  assert (ETRIP : st_trip X flush = st_rdo (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))
                                          (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X)))).
  { unfold st_trip. rewrite Eleft. reflexivity. }

  assert (OLR : (length (cs_out_rev (ds_strm (st_trip X flush))) <= length rest0)%nat).
  { pose proof RM as R. destruct (sb_lastv X flush =? 0); [| cbv iota in R; rewrite P.Zg_sto_ole.fst_pr in R; exact R].
    cbv iota in R. eapply Nat.le_trans; [apply P.Zg_sto_ole.ole_loop| exact R]. }
  rewrite ETRIP in OLR.
  assert (OLc : (length (cs_out_rev (ds_strm (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply P.Zg_sto_ole.ole_rdo| exact OLR]).
  assert (OLe : (length (cs_out_rev (ds_strm (st_emit1 X flush))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply P.Zg_sto_ole.ole_copy| exact OLc]).
  assert (RAO : 0 <= cs_avail_out (ds_strm X) < 2^31) by (clear - GRw GRh GRl GRwa GRha GRla Hao AO; lia).
  assert (RAI : 0 <= cs_avail_in (ds_strm X) < 2^31) by (clear - GRw GRh GRl GRwa GRha GRla Vai AI; lia).
  assert (RSTR : ds_strstart X <= 2 * wsG) by (clear - GRw GRh GRl GRwa GRha GRla Vstr; lia).

  destruct EOK as (BI0 & RP1 & FPOK). rewrite LBS in BI0, RP1, FPOK. try rewrite (Z.mul_comm lbG 4) in BI0. try rewrite (Z.mul_comm lbG 4) in RP1. try rewrite (Z.mul_comm lbG 4) in FPOK.
  destruct FPOK as [BI2 FPK]. cbv zeta in FPK. destruct FPK as (RP3 & RP3' & RPB3 & RPO3 & RPOL3 & RTO3).
  pose proof (sb_keep X None 0 (sb_lastv X flush)) as KK1. cbv zeta in KK1. destruct KK1 as (K1s & _).
  apply (cut_tsb1 (ALLOC := ALLOC) RT AF TSB Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO T Σc k X BI0 ltac:(lia)).
  intros Σ1.
  apply (glue_emit (ALLOC := ALLOC) RT AF TRFB MCPY Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7
    s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO T Σ1 (k + 0)
           (tr_stored_block X None 0 (sb_lastv X flush)) (sb_len X) (ds_strstart X - ds_block_start X) (ds_block_start X) (ds_strstart X) (sb_lastv X flush)
           RL1 RP1 BI2 RPB3 (conj RP3 RP3') (conj RPO3 RPOL3) ltac:(rewrite K1s; exact RAO)).
  { cbv zeta. lazymatch goal with |- (length (cs_out_rev (ds_strm ?X4)) <= _)%nat => replace X4 with (st_emit1 X flush) by (unfold st_emit1; rewrite flush_pending_eq; reflexivity) end.
    exact OLe. }
  cbv zeta. lazymatch goal with |- KDISP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?X4 _ _ _ _ _ =>
    replace X4 with (st_emit1 X flush) by (unfold st_emit1; rewrite flush_pending_eq; reflexivity) end.
  assert (RAO4 : 0 <= cs_avail_out (ds_strm (st_emit1 X flush)) < 2^31) by (rewrite AO4; clear - GRw GRh GRl GRwa GRha GRla RAO HH Hhr; lia).
  assert (RN1 : ds_strstart X - ds_block_start X <> 0 -> lc_len (ds_strstart X - ds_block_start X) (sb_len X) <= cs_avail_out (ds_strm (st_emit1 X flush))).
  { intros NL. destruct (COK NL) as (_ & _ & Hn1 & _). exact Hn1. }
  pose proof (lc_len_pos X flush HV ltac:(lia) AI HH Hbr) as HN1.
  apply (glue_copy RT AF MCPY Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO T Σ1 (k + 0)
           (st_emit1 X flush) _ (sb_len X) (ds_block_start X) (ds_strstart X) (sb_lastv X flush) _ eq_refl eq_refl Vbs RSTR RL1 A6 RAO4 RN1 HN1 OLc).
  all: revert HV5 I5 P5 PO5 BV5 BB5 AO5 OL5 Hn2 Hz Hnz Hbs5 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 D1 D2 D3 D4 D5 ROK ETRIP OLR OLc;
       generalize (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as n2;
       generalize (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as X5;
       intros X5 n2 HV5 I5 P5 PO5 BV5 BB5 AO5 OL5 Hn2 Hz Hnz Hbs5 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 D1 D2 D3 D4 D5 ROK ETRIP OLR OLc.
  all: pose proof (vi_wrap _ HV5) as Vwr5; pose proof (vi_ad _ HV5) as Vad5; pose proof (vi_ni _ HV5) as Vni5; pose proof (vi_inlen _ HV5) as Vinl5;
       pose proof (vi_ti _ HV5) as Vti5; pose proof (vi_ai _ HV5) as Vai5.
  all: rewrite D3, B3, INP, arr_len_of_list in Vinl5.
  all: pose proof (trip_facts X flush TI ltac:(lia) HH) as TF; cbv zeta in TF; destruct TF as (TI' & S' & BS' & IN' & AN' & AI' & AO' & OLAO' & BV');
       pose proof S' as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12); dsred in W4; dsred in W2; dsred in W11.
  all: pose proof (sb_lastv_range X flush) as Rlv.
  all: assert (TAIL : KLAT RT Σ0 PMc L wsG hsG lbG flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me T Σ1 (k + 0) (sb_lastv X flush) (st_trip X flush)).
  1,3: apply (glue_latch RT AF Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 me MST LO LOS SPH ONO T Σ1 (k + 0) (sb_lastv X flush) (st_trip X flush) Rlv).
  1,3: intros Hl0; rewrite Hl0 in RM, KB; change (0 =? 0) with true in RM, KB; cbv iota in RM, KB;
       assert (TS' : TS (st_trip X flush))
         by (constructor; [exact TI'| rewrite W4; exact WS| rewrite W2; exact LBS| rewrite IN'; exact INP| clear - GRw GRh GRl GRwa GRha GRla AI AI'; lia| clear - GRw GRh GRl GRwa GRha GRla AO AO'; lia
                          | clear - GRw GRh GRl GRwa GRha GRla INL AN'; lia]);
       exact (IH T Σ1 (k + 0) (st_trip X flush) TS' ltac:(clear - GRw GRh GRl GRwa GRha GRla FUEL AO'; lia) RM (fun Σ' k' Hk' => KB Σ' k' ltac:(clear - GRw GRh GRl GRwa GRha GRla Hk'; lia))).
  1,2: intros Hl1; rewrite Hl1 in KB; change (1 =? 0) with false in KB; cbv iota in KB; rewrite P.Zg_sto_ole.fst_pr, P.Zg_sto_ole.snd_pr in KB; change (1 - 1) with 0 in KB; exact (KB Σ1 (k + 0) ltac:(lia)).
  -
    intros En. rewrite ETRIP, En, st_rdo_0 in TAIL. exact TAIL.
  -
    intros En.
    assert (TIE5 : P.Z_defl_iface.din_tie inp X5) by (split; [rewrite D3, B3; exact INP| exact TIEB]).
    assert (RAI5 : 0 <= cs_avail_in (ds_strm X5) < 2^31) by (rewrite D1, B1; clear - GRw GRh GRl GRwa GRha GRla RAI; lia).
    assert (RAO5 : 0 <= cs_avail_out (ds_strm X5) < 2^31).
    { rewrite AO5. destruct (Z.eq_dec (ds_strstart X - ds_block_start X) 0) as [E0|E0].
      - rewrite (Hz E0). clear - GRw GRh GRl GRwa GRha GRla RAO4. lia.
      - destruct (Hnz E0) as [En2 _]. pose proof (RN1 E0) as Hn1. clear - GRw GRh GRl GRwa GRha GRla RAO4 En2 Hn1 Hn2 RL1. lia. }
    assert (RINL5 : cs_next_in (ds_strm X5) + cs_avail_in (ds_strm X5) <= zlength inp) by (rewrite D1, D2, B1, B2; exact INL).
    apply (glue_rdo (ALLOC := ALLOC) RT AF MCPY ADL Σ0 PMc L flush used0 inp rest0 lo sp_ gp ra s0 s1 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 me FDO MST LO LOS SPH LAY BEL IO AL INO ONO T Σ1 (k + 0)
             X5 n2 (sb_lastv X flush) TIE5 HV5 RAI5 RAO5 RINL5 ltac:(exact (ROK En)) OLR).
    rewrite <- ETRIP. exact TAIL.
Qed.
End LP.
