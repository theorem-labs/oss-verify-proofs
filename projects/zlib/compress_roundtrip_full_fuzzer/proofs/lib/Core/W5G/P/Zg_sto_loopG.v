(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_sto_loopG.v md5                                 ; wrap-2 edits merged from live W5G/P/Zg_sto_loop.v md5                                  (base W5R/P/Zg_sto_loop.v md5                                 ); module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_sto_loopG — deflate_stored's main loop (head, emit, copy, direct read, latch) at every deflateInit2
      geometry (mmap-port,           ; geometry pin, the stored family by hand; beside Zg_sto_loop, which is unchanged)

    Zg_sto_loop's induction over [sto_ctxG] / [TKG] / [TK10G]: the loop's min_block is [mbG WS LB] (old: 32768) and
    [TSG] carries [ds_w_size = WS] / [ds_lit_bufsize = LB] (old: 32768 / 16384).  [HGEO] is the geometry's range, which
    the top takes from [DREPG]'s [geoG].  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto_loop.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto_loop.v md5                                  (base W5R/P/Zg_sto_loop.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto_loop.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 8304117c28d0a86a94df2a9114f8cca4 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)
(* 1.4 (                       , over     's runC head / emit / copy / rdo): the head has a second break exit (KB2 at
          , the flush test), so the loop carries a second break continuation; the copy reaches read_buf from two pcs
   (KRDO at         and        ), so the latch fact is proved once (KLT) and used by sto_rdo and sto_rdo2. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.InitMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zg_adler32_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_sto_ole.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_copy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_rdo.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_headG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_copyG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_rdoG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.ZChkAdl ubsan_halts.Z.AdlerModel
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4
  ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7 ubsan_halts.Z.RefDeflStored8
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section LOOPG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.
Hypothesis HADL : adler32_stmt.
Hypothesis TIEB : Forall (fun b => 0 <= b < 256) inp.
Hypothesis HGEO : 512 <= WS <= 32768 /\ 128 <= LB <= 32768.

Record TSG (X : deflate_state) : Prop := mkTSG {
  tsg_ti : st_entry X;
  tsg_ws : ds_w_size X = WS;
  tsg_lbs : ds_lit_bufsize X = LB;
  tsg_inp : cs_input (ds_strm X) = arr_of_list inp;
  tsg_ai : cs_avail_in (ds_strm X) < 2^31;
  tsg_ao : cs_avail_out (ds_strm X) < 2^31 }.

Lemma sto_latchG : forall (Q : machine_state -> Prop) (last : Z) (X6 : deflate_state),
  (last = 0 -> TKG L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_HEAD X6) ->
  (last = 1 -> TK10G L WS HS LB flush ai0 0 rest0 lo r F fc me Q Z_STO_BREAK (dl_S L) X6) ->
  0 <= last <= 1 ->
  KLATCHG L WS HS LB flush ai0 rest0 lo r F fc me Q last X6.
Proof.
  intros Q last X6 KH KB RL. unfold KLATCHG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_LATCH, stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  zstep. br_cases K.
  -
    destruct DR as [ZS ST]. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
    pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. below_openG BEL.
    pose proof ST as ST0. open_DSTG ST. clear LAY. open_A GA.
    pose proof (munch_refl [(lo, bv_unsigned (r_sp r))] m') as MUf. pose proof (wmono_refl psegs m') as WMf. unfold slow_WG in MU.
    zstep. zs. name_mem mB.
    unfold TK10G in KB. eapply (KB ltac:(lia)).
    tr_groupsG MUf WMf.
    split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
    { constructor; [eexists _, _, _, _, _; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact (stg_lay _ _ _ _ ST0)| exact GEO]. }
    split; [exact SZ|].
    split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO; io_openG IO; slia]]|].
    split; [exact RM|]. split; [unfold sto_frameG; eexists; exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
  -
    unfold TKG in KH. eapply (KH ltac:(lia)). exact INV.
Qed.

Lemma sto_loopG : forall (f : nat) (Q : machine_state -> Prop) (X : deflate_state),
  TSG X -> cs_avail_out (ds_strm X) + 1 <= Z.of_nat f ->
  Box (length (cs_out_rev (ds_strm (fst (deflate_stored_loop f X flush (mbG WS LB))))) <= length rest0)%nat ->
  TK10G L WS HS LB flush ai0 (1 - snd (deflate_stored_loop f X flush (mbG WS LB))) rest0 lo r F fc me Q Z_STO_BREAK (dl_S L)
    (fst (deflate_stored_loop f X flush (mbG WS LB))) ->
  TK10G L WS HS LB flush ai0 (1 - snd (deflate_stored_loop f X flush (mbG WS LB))) rest0 lo r F fc me Q Z_STO_BREAK2 (dl_S L)
    (fst (deflate_stored_loop f X flush (mbG WS LB))) ->
  TKG L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_HEAD X.
Proof using L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB HADL TIEB HGEO.
  induction f as [|f IH]; intros Q X TSX FUEL RM KB KB2.
  { exfalso. pose proof (se_ao _ (tsg_ti _ TSX)). lia. }
  pose proof TSX as [TI WSX LBX INP AI AO].
  pose proof TI as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr.
  rewrite WSX in Vstr.
  rewrite sloop_S' in RM, KB, KB2.
  eapply (sto_headG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL Q X); [exact Vbv| clear - Hao AO; lia| clear - Vai AI; lia| exact Vbs| exact Vstr| | |].
  {   intros Hbr. rewrite Hbr in KB. cbv iota in KB. rewrite fst_pr, snd_pr in KB. exact KB. }
  {   intros Hbr. rewrite Hbr in KB2. cbv iota in KB2. rewrite fst_pr, snd_pr in KB2. exact KB2. }
  intros Hbr. rewrite Hbr in RM, KB, KB2.
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)).
  { unfold sb_broke in Hbr. apply Bool.orb_false_elim in Hbr. destruct Hbr as [Hbr' _]. apply Z.ltb_ge in Hbr'. exact Hbr'. }
  destruct (so_trip_ok_TI X flush (mbG WS LB) TI ltac:(lia)) as [_ HT]. destruct (HT Hbr) as (EOK & COK & ROK & HVT). clear HT.
  pose proof (sb_left_eq X HV ltac:(lia)) as Eleft.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).

  (* the latch, once: both read_buf entries end there *)
  assert (KLT : KLATCHG L WS HS LB flush ai0 rest0 lo r F fc me Q (sb_lastv X flush) (st_trip X flush)).
  { pose proof (trip_facts X flush TI ltac:(lia) HH) as T. cbv zeta in T. destruct T as (TI' & S' & BS' & IN' & AN' & AI' & AO' & OLAO' & BV').
    pose proof S' as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred in W4. dsred in W2. dsred in W11.
    pose proof (sb_lastv_range X flush) as Rlv.
    refine (sto_latchG Q (sb_lastv X flush) (st_trip X flush) _ _ Rlv).
    -
      intros Hl0. rewrite Hl0 in RM, KB, KB2. change (0 =? 0) with true in RM, KB, KB2. cbv iota in RM, KB, KB2.
      assert (TS' : TSG (st_trip X flush)).
      { constructor; [exact TI'| rewrite W4; exact WSX| rewrite W2; exact LBX| rewrite IN'; exact INP| clear - AI AI'; lia| clear - AO AO'; lia]. }
      refine (IH Q (st_trip X flush) TS' ltac:(clear - FUEL AO'; lia) RM KB KB2).
    -
      intros Hl1. rewrite Hl1 in KB. change (1 =? 0) with false in KB. cbv iota in KB. rewrite fst_pr, snd_pr in KB. change (1 - 1) with 0 in KB. exact KB. }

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
  { pose proof (unbox _ RM) as R. destruct (sb_lastv X flush =? 0); [| cbv iota in R; rewrite fst_pr in R; exact R].
    cbv iota in R. eapply Nat.le_trans; [apply ole_loop| exact R]. }
  rewrite ETRIP in OLR.
  assert (OLc : (length (cs_out_rev (ds_strm (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply ole_rdo| exact OLR]).
  assert (OLe : (length (cs_out_rev (ds_strm (st_emit1 X flush))) <= length rest0)%nat)
    by (eapply Nat.le_trans; [apply ole_copy| exact OLc]).
  assert (RAO : 0 <= cs_avail_out (ds_strm X) < 2^31) by (clear - Hao AO; lia).
  assert (RAI : 0 <= cs_avail_in (ds_strm X) < 2^31) by (clear - Vai AI; lia).
  assert (RSTR : ds_strstart X <= 2 * WS) by (clear - Vstr; lia).
  refine (sto_emitG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HFL HTSB HTFB Q X RAO RAI Vbs RSTR HH EOK ltac:(constructor; exact OLe) _).
  assert (RAO4 : 0 <= cs_avail_out (ds_strm (st_emit1 X flush)) < 2^31) by (rewrite AO4; clear - RAO HH Hhr; lia).
  assert (RN1 : ds_strstart X - ds_block_start X <> 0 -> lc_len (ds_strstart X - ds_block_start X) (sb_len X) <= cs_avail_out (ds_strm (st_emit1 X flush))).
  { intros NL. destruct (COK NL) as (_ & _ & Hn1 & _). exact Hn1. }
  refine (sto_copyG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX Q X (st_emit1 X flush) Vbs RSTR RL1 A6 RAO4 RN1 ltac:(constructor; exact OLc) _ _).
  all: revert HV5 I5 P5 PO5 BV5 BB5 AO5 OL5 Hn2 Hz Hnz Hbs5 C1 C2 C3 C4 C5 C6 C7 C8 C9 C10 C11 D1 D2 D3 D4 D5 ROK ETRIP OLR OLc.
  all: generalize (snd (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as n2.
  all: generalize (fst (st_copy (st_emit1 X flush) (ds_strstart X - ds_block_start X) (sb_len X))) as X5.
  all: intros X5 n2; intros.
  all: pose proof (vi_wrap _ HV5) as Vwr5; pose proof (vi_ad _ HV5) as Vad5; pose proof (vi_ni _ HV5) as Vni5; pose proof (vi_inlen _ HV5) as Vinl5.
  all: pose proof (vi_ti _ HV5) as Vti5; pose proof (vi_ai _ HV5) as Vai5.
  all: rewrite D3, B3, INP, arr_len_of_list in Vinl5.
  all: assert (TIE5 : din_tie inp X5) by (split; [rewrite D3, B3; exact INP| exact TIEB]).
  all: assert (RAI5 : 0 <= cs_avail_in (ds_strm X5) < 2^31) by (rewrite D1, B1; clear - RAI; lia).
  all: assert (RAO5 : 0 <= cs_avail_out (ds_strm X5) < 2^31)
         by (rewrite AO5; destruct (Z.eq_dec (ds_strstart X - ds_block_start X) 0) as [E0|E0];
             [rewrite (Hz E0); clear - RAO4; lia
             | destruct (Hnz E0) as [En2 _]; pose proof (RN1 E0) as Hn1; clear - RAO4 En2 Hn1 Hn2 RL1; lia]).
  all: assert (RN : n2 = 0 \/ (0 < n2 <= cs_avail_in (ds_strm X5) /\ n2 <= cs_avail_out (ds_strm X5)))
         by (destruct (Z.eq_dec n2 0) as [En|En]; [left; exact En| right; exact (ROK En)]).
  - refine (sto_rdoG L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HADL Q (sb_lastv X flush) X5 n2 TIE5 HV5 Vwr5 Vad5 RAI5 RAO5 Vni5 Vinl5 Vti5 RN ltac:(constructor; exact OLR) _).
    rewrite <- ETRIP. exact KLT.
  - refine (sto_rdo2G L WS HS LB flush ai0 inp rest0 lo r F fc me CTX HADL Q (sb_lastv X flush) X5 n2 TIE5 HV5 Vwr5 Vad5 RAI5 RAO5 Vni5 Vinl5 Vti5 RN ltac:(constructor; exact OLR) _).
    rewrite <- ETRIP. exact KLT.
Qed.
End LOOPG.
