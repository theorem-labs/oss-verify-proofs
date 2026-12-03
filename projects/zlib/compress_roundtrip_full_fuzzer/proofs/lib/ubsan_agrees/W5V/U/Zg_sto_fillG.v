(** * W5V.U.Zg_sto_fillG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_sto_fill.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_slide.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_ole.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_headG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_usedG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel
     RefDeflStored1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_fill: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_RD2 : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x598)%Z).







Lemma or4_eqG : forall flush, 0 <= flush <= 5 -> (Z.lor flush 4 = 4 <-> (flush = Z_NO_FLUSH \/ flush = Z_FINISH)).
Proof.
  intros flush H. unfold Z_NO_FLUSH, Z_FINISH.
  assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; (split; [intros E; cbv in E; first [lia | discriminate E] | intros [E|E]; try lia; reflexivity]).
Qed.

Lemma lor4_rangeG : forall flush, 0 <= flush <= 5 -> 0 <= Z.lor flush 4 < 8.
Proof.
  intros flush H. assert (C : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5) by lia.
  destruct C as [-> |[-> |[-> |[-> |[-> | ->]]]]]; cbv; split; try (intros E; discriminate E); reflexivity.
Qed.

Lemma win_set_block_startG : forall s v, ds_window (set_block_start s v) = ds_window s. Proof. reflexivity. Qed.


Section FILL.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Lemma lastt_tailG : forall (Q : machine_state -> Prop) (lz last : Z) (Z' : deflate_state),
  lz = 1 - last -> 0 <= last <= 1 -> 0 <= cs_avail_in (ds_strm Z') < 2^31 -> 0 <= ds_block_start Z' < 2^63 -> 0 <= ds_strstart Z' < 2^32 ->
  (last = 1 -> TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_EPIBU 3 Z') ->
  (last = 0 -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH -> cs_avail_in (ds_strm Z') = 0 -> ds_strstart Z' = ds_block_start Z' ->
     TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_EPI 1 Z') ->
  (last = 0 -> (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm Z') =? 0) && (ds_strstart Z' =? ds_block_start Z')) = false ->
     TK11G L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_FILL Z') ->
  TK11G L WS HS LB flush ai0 lz rest0 lo r F fc me Q (symaddr (Symbols.Ubsan.s_deflate_stored + 0x4c4)%Z) Z'.
Proof using HFL CTX inp.
  intros Q lz last X2 Elz RL RAI RBS RSTR KFD KBD KF. unfold TK11G. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & FRC & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FRC. unfold stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  destruct (lgo_S _ _ _ _ LAY) as (_ & LSm & _). assert (AL : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  open_DSTG ST. open_A GA. open_zs ZS. subst lz.
  zstep. br_cases K0.
  {   zstep. zstep. unfold TK10G in KFD. eapply (KFD ltac:(lia)). exact INV. }
  assert (Hl0 : last = 0) by lia. rewrite Hl0; change (1 - 0) with 1.
  zs. zs. zs. zs.
  destruct (or4_eqG flush HFL) as [OR1 OR2]. pose proof (lor4_rangeG flush HFL) as RLOR.
  br_cases K1; rewrite ?unsigned_lit in K1 by lia.
  {
    unfold TK11G in KF. eapply KF; [exact Hl0| |exact INV].
    destruct (OR1 K1) as [E|E]; rewrite E; reflexivity. }
  assert (NF : flush <> Z_NO_FLUSH /\ flush <> Z_FINISH).
  { split; intros E; apply K1; apply OR2; [left|right]; exact E. }
  zstep. zstep. br_cases K2.
  { exfalso; lia. }
  zstep. zstep. br_cases K3.
  { exfalso; exact (K3 AL). }
  zstep. zstep. br_cases K4.
  {
    unfold TK11G in KF. eapply KF; [exact Hl0| |exact INV].
    rewrite (Z_dkit.sx32_wz (cs_avail_in (ds_strm X2))) in K4 by lia; rewrite unsigned_lit in K4 by lia. replace (cs_avail_in (ds_strm X2) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Bool.andb_false_r. reflexivity. }
  zstep. zstep. br_cases K5.
  {
    unfold TK11G in KF. eapply KF; [exact Hl0| |exact INV].
    replace (ds_strstart X2 =? ds_block_start X2) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Bool.andb_false_r. reflexivity. }
  assert (A0 : cs_avail_in (ds_strm X2) = 0).
  { first [lia | (rewrite (Z_dkit.sx32_wz (cs_avail_in (ds_strm X2))) in K4 by lia; rewrite ?unsigned_lit in K4 by lia; lia)
         | (let T := type of K4 in idtac "DBGA0" T; fail 1)]. }
  assert (A1 : ds_strstart X2 = ds_block_start X2).
  { first [lia | (rewrite ?unsigned_lit in K5 by lia; lia) | (let T := type of K5 in idtac "DBGA1" T; fail 1)]. }
  zstep. zstep. unfold TK10G, stoRG in KBD. rewrite Hl0 in KBD. change (1 - 0) with 1 in KBD. destruct NF as [NF1 NF2]. eapply (KBD eq_refl NF1 NF2 A0 A1). exact INV.
Qed.

Definition KFILLG (Q : machine_state -> Prop) (X : deflate_state) : Prop := TK11G L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_FILL X.

Definition KRD2G (Q : machine_state -> Prop) (X : deflate_state) (have : Z) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 y9 y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17 (wz have) y20 y28 y29 y30 y31)
                    F (wz Z_STO_RD2) fc None m' (seg_rom usegs)).



Lemma sto_lasttG : forall (Q : machine_state -> Prop) (lz last : Z) (Y : deflate_state),
  lz = 1 - last -> 0 <= last <= 1 ->
  0 <= ds_strstart Y < 2^32 -> 0 <= ds_high_water Y < 2^64 -> 0 <= cs_avail_in (ds_strm Y) < 2^31 -> 0 <= ds_block_start Y < 2^63 ->
  (last = 1 -> TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_EPIBU 3 (hw_st Y)) ->
  (last = 0 -> flush <> Z_NO_FLUSH -> flush <> Z_FINISH -> cs_avail_in (ds_strm (hw_st Y)) = 0 -> ds_strstart (hw_st Y) = ds_block_start (hw_st Y) ->
     TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_EPI 1 (hw_st Y)) ->
  (last = 0 -> (negb (flush =? Z_NO_FLUSH) && negb (flush =? Z_FINISH) && (cs_avail_in (ds_strm (hw_st Y)) =? 0) && (ds_strstart (hw_st Y) =? ds_block_start (hw_st Y))) = false ->
     KFILLG Q (hw_st Y)) ->
  TKG L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_LASTT Y.
Proof using All.
  intros Q lz last Y Elz RL RSTR RHW RAI RBS KFD KBD KF.
  pose proof (lastt_tailG Q lz last (hw_st Y) Elz RL) as LT.
  assert (EHs : ds_strstart (hw_st Y) = ds_strstart Y) by (unfold hw_st; destruct (ds_high_water Y <? ds_strstart Y); reflexivity).
  assert (EHb : ds_block_start (hw_st Y) = ds_block_start Y) by (unfold hw_st; destruct (ds_high_water Y <? ds_strstart Y); reflexivity).
  assert (EHi : ds_strm (hw_st Y) = ds_strm Y) by (unfold hw_st; destruct (ds_high_water Y <? ds_strstart Y); reflexivity).
  rewrite EHs, EHb, EHi in LT.
  specialize (LT ltac:(lia) ltac:(lia) ltac:(lia) KFD).
  rewrite EHs, EHb, EHi in KBD, KF.
  specialize (LT KBD KF). unfold TK11G in LT. rewrite EHs in LT.
  unfold TKG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & FRC & STK & MU & WM & MI). sto_geo DR SZ. unfold Z_STO_LASTT, stoRG. unfold sto_WG, slow_WG in MU. unfold sto_frame in FRC.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof DR as DR0. destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof ST as ST0. open_DSTG ST. open_A GA. open_D GD.
  zstep. zstep. rewrite ?Z.mod_small by lia. try rewrite (zx32_wz (ds_strstart Y)) by lia. zstep. br_cases K. all: try rewrite (zx32_wz (ds_strstart Y)) in K by lia.
  - assert (EH : hw_st Y = Y).
    { unfold hw_st. replace (ds_high_water Y <? ds_strstart Y) with false; [reflexivity|].
      symmetry; apply Z.ltb_nlt; first [lia | (rewrite ?unsigned_lit in K by lia; lia) | (let T := type of K in idtac "DBGK" T; fail 1)]. }
    unfold stoRG in LT. rewrite EH in LT. eapply LT. exact INV.
  - assert (HL : ds_high_water Y < ds_strstart Y) by first [lia | (rewrite ?unsigned_lit in K by lia; lia) | (let T := type of K in idtac "DBGK2" T; fail 1)].
    assert (EH : hw_st Y = set_high_water Y (ds_strstart Y)) by (unfold hw_st; replace (ds_high_water Y <? ds_strstart Y) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    unfold stoRG in LT. rewrite EH in LT.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mc) as MUf;
      pose proof (wmono_refl usegs mc) as WMf end.
    zs.
    tr_groupsG MUf WMf. eapply LT.
    split; [split|].
    + first [exact ZS | (destruct ZS as (q1 & q2 & q3 & q4 & ZS); exists q1, q2, q3, q4; exact ZS) | (let T := type of ZS in idtac "DBGZ" T; match goal with |- ?G => idtac "DBGG" G end; fail 1)].
    + constructor; [eexists _, _, _, _, _; exact GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY | exact GEO].
    + split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [unfold dout in *; pose proof (outv_length rest0 (ds_strm Y) (unbox _ RM)) as OLY; eapply u8arr_transport; [exact DOUT | exact MUf | exact WMf | cbn [disjoint_from]; rewrite ?OLY; first [slia | (rewrite ?outv_length by exact (unbox _ RM); slia) | lia]]|]. split; [exact RM|]. split; [exact FRC|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.

Variables (Q : machine_state -> Prop) (X2 : deflate_state).
Let have := ds_window_size X2 - ds_strstart X2.
Hypothesis HV2 : so_inv X2.
Hypothesis WSh : ds_w_size X2 = WS.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X2) < 2^31.
Hypothesis K : KRD2G Q (fst (st_slide3 X2 have)) (snd (st_slide3 X2 have)).

Lemma sto_slide2G : KFILLG Q X2.
Proof using All.
  unfold KFILLG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & FRC & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FRC. unfold Z_STO_FILL, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'. pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  destruct (lgo_S _ _ _ _ LAY) as (_ & LSm & _). assert (AL : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  pose proof (vi_str _ HV2) as Vstr. pose proof (vi_bs _ HV2) as Vbs. pose proof (vi_wsz _ HV2) as Vwsz. pose proof (vi_ins _ HV2) as Vins.
  pose proof (vi_mat _ HV2) as Vmat. rewrite WSh in Vstr, Vwsz, Vins.
  open_DSTG ST. open_A GA. open_D GD. open_zs ZS. unfold sto_WG, slow_WG in MU. unfold KRD2G in K.
  pose proof (munch_refl [(dl_Aw L, dl_Aw L + (2 * WS)); (dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] m') as MUf.
  pose proof (wmono_refl usegs m') as WMf.
  zstep. zstep. br_cases Ka.
  { exfalso; lia. }
  zstep. zstep. br_cases Kb.
  { exfalso; exact (Kb AL). }
  rd_lo4 GA 104%nat. zstep. zs. zs. try fold have. zstep. br_cases K1.
  {
    assert (K1' : cs_avail_in (ds_strm X2) <= have) by first [lia | (rewrite ?unsigned_lit in K1 by lia; lia) | (rewrite ?(Z_dkit.sx32_wz (cs_avail_in (ds_strm X2))) in K1 by lia; rewrite ?unsigned_lit in K1 by lia; lia) | (let T := type of K1 in idtac "DBGK1" T; fail 1)].
    rewrite (st_slide3_false X2 have) in K by (apply Bool.andb_false_iff; left; apply Z.ltb_ge; exact K1'). rewrite fst_pr, snd_pr in K.
    eapply K. exact INV. }
  assert (K1' : have < cs_avail_in (ds_strm X2)) by first [lia | (rewrite ?unsigned_lit in K1 by lia; lia) | (rewrite ?(Z_dkit.sx32_wz (cs_avail_in (ds_strm X2))) in K1 by lia; rewrite ?unsigned_lit in K1 by lia; lia) | (let T := type of K1 in idtac "DBGK1n" T; fail 1)].
  zstep. zs. zstep. br_cases K2.
  {
    assert (K2' : ds_block_start X2 < ds_w_size X2) by first [lia | (rewrite ?unsigned_lit in K2 by lia; lia) | (let T := type of K2 in idtac "DBGK2" T; fail 1)].
    rewrite (st_slide3_false X2 have) in K by (apply Bool.andb_false_iff; right; apply Z.leb_gt; exact K2'). rewrite fst_pr, snd_pr in K.
    eapply K. exact INV. }
  assert (K2' : ds_w_size X2 <= ds_block_start X2) by first [lia | (rewrite ?unsigned_lit in K2 by lia; lia) | (let T := type of K2 in idtac "DBGK2n" T; fail 1)].
  assert (EC : (have <? cs_avail_in (ds_strm X2)) && (ds_w_size X2 <=? ds_block_start X2) = true).
  { apply Bool.andb_true_iff. split; [apply Z.ltb_lt; exact K1'| apply Z.leb_le; exact K2']. }
  rewrite (st_slide3_true X2 have EC) in K. cbv zeta in K. rewrite fst_pr, snd_pr, ?win_set_block_startG, ?win_set_strstartG in K.
  rewrite (wrap32_mod (have + ds_w_size X2)), (Z.mod_small (have + ds_w_size X2)) in K by lia.
  match type of K with context [sl_fix ?x] => assert (HX : exists X, X = x) by (eexists; reflexivity) end.
  destruct HX as [X EX]. rewrite <- EX in K.
  pose proof (sl_fix_facts X) as (E1 & E2 & E3 & E4 & E5 & E6 & E7). pose proof (hw_sl_fixG X) as E8.
  assert (EM2 : ds_matches X = ds_matches X2) by (rewrite EX; reflexivity).
  assert (ES2 : ds_strstart X = ds_strstart X2 - ds_w_size X2) by (rewrite EX; reflexivity).
  assert (EI2 : ds_insert X = ds_insert X2) by (rewrite EX; reflexivity).
  open_winG Gwin. try rd_lo4 GA 152%nat.
  zs. zs. zs. zs. zs. zs.
  zstep. br_cases Kp1.
  { exfalso; first [lia | (rewrite ?unsigned_lit in Kp1 by lia; lia) | (let T := type of Kp1 in idtac "DBGKp1" T; fail 1)]. }
  zstep. zstep. zstep. zstep. br_cases Kp2.
  { exfalso; first [ (replace (0 <? dl_Aw L) with true in Kp2 by (symmetry; apply Z.ltb_lt; lia); rewrite ?unsigned_lit in Kp2 by lia; replace (dl_Aw L + ds_w_size X2 <? 1) with false in Kp2 by (symmetry; apply Z.ltb_nlt; lia); replace (dl_Aw L + WS <? 1) with false in Kp2 by (symmetry; apply Z.ltb_nlt; lia); replace (dl_Aw L + ds_w_size X2 =? 0) with false in Kp2 by (symmetry; apply Z.eqb_neq; lia); lazymatch type of Kp2 with context [dl_Aw] => fail | context [ds_w_size] => fail | _ => idtac end; revert Kp2; vm_compute; intro H; discriminate H)
                   | (let T := type of Kp2 in idtac "DBGKp2" T; fail 1)]. }
  zstep. zstep. rewrite ?(Z.mod_small (ds_strstart X2 - ds_w_size X2)) by lia.
  pose proof (u8arr_sub_bytes _ (dl_Aw L) _ (Z.to_nat (ds_w_size X2)) (Z.to_nat (ds_strstart X2 - ds_w_size X2)) Gwin ltac:(rewrite av8_length; lia)) as SRC.
  rewrite av8_slice in SRC by lia. rewrite Z2Nat.id in SRC by lia.
  assert (LSRC : length (map (Z_to_bv 8) (arr_slice (ds_window X2) (ds_w_size X2) (ds_strstart X2 - ds_w_size X2))) = Z.to_nat (ds_strstart X2 - ds_w_size X2))
    by (rewrite length_map; apply arr_slice_length').
  destruct (u8arr_split3 _ (dl_Aw L) _ (Z.to_nat 0) (Z.to_nat (ds_strstart X2 - ds_w_size X2)) Gwin ltac:(rewrite av8_length; lia)) as (O1 & O2 & O3). clear Gwin.
  rewrite !Z2Nat.id in O2 by lia. rewrite !Z2Nat.id in O3 by lia.
  replace (dl_Aw L + 0) with (dl_Aw L) in O2 by lia. replace (dl_Aw L + 0 + (ds_strstart X2 - ds_w_size X2)) with (dl_Aw L + (ds_strstart X2 - ds_w_size X2)) in O3 by lia.
  zstep.
  match goal with |- evt _ _ (MS _ _ ?P _ _ _ _) => idtac "DBGPC" P end.
  call (memcpy_Z (dl_Aw L) (dl_Aw L + ds_w_size X2) (ds_strstart X2 - ds_w_size X2)).
  1:{ exact SRC. } 1:{ exact LSRC. } 1:{ exact O2. } 1:{ lia. } 1:{ eassumption. } 1:{ lia. } 1:{ lia. } 1:{ lia. }
  pose proof (u8arr_join2z _ (dl_Aw L) _ _ (ds_strstart X2 - ds_w_size X2) ltac:(rewrite LSRC; lia) PC O3) as WIN.
  pose proof (av8_blit' (ds_window X2) (ds_window X2) (2 * ds_w_size X2) 0 (ds_w_size X2) (ds_strstart X2 - ds_w_size X2) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(pose proof (lng_win _ LENS); lia)) as EBL.
  cbn [Z.to_nat firstn app Nat.add] in EBL. rewrite <- LSRC, length_map, arr_slice_length' in WIN.
  match type of EBL with ?a = _ => match type of WIN with u8arr _ _ _ ?b => replace b with a in WIN by reflexivity end end.
  rewrite EBL, arr_blit_upd in WIN. clear EBL.
  pose proof (arr_len_blit (ds_window X2) 0 (ds_window X2) (ds_w_size X2) (ds_strstart X2 - ds_w_size X2)) as LNW.
  rewrite arr_blit_upd, (lng_win _ LENS) in LNW.
  pose proof (av8_zlength (arr_upd (ds_window X2) 0 (arr_slice (ds_window X2) (ds_w_size X2) (ds_strstart X2 - ds_w_size X2))) (2 * ds_w_size X2) ltac:(lia)) as LWF.
  try clear O1. clear O3 PC POST SRC LSRC.

  let leaf := fun mv iv => (
    assert (EWd : set_insert (set_matches X mv) iv = sl_fix X)
      by (rewrite (sl_fix_decG X), EM2, ES2, EI2;
          repeat (match goal with |- context [if ?c then _ else _] =>
                    first [replace c with true by (symmetry; apply Z.ltb_lt; lia) | replace c with false by (symmetry; apply Z.ltb_ge; lia)]; cbv iota end);
          reflexivity);
    replace (wz (ds_strstart X2 - ds_w_size X2)) with (wz (ds_strstart (sl_fix X))) by (rewrite E1, ES2; reflexivity);
    first [replace (wz (ds_w_size X2 + have)) with (wz (have + ds_w_size X2)) by (f_equal; lia) | idtac];
    eapply K; rewrite <- EWd, EX;
    split; [split; [first [exact ZS | (eexists _, _, _, _; exact ZS) | (let T := type of ZS in idtac "DBGZS" T; match goal with |- ?G => idtac "DBGZG" G end; fail 1)]|]|];
    [ constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | unfold dwinG; dsred; exact WIN| exact Gprev| exact Ghead| exact Gpend| | exact LAY | exact GEO];
      destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13];
      constructor; dsred; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact LNW| exact l11| exact l12| exact l13]
    | split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]|];
      split; [exact RM|]; split; [first [exact FRC | (eapply rw_cells_transport; [exact FRC|exact MUf|exact WMf|cbn [disjoint_from]; slia])]|]; split; [exact STK|]; split; [exact MU|]; split; [exact WM| assumption] ]) in
  zs; zstep; zstep; br_cases Km;
  [ | zs; zs ];
  (zs; zs; zs; zs; zstep; br_cases Ki; [ | zs ]); name_mem mB; tr_groupsG MUf WMf;
  [ leaf (ds_matches X2) (ds_insert X2)
  | leaf (ds_matches X2) (ds_strstart X2 - ds_w_size X2)
  | leaf (ds_matches X2 + 1) (ds_insert X2)
  | leaf (ds_matches X2 + 1) (ds_strstart X2 - ds_w_size X2) ].
Qed.
End FILL.
