(** * W5H.U.Zg_sto_read2G — the wrap-2 twin of W5V.U.Zg_sto_read2G at zlib 1.4 (                 ,                        's 1.4
      W5V text, which reads through W5H's every-wrap read_buf_win_specGw, without its unused wrap <> 2 hypothesis); from: U G copy of                      at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                      md5                                  *)
(* w5u-carry (       ): U/Zg_sto_read2.v, source md5                                 , mover md5                                  *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_slide.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_readbuf.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_emitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_rdoG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_usedG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_fillG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbuf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel ZChkAdl AdlerModel
     RefDeflStored1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_read2: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_FINAL : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x620)%Z).

Ltac join_x18G v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?Lt None (TNode ?A ?o2 (TNode (TNode (TNode TEmpty (Some _) TEmpty) ?o10 ?B) ?o6 ?C))) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode Lt None (TNode A o2 (TNode (TNode (TNode TEmpty (Some v) TEmpty) o10 B) o6 C))) F (wz pcj) fc None m rom))
  end.





Lemma rb_wsize_sG : forall s off n, ds_w_size (fst (read_buf s (RB_window off) n)) = ds_w_size s.
Proof.
  intros s off n. unfold read_buf. cbv zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0) eqn:E; [reflexivity|].
  dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; reflexivity.
Qed.

(*                      the other two sizes, so the transport of dheadG / dpendG across the read sees them *)
Lemma rb_hsize_sG : forall s off n, ds_hash_size (fst (read_buf s (RB_window off) n)) = ds_hash_size s.
Proof.
  intros s off n. unfold read_buf. cbv zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0) eqn:E; [reflexivity|].
  dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; reflexivity.
Qed.
Lemma rb_lbsize_sG : forall s off n, ds_lit_bufsize (fst (read_buf s (RB_window off) n)) = ds_lit_bufsize s.
Proof.
  intros s off n. unfold read_buf. cbv zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0) eqn:E; [reflexivity|].
  dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; reflexivity.
Qed.

Lemma rb_out_sG : forall s off n, cs_out_rev (ds_strm (fst (read_buf s (RB_window off) n))) = cs_out_rev (ds_strm s).
Proof.
  intros s off n. unfold read_buf. cbv zeta.
  destruct ((if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) =? 0) eqn:E; [reflexivity|].
  dsred. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; reflexivity.
Qed.

Lemma st_fillw_rbG : forall s n R, n <> 0 -> R = fst (read_buf s (RB_window (ds_strstart s)) n) ->
  st_fillw s n = set_insert (set_strstart R (ds_strstart R + n)) (ds_insert R + MIN n (wrap32 (ds_w_size R - ds_insert R))).
Proof.
  intros s n R Hn HR. subst R. unfold st_fillw. replace (negb (n =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; exact Hn).
  destruct (read_buf s (RB_window (ds_strstart s)) n) as [R x]. reflexivity.
Qed.

Section READ2.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HADL : adler32_stmt.

Definition KFING (Q : machine_state -> Prop) (X : deflate_state) : Prop := TK10G L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_FINAL (ds_strstart X) X.


Lemma sto_hw2G : forall (Q : machine_state -> Prop) (Y : deflate_state)
    (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
  STOINVG L WS HS LB flush rest0 lo r me Y m' -> 0 <= ds_strstart Y < 2^32 -> 0 <= ds_high_water Y < 2^64 ->
  KFING Q (hw_st Y) ->
  evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 y9 y10 (wz (ds_strstart Y)) y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31)
                  F (wz Z_STO_FIN2) fc None m' (seg_rom usegs)).
Proof using CTX inp.
  intros until m'. intros INV RSTR RHW K.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR. unfold Z_STO_FIN2, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. below_openG BEL. pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  open_DSTG ST. open_D GD. unfold sto_WG, slow_WG in MU.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zstep. zstep. zstep. rewrite (Z.mod_small (ds_strstart Y)) by lia. zs.
  br_cases K1.
  -
    replace (wz (ds_strstart Y)) with (wz (ds_strstart (hw_st Y))) by (destruct (hw_st_facts Y) as (E & _); rewrite E; reflexivity).
    unfold KFING in K. eapply K.
    unfold hw_st. replace (ds_high_water Y <? ds_strstart Y) with false by (symmetry; apply Z.ltb_ge; exact K1).
    split; [split; [exact ZS|]|].
    { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY | exact GEO]. }
    split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [exact DOUT|]. split; [exact RM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
  - zs. name_mem mB.
    replace (wz (ds_strstart Y)) with (wz (ds_strstart (hw_st Y))) by (destruct (hw_st_facts Y) as (E & _); rewrite E; reflexivity).
    unfold KFING in K. eapply K.
    unfold hw_st. replace (ds_high_water Y <? ds_strstart Y) with true by (symmetry; apply Z.ltb_lt; exact K1).
    tr_groupsG MUf WMf.
    split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
    { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS| exact LAY | exact GEO]. }
    split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|].
    split; [exact RM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.

Variables (Q : machine_state -> Prop) (X3 : deflate_state) (have : Z).
Let n := fmin have (cs_avail_in (ds_strm X3)).
Hypothesis HV3 : so_inv X3.
Hypothesis TIE : din_tie inp X3.
Hypothesis WSh : ds_w_size X3 = WS.
Hypothesis RAI : cs_avail_in (ds_strm X3) < 2^31.
Hypothesis RHV : 0 <= have /\ ds_strstart X3 + have <= (2 * WS).
Hypothesis K : KFING Q (hw_st (st_fillw X3 n)).

Lemma sto_read2G : KRD2G L WS HS LB flush ai0 rest0 lo r F fc me Q X3 have.
Proof using All.
  unfold KRD2G. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR. unfold Z_STO_RD2, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'. pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof (vi_str _ HV3) as Vstr. pose proof (vi_bs _ HV3) as Vbs. pose proof (vi_ins _ HV3) as Vins. pose proof (vi_hw _ HV3) as Vhw.
  pose proof (vi_ni _ HV3) as Vni. pose proof (vi_inlen _ HV3) as Vinl. pose proof (vi_ai _ HV3) as Vai. pose proof (vi_wrap _ HV3) as Vwr.
  pose proof (vi_ad _ HV3) as Vad. pose proof (vi_ti _ HV3) as Vti.
  destruct TIE as [TIE1 TIE2]. rewrite TIE1, arr_len_of_list in Vinl. rewrite WSh in Vstr, Vins.
  open_DSTG ST. open_A GA. open_D GD. open_zs ZS. unfold sto_WG, slow_WG in MU. unfold KFING in K.
  zstep. zs.
  pose proof (lgo_S _ _ _ _ LAY) as LSF. destruct LSF as (LS1 & LS2 & LS3).
  assert (LSa : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  if_cases K1; zify_cond K1; rewrite ?unsigned_lit in K1 by lia.
  { exfalso; lia. }
  zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
  { exfalso; apply K2; exact LSa. }
  zs. zstep.
  join_x18G (wz n) (symaddr (Symbols.Ubsan.s_deflate_stored + 0x5b4)%Z).
  { br_cases K3.
    - replace (wz n) with (wz have) by (f_equal; subst n; unfold fmin; destruct (Z.ltb_spec (cs_avail_in (ds_strm X3)) have); lia). apply evt_done. reflexivity.
    - zstep. replace (wz n) with (wz (cs_avail_in (ds_strm X3))) by (f_equal; subst n; unfold fmin; destruct (Z.ltb_spec (cs_avail_in (ds_strm X3)) have); lia).
      apply evt_done. reflexivity. }
  intros ms' ->.
  assert (RN : 0 <= n <= have /\ n <= cs_avail_in (ds_strm X3)) by (subst n; apply fmin_range; lia).
  zstep. if_cases K5; zify_cond K5; rewrite ?unsigned_lit in K5 by lia.
  {
    assert (En : n = 0) by lia. rewrite En, st_fillw_0 in K.
    eapply (sto_hw2G Q X3); [exact INV| lia| lia| exact K]. }
  assert (RNp : 0 < n <= cs_avail_in (ds_strm X3)) by lia.
  pose proof (st_fillw_facts X3 n RNp) as [EFS EFH].
  pose proof (sto_dinG _ _ _ _ _ _ _ _ _ CTX m' MU) as DIN.
  zstep. zs. zs. zs.
  assert (MS1 : ds_strstart X3 mod 4294967296 = ds_strstart X3) by (apply Z.mod_small; lia).
  zstep. if_cases K6; rewrite ?MS1 in K6; zify_cond K6; rewrite ?unsigned_lit in K6 by lia.
  { exfalso; lia. }
  zs. zs. zs. zstep.
  replace (0 <? dl_Aw L) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (ds_strstart X3 mod 4294967296 + dl_Aw L <? 1) with false by (symmetry; apply Z.ltb_ge; rewrite Z.mod_small by lia; lia).
  cbn [Z.b2z Z.lxor]. change (Z.lxor 1 0) with 1. if_false.
  zs. zs.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  pose proof INV as INV0. destruct INV as (DRc & SZc & DOUTc & RMc & FRc & STKc & MUc & WMc & MIc). clear MUc. unfold sto_frame in FRc. unfold dout in DOUTc. pose proof (outv_length rest0 (ds_strm X3) (unbox _ RMc)) as OL.
  rewrite (Z.add_comm (ds_strstart X3 mod 4294967296) (dl_Aw L)), MS1.
  pose proof (tcg_sp16 _ _ _ _ _ _ _ _ _ CTX) as SP16. pose proof (lng_win _ LENS) as LNW0.
  call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbuf.read_buf_win_specGw HADL L WS HS LB X3 inp (Z.of_nat (length rest0)) lo n (ds_strstart X3) (dl_Aw L + ds_strstart X3)).
  all: try first [assumption | reflexivity | lia | (unfold Z_READBUF_STACK in *; lia) | eassumption].
  all: try (rewrite ESP; assumption).
  all: try (rewrite ESP; lia).
  all: try (rewrite ESP; unfold dlay_belowG; repeat split; lia).
  rewrite ESP in PC.
  try clear GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS. try clear hA1 hA2 hA3 hA4 hA5 hD0 hD1 hD2 hD3 hD4 zp1 zp2 zp3 zresv.
  destruct PC0 as (ZS1 & ST1). pose proof (stg_lay _ _ _ _ ST1) as LAY1.
  open_DSTG ST1. open_A GA. open_D GD. open_zs ZS1.
  pose proof (read_buf_small X3 (ds_strstart X3) n) as RBS. cbv zeta in RBS.
  pose proof (rb_wsize_sG X3 (ds_strstart X3) n) as RBW. pose proof (rb_hsize_sG X3 (ds_strstart X3) n) as RBH. pose proof (rb_lbsize_sG X3 (ds_strstart X3) n) as RBL.
  set (R1 := fst (read_buf X3 (RB_window (ds_strstart X3)) n)) in *.
  destruct RBS as (S1 & S2 & S3 & S4 & S5 & S6 & S7).
  assert (Esnd : (read_buf X3 (RB_window (ds_strstart X3)) n).2 = n) by (rewrite S1; unfold rb_len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm X3))); lia).
  rewrite Esnd. rewrite S4 in *.
  zs. zs. zs. zs. zs.
  rewrite RBW, S5, WSh.
  assert (EIA : 0 <= ds_insert X3 <= WS) by lia.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968)] x13) as MUg. pose proof (wmono_refl usegs x13) as WMg.
  zs. zstep.
  remember (if n <? WS - ds_insert X3 then n else WS - ds_insert X3) as mn eqn:Emn.
  join_x18G (wz mn) (symaddr (Symbols.Ubsan.s_deflate_stored + 0x604)%Z).
  { br_cases K3.
    - replace (wz mn) with (wz n) by (f_equal; rewrite Emn; destruct (Z.ltb_spec n (WS - ds_insert X3)); lia). apply evt_done. reflexivity.
    - zstep. replace (wz mn) with (wz (WS - ds_insert X3)) by (f_equal; rewrite Emn; destruct (Z.ltb_spec n (WS - ds_insert X3)); lia).
      apply evt_done. reflexivity. }
  intros ms' ->.
  zs. zs. name_mem mB. tr_groupsG MUg WMg.
  replace (wz (ds_strstart X3 + n)) with (wz (ds_strstart (st_fillw X3 n))) by (rewrite EFS; reflexivity).
  assert (EY : MIN n (wrap32 (ds_w_size R1 - ds_insert R1)) = mn).
  { unfold MIN. rewrite wrap32_mod, Z.mod_small by (rewrite RBW, S5, WSh; lia). rewrite RBW, S5, WSh, Emn. destruct (Z.ltb_spec n (WS - ds_insert X3)), (Z.ltb_spec (WS - ds_insert X3) n); lia. }
  eapply (sto_hw2G Q (st_fillw X3 n)); [| rewrite EFS; lia | rewrite EFH; lia | exact K].
  rewrite (st_fillw_rbG X3 n R1) by (try lia; reflexivity). rewrite EY, S5. rewrite S4 in *.
  split; [split|].
  - eexists _, _, _, _; unfold zs_call_cells, zs_priv_cells; cbn [app]; dsred; close_cells ZS1.
  - constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD
                   | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                   | first [exact Gwin| (dsred; exact Gwin)]| first [exact Gprev| (dsred; exact Gprev)]| first [exact Ghead| (dsred; exact Ghead)]| first [exact Gpend| (dsred; exact Gpend)]
                   | first [exact LENS| (dsred; exact LENS)| (destruct LENS; constructor; dsred; assumption)]| first [exact LAY1| (dsred; exact LAY1)]| (match goal with H : geoG _ |- _ => exact H end)].
  - assert (EO : cs_out_rev (ds_strm (set_insert (set_strstart R1 (ds_strstart X3 + n)) (ds_insert X3 + mn))) = cs_out_rev (ds_strm X3))
      by (dsred; apply rb_out_sG).
    split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [unfold dout; unfold outv; rewrite EO; exact DOUTc|].
    split; [constructor; rewrite EO; exact (unbox _ RMc)|].
    split; [exact FRc|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.
End READ2.
