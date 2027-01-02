(** * W5H.U.Zg_sto_rdoG — the wrap-2 twin of W5V.U.Zg_sto_rdoG at zlib 1.4 (                 ,                        's 1.4
      W5V text without its wrap <> 2 restriction, over W5H's wrap-any read_buf model); from: U G copy of                    at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                    md5                                  *)
(* w5u-carry (       ): U/Zg_sto_rdo.v, source md5                                 , mover md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_readbuf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fw_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbuf.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbufGo.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_headG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_emitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_copyG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel ZChkAdl AdlerModel
     RefDeflFast1 RefDeflFastM RefDeflStored1 RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_rdoG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_defl_iface2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fast_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbuf.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_slow_frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Z_defl_ifaceGw.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_rdo: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition rdo_strmG (s : deflate_state) (l : list Z) (n : Z) : cstrm :=
  let st := rbo_strm s l n in cset_total_out (cset_avail_out st (cs_avail_out st - n)) (wrap64 (cs_total_out st + n)).







Lemma st_rdo_rdoG : forall s n, 0 < n <= cs_avail_in (ds_strm s) ->
  st_rdo s n = set_strm s (rdo_strmG s (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) n).
Proof.
  intros s n Hn. unfold st_rdo.
  replace (negb (n =? 0)) with true by (symmetry; apply Bool.negb_true_iff; apply Z.eqb_neq; lia).
  rewrite (read_buf_eqo_any s n n) by (first [unfold rb_len; symmetry; apply rb_len_eq; exact Hn | unfold rb_len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia]).
  first [reflexivity | (unfold rdo_strmG; destruct s; reflexivity)].
Qed.

Ltac kill_brG K := exfalso; first [lia
  | (rewrite ?unsigned_lit in K by lia; lia)
  | (rewrite ?Z.mod_small in K by lia; rewrite ?unsigned_lit in K by lia; lia)
  | (let T := type of K in idtac "DBGK" T; fail 2)].

(**                      the read into next_out is W5H's every-wrap G contract [read_buf_out_specGw]; its post names
    W5H's [rbo_zs], whose [rbn_adler] also covers wrap 2.         (W5H twin): here that IS the model (W5H's rbo_zs and
    rbn_adler are the imported ones), so W5V's bridge lemma rbo_zs_w5h is not restated. *)

Section RDO.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HADL : adler32_stmt.

Definition KLATCHG (Q : machine_state -> Prop) (last : Z) (X6 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X6 m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 last r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31)
                    F (wz Z_STO_LATCH) fc None m' (seg_rom usegs)).

Variables (Q : machine_state -> Prop) (last : Z) (X5 : deflate_state) (n : Z).
Hypothesis TIE : din_tie inp X5.
Hypothesis HV5 : so_inv X5.
Hypothesis RWR : 0 <= ds_wrap X5 <= 2.
Hypothesis RAD : 1 <= ds_wrap X5 -> 0 <= cs_adler (ds_strm X5) < 2^64.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X5) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X5) < 2^31.
Hypothesis RNI : 0 <= cs_next_in (ds_strm X5).
Hypothesis RINL : cs_next_in (ds_strm X5) + cs_avail_in (ds_strm X5) <= zlength inp.
Hypothesis RTI : 0 <= cs_total_in (ds_strm X5) < 2^64.
Hypothesis RN : n = 0 \/ (0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5)).
Hypothesis RM6 : Box (length (cs_out_rev (ds_strm (st_rdo X5 n))) <= length rest0)%nat.
Hypothesis KL : KLATCHG Q last (st_rdo X5 n).

Lemma sto_rdoG : KRDOG L WS HS LB flush ai0 rest0 lo r F fc me Q last X5 n.
Proof using All.
  unfold KRDOG. intros until m'. intros INV. pose proof KL as KL'. unfold KLATCHG in KL'. unfold Z_STO_RDO, stoRG.
  assert (RNz : 0 <= n < 2^31) by lia.
  zstep. br_cases K.
  { assert (En : n = 0) by lia. rewrite En, st_rdo_0 in KL'. unfold stoRG in KL'. eapply KL'. exact INV. }
  assert (RN' : 0 < n <= cs_avail_in (ds_strm X5) /\ n <= cs_avail_out (ds_strm X5)) by lia. clear RN.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. pose proof FR as RW0. unfold sto_frame in FR.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (tcg_sp16 _ _ _ _ _ _ _ _ _ CTX) as SP16.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof DR as DR0. destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  destruct (lgo_S _ _ _ _ LAY) as (_ & LSm & _). assert (AL : Z.land (dl_S L) 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2^3) with 8; lia).
  pose proof (sto_dinG _ _ _ _ _ _ _ _ _ CTX m' MU) as DIN.
  pose proof ST as ST0. pose proof ZS as ZS0.
  open_DSTG ST. open_A GA. open_zs ZS.
  zstep. zstep. br_cases K1.
  1:{ exfalso; lia. }
  zstep. zstep. br_cases K2.
  1:{ exfalso; exact (K2 AL). }
  zstep. zstep.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  unfold sto_WG, slow_WG in MU.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(lo, bv_unsigned (wz (bv_unsigned (r_sp r) + -112))); (dl_S L, dl_S L + 112); (dl_NO L, dl_NO L + Z.of_nat (length rest0))] mc) as MUf;
    pose proof (wmono_refl usegs mc) as WMf end.
  assert (KLn : (length (cs_out_rev (ds_strm X5)) + Z.to_nat n <= length rest0)%nat).
  { pose proof (unbox _ RM6) as R6. rewrite (st_rdo_eq X5 n) in R6 by lia. unfold st_rbfin, rb_mid in R6.
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; dsred in R6; rewrite cs_emit_out_len, arr_slice_length' in R6; dsred in R6; lia. }
  zstep.
  call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbufGo.read_buf_out_specGw HADL L WS HS LB X5 inp rest0 lo n (dl_NO L + Z.of_nat (length (cs_out_rev (ds_strm X5))))).
  all: try first [assumption | reflexivity | lia | (unfold Z_READBUF_STACK in *; lia) | eassumption].
  all: try (rewrite ESP; assumption).
  all: try (rewrite ESP; lia).
  all: try (rewrite ESP; unfold dlay_belowG; repeat split; lia).
  all: try (rewrite ESP; rewrite Z.add_mod by lia; rewrite SP16; reflexivity).
  all: try (pose proof (unbox _ RM6) as R6; rewrite (st_rdo_eq X5 n) in R6 by lia; unfold st_rbfin, rb_mid in R6;
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; dsred in R6; rewrite cs_emit_out_len, arr_slice_length' in R6; dsred in R6; lia).
  rewrite ESP in *.
  replace (rb_len X5 n) with n in * by (unfold rb_len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm X5))); lia).
  replace (n =? 0) with false in * by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta in *.
  destruct PC0 as (p1 & p2 & p3 & resv & ZS2). unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5H.U.Zg_readbuf.rbo_zs in ZS2.
  try clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS.
  pose proof PC1 as ST1. open_DSTG ST1.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (munch_refl [(dl_S L, dl_S L + 112)] mc) as MUs;
    pose proof (wmono_refl usegs mc) as WMs end.
  zstep. zstep. br_cases K3.
  1:{ exfalso; lia. }
  zstep. zstep. br_cases K4.
  1:{ exfalso; exact (K4 AL). }
  zstep. zstep. zstep. zstep. zstep. br_cases K5.
  1:{ kill_brG K5. }
  zstep. br_cases K6.
  1:{ kill_brG K6. }
  zstep. br_cases K7.
  1:{ kill_brG K7. }
  zstep. zstep. zstep. zstep. zs. zs. zs. zstep.
  tr_groupsG MUs WMs.
  rewrite (st_rdo_rdoG X5 n) in KL' by lia.
  unfold stoRG in KL'. eapply KL'.
  assert (Ll : length (arr_slice (cs_input (ds_strm X5)) (cs_next_in (ds_strm X5)) n) = Z.to_nat n) by apply arr_slice_length'.
  split; [split|].
  - eexists _, _, _, _. unfold zs_call_cells, zs_priv_cells. cbn [app]. unfold rdo_strmG, rbo_strm, rbn_adler in *.
    destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)]; dsred; unfold cs_emit; dsred; rewrite ?rev_append_rev, ?length_app, ?length_rev, ?Ll;
    first [close_cells ZS2 | (let T := type of ZS2 in idtac "DBGZS" T; match goal with |- ?G => idtac "DBGG" G end; fail 1)].
    all: try (rewrite ?wrap64_mod; first [cell_eq | (f_equal; lia)]).
    all: try (rewrite ?unsigned_lit by lia; rewrite (Z_dkit.bv_swrap32_id (cs_avail_out (ds_strm X5) - n)) by lia; reflexivity).
  - constructor; [exact GA0| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lensG LENS | exact LAY0 | exact GEO].
  - split; [first [exact SZ | exact SZc | (unfold dszG in *; dsred; repeat split; lia)]|]. split; [unfold dout in *; unfold rdo_strmG, rbo_strm; destruct (ds_wrap X5 =? 1); [|destruct (ds_wrap X5 =? 2)];
      (apply (u8arr_transport usegs _ _ _ _ _ POST MUs WMs); cbn [disjoint_from];
       rewrite ?outv_length by (rewrite ?cs_emit_out_len, ?Ll; lia); first [lia | slia | (let T := match goal with |- ?G => G end in idtac "DBGD" T; fail 1)])|].
    split; [rewrite <- (st_rdo_rdoG X5 n) by lia; exact RM6|].
    split; [first [exact FR | (unfold sto_frame; exact FR)]|]. split; [assumption|]. split; [unfold sto_WG, slow_WG; first [exact MU | assumption]|]. split; [first [exact WM | assumption]| assumption].
Qed.
End RDO.
