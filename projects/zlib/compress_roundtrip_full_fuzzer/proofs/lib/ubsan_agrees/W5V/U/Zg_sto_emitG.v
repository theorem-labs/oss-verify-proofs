(** * W5V.U.Zg_sto_emitG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_sto_emit.v, source md5                                 , mover md5                                  *)
                                                  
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpendG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_headG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel TrSmallModel DeflateSafe
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_emit: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_COPY : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x230)%Z).

Lemma dlay_below_lowerG : forall L WS HS LB lo hi hi', dlay_belowG L WS HS LB lo hi -> hi' <= hi -> dlay_belowG L WS HS LB lo hi'.
Proof. intros L WS HS LB lo hi hi' H Hle. unfold dlay_belowG in *. lia. Qed.










Lemma fp_ok_of_soG : forall s, so_fp_ok (ds_lit_bufsize s * 4) s -> fp_ok s.
Proof.
  intros s H. unfold so_fp_ok in H. cbv zeta in H. destruct H as [B (P1 & P2 & P3 & P4 & P5 & P6)].
  unfold fp_ok. cbv zeta. split; [exact B|]. cbv zeta.
  split; [split; lia|]. split; [exact P3|]. split; [exact P4|]. split; [exact P5| exact P6].
Qed.

Ltac pb_store'G ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

Section EMIT.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmtG.
Hypothesis HTFB : tr_flush_bits_stmtG.

Definition KCOPYG (Q : machine_state -> Prop) (X X4 : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X4 m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 (sb_lastv X flush) r y1 y5 y6 y7 (wz (ds_strstart X - ds_block_start X)) y10 y11 y12 y13 y14 y15 y16 y17 (wz (sb_len X)) y20 y28 y29 y30 y31)
                    F (wz Z_STO_COPY) fc None m' (seg_rom usegs)).

Variables (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 2 * WS.
Hypothesis LBS : ds_lit_bufsize X = LB.
Hypothesis HH : sb_hdr X <= cs_avail_out (ds_strm X).
Hypothesis EOK : so_emit_ok X flush.
Hypothesis RM4 : Box (length (cs_out_rev (ds_strm (st_emit1 X flush))) <= length rest0)%nat.
Hypothesis KC : KCOPYG Q X (st_emit1 X flush).

Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).

Ltac bdec1G := match goal with
 | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia) | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
 | |- context [?a =? ?b] => first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia) | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ]
 end.

Lemma patb0G : forall len, bv_unsigned (wz len) mod 2^8 = wrap8 len mod 2^8.
Proof. intros len. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma patb1G : forall len, 0 <= len -> bv_unsigned (wz (Z.shiftr len 8)) mod 2^8 = wrap8 (Z.shiftr len 8) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. bits8. Qed.
Lemma patb2G : forall len, 0 <= len -> bv_unsigned (wz (Z.lxor len 18446744073709551615)) mod 2^8 = wrap8 (Z.lnot len) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. change 18446744073709551615 with (Z.ones 64). bits8. Qed.
Lemma patb3G : forall len, 0 <= len ->
  bv_unsigned (wz (Z.shiftr (Z.lxor len 18446744073709551615) 8)) mod 2^8 = wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8) mod 2^8.
Proof. intros len H. rewrite lo8_unsigned_wz. unfold wrap32. change 18446744073709551615 with (Z.ones 64). change 4294967295 with (Z.ones 32). bits8. Qed.

Lemma patb1'G : forall len, 0 <= len < 2^31 -> bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 len) 8))) mod 2^8 = wrap8 (Z.shiftr len 8) mod 2^8.
Proof.
  intros len H.
  assert (E : bv_wrap 32 len = len) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
  assert (B : 0 <= Z.shiftr len 8 < 2^31) by (rewrite Z.shiftr_div_pow2 by lia; split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite E, (bv_swrap32_id (Z.shiftr len 8)) by lia.
  apply patb1G. lia.
Qed.

Lemma sw_low8G : forall V, 0 <= V -> bv_swrap 32 (Z.shiftr (bv_wrap 32 V) 8) mod 2^8 = Z.shiftr V 8 mod 2^8.
Proof.
  intros V H.
  assert (E : bv_wrap 32 V = Z.land V (Z.ones 32)).
  { unfold bv_wrap, bv_modulus. rewrite Z.land_ones by lia. reflexivity. }
  rewrite E, Z.shiftr_land.
  change (Z.shiftr (Z.ones 32) 8) with 16777215.
  assert (B1 : - 2^31 <= Z.land (Z.shiftr V 8) 16777215 < 2^31).
  { split.
    - assert (0 <= Z.land (Z.shiftr V 8) 16777215) by (apply Z.land_nonneg; right; lia). lia.
    - change 16777215 with (Z.ones 24); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (Z.shiftr V 8) (2^24) ltac:(lia)). lia. }
  rewrite (bv_swrap32_id _ B1).
  rewrite <- Z.land_ones by lia. rewrite <- Z.land_ones by lia.
  rewrite <- Z.land_assoc. f_equal; vm_compute; try reflexivity.
Qed.

Lemma patb3'G : forall len, 0 <= len -> bv_unsigned (wz (bv_swrap 32 (Z.shiftr (bv_wrap 32 (Z.lxor len 18446744073709551615)) 8))) mod 2^8 = wrap8 (Z.shiftr (wrap32 (Z.lnot len)) 8) mod 2^8.
Proof.
  intros len H.
  rewrite lo8_unsigned_wz, sw_low8G by (apply Z.lxor_nonneg; split; intros; lia).
  rewrite <- (patb3G len H). rewrite lo8_unsigned_wz. reflexivity.
Qed.

Lemma zg_last_andG : forall Y fl, sb_lastv Y fl = Z.land (if fl =? Z_FINISH then 1 else 0) (sb_lastv Y Z_FINISH mod 18446744073709551616).
Proof.
  intros Y fl. unfold sb_lastv.
  destruct (fl =? Z_FINISH) eqn:E; destruct (sb_len Y =? wrap32 (sb_left Y + cs_avail_in (ds_strm Y))) eqn:E2;
    unfold Z_FINISH in *; cbn; reflexivity.
Qed.

Lemma sto_emitG : KEMITG L WS HS LB flush ai0 rest0 lo r F fc me Q X.
Proof using All.
  unfold KEMITG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & FR & STK & MU & WM & MI). sto_geo DR SZ. unfold Z_STO_EMIT, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_openG BEL'.
  pose proof (tcg_io _ _ _ _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_openG IO'.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  destruct EOK as (BI0 & RP1 & FPOK). rewrite LBS, (Z.mul_comm LB 4) in BI0, RP1, FPOK.
  remember (sb_lastv X flush) as last eqn:Elast.
  pose proof (sb_lastv_range X flush) as Rlast. rewrite <- Elast in Rlast.
  do 6 zstep.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  unfold sto_WG, slow_WG in MU.
  unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) (unbox _ RM)) as OL. open_zs ZS.
  call (HTSB L WS HS LB X None 0 last lo).
  1:{ exact ST. } 1:{ exact SZ. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. eapply dlay_below_lowerG; [exact BEL| lia]. }
  1:{ exact BI0. } 1:{ lia. } 1:{ intros C; exfalso; apply C; reflexivity. } 1:{ exact I. } 1:{ lia. } 1:{ exact Rlast. }
  1:{ reflexivity. } 1:{ reflexivity. } 1:{ reflexivity. } 1:{ rewrite Elast. f_equal. symmetry. apply zg_last_andG. }
  name_mem m1. rewrite ESP in PC. rename PC into STK1. clear ST.
  assert (HX1 : exists X1, X1 = tr_stored_block X None 0 last) by (eexists; reflexivity). destruct HX1 as [X1 EX1].
  pose proof (sb_keep X None 0 last) as KK. cbv zeta in KK. rewrite <- EX1 in KK, RP1, FPOK, POST, PC0. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
  rename POST into SZ1. rename PC0 into POST. open_DSTG POST. open_A GA. open_pendG Gpend. pose proof (lng_pend _ LENS) as LNP.
  pose proof (munch_refl [(dl_Ab L, dl_Ab L + 4 * LB)] m1) as MUf. pose proof (wmono_refl usegs m1) as WMf.
  zstep. zstep. zstep. zstep.
  zstep. br_cases Kc1. { revert Kc1; do 8 (try bdec1G); cbn; intro Kc1; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc1; rewrite ?unsigned_lit in Kc1 by lia; lia. }
  zstep. zstep. zstep.
  zstep. br_cases Kc2. { revert Kc2; do 8 (try bdec1G); cbn; intro Kc2; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc2; rewrite ?unsigned_lit in Kc2 by lia; lia. }
  zstep. br_cases Kc3. { revert Kc3; do 8 (try bdec1G); cbn; intro Kc3; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc3; rewrite ?unsigned_lit in Kc3 by lia; lia. }
  pb_store'G Gpend (dl_Ab L) (ds_pending X1 - 4) (wrap8 (sb_len X)) ltac:(apply patb0G).
  zstep. zstep. zstep. zstep.
  zstep. br_cases Kc4. { revert Kc4; do 8 (try bdec1G); cbn; intro Kc4; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc4; rewrite ?unsigned_lit in Kc4 by lia; lia. }
  zstep. zstep. zstep.
  zstep. br_cases Kc5. { revert Kc5; do 8 (try bdec1G); cbn; intro Kc5; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc5; rewrite ?unsigned_lit in Kc5 by lia; lia. }
  zstep. br_cases Kc6. { revert Kc6; do 8 (try bdec1G); cbn; intro Kc6; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc6; rewrite ?unsigned_lit in Kc6 by lia; lia. }
  zstep.
  pb_store'G Gpend (dl_Ab L) (ds_pending X1 - 3) (wrap8 (Z.shiftr (sb_len X) 8)) ltac:(apply patb1'G; lia).
  zstep. zstep. zstep. zstep.
  zstep. br_cases Kc7. { revert Kc7; do 8 (try bdec1G); cbn; intro Kc7; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc7; rewrite ?unsigned_lit in Kc7 by lia; lia. }
  zstep. zstep. zstep.
  zstep. br_cases Kc8. { revert Kc8; do 8 (try bdec1G); cbn; intro Kc8; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc8; rewrite ?unsigned_lit in Kc8 by lia; lia. }
  zstep. br_cases Kc9. { revert Kc9; do 8 (try bdec1G); cbn; intro Kc9; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc9; rewrite ?unsigned_lit in Kc9 by lia; lia. }
  zstep.
  pb_store'G Gpend (dl_Ab L) (ds_pending X1 - 2) (wrap8 (Z.lnot (sb_len X))) ltac:(apply patb2G; lia).
  zstep. zstep. zstep. zstep.
  zstep. br_cases Kc10. { revert Kc10; do 8 (try bdec1G); cbn; intro Kc10; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc10; rewrite ?unsigned_lit in Kc10 by lia; lia. }
  zstep. zstep. zstep.
  zstep. br_cases Kc11. { revert Kc11; do 8 (try bdec1G); cbn; intro Kc11; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc11; rewrite ?unsigned_lit in Kc11 by lia; lia. }
  zstep. br_cases Kc12. { revert Kc12; do 8 (try bdec1G); cbn; intro Kc12; rewrite ?Z.lxor_0_r, ?Z.lxor_0_l, ?Z.lxor_nilpotent in Kc12; rewrite ?unsigned_lit in Kc12 by lia; lia. }
  zstep.
  pb_store'G Gpend (dl_Ab L) (ds_pending X1 - 1) (wrap8 (Z.shiftr (wrap32 (Z.lnot (sb_len X))) 8)) ltac:(apply patb3'G; lia).
  name_mem mB.
  assert (EA4 : exists X2, X2 = sb_patch X1 (sb_len X)) by (eexists; reflexivity). destruct EA4 as [X2 EX2].
  pose proof (sb_patch_keep X1 (sb_len X)) as KK2. rewrite <- EX2 in KK2. destruct KK2 as (K2s & K2w & K2ws & K2hs & K2lbs & K2bs & K2str & K2p & K2wr & K2bv).
  rewrite <- EX2 in FPOK.
  assert (EST : st_emit1 X flush = flush_pending X2) by (unfold st_emit1; rewrite <- Elast, <- EX1, <- EX2; reflexivity).
  rewrite EST in KC, RM4.
  assert (LB2 : ds_lit_bufsize X2 = LB) by (rewrite K2lbs, K1lbs; exact LBS).
  assert (FP2 : fp_ok X2) by (apply fp_ok_of_soG; rewrite LB2, (Z.mul_comm LB 4); exact FPOK).
  tr_groupsG MUf WMf.
  assert (ST2 : DSTG mB L X2).
  { rewrite EX2. unfold sb_patch. cbv zeta.
    destruct LENS as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
    constructor; [exists hA1, hA2, hA3, hA4, hA5; exact GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| | exact LAY0 | exact GEO].
    constructor; [exact l1| exact l2| exact l3| exact l4| exact l5| exact l6| exact l7| exact l8| exact l9| exact l10| exact l11| exact l12| ].
    dsred. rewrite !arr_len_set. exact LNP. }
  clear MUf WMf. unfold sto_frame in FR.
  zstep. zstep.
  assert (ES2 : ds_strm X2 = ds_strm X) by (rewrite K2s; exact K1s).
  call (flush_pending_specG HTFB L WS HS LB X2 rest0 (zlength inp) lo).
  1:{ split; [exists zp1, zp2, zp3, zresv; rewrite ES2; exact ZS | exact ST2]. }
  1:{ unfold dszG in *. repeat split; lia. }
  1:{ unfold dout. rewrite ES2. exact DOUT. }
  1:{ match goal with H : mem_inv usegs _ |- _ => exact H end. }
  1:{ rewrite ESP. exact STK1. }
  1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. eapply dlay_below_lowerG; [exact BEL| lia]. }
  1:{ exact IO. }
  1:{ exact FP2. }
  1:{ rewrite ES2. exact RAO. }
  1:{ exact (unbox _ RM4). }
  1:{ reflexivity. }
  unfold KCOPYG in KC. subst last. rewrite <- zg_last_andG. eapply KC.
  unfold STOINVG.
  repeat match goal with H : DREPG _ _ _ |- _ => destruct H end.
  repeat match goal with H : DSTG _ _ _ |- _ => destruct H end.
  try (match goal with H : stk usegs _ lo (bv_unsigned (wz _)) |- _ => rewrite ESP in H end).
  repeat (first [assumption | exact RM4 | split]); try exact RM4; try (rewrite ESP; assumption); try (unfold sto_WG, slow_WG; assumption).
  all: try (destruct (dlay_rangesG _ _ _ _ (proj1 LAY)) as [[A1 A2] _]; lia).
  all: try lia.
  all: try (unfold dsC_cells; cbn; destruct (dlay_rangesG _ _ _ _ (proj1 LAY)) as [[A1 A2] _]; lia).
  all: match goal with |- ?G => fail 0 "REMAIN" G end.
  Qed.

End EMIT.
