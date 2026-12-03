(*         restore_r1: the       TACTIC text restored over         's conv_large_r1 text; hex and decimal literals moved old ubsan link -> v6 by reloc_map_r3 *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                    md5                                  *)
(* w5u-carry (       ): U/Zg_sto_fin.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_flushpend OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_readbuf OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_ole OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_head OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_emit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_read2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk SendModel FillWinModel TrSmallModel DeflateSafe
     RefDeflFast1 RefDeflFastM RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7 RefDeflStored8 RefDeflStored9 RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_fin: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_EMITF : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6b4)%Z).
Definition Z_STO_TSBF : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6fc)%Z).





Ltac join_x18 v pcj :=
  lazymatch goal with
  | |- evt _ _ (MS (TNode ?Lt None (TNode ?A ?o2 (TNode (TNode (TNode TEmpty (Some _) TEmpty) ?o10 ?B) ?o6 ?C))) ?F _ ?fc None ?m ?rom) =>
      eapply (evt_cut usegs (fun ms' => ms' = MS (TNode Lt None (TNode A o2 (TNode (TNode (TNode TEmpty (Some v) TEmpty) o10 B) o6 C))) F (wz pcj) fc None m rom))
  end.

Lemma hdr_srlw : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 3) = Z.shiftr x 3.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
  rewrite E. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 <= x / 2^3 <= x) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]). apply bv_swrap32_id. lia.
Qed.

Ltac dbg := match goal with |- ?G => fail 1 "DBG:" G end.

Lemma hdr_mach2 : forall b, 0 <= b <= 16 ->
  bv_swrap 32 (Z.shiftr (bv_wrap 32 ((bv_unsigned (sx32 (wz b)) + 42) mod 18446744073709551616)) 3) = (b + 42) / 2^3.
Proof.
  intros b Hb. unfold sx32.
  assert (E1 : bv_unsigned (wz b) = b) by (apply unsigned_lit; lia).
  rewrite E1. rewrite (bv_swrap32_id b) by lia.
  assert (E2 : bv_unsigned (wz b) = b) by exact E1. rewrite E2. rewrite Z.mod_small by lia.
  rewrite hdr_srlw by lia. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma lxor_sign : forall x, 0 <= x < 9223372036854775808 -> Z.lxor x 9223372036854775808 = x + 9223372036854775808.
Proof.
  intros x H. symmetry. apply Z.add_nocarry_lxor. apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0. change 9223372036854775808 with (2^63) in *. rewrite Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 63 n) as [E|E]; [|rewrite andb_false_r; reflexivity].
  subst n. rewrite <- (Z.mod_small x (2^63)) by lia. rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Ltac b2zr := match goal with |- context [Z.b2z ?c] => destruct c end; cbn; lia.
Ltac b2zc := repeat match goal with |- context [Z.b2z (?a <? ?b)] => destruct (Z.ltb_spec a b) end; cbn [Z.b2z] in *; try lia.
Ltac ubc K := rewrite ?lxor_sign in K by lia; rewrite ?unsigned_lit in K by b2zr; revert K; b2zc.

Lemma sx32_small : forall t, 0 <= t < 2^31 -> sx32 (wz t) = wz t.
Proof.
  intros t H. unfold sx32. assert (E1 : bv_unsigned (wz t) = t) by (apply unsigned_lit; lia).
  rewrite E1. rewrite (bv_swrap32_id t) by lia. reflexivity.
Qed.

Ltac kc K := rewrite ?sx32_small in K by lia; rewrite ?Z.add_0_r in K; rewrite ?bv_swrap32_id in K by lia; rewrite ?unsigned_lit in K by lia.
Ltac bdec1 := match goal with
 | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia) | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
 | |- context [?a <=? ?b] => first [ replace (a <=? b) with true by (symmetry; apply Z.leb_le; lia) | replace (a <=? b) with false by (symmetry; apply Z.leb_gt; lia) ]
 | |- context [?a =? ?b] => first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia) | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ]
 end.
Ltac nfc EMB := unfold fin_cond; cbv zeta; rewrite EMB; rewrite wrap32_mod, Z.mod_small by lia; unfold Z_FINISH, Z_NO_FLUSH in *;
  do 12 (try bdec1); cbn; rewrite ?andb_false_r, ?andb_false_l, ?orb_false_r, ?orb_true_r, ?andb_true_r; first [reflexivity | dbg].


Section FIN.
Variables (L : dlay) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctx L inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.
Hypothesis HTSB : tr_stored_block_stmt.
Hypothesis HTFB : tr_flush_bits_stmt.



Lemma sto_epibu : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10 L flush ai0 lz rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) Z_STO_EPIBU code dF.
Proof using CTX.
  intros lz dF code. unfold TK10. intros until m'. intros INV.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR. unfold Z_STO_EPIBU, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. below_open BEL. pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  open_DST ST. open_D GD. unfold sto_W, slow_W in MU.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] m') as MUf. pose proof (wmono_refl usegs m') as WMf.
  zstep. zstep. name_mem mB.
  eapply (sto_epi L flush ai0 inp rest0 lo r F fc me CTX lz dF code).
  tr_groups MUf WMf. unfold STOINV.
  split; [split; [first [exact ZS| eapply dzs_munch; [exact ZS| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|]|].
  { constructor; [exact GA| exact GB| exact GC| eexists _, _, _, _, _; unfold dsD_cells; dsred; close_cells GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| exact LENS| exact LAY]. }
  split; [first [exact DOUT| eapply (dout_munch _ m' mB); [exact DOUT| exact RM| exact MUf| exact WMf| cbn [disjoint_from]; slia]]|].
  split; [exact RM|]. split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| assumption].
Qed.


Variables (X : deflate_state).
Let Q := slow_post_gen r F fc L (fst (st_final X flush)) (bs_code (snd (st_final X flush))) inp rest0 lo me.
Let left := ds_strstart X - ds_block_start X.
Hypothesis HV : so_inv X.
Hypothesis WS : ds_w_size X = 32768.
Hypothesis PBS : ds_pending_buf_size X = 65536.
Hypothesis LBS : ds_lit_bufsize X = 16384.
Hypothesis RAI : cs_avail_in (ds_strm X) < 2^31.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis FOK : so_final_ok X flush.
Hypothesis RMF : Box (length (cs_out_rev (ds_strm (fst (st_final X flush)))) <= length rest0)%nat.



Lemma fin_tsbf : forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (lastv : Z) (m' : mem),
  STOINV L flush rest0 lo r me X m' -> fin_cond X flush = true -> lastv = fin_last X flush ->
  evt usegs Q (MS (stoR L flush ai0 1 r y1 y5 y6 y7 (wz lastv) (wz (dl_Aw L)) (wz (ds_block_start X + dl_Aw L)) (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz Z_STO_TSBF) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WS HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC HLV. subst lastv.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR. unfold Z_STO_TSBF, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_open BEL'. pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  assert (ELEFT : wrap32 (ds_strstart X - ds_block_start X) = left) by (subst left; rewrite wrap32_mod; apply Z.mod_small; lia).
  unfold Q. rewrite st_final_eq, FC, fst_pr, snd_pr.
  assert (RL0 : 0 <= fin_last X flush <= 1) by (unfold fin_last; destruct (_ && _ && _); lia).
  assert (RLEN0 : 0 <= fin_len X <= left /\ fin_len X <= t_have X) by (unfold fin_len, MIN; rewrite ELEFT; destruct (Z.ltb_spec (t_have X) left); lia).
  unfold so_final_ok in FOK. cbv zeta in FOK. rewrite LBS in FOK. change (16384 * 4) with 65536 in FOK.
  remember (fin_last X flush) as last eqn:Elast0.
  remember (fin_len X) as len eqn:Elen0.
  pose proof ST as ST0. open_DST ST. open_A GA. open_zs ZS. unfold sto_W, slow_W in MU.
  zstep. zstep. zstep. zstep. zstep.
  assert (C1 : (ds_block_start X + dl_Aw L <? dl_Aw L) = false) by (apply Z.ltb_ge; lia).
  assert (C2 : (ds_block_start X + 9223372036854775808 <? 9223372036854775808) = false) by (apply Z.ltb_ge; lia).
  br_cases K0.
  1:{ exfalso. rewrite lxor_sign in K0 by lia. rewrite C2, C1 in K0. cbn in K0. change (Z.lxor (Z.lxor 0 0) 1) with 1 in K0. rewrite !unsigned_lit in K0 by lia. discriminate K0. }
  zstep. zstep. zstep. zstep.
  assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -112)) = bv_unsigned (r_sp r) + -112) by (apply unsigned_lit; lia).
  unfold dout in DOUT. pose proof (outv_length rest0 (ds_strm X) (unbox _ RM)) as OL.
  destruct FOK as (BI0 & RP1 & FPOK); [exact FC|].
  call (HTSB L X (Some (ds_block_start X)) len last lo).
  1:{ exact ST0. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ rewrite ESP. eapply dlay_below_lower; [exact BEL| lia]. }
  1:{ exact BI0. } 1:{ exact RP1. } 1:{ intros _ C; discriminate C. } 1:{ cbn [fb_buf_ok]. lia. } 1:{ lia. } 1:{ exact RL0. }
  1:{ reflexivity. } 1:{ unfold tsb_buf_ptr; f_equal; lia. } 1:{ reflexivity. } 1:{ reflexivity. }
  name_mem m1. rewrite ESP in PC. rename PC into STK1. clear ST0. try clear GA. try clear GB. try clear GC. try clear GD. try clear Glt. try clear Gdt. try clear Gbt. try clear Gblc. try clear Gheap. try clear Gdep. try clear Gwin. try clear Gprev. try clear Ghead. try clear Gpend. try clear LENS.
  assert (HX1 : exists X1, X1 = tr_stored_block X (Some (ds_block_start X)) len last) by (eexists; reflexivity). destruct HX1 as [X1 EX1].
  pose proof (sb_keep X (Some (ds_block_start X)) len last) as KK. cbv zeta in KK. rewrite <- EX1 in KK, RP1, FPOK, POST. destruct KK as (K1s & K1w & K1ws & K1hs & K1lbs & K1bs & K1str).
  open_DST POST. open_A GA. rewrite K1bs in GA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212)] m1) as MUf. pose proof (wmono_refl usegs m1) as WMf.
  zstep. zstep. zstep. zstep. zstep.
  br_cases K1c. 1:{ exfalso. ubc K1c. }
  zstep. zstep. name_mem mB.
  assert (HX2 : exists X2, X2 = set_block_start X1 (ds_block_start X1 + len)) by (eexists; reflexivity). destruct HX2 as [X2 EX2].
  rewrite <- EX2 in FPOK.
  assert (K2s : ds_strm X2 = ds_strm X1) by (rewrite EX2; reflexivity).
  apply (dsB_munch m1 mB L X1 [(dl_As L, dl_As L + 212)]) in GB; [ | exact MUf | exact WMf | cbn [disjoint_from]; slia ].
  tr_groups MUf WMf.
  assert (ST2 : DST mB L X2).
  { rewrite EX2, K1bs.
    constructor; [eexists _, _, _, _, _; unfold dsA_cells; dsred; close_cells GA| exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
                 | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS| exact LAY]. }
  clear GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  assert (ES2 : ds_strm X2 = ds_strm X) by (rewrite K2s; exact K1s).
  assert (LB2 : ds_lit_bufsize X2 = 16384) by (rewrite EX2; change (ds_lit_bufsize (set_block_start X1 (ds_block_start X1 + len))) with (ds_lit_bufsize X1); rewrite K1lbs; exact LBS).
  assert (FP2 : fp_ok X2) by (apply (fp_ok_of_so X2 LB2 FPOK)).
  assert (EF : st_femit X flush = flush_pending X2) by (unfold st_femit; cbv zeta; rewrite <- Elen0, <- Elast0, <- EX1, <- EX2; reflexivity).
  rewrite st_final_eq, FC, fst_pr in RMF. rewrite EF in RMF |- *.
  zstep.
  call (flush_pending_spec HTFB L X2 rest0 (zlength inp) lo).
  1:{ split; [exists zp1, zp2, zp3, zresv; rewrite ES2; exact ZS | exact ST2]. }
  1:{ unfold dout. rewrite ES2. exact DOUT. }
  1:{ match goal with H : mem_inv usegs _ |- _ => exact H end. }
  1:{ rewrite ESP. exact STK1. }
  1:{ rewrite ESP. lia. }
  1:{ rewrite ESP. eapply dlay_below_lower; [exact BEL| lia]. }
  1:{ exact IO. }
  1:{ exact FP2. }
  1:{ rewrite LB2. lia. }
  1:{ rewrite ES2. exact RAO. }
  1:{ exact (unbox _ RMF). }
  1:{ reflexivity. }
  Ltac finish_inv ESP RMF :=
    unfold STOINV;
    repeat match goal with H : DREP _ _ _ |- _ => destruct H end;
    repeat match goal with H : DST _ _ _ |- _ => destruct H end;
    try (match goal with H : stk usegs _ lo (bv_unsigned (wz _)) |- _ => rewrite ESP in H end);
    repeat (first [assumption | exact RMF | split]); try exact RMF; try (rewrite ESP; assumption); try (unfold sto_W, slow_W; assumption);
    try lia;
    match goal with |- ?G => fail 0 "REMAIN" G end.
  zstep. br_cases Kl.
  - rewrite ?unsigned_lit in Kl by lia. assert (EL0 : last = 0) by lia. rewrite EL0. replace (negb (0 =? 0)) with false by reflexivity. cbv iota.
    zstep. zstep.
    eapply (sto_epi L flush ai0 inp rest0 lo r F fc me CTX 1 (flush_pending X2) (bs_code need_more)).
    finish_inv ESP RMF.
  - rewrite ?unsigned_lit in Kl by lia. assert (EL1 : last = 1) by lia. rewrite EL1. replace (negb (1 =? 0)) with true by reflexivity. cbv iota.
    zstep.
    eapply (sto_epibu 1 (flush_pending X2) (bs_code finish_started)).
    finish_inv ESP RMF.
Qed.

Lemma fin_a70 : forall (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
  STOINV L flush rest0 lo r me X m' -> fin_cond X flush = true -> fin_last X flush = 0 ->
  evt usegs Q (MS (stoR L flush ai0 1 r y1 y5 y6 y7 (wz 0) y10 y11 (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6e8)%Z)) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WS HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC HL. unfold stoR.
  pose proof INV as INV0.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. destruct (lo_S L LAY) as (SS1 & SS2 & SS3).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  open_DST ST. open_A GA. open_zs ZS. unfold sto_W, slow_W in MU.
  zstep. zstep. zstep. zstep. zstep.
  br_cases K.
  1:{ exfalso. rewrite ?unsigned_lit in K by b2zr. revert K. b2zc. }
  eapply (fin_tsbf _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 m'); [exact INV0 | exact FC | symmetry; exact HL].
Qed.

Lemma fin_b2c : forall (y1 y5 y6 y7 y10 y11 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
  STOINV L flush rest0 lo r me X m' -> fin_cond X flush = true ->
  evt usegs Q (MS (stoR L flush ai0 1 r y1 y5 y6 y7 (wz (fin_last X flush)) y10 y11 (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x7a4)%Z)) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WS HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC. unfold stoR.
  pose proof INV as INV0.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. destruct (lo_S L LAY) as (SS1 & SS2 & SS3).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  open_DST ST. open_A GA. open_zs ZS. unfold sto_W, slow_W in MU.
  zstep. zstep. zstep. zstep. zstep.
  br_cases K.
  2:{ exfalso. rewrite ?unsigned_lit in K by b2zr. revert K. b2zc. }
  eapply (fin_tsbf _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fin_last X flush) m'); [exact INV0 | exact FC | reflexivity].
Qed.

Lemma fin_emitf : forall (y1 y5 y6 y7 y9 y10 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
  STOINV L flush rest0 lo r me X m' -> fin_cond X flush = true ->
  evt usegs Q (MS (stoR L flush ai0 1 r y1 y5 y6 y7 y9 y10 (wz (t_have X)) (wz (ds_block_start X)) (wz left) (wz left) y15 y16 y17 y18 y20 y28 y29 y30 y31)
                  F (wz Z_STO_EMITF) fc None m' (seg_rom usegs)).
Proof using RMF FOK RAO RAI LBS PBS WS HV HTFB HTSB HFL CTX.
  intros until m'. intros INV FC. unfold Z_STO_EMITF, stoR.
  pose proof INV as INV0.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY. destruct (lo_S L LAY) as (SS1 & SS2 & SS3).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _).
  assert (ELEFT : wrap32 (ds_strstart X - ds_block_start X) = left) by (subst left; rewrite wrap32_mod; apply Z.mod_small; lia).
  assert (EFL : fin_len X = (if left <? t_have X then left else t_have X)).
  { unfold fin_len, MIN. rewrite ELEFT. destruct (Z.ltb_spec (t_have X) left), (Z.ltb_spec left (t_have X)); lia. }
  open_DST ST. open_A GA. open_zs ZS. unfold sto_W, slow_W in MU.
  zstep. zstep.
  join_x18 (wz (fin_len X)) (symaddr (Symbols.Ubsan.s_deflate_stored + 0x6c0)%Z).
  { br_cases K1.
    - try rewrite Z.add_0_r in K1. try rewrite (bv_swrap32_id (ds_strstart X - ds_block_start X)) in K1 by lia. try rewrite (sx32_small (t_have X)) in K1 by lia. try rewrite ?unsigned_lit in K1 by lia.
      try rewrite (bv_swrap32_id (t_have X)) in K1 by lia. rewrite ?unsigned_lit in K1 by lia.
      replace (wz (fin_len X)) with (wz (t_have X)) by (f_equal; rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia).
      try rewrite (bv_swrap32_id (t_have X)) by lia.
      try rewrite sx32_small by lia. apply evt_done. cbv [mkR]. unfold sx32. rewrite ?unsigned_lit by lia.
      rewrite ?Z.add_0_r, ?(bv_swrap32_id (t_have X)) by lia. reflexivity.
    - zstep. try rewrite Z.add_0_r. try rewrite (bv_swrap32_id (ds_strstart X - ds_block_start X)) by lia. apply evt_done. cbv [mkR].
      rewrite ?Z.add_0_r, ?(bv_swrap32_id (t_have X)) in K1 by lia. rewrite ?unsigned_lit in K1 by lia.
      replace (wz (fin_len X)) with (wz left) by (f_equal; rewrite EFL; destruct (Z.ltb_spec left (t_have X)); lia).
      reflexivity. }
  intros ms' ->.
  zstep. zstep. zstep.
  br_cases K2.
  - assert (F4 : flush <> 4).
    { intro E. rewrite E in K2. first [ (vm_compute in K2; first [discriminate K2 | (apply K2; reflexivity) | lia]) | (revert K2; dbg) ]. }
    zstep. eapply fin_a70; [exact INV0 | exact FC | ].
    unfold fin_last. replace (flush =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; unfold Z_FINISH; lia). reflexivity.
  - assert (F4 : flush = 4).
    { destruct (Z.eq_dec flush 4) as [E|E]; [exact E|]. exfalso. rewrite ?unsigned_lit in K2 by lia.
      first [ lia | (apply E; exact K2) | (unfold bv_eqb in K2; apply Z.eqb_eq in K2; lia) | (revert K2; dbg) ]. }
    zstep. zstep. br_cases K3.
    1:{ exfalso. first [lia | (revert K3; dbg)]. }
    zstep. zstep. br_cases K4.
    1:{ exfalso. first [ (replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K4 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
        rewrite SS2 in K4; unfold bv_eqb in K4; apply K4; reflexivity) | (revert K4; dbg) ]. }
    zstep. zstep. br_cases K5.
    + rewrite ?bv_swrap32_id in K5 by lia. rewrite ?unsigned_lit in K5 by lia.
      rewrite sx32_small, unsigned_lit in K5 by lia.
      assert (A0 : cs_avail_in (ds_strm X) = 0) by exact K5.
      zstep. zstep. zstep. zstep.
      assert (KB2 : forall (y1 y5 y6 y7 s1v y10 y11 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word), s1v = wz (fin_last X flush) ->
        evt usegs Q (MS (stoR L flush ai0 1 r y1 y5 y6 y7 s1v y10 y11 (wz (ds_block_start X)) y13 y14 y15 y16 y17 (wz (fin_len X)) y20 y28 y29 y30 y31)
                  F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x7a4)%Z)) fc None m' (seg_rom usegs))).
      { intros until s1v. intros y10' y11' y13' y14' y15' y16' y17' y20' y28' y29' y30' y31' ->. eapply fin_b2c; [exact INV0 | exact FC]. }
      eapply KB2. f_equal. unfold fin_last. rewrite EFL, ELEFT. subst left.
      rewrite !Z.add_0_r, !bv_swrap32_id by lia. rewrite !Z.mod_small by lia.
      rewrite F4. unfold Z_FINISH. rewrite Z.eqb_refl, A0. cbn [Z.eqb andb].
      destruct (Z.ltb_spec (ds_strstart X - ds_block_start X) (t_have X)), (Z.ltb_spec (t_have X) (ds_strstart X - ds_block_start X)); cbn [Z.b2z Z.lxor];
      repeat match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end; first [reflexivity | lia].
    + rewrite ?bv_swrap32_id in K5 by lia. rewrite ?unsigned_lit in K5 by lia.
      rewrite sx32_small, unsigned_lit in K5 by lia.
      assert (A0 : cs_avail_in (ds_strm X) <> 0) by first [lia | (unfold bv_eqb in K5; apply Z.eqb_neq in K5; lia) | (intro E; apply K5; rewrite E; reflexivity) | (revert K5; dbg)].
      zstep. eapply fin_a70; [exact INV0 | exact FC | ].
      unfold fin_last. replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A0).
      destruct (flush =? Z_FINISH); reflexivity.
Qed.

Lemma sto_final : KFIN L flush ai0 rest0 lo r F fc me Q X.
Proof using RMF FOK RAO RAI LBS PBS WS HV left HTFB HTSB HFL CTX.
  unfold KFIN, TK10. intros until m'. intros INV.
  pose proof INV as (DR & DOUT & RM & FR & STK & MU & WM & MI). unfold sto_frame in FR. unfold Z_STO_FINAL, stoR.
  pose proof (tc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (st_lay _ _ _ _ ST) as LAY. lay_open LAY.
  pose proof (tc_bel _ _ _ _ _ _ CTX) as BEL. pose proof BEL as BEL'. below_open BEL'. pose proof (tc_io _ _ _ _ _ _ CTX) as IO. pose proof IO as IO'. io_open IO'.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv. pose proof (vi_ai _ HV) as Vai. rewrite WS in Vstr.
  destruct (t_have_eq X Vbv ltac:(lia)) as (ETH & RTH & _). rewrite PBS in ETH.
  replace (65536 - (ds_bi_valid X + 42) / 2 ^ 3 <? 65536) with true in ETH by (symmetry; apply Z.ltb_lt; lia).
  open_DST ST. open_A GA. open_D GD. open_zs ZS. unfold sto_W, slow_W in MU.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  br_cases K1; [| exfalso; rewrite hdr_mach2 in K1 by lia; rewrite ?unsigned_lit in K1 by lia; lia].
  rewrite hdr_mach2 by lia.
  assert (ETH' : forall e, e = (ds_bi_valid X + 42) / 2^3 -> wz (ds_pending_buf_size X - e mod 18446744073709551616) = wz (t_have X)).
  { intros e He. f_equal. rewrite Z.mod_small by lia. rewrite ETH. subst e. rewrite PBS. reflexivity. }
  rewrite (ETH' _ eq_refl).
  zstep. zstep. zstep. zstep. zstep.
  br_cases K2; [exfalso; ubc K2|].
  zstep. zstep. zstep.
  br_cases K3; [| exfalso; revert K3; rewrite Z.add_0_r, (bv_swrap32_id (t_have X)) by lia; rewrite (sx32_small (ds_w_size X)) by lia; rewrite ?unsigned_lit by lia; lia].
  zstep. zstep.
  pose proof (t_mb_eq X ltac:(lia)) as EMB. rewrite WS in EMB. replace (t_have X <=? 32768) with false in EMB by (symmetry; apply Z.leb_gt; lia).
  assert (KNO : fin_cond X flush = false -> TK10 L flush ai0 1 rest0 lo r F fc me Q Z_STO_EPI 0 X).
  { intros NFC. unfold Q. rewrite st_final_eq, NFC, fst_pr, snd_pr. exact (sto_epi L flush ai0 inp rest0 lo r F fc me CTX 1 X (bs_code need_more)). }
  unfold TK10 in KNO.
  assert (KEM : forall (y1 y5 y6 y7 y9 y10 y15 y16 y17 y18 y20 y28 y29 y30 y31 a3v a4v : word), fin_cond X flush = true -> a3v = wz left -> a4v = wz left ->
     evt usegs Q (MS (stoR L flush ai0 1 r y1 y5 y6 y7 y9 y10 (wz (t_have X)) (wz (ds_block_start X)) a3v a4v y15 y16 y17 y18 y20 y28 y29 y30 y31)
                  F (wz Z_STO_EMITF) fc None m' (seg_rom usegs))).
  { intros until a4v. intros FC -> ->. eapply fin_emitf; [exact INV | exact FC]. }
  br_cases K4; kc K4.
  1:{ eapply KEM; [ | reflexivity | f_equal; rewrite ?Z.add_0_r, ?bv_swrap32_id by lia; reflexivity ].
      unfold fin_cond; cbv zeta; rewrite EMB; rewrite wrap32_mod, Z.mod_small by lia.
      replace (32768 <=? ds_strstart X - ds_block_start X) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  zstep. zstep. zstep. br_cases K5; kc K5.
  1:{ assert (F0 : flush = 0) by first [lia | (revert K5; dbg)].
      eapply KNO; [ nfc EMB | exact INV ]. }
  assert (F0 : flush <> 0) by first [lia | (revert K5; dbg)].
  zstep. zstep. zstep. zstep.
  destruct (lo_S L LAY) as (SS1 & SS2 & SS3).
  br_cases K6; kc K6;
    (rewrite Z.mod_small in K6 by lia;
     (destruct (Z.eq_dec flush Z_FINISH) as [E4|E4]; [rewrite (proj2 (Z.eqb_eq _ _) E4) in K6 | rewrite (proj2 (Z.eqb_neq _ _) E4) in K6]);
     (destruct (Z_lt_le_dec 0 (ds_strstart X - ds_block_start X)) as [EL|EL];
      [rewrite (proj2 (Z.ltb_lt _ _) EL) in K6 | rewrite (proj2 (Z.ltb_ge _ _) EL) in K6]);
     try (exfalso; vm_compute in K6; first [discriminate K6 | (apply K6; reflexivity) | congruence])).
  1:{ eapply KNO; [ nfc EMB | exact INV ]. }
  all: zstep; zstep; br_cases K7; [exfalso; first [lia | (revert K7; dbg)] | ];
       zstep; zstep; br_cases K8;
       [ exfalso; first [ (replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K8 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity);
                           rewrite SS2 in K8; unfold bv_eqb in K8; apply K8; reflexivity) | (revert K8; dbg) ] | ];
       zstep; zstep; zstep; br_cases K9; kc K9;
       [ eapply KNO; [ nfc EMB | exact INV ]
       | zstep; zstep; zstep; br_cases K10; kc K10;
         [ first [ (exfalso; lia) | eapply KNO; [ nfc EMB | exact INV ] ]
         | eapply KEM; [ nfc EMB | reflexivity | f_equal; rewrite ?Z.add_0_r, ?bv_swrap32_id by lia; reflexivity ] ] ].
Qed.
End FIN.
