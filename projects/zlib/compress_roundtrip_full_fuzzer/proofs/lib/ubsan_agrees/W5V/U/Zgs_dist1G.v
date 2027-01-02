(** * W5V.U.Zgs_dist1G — U G copy of                   at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                   md5                                  *)
(*                   (u5/gfix30):             's generator output          (ho-dist3-walkc) with the lookahead bound at the
   window, `<= 2 * WS` (the generator kept the base's 65536), as       's fast twin Zg_fast_dist1G. *)
(* w5u-carry (       ): U/Zgs_dist1.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_cb1.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_dist1: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* local copy of the swrap modulus fact (Z_defl_kit.swrap32_mod32 is admitted there) *)
Lemma swrap_mod_locG : forall (n : N) x k, 0 <= k <= Z.of_N n -> (bv_swrap n x) mod 2^k = x mod 2^k.
Proof.
  intros n x k Hk. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  set (M := 2 ^ Z.of_N n). set (h := M / 2).
  assert (HM : M = 2^(Z.of_N n - k) * 2^k) by (unfold M; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (Hk2 : 0 < 2^k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hr : 0 < 2^(Z.of_N n - k)) by (apply Z.pow_pos_nonneg; lia).
  assert (HMp : 0 < M) by (rewrite HM; apply Z.mul_pos_pos; assumption).
  pose proof (Z.div_mod (x + h) M ltac:(lia)) as D.
  replace ((x + h) mod M - h) with (x + (- ((x + h) / M) * 2^(Z.of_N n - k)) * 2^k).
  - apply Z.mod_add. lia.
  - rewrite HM in D at 1. set (q := (x + h) / M) in *. set (r := 2^(Z.of_N n - k)) in *. set (t := 2^k) in *. clearbody q r t. lia.
Qed.

Lemma swrap32_mod32_locG : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof. intros z. apply (swrap_mod_locG 32). cbn. lia. Qed.









(* mmap-port             a local copy of cvm Z_tr_cb1's lemma (as Zg_fast_dist1 has), so this text does not depend on
   which Z_tr_cb1 lineage is in the tree (the trees family takes zl14lu's, which does not state it). *)
Lemma unsigned_wz_posG : forall z, 0 <= z < 2^64 -> bv_unsigned (wz z) = z.
Proof. intros z H. apply unsigned_lit. exact H. Qed.
Lemma wb32_s1G : forall S, bv_swrap 32 (bv_wrap 32 (S mod 18446744073709551616) ≫ 8) = (S mod 4294967296) / 256.
Proof.
  intros S. rewrite Z.shiftr_div_pow2 by lia.
  assert (H1 : bv_wrap 32 (S mod 18446744073709551616) = S mod 4294967296).
  { unfold bv_wrap, bv_modulus. cbn [Z.of_N]. apply Z.mod_mod_divide. exists (2^32). reflexivity. }
  rewrite H1. pose proof (Z.mod_pos_bound S 4294967296 ltac:(lia)). apply bv_swrap32_id. lia.
Qed.
Lemma b1_srlw_s1G : forall S e, S mod 4294967296 = e mod 4294967296 ->
  bv_unsigned (wz (bv_swrap 32 (bv_wrap 32 (S mod 18446744073709551616) ≫ 8))) mod 2^8 = wrap8 (Z.shiftr (wrap16 (wrap32 e)) 8) mod 2^8.
Proof.
  intros S e E. rewrite wb32_s1G. pose proof (Z.mod_pos_bound S 4294967296 ltac:(lia)).
  rewrite unsigned_wz_posG by lia. rewrite E.
  pose proof (Z.mod_pos_bound e 4294967296 ltac:(lia)).
  unfold wrap8, wrap16, wrap32. change 255 with (Z.ones 8). change 65535 with (Z.ones 16). change 4294967295 with (Z.ones 32). rewrite !Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia. change (2^8) with 256 in *. change (2^16) with 65536 in *. change (2^32) with 4294967296 in *.
  Z.div_mod_to_equations. lia.
Qed.

Lemma shl48_bridgeG : forall (T d : Z), Z.land (T mod 18446744073709551616) 65535 = d ->
  wz ((T mod 18446744073709551616) ≪ 48) = wz (d * 281474976710656).
Proof.
  intros T d H. apply Z_to_bv_eqm. rewrite Z.shiftl_mul_pow2 by lia.
  pose proof (Z.mod_pos_bound T 18446744073709551616 ltac:(lia)) as Hx.
  change 65535 with (Z.ones 16) in H. rewrite Z.land_ones in H by lia.
  subst d. set (x := T mod 18446744073709551616) in *. clearbody x.
  pose proof (Z.div_mod x (2^16) ltac:(lia)) as DM.
  assert (E : x * 2^48 = (x mod 2^16) * 2^48 + (x / 2^16) * 2^64).
  { replace (x * 2^48) with ((2^16 * (x / 2^16) + x mod 2^16) * 2^48) at 1 by (f_equal; lia). ring. }
  rewrite E, Z.mod_add by lia. reflexivity.
Qed.

Ltac to_ifG := repeat (lazymatch goal with |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail | _ => zs end).

Section DIST1.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Definition KT1G (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r fj me (sdist1 X) m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) (wz (ds_lookahead X)) (wz (symaddr Symbols.Ubsan.s__dist_code)) (wz (sdist_D X)) (wz (sdist_D X * 281474976710656)) y15 y16 y17 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x334)%Z)) fc None m' (seg_rom usegs)).

Lemma slow_tdist1G : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r fj me X m ->
  strip_inv X -> 3 <= ds_prev_length X -> 1 <= ds_lookahead X <= 2 * WS -> ds_w_size X = WS -> ds_lit_bufsize X = LB -> KT1G Q X ->
  evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x23c)%Z)) fc None m (seg_rom usegs)).
Proof using CTX inp.
  intros until m. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI) SV PL3 RLA WSh LBS HK. pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WSh in *.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD. open_pendG Gpend. open_ct Glt.
  pose proof (lng_pend _ LENS) as Lpend. pose proof (lng_ltf _ LENS) as Lltf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 9 zs.
  destruct (dist_reg_facts (ds_strstart X) (ds_prev_match X) ltac:(lia) Rpm) as [Rdv Edv]. unfold dist_reg in Rdv, Edv.
  remember (bv_swrap 32 (bv_unsigned (wz (ds_strstart X)) + Z.lxor (bv_unsigned (sx32 (wz (ds_prev_match X)))) 18446744073709551615)) as dv eqn:Edvdef.
  rewrite Edvdef in Edv. rewrite swrap32_mod32_locG in Edv. rewrite unsigned_lit in Edv by lia. apply box in Edv.
  br_false.
  do 3 zs. zs. rewrite xor_guard by lia. br_false. zs. br_false. do 2 zs.
  pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (sdist X)) ltac:(unfold sdist; apply tally_b0; exact (unbox _ Edv)).
  do 6 zs. br_false. do 3 zs. zs. rewrite xor_guard by lia. br_false. zs. br_false. do 1 zs.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (sdist X))) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1)
    (wrap8 (Z.shiftr (sdist X) 8)) ltac:(unfold sdist; apply b1_srlw_s1G; exact (unbox _ Edv)).
  do 3 zs.
  zs.
  replace (Z.land (ds_prev_length X + -3) 255) with (wrap8 (ds_prev_length X - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_prev_length X - 3) < 256) by (apply wrap8_range).
  name_mem mB.
  assert (RLB : relro_clean mB) by (apply (slow_relroG L WS HS LB inp rest0 lo r me CTX); unfold slow_WG; exact MU).
  (* 1.4: _length_code is file-static, addressed pc-relative (auipc + add): no GOT read *)
  clear RLB.
  to_ifG. br_false.
  do 3 zs. zs. rewrite xor_guard by lia. br_false. zs. br_false. do 5 zs.
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (sdist X))) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 (Z.shiftr (sdist X) 8)))
    (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 (ds_prev_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  zs. assert (HL : 0 <= Z.land (ds_prev_length X + -3) 255 < 256) by (change 255 with (Z.ones 8); rewrite Z.land_ones by lia; pose proof (Z.mod_pos_bound (ds_prev_length X + -3) (2^8) ltac:(lia)); lia).
  replace (bv_ltu (wz 18446744073709478775) (wz (Z.land (ds_prev_length X + -3) 255))) with false; [cbv iota | symmetry; br_norm; apply Z.ltb_ge; lia].
  assert (MIB : mem_inv usegs _) by eassumption.
  pose proof (rod_length_code _ MIB) as TLC. unfold Z_LENGTH_CODE in TLC.
  zs.
  ld8ro TLC length_code_a 256 (symaddr Symbols.Ubsan.s__length_code) (wrap8 (ds_prev_length X - 3)) lcode Elcode ltac:(pose proof (length_code_range (wrap8 (ds_prev_length X - 3)) Rlc); lia).
  clear TLC.
  pose proof (length_code_range (wrap8 (ds_prev_length X - 3)) Rlc) as Rcode. rewrite <- Elcode in Rcode.
  zs. zs. zs. assert (HD : 0 <= lcode < 256) by lia.
  replace (bv_ltu (wz (18446744073709551615 - (dl_As L + 212))) (wz ((lcode + 257) ≪ 2))) with false; [cbv iota | symmetry; br_norm; rewrite Z.shiftl_mul_pow2 by lia; rewrite unsigned_lit by lia; apply Z.ltb_ge; lia].
  replace (wz (lcode ≪ 2 + (dl_As L + 212))) with (wz (dl_As L + 212 + 4 * lcode)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs _ (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. replace (wz (dl_As L + 212 + (lcode + 257) ≪ 2)) with (wa (dl_As L + 212 + 4 * lcode + 1028)) by (unfold wa; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  zs. clear RD. zs. zs.
  pose proof (tally_dd_mod _ (ds_strstart X - 1 - ds_prev_match X) (unbox _ Edv)) as EDD.
  replace ((ds_strstart X - 1 - ds_prev_match X + -1) mod 2 ^ 16) with (sdist_D X) in EDD by (unfold sdist_D; f_equal; lia).
  apply box in EDD.
  assert (Rdd : 0 <= sdist_D X) by (unfold sdist_D; apply Z.mod_pos_bound; lia).
  remember (sdist_D X) as dd eqn:Edd.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  do 4 zs.
  name_mem mC.
  tr_groupsG MUf WMf.
  subst dd lcode. unfold KT1G in HK.
  pose proof (unbox _ EDD) as EDD0. rewrite (shl48_bridgeG _ _ EDD0).
  assert (Ea3 : ((ds_strstart X + Z.lxor (bv_unsigned (sx32 (wz (ds_prev_match X)))) 18446744073709551615 + -1) mod 18446744073709551616) mod 65536 = sdist_D X) by (rewrite <- EDD0; change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; reflexivity).
  rewrite Ea3.
  eapply HK.
  all: try exact (unbox _ EDD).
  split; [split|].
  - exact ZS.
  - unfold sdist1. cbv zeta. constructor;
      [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
  - split; [first [exact SZ | (unfold dszG in *; dsred; exact SZ) | (unfold dszG in *; cbn; exact SZ)]|]. split; [apply (dout_munch _ mA mC L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End DIST1.
