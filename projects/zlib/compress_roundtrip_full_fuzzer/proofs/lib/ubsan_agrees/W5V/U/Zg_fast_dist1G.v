(** * W5V.U.Zg_fast_dist1G — U G copy of                       at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(*                   (gfix17,           s2): REGENERATED from the 1.4 base W5V/U/Zg_fast_dist1 (                   )
   with                               , then by hand: the porter's `65536 -> 4 * LB` undone where 65536 is 2^16
   (land16 / the bridge lemmas / dist_regf_factsG); the lookahead bound is the window 2 * WS; the dropped pins
   (ds_w_size X = 32768, ds_lit_bufsize X = 16384) are no longer intro'd, and the base's `rewrite WS` is FINVG's
   dszG fact; the G state handling as the world G text has it (dszG, 17 fields with GEO, lay_openG / io_openG). *)
(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                       md5                                  *)
(* w5u-carry (       ): U/Zg_fast_dist1.v, source md5                                 , mover md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Znumtheory.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_fast_dist1: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma ltu_add_false_FG : forall a x, 0 <= a -> 0 <= x -> a + x < 2^64 -> bv_ltu (Z_to_bv 64 (a + x)) (Z_to_bv 64 a) = false.
Proof.
  intros a x Ha Hx Hb. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia.
Qed.

Lemma land16_mod_FG : forall x, 0 <= x -> Z.land x 65535 = x mod 65536.
Proof. intros x Hx. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. change (2^16) with 65536. reflexivity. Qed.

Lemma modnn_FG : forall a, 0 <= a mod 18446744073709551616.
Proof. intros a. apply Z.mod_pos_bound. lia. Qed.

Lemma bridge_T2G : forall (dv tdD : Z), Z.land ((dv + -1) mod 18446744073709551616) 65535 = tdD ->
  tdD = ((dv + -1) mod 18446744073709551616) mod 65536.
Proof. intros dv tdD H. rewrite <- H. apply land16_mod_FG. apply modnn_FG. Qed.

Lemma bridge_TG : forall (dv tdD : Z), Z.land ((dv + -1) mod 18446744073709551616) 65535 = tdD ->
  ((dv + -1) mod 18446744073709551616) mod 65536 = tdD.
Proof. intros dv tdD H. rewrite <- H. symmetry. apply land16_mod_FG. apply modnn_FG. Qed.

Lemma bridge_wz_FG : forall dv tdD : Z, Z.land ((dv + -1) mod 18446744073709551616) 65535 = tdD ->
  wz (((dv + -1) mod 18446744073709551616) mod 65536) = wz tdD.
Proof. intros dv tdD H. rewrite (bridge_TG dv tdD H). reflexivity. Qed.

Ltac gA0G := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (?a + ?x)) (wz ?a) then _ else _) _ _ _ _) =>
  replace (bv_ltu (wz (a + x)) (wz a)) with false by (symmetry; apply ltu_add_false_FG; lia); cbv iota end.

Ltac gXbG := rewrite xor_guard by lia; unfold bv_eqb; rewrite ?unsigned_lit by lia; cbv [Z.eqb]; cbv iota.

Ltac gZG := lazymatch goal with |- evt _ _ (MS _ _ (if bv_eqb (wz ?e) (wz 0) then _ else _) _ _ _ _) =>
  replace (bv_eqb (wz e) (wz 0)) with false by (unfold bv_eqb; rewrite ?unsigned_lit by lia; first [apply Z.eqb_neq; lia | symmetry; apply Z.eqb_neq; lia]); cbv iota end.

Lemma ltu_sub_false_FG : forall K v, 0 <= K -> 0 <= v -> v + K <= 18446744073709551615 ->
  bv_ltu (Z_to_bv 64 (18446744073709551615 - K)) (Z_to_bv 64 v) = false.
Proof.
  intros K v HK Hv H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_nlt. lia.
Qed.

Ltac gA2G := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (18446744073709551615 - ?K)) (wz ?v) then _ else _) _ _ _ _) =>
  replace (bv_ltu (wz (18446744073709551615 - K)) (wz v)) with false by (symmetry; apply ltu_sub_false_FG; lia); cbv iota end.

Ltac gA3G := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz ?big) (wz ?v) then _ else _) _ _ _ _) =>
  replace (bv_ltu (wz big) (wz v)) with false by (symmetry; unfold bv_ltu; rewrite !unsigned_lit by lia; apply Z.ltb_nlt; lia); cbv iota end.

Ltac gA1FG := lazymatch goal with |- evt _ _ (MS _ _ (if bv_ltu (wz (18446744073709551615 - ?K)) (wz (?v ≪ 2)) then _ else _) _ _ _ _) =>
  replace (bv_ltu (wz (18446744073709551615 - K)) (wz (v ≪ 2))) with false by (symmetry; rewrite Z.shiftl_mul_pow2 by lia; apply ltu_sub_false_FG; lia); cbv iota end.

Ltac brkG := first [gA0G | gA2G | gA3G | gA1FG | gZG | gXbG].

Definition dist_regfG (ss ms : Z) : Z := bv_swrap 32 (ss - bv_unsigned (sx32 (wz ms))).









Lemma unsigned_wz_posG : forall z, 0 <= z < 2^64 -> bv_unsigned (wz z) = z.
Proof. intros z H. apply unsigned_lit. exact H. Qed.

(* local copy of the swrap modulus fact *)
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

Lemma dist_regf_factsG : forall ss ms, 0 <= ss <= 65536 -> 0 <= ms < 2^32 ->
  - 2^31 <= dist_regfG ss ms < 2^31 /\ dist_regfG ss ms mod 2^32 = (ss - ms) mod 2^32.
Proof.
  intros ss ms Hss Hms. unfold dist_regfG.
  assert (E : bv_unsigned (sx32 (wz ms)) mod 2^32 = ms mod 2^32).
  { unfold sx32. rewrite !Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *.
    Z.div_mod_to_equations. lia. }
  remember (bv_unsigned (sx32 (wz ms))) as u eqn:Eu. clear Eu.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Section FDIST1.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Definition KT1FG (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINVG L WS HS LB flush rest0 lo r fj me (tdist1 X) m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (symaddr Symbols.Ubsan.s__dist_code)) (wz (tdist_D X)) (wz (tdist_D X * 281474976710656)) y13 y14 y15 y16 y17 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x27c)%Z)) fc None m' (seg_rom usegs)).

Lemma fast_tdist1G : forall (Q : machine_state -> Prop) (X : deflate_state),
  trip_inv X -> 3 <= ds_match_length X -> 1 <= ds_lookahead X <= 2 * WS -> KT1FG Q X ->
  FKDG L WS HS LB flush rest0 lo r fj F fc me Q X.
Proof using CTX inp.
  intros Q X SV ML3 RLA HK. unfold FKDG. intros until m'. intros (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). rename m' into m. pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite SZw0 in *. (*        gfix17: the base's pin rewrite (ds_w_size X = 32768) at the geometry *)
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO]. pose proof SZ as (SZw & SZh & SZl). pose proof (geoG_ranges _ GEO) as (Rgw & Rgh & Rgl).
  open_A GA. open_D GD. open_pendG Gpend. open_ct Glt.
  pose proof (lng_pend _ LENS) as Lpend. pose proof (lng_ltf _ LENS) as Lltf.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold fastR, Z_FAST_DIST. unfold fast_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 212, dl_As L + 2504); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + (4 * LB))] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  do 7 zs. zs. brkG. do 3 zs. zs. brkG. zs. brkG.
  destruct (dist_regf_factsG (ds_strstart X) (ds_match_start X) ltac:(lia) Rms) as [Rdv Edv]. unfold dist_regfG in Rdv, Edv.
  remember (bv_swrap 32 (ds_strstart X - bv_unsigned (sx32 (wz (ds_match_start X))))) as dv eqn:Edvdef.
  apply box in Edv.
  zs.
  pb_store Gpend (ds_pending_buf X) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 (wrap32 (ds_strstart X - ds_match_start X))))
    ltac:(apply tally_b0; rewrite <- Edvdef; exact (unbox _ Edv)).
  do 5 zs. zs. brkG. do 3 zs. zs. brkG. zs. brkG. zs.
  pb_store Gpend (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 (wrap32 (ds_strstart X - ds_match_start X))))) (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 1)
    (wrap8 (Z.shiftr (wrap16 (wrap32 (ds_strstart X - ds_match_start X))) 8)) ltac:(rewrite <- Edvdef; apply b1_srlw_s1G; exact (unbox _ Edv)).
  do 5 zs. zs. brkG. do 3 zs. zs. brkG. zs. brkG. do 5 zs.
  replace (Z.land (ds_match_length X + -3) 255) with (wrap8 (ds_match_length X - 3)) by (unfold wrap8; f_equal; lia).
  assert (Rlc : 0 <= wrap8 (ds_match_length X - 3) < 256) by (apply wrap8_range).
  pb_store Gpend (arr_set (arr_set (ds_pending_buf X) (ds_lit_bufsize X + ds_sym_next X) (wrap8 (wrap16 (wrap32 (ds_strstart X - ds_match_start X))))) (ds_lit_bufsize X + ds_sym_next X + 1) (wrap8 (Z.shiftr (wrap16 (wrap32 (ds_strstart X - ds_match_start X))) 8)))
    (4 * ds_lit_bufsize X) (dl_Ab L) (ds_lit_bufsize X + ds_sym_next X + 2) (wrap8 (wrap8 (ds_match_length X - 3)))
    ltac:(rewrite unsigned_lit by lia; unfold wrap8; change 255 with (Z.ones 8); rewrite !Z.land_ones by lia; change (2^8) with 256; Z.div_mod_to_equations; lia).
  zs. brkG. zs.
  assert (MIB : mem_inv usegs _) by eassumption.
  pose proof (rod_length_code _ MIB) as TLC. unfold Z_LENGTH_CODE in TLC.
  ld8ro TLC length_code_a 256 (symaddr Symbols.Ubsan.s__length_code) (wrap8 (ds_match_length X - 3)) lcode Elcode ltac:(pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc); lia).
  clear TLC.
  pose proof (length_code_range (wrap8 (ds_match_length X - 3)) Rlc) as Rcode. rewrite <- Elcode in Rcode.
  zs. zs. zs. brkG.
  replace (wz (lcode ≪ 2 + (dl_As L + 212))) with (wz (dl_As L + 212 + 4 * lcode)) by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).
  pose proof (u16arr_read usegs m0 (dl_As L + 212) (avct (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573) (2 * (lcode + 257))
                (wz (arr_get (ds_dyn_ltree_fc X) (lcode + 257))) (wa (dl_As L + 212 + 4 * lcode + 1028)) Glt
                (avct_nth_fc _ _ 573 (lcode + 257) ltac:(lia)) ltac:(lia) ltac:(unfold wa; f_equal; lia)) as RD.
  zs. replace (wz (dl_As L + 212 + (lcode + 257) ≪ 2)) with (wa (dl_As L + 212 + 4 * lcode + 1028)) by (unfold wa; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia). zs. clear RD. zs. zs.
  pose proof (tally_dd_mod dv (ds_strstart X - ds_match_start X) (unbox _ Edv)) as EDD.
  replace ((ds_strstart X - ds_match_start X + -1) mod 2 ^ 16) with (tdist_D X) in EDD by (unfold tdist_D; reflexivity).
  apply box in EDD.
  assert (Rdd : 0 <= tdist_D X) by (unfold tdist_D; apply Z.mod_pos_bound; lia).
  remember (tdist_D X) as dd eqn:Edd.
  ct_store_fc Glt (ds_dyn_ltree_fc X) (ds_dyn_ltree_dl X) 573 (dl_As L + 212) (lcode + 257) (wrap16 (arr_get (ds_dyn_ltree_fc X) (lcode + 257) + 1))
    ltac:(first [apply le2_swrap16_inc_mod | apply le2_swrap16_inc | apply le2_sx16_inc]; apply Rlfc; lia).
  do 4 zs.
  name_mem mC.
  tr_groupsG MUf WMf.
  subst dd lcode. unfold KT1FG, fastR in HK.
  pose proof (unbox _ EDD) as EDD0.
  rewrite <- Edvdef. rewrite (shl48_bridgeG _ _ EDD0).
  rewrite (bridge_wz_FG _ _ EDD0).
  eapply HK.
  split; [split|].
  - exact ZS.
  - unfold tdist1. cbv zeta. constructor;
      [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
      | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | exact LAY1 | exact GEO].
  - split; [exact SZ|]. split; [apply (dout_munch _ mA mC L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.
End FDIST1.
