(** * W5V.U.Zg_sto_headG — U G copy of                     at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                     md5                                  *)
(* w5u-carry (       ): U/Zg_sto_head.v, source md5                                 , mover md5                                  *)
                                                  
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel RefDeflStored2 RefDeflStored5 RefDeflStored6 RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_sto_head: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_STO_EMIT : Z := (symaddr (Symbols.Ubsan.s_deflate_stored + 0x154)%Z).

Section PURE.
Variable X : deflate_state.
Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.

Lemma sb_left_eq'G : 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> sb_left X = ds_strstart X - ds_block_start X.
Proof using have v. intros H1 H2. unfold sb_left. rewrite wrap32_mod. apply Z.mod_small. lia. Qed.




End PURE.





Lemma zg_land63G : forall x, 0 <= x < 2^63 -> Z.land x (2^63) = 0.
Proof.
  intros x Hx. apply Z.bits_inj_0. intros n. rewrite Z.land_spec.
  destruct (Z.lt_ge_cases n 63) as [Hn|Hn].
  - rewrite Z.pow2_bits_eqb by lia. replace (63 =? n) with false by (symmetry; apply Z.eqb_neq; lia). apply andb_false_r.
  - destruct (Z.eq_dec n 63) as [->|Hne].
    + replace (Z.testbit x 63) with false by (symmetry; rewrite Z.testbit_false by lia; rewrite Z.div_small by lia; reflexivity).
      apply andb_false_l.
    + rewrite Z.pow2_bits_eqb by lia. replace (63 =? n) with false by (symmetry; apply Z.eqb_neq; lia). apply andb_false_r.
Qed.
Lemma zg_xor63G : forall x, 0 <= x < 2^63 -> Z.lxor x (2^63) = x + 2^63.
Proof. intros x Hx. rewrite Z.add_nocarry_lxor by (apply zg_land63G; lia). reflexivity. Qed.
Lemma slt0_lxorG : forall b, 0 <= b < 2^63 -> (9223372036854775808 <? Z.lxor b 9223372036854775808) = (0 <? b).
Proof. intros b Hb. change 9223372036854775808 with (2^63). rewrite zg_xor63G by lia.
  destruct (Z.ltb_spec 0 b); destruct (Z.ltb_spec (2^63) (b + 2^63)); lia. Qed.

Lemma lss_guardG : forall bs ss, 0 <= bs <= ss -> ss < 2^62 ->
  (Z.lxor (ss - bs) 9223372036854775808 <? Z.lxor ss 9223372036854775808) = (0 <? bs).
Proof. intros bs ss H1 H2. change 9223372036854775808 with (2^63).
  rewrite !zg_xor63G by (try (change (2^63) with (2*2^62)); lia).
  destruct (Z.ltb_spec 0 bs); destruct (Z.ltb_spec (ss - bs + 2^63) (ss + 2^63)); lia. Qed.



Lemma zg_len1_machG : forall X, 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  sb_len1 X = (if ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) <? 65535 then ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) else 65535).
Proof.
  intros X H1 H2 H3. unfold sb_len1. rewrite sb_left_eq'G by assumption.
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); [|reflexivity].
  rewrite wrap32_mod. apply Z.mod_small. lia.
Qed.

Lemma zg_len_eqG : forall X, 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  sb_len X = (if cs_avail_out (ds_strm X) - sb_hdr X <?
                 (if ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) <? 65535 then ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) else 65535)
              then cs_avail_out (ds_strm X) - sb_hdr X
              else (if ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) <? 65535 then ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) else 65535)).
Proof. intros X H1 H2 H3. unfold sb_len. rewrite zg_len1_machG by assumption. reflexivity. Qed.

Lemma zg_lastvG : forall X, sb_lastv X Z_FINISH = (if sb_len X =? wrap32 (sb_left X + cs_avail_in (ds_strm X)) then 1 else 0).
Proof. intros X. unfold sb_lastv. reflexivity. Qed.

Lemma zg_len_bigG : forall X, 0 <= ds_block_start X <= ds_strstart X -> ds_strstart X <= 65536 -> 0 <= cs_avail_in (ds_strm X) < 2^31 ->
  65535 <= ds_strstart X - ds_block_start X -> 65535 < cs_avail_out (ds_strm X) - sb_hdr X -> sb_len X = 65535.
Proof.
  intros X H1 H2 H3 H4 H5. rewrite zg_len_eqG by assumption.
  assert (HV : (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) <? 65535) = false) by (apply Z.ltb_ge; lia).
  rewrite HV. cbv iota.
  assert (HH : (cs_avail_out (ds_strm X) - sb_hdr X <? 65535) = false) by (apply Z.ltb_ge; lia).
  rewrite HH. reflexivity.
Qed.

Ltac zsplitG := repeat match goal with
  | |- context [if ?c then _ else _] => let H := fresh "H" in destruct c eqn:H;
      (try apply Z.ltb_lt in H); (try apply Z.ltb_ge in H); (try apply Z.eqb_eq in H); (try apply Z.eqb_neq in H)
  end.

Lemma hdr_srlwG : forall x, 0 <= x < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 x) 3) = Z.shiftr x 3.
Proof.
  intros x Hx. assert (E : bv_wrap 32 x = x) by (unfold bv_wrap, bv_modulus; cbn [Z.of_N]; apply Z.mod_small; lia).
  rewrite E. rewrite Z.shiftr_div_pow2 by lia.
  assert (0 <= x / 2^3 <= x) by (split; [apply Z.div_pos; lia| apply Z.div_le_upper_bound; lia]). apply bv_swrap32_id. lia.
Qed.

Lemma zg_lxor_b2zG : forall a b, 0 <= a -> 0 <= b -> Z.b2z (Z.lxor a b <? 1) = if a =? b then 1 else 0.
Proof.
  intros a b Ha Hb. pose proof (proj2 (Z.lxor_nonneg a b) ltac:(lia)) as N.
  destruct (Z.eqb_spec a b) as [E|NE].
  - subst. rewrite Z.lxor_nilpotent. reflexivity.
  - destruct (Z.eq_dec (Z.lxor a b) 0) as [Z0|Z0].
    + exfalso. apply NE. apply (proj1 (Z.lxor_eq_0_iff a b)). exact Z0.
    + replace (Z.lxor a b <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Section HEAD.
Variables (L : dlay) (WS HS LB : Z) (flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Definition KEMITG (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 (wz (ds_strstart X - ds_block_start X)) y10 (wz (sb_lastv X Z_FINISH)) y12 y13 y14 y15 y16 y17 (wz (sb_len X)) y20 y28 y29 y30 y31)
                    F (wz Z_STO_EMIT) fc None m' (seg_rom usegs)).
(*                         (hand): a1 (x11) is pinned at Z_STO_EMIT. The 1.4 UBSan code forms `last` AT        ,
   `and s3,s6,a1` with s6 = (flush == Z_FINISH), from a1 = (len == left + avail_in): `subw a2,s2,a2; xor a1,a2,a1;
   seqz a1,a1` at        , or `li a1,0` at         when len < left (so the equality is false there too). That flag
   is sb_lastv X Z_FINISH. With a1 free, sto_emitG (KEMITG) would have to emit a block whose last bit is arbitrary.
   y11 stays a binder (unused) so the binder positions do not move. *)

Variables (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 2 * WS.
Hypothesis KB : sb_broke X flush (mbG WS LB) = true -> TK10G L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_BREAK (dl_S L) X.
Hypothesis KE : sb_broke X flush (mbG WS LB) = false -> KEMITG Q X.

Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.










Lemma zg_w32G : forall x, 0 <= x < 2^32 -> wrap32 x = x.
Proof. intros x H. rewrite wrap32_mod, Z.mod_small by lia. reflexivity. Qed.

Ltac bdec1G := match goal with
 | |- context [?a <? ?b] => first [ replace (a <? b) with true by (symmetry; apply Z.ltb_lt; lia) | replace (a <? b) with false by (symmetry; apply Z.ltb_ge; lia) ]
 | |- context [?a =? ?b] => first [ replace (a =? b) with true by (symmetry; apply Z.eqb_eq; lia) | replace (a =? b) with false by (symmetry; apply Z.eqb_neq; lia) ]
 end.
Ltac bfinG := rewrite ?sb_broke_eq; unfold sb_brk; try rewrite sb_left_eq'G by lia; try rewrite zg_w32G by lia;
  unfold Z_FINISH, Z_NO_FLUSH in *; do 10 (try bdec1G); reflexivity.
Ltac eqcG := f_equal; rewrite ?bv_swrap32_id by lia; rewrite ?zg_lxor_b2zG by lia; unfold sb_lastv;
  try rewrite sb_left_eq'G by lia; try rewrite zg_w32G by lia; unfold Z_FINISH;
  repeat (match goal with |- context [?a =? ?b] => destruct (Z.eqb_spec a b) end);
  first [reflexivity | (exfalso; lia) | lia].
Ltac lenpG := rewrite zg_len_eqG by lia;
  destruct (Z.ltb_spec (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X)) 65535); cbv iota;
  match goal with |- context [cs_avail_out (ds_strm X) - sb_hdr X <? ?b] => destruct (Z.ltb_spec (cs_avail_out (ds_strm X) - sb_hdr X) b) end;
  cbv iota; lia.
Ltac lenwG := f_equal; rewrite ?bv_swrap32_id by lia; lenpG.
Ltac weqG := first [reflexivity | (f_equal; rewrite ?bv_swrap32_id by lia; lia)].
Ltac kcleanG K := rewrite ?bv_swrap32_id in K by lia.

Lemma sto_headG : forall lz, TKG L WS HS LB flush ai0 lz rest0 lo r F fc me Q Z_STO_HEAD X.
Proof using All.
  intros lz. unfold TKG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). sto_geo DR SZ. unfold sto_frame in FR. unfold Z_STO_HEAD, stoRG.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  destruct DR as [ZS ST]. pose proof (stg_lay _ _ _ _ ST) as LAY. lay_openG LAY.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. below_openG BEL.
  open_DSTG ST. open_A GA. open_D GD. open_zs ZS.
  pose proof (sb_hdr_eq X RBV) as [EH RH].
  pose proof (lgo_S _ _ _ _ (tcg_lay _ _ _ _ _ _ _ _ _ CTX)) as [SPOS [SMOD _]].
  zs. zstep. br_cases K0.
  { exfalso. lia. }
  zs. zstep. br_cases K1.
  { exfalso.
    replace (Z.land (dl_S L) 7) with (dl_S L mod 8) in K1 by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    rewrite SMOD in K1. unfold bv_eqb in K1. apply K1. reflexivity. }
  zs. zs. zs. zs. zs.
  rewrite hdr_srlwG by lia. change (Z.shiftr (ds_bi_valid X + 42) 3) with (sb_hdr X).
  zstep. br_cases K2.
  { unfold TK10G in KB. eapply KB.
    - rewrite sb_broke_eq. unfold bv_ltu in K2. rewrite ?unsigned_lit in K2 by lia.
      replace (cs_avail_out (ds_strm X) <? sb_hdr X) with true by (first [ (symmetry; apply Z.ltb_lt; lia) | (apply Z.ltb_lt; lia) ]). reflexivity.
    - exact INV. }
  zs. zs. zs. zs. zs. zstep.
  rewrite slt0_lxorG by lia. rewrite lss_guardG by lia.
  replace (bv_eqb (wz (Z.b2z (0 <? ds_block_start X))) (wz (Z.b2z (0 <? ds_block_start X)))) with true by (unfold bv_eqb; symmetry; apply Z.eqb_refl).
  cbn [negb]. cbv iota.
  assert (HE : forall (y1 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17 y20 y28 y29 y30 y31 s1v a1v s2v : word) (m' : mem),
    sb_broke X flush (mbG WS LB) = false -> s1v = wz (ds_strstart X - ds_block_start X) -> a1v = wz (sb_lastv X Z_FINISH) ->
    s2v = wz (sb_len X) -> STOINVG L WS HS LB flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 s1v y10 a1v y12 y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31) F (wz Z_STO_EMIT) fc None m' (seg_rom usegs))).
  { intros q1 q5 q6 q7 q10 q12 q13 q14 q15 q16 q17 q20 q28 q29 q30 q31 s1v a1v s2v q' HB E1 E2 E3 INV'. subst s1v a1v s2v.
    unfold KEMITG in KE. exact (KE HB q1 q5 q6 q7 q10 (wz 0) q12 q13 q14 q15 q16 q17 q20 q28 q29 q30 q31 q' INV'). }

  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)) by lia.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  assert (K04 : forall (y1 y5 y6 y7 s1v a1v y12 y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31 : word),
    sb_len X < mbG WS LB -> s1v = wz (ds_strstart X - ds_block_start X) -> s2v = wz (sb_len X) ->
    a1v = wz (if sb_len X =? ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X) then 1 else 0) ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 s1v (wz (dl_S L)) a1v y12 y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x140)%Z)) fc None m' (seg_rom usegs))).
  { intros ? ? ? ? s1v a1v ? ? ? ? ? ? s2v ? ? ? ? ? HLT -> -> ->. unfold stoRG.
    zs. zs. zs. zs.
    zstep. br_cases K;
    (destruct (Z.eq_dec flush Z_FINISH) as [F4|F4]; [ try rewrite (proj2 (Z.eqb_eq flush Z_FINISH) F4) in K | try rewrite (proj2 (Z.eqb_neq flush Z_FINISH) F4) in K ]);
    (destruct (Z.eq_dec flush 0) as [F0|F0]; [ try rewrite (proj2 (Z.eqb_eq flush 0) F0) in K | try rewrite (proj2 (Z.eqb_neq flush 0) F0) in K ]);
    (destruct (Z_lt_le_dec 0 (sb_len X)) as [SP|SP]; [ try rewrite (proj2 (Z.ltb_lt 0 (sb_len X)) SP) in K | try rewrite (proj2 (Z.ltb_ge 0 (sb_len X)) SP) in K ]);
    (destruct (Z.eq_dec (sb_len X) (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X))) as [EV|EV];
      [ try rewrite (proj2 (Z.eqb_eq _ _) EV) in K | try rewrite (proj2 (Z.eqb_neq _ _) EV) in K ]);
    try (vm_compute in K; first [discriminate K | (exfalso; apply K; reflexivity)]);
    first [ (eapply HE; [bfinG | weqG | eqcG | weqG | exact INV])
          | (unfold TK10G in KB; eapply KB; [bfinG | exact INV])
          | (exfalso; unfold Z_FINISH in *; lia) | idtac ].
    all: match goal with K : ?k |- evt _ _ (MS _ _ ?pc _ _ _ _) => fail 0 "LEAF" pc "K=" k | |- ?g => fail 0 "SIDE" g end. }
  assert (KCC : forall (y1 y5 y6 y7 s1v a1v a2v y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31 : word),
    ds_strstart X - ds_block_start X <= sb_len X -> s1v = wz (ds_strstart X - ds_block_start X) ->
    a2v = wz (ds_strstart X - ds_block_start X) -> s2v = wz (sb_len X) ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 s1v (wz (dl_S L)) a1v a2v y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x12c)%Z)) fc None m' (seg_rom usegs))).
  { intros ? ? ? ? s1v a1v a2v ? ? ? ? ? s2v ? ? ? ? ? HGE -> -> ->. unfold stoRG.
    zs. zs. zs. zs. zstep. br_cases K; kcleanG K.
    - eapply HE; [bfinG | weqG | eqcG | weqG | exact INV].
    - eapply K04; [lia | weqG | weqG | eqcG]. }
  assert (KF8 : forall (y1 y5 y6 y7 s1v a1v y12 y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31 : word),
    sb_len X < ds_strstart X - ds_block_start X -> s1v = wz (ds_strstart X - ds_block_start X) -> s2v = wz (sb_len X) ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 s1v (wz (dl_S L)) a1v y12 y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x110)%Z)) fc None m' (seg_rom usegs))).
  { intros ? ? ? ? s1v a1v ? ? ? ? ? ? s2v ? ? ? ? ? HLT -> ->. unfold stoRG.
    zs. zstep. br_cases K; kcleanG K.
    - eapply K04; [lia | weqG | weqG | eqcG].
    - zs. eapply HE; [bfinG | weqG | eqcG | weqG | exact INV]. }
  assert (KJ1 : forall (y1 y5 y6 y7 s1v a1v a2v y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31 : word),
    sb_len X = cs_avail_out (ds_strm X) - sb_hdr X -> s1v = wz (ds_strstart X - ds_block_start X) ->
    a2v = wz (ds_strstart X - ds_block_start X) -> a1v = wz (cs_avail_out (ds_strm X) - sb_hdr X) ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 s1v (wz (dl_S L)) a1v a2v y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x124)%Z)) fc None m' (seg_rom usegs))).
  { intros ? ? ? ? s1v a1v a2v ? ? ? ? ? s2v ? ? ? ? ? ELEN -> -> ->. unfold stoRG.
    zs. zstep. br_cases K; kcleanG K.
    - eapply KF8; [lia | weqG | weqG].
    - eapply KCC; [lia | weqG | weqG | weqG]. }
  assert (KJ2 : forall (y1 y5 y6 y7 s1v a1v a2v y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31 : word),
    s1v = wz (ds_strstart X - ds_block_start X) ->
    a2v = wz (ds_strstart X - ds_block_start X) -> s2v = wz (sb_len X) ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 1 r y1 y5 y6 y7 s1v (wz (dl_S L)) a1v a2v y13 y14 y15 y16 y17 s2v y20 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_stored + 0x10c)%Z)) fc None m' (seg_rom usegs))).
  { intros ? ? ? ? s1v a1v a2v ? ? ? ? ? s2v ? ? ? ? ? -> -> ->. unfold stoRG.
    zstep. br_cases K; kcleanG K.
    - eapply KCC; [lia | weqG | weqG | weqG].
    - eapply KF8; [lia | weqG | weqG]. }
  zs. zs. zstep. br_cases K4; kcleanG K4.
  - zs. zstep. br_cases K5; kcleanG K5.
    + eapply KJ2; [weqG | weqG | lenwG].
    + eapply KJ1; [lenpG | weqG | weqG | weqG].
  - zs. zs. zstep. br_cases K10; kcleanG K10.
    + zs. zs. zstep. br_cases K11; kcleanG K11.
      * eapply KJ2; [weqG | weqG | lenwG].
      * zs. eapply KJ1; [lenpG | weqG | weqG | weqG].
    + zs. zs. zstep. br_cases K12; kcleanG K12.
      * eapply KJ1; [lenpG | weqG | weqG | weqG].
      * eapply KJ2; [weqG | weqG | lenwG].
Qed.
End HEAD.
