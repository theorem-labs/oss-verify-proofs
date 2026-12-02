(** * W5V.U.Zgs_hashG — U G copy of                  at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                  md5                                  *)
(* w5u-carry (       ): U/Zgs_hash.v, source md5                                 , mover md5                                  *)
                                                  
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_lmatch.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_lmatchG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel LmatchModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zgs_hash: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* mmap-port             local copy of cvm Z_lmatch's ltu_nowrapG (the w14u Z_lmatch edition does not state it) *)
Lemma ltu_nowrapG : forall a k, 0 <= a -> 0 <= k -> a + k < 2^64 -> bv_ltu (Z_to_bv 64 (a + k)) (Z_to_bv 64 a) = false.
Proof.
  intros a k Ha Hk H. unfold bv_ltu. rewrite !unsigned_lit by lia. apply Z.ltb_ge. lia.
Qed.
Lemma far_swr_rangeG : forall x, -2147483648 <= bv_swrap 32 x < 2147483648.
Proof.
  intro x. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  change (4294967296 / 2) with 2147483648. change (2^64) with 18446744073709551616. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma far_iffG : forall s ms : Z, (4096 < wrap32 (s - ms)) <-> (4097 <= bv_swrap 32 (s - bv_unsigned (sx32 (wz ms))) mod 2^64).
Proof.
  intros s ms.
  assert (EX : bv_unsigned (sx32 (wz ms)) mod 2^32 = ms mod 2^32).
  { unfold sx32. rewrite !unsigned_lit_wrap. rewrite swrap32_mod64_mod32. lia. }
  assert (E2 : (s - ms) mod 2^32 = (s - bv_unsigned (sx32 (wz ms))) mod 2^32) by lia.
  assert (E3 : (s - bv_unsigned (sx32 (wz ms))) mod 2^32 = (bv_swrap 32 (s - bv_unsigned (sx32 (wz ms))) mod 2^64) mod 2^32).
  { rewrite swrap32_mod64_mod32. reflexivity. }
  pose proof (far_swr_rangeG (s - bv_unsigned (sx32 (wz ms)))) as R0.
  rewrite wrap32_mod, E2, E3.

  split; intro; lia.
Qed.

Section HASH.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Definition KLMG (Q : machine_state -> Prop) (s : deflate_state) (hh : Z) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r fj me s m' ->
    evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz 2) (wz hh) (wz (ds_prev_length s)) y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x1c8)%Z)) fc None m' (seg_rom usegs)).

Ltac tbrG K := zstep; first [ gdecide_false | if_cases K;
  [ zify_cond K; rewrite ?unsigned_lit in K by lia; exfalso; lia
  | zify_cond K; rewrite ?unsigned_lit in K by lia ] | match goal with |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => fail 0 "TBRC" c end ].
Lemma slow_hashG : forall (Q : machine_state -> Prop) (X : deflate_state),
  strip_inv X -> 3 <= ds_lookahead X -> ds_w_size X = WS -> ds_hash_size X = HS -> KLMG Q (hash_st X) (hash_hh X) ->
  KHG L WS HS LB flush rest0 lo r fj F fc me Q X.
Proof using CTX inp.
  intros Q X SV LA3 WSh HSh HK. unfold KHG, SKG, Z_SLOW_HASH.
  intros y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct SV as [Rstr Rsl Rlook Rih Rhm Rwm Rhs Rml Rms Rpl Rpm Rma Rstrat Rlazy Rsn Rse Rwb Rhb Rpb Rlfc Rdfc].
  rewrite WSh in *. rewrite HSh in *.
  destruct SI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DR))) as (Rgw0 & Rgh0 & Rgl0). pose proof SZ as (SZw0 & SZh0 & SZl0).
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO1]. pose proof (geoG_ranges _ GEO1) as (Rgw_1 & Rgh_1 & Rgl_1).
  open_A GA. dsred in GA. open_u16G Gprev. open_u16G Ghead.
  pose proof (lng_prev _ LENS) as Lprev. pose proof (lng_head _ LENS) as Lhead.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0. pose proof (lgo_h _ _ _ _ LAY) as (_ & Hh16 & _ & _). pose proof (lgo_p _ _ _ _ LAY) as (_ & Hp16 & _ & _).
  unfold slowR. unfold slow_frame in FR. unfold slow_WG in MU.
  name_mem mA.
  pose proof (munch_refl [(dl_As L, dl_As L + 212); (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. tbrG K0.
  do 6 zs.
  tbrG K1.
  do 3 zs.
  tbrG K2.
  tbrG K3.
  zs.
  ld8 Gwin (ds_window X) (2 * ds_w_size X) (dl_Aw L) (ds_strstart X + 2) ltac:(apply Rwb; lia).
  do 9 zs.
  rewrite (hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) by lia.
  pose proof (update_hash_range X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2)) ltac:(lia)) as Rhv.
  remember (update_hash X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) as h eqn:Eh.
  rewrite (shl32_shr31 h) by lia.
  tbrG K4.
  do 3 zs.
  tbrG K5.
  tbrG K6.
  zs.
  al2 (dl_Ah L + 2 * h).
  zstep. replace (negb (bv_eqb (wz 0) (wz 0))) with false by reflexivity. cbv iota.
  pose proof (rw_cells_read_at usegs _ (dl_As L) _ 88 (C4 (wz (ds_w_mask X))) 4 (wa (dl_As L + 88)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RDw.
  pose proof (rw_cells_read_at usegs _ (dl_As L) _ 112 (C8 (wz (dl_Ap L))) 8 (wa (dl_As L + 112)) GA ltac:(cells_cbv; reflexivity) ltac:(reflexivity) ltac:(reflexivity)) as RDp.
  do 5 zs.
  rewrite (Z.land_comm (ds_w_mask X) (ds_strstart X)), Z.shiftl_mul_pow2 by lia. change (2^1) with 2. rewrite (Z.mul_comm _ 2).
  pose proof (LmatchModel.land_upper_both (ds_strstart X) (ds_w_mask X) ltac:(lia) ltac:(lia)) as Rpi.
  remember (Z.land (ds_strstart X) (ds_w_mask X)) as pi eqn:Epi.
  zstep. rewrite (ltu_nowrapG (dl_Ap L) (2 * pi) ltac:(lia) ltac:(lia) ltac:(lia)). cbv iota.
  do 3 zs.
  tbrG K9.
  tbrG K10.
  zs.
  al2 (dl_Ap L + 2 * pi).
  zstep. replace (negb (bv_eqb (wz 0) (wz 0))) with false by reflexivity. cbv iota.
  ld16 Ghead (ds_head X) (ds_hash_size X) (dl_Ah L) h ltac:(apply Rhb; lia).
  st16 Gprev (ds_prev X) (ds_w_size X) (dl_Ap L) pi (arr_get (ds_head X) h) ltac:(reflexivity).
  tbrG K12.
  st16 Ghead (ds_head X) (ds_hash_size X) (dl_Ah L) h (wrap16 (ds_strstart X)) ltac:(apply le2_wz_mod; rewrite unsigned_lit by lia; rewrite wrap16_mod, Z.mod_mod by lia; reflexivity).
  zs.
  do 6 zs.
  name_mem mB.
  tr_groupsG MUf WMf.
  subst h pi. unfold KLMG in HK. assert (EPL : ds_prev_length (hash_st X) = ds_match_length X) by reflexivity. rewrite EPL in HK.
  rewrite (sx32_wz (ds_match_length X)) by lia.
  eapply HK.
  unfold SINVG. split.
  - split; [exact ZS|]. unfold hash_st, ins_str. constructor;
      [do 5 eexists; unfold dsA_cells; dsred; eapply rw_cells_sim; [exact GA| cells_sim_tac]
      | exact GB| exact GC| exact GD| exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
      | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens_set LENS | (match goal with H : dlay_okG _ _ _ _ |- _ => exact H end) | (match goal with H : geoG _ |- _ => exact H end)].
    all: try reflexivity.
    all: try (rewrite <- (hash_mach X (ds_ins_h X) (arr_get (ds_window X) (ds_strstart X + 2))) by lia; reflexivity).
    all: try (unfold sx32; unfold le4; rewrite !unsigned_lit_wrap; rewrite <- (Z_to_le_bytes_mod 4 (bv_swrap 32 (ds_match_start X mod 2^64) mod 2^64) 32) by lia; rewrite <- (Z_to_le_bytes_mod 4 (ds_match_start X mod 2^64) 32) by lia; f_equal; apply swrap32_mod64_mod32).
    all: try (unfold sx32; unfold le4; rewrite !unsigned_lit_wrap; rewrite <- (Z_to_le_bytes_mod 4 (bv_swrap 32 (ds_match_length X mod 2^64) mod 2^64) 32) by lia; rewrite <- (Z_to_le_bytes_mod 4 (ds_match_length X mod 2^64) 32) by lia; f_equal; apply swrap32_mod64_mod32).
  - split; [first [exact SZ | (unfold dszG in *; dsred; repeat split; lia)]|]; split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
    split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Lemma slow_lmG : forall (Q : machine_state -> Prop) (s : deflate_state) (hh : Z),
  0 <= ds_prev_length s <= 258 -> 0 <= ds_max_lazy_match s < 2^31 -> ds_w_size s = WS -> 0 <= ds_strstart s <= 65536 ->
  ds_match_length s = 2 -> 0 <= hh < 65536 -> 0 <= ds_strategy s <= 4 ->
  (sl_lm_cond s hh = true -> lm_ok s hh) -> strip_inv (st_lm s hh) ->
  KDG L WS HS LB flush rest0 lo r fj F fc me Q (st_lm s hh) ->
  KLMG Q s hh.
Proof using CTX inp.
  intros Q s hh Rpl Rlazy WSh Rss ML2 Rhh Rstrat LMOK SVF HK. unfold KLMG. intros y1 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 m' SI.
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  lay_openG LAY. below_openG BEL. pose proof IO as I0. io_openG I0.
  unfold KDG in HK. unfold slowR in *. unfold Z_SLOW_DECIDE in HK.
  pose proof SI as (DR & SZ & DOUT & ROOM & FR & STK & MU & WM & MI). sto_geo DR SZ.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1 GEO1]. pose proof (geoG_ranges _ GEO1) as (Rgw_1 & Rgh_1 & Rgl_1).
  open_A GA. dsred in GA.
  unfold slow_frame in FR. unfold slow_WG in MU.
  zstep. if_cases KH0; zify_cond KH0; rewrite ?unsigned_lit in KH0 by lia.
  - assert (EST : st_lm s hh = s) by (apply st_lm_false; unfold sl_lm_cond; replace (hh =? 0) with true by (symmetry; apply Z.eqb_eq; lia); reflexivity).
    rewrite EST in HK. rewrite ML2 in HK. eapply HK. exact SI.
  - zs. zstep. if_cases KLZ; zify_cond KLZ; rewrite ?unsigned_lit in KLZ by lia.
    + assert (EST : st_lm s hh = s).
      { apply st_lm_false. unfold sl_lm_cond. replace (ds_prev_length s <? ds_max_lazy_match s) with false by (symmetry; apply Z.ltb_ge; lia).
        rewrite andb_false_r. reflexivity. }
      rewrite EST in HK. rewrite ML2 in HK. eapply HK. exact SI.
    + zs. zs. zs. zs. zstep. if_cases KD0; zify_cond KD0; rewrite ?WSh in KD0.
      * assert (EST : st_lm s hh = s).
        { apply st_lm_false. unfold sl_lm_cond. rewrite WSh.
          replace (wrap32 (ds_strstart s - hh) <=? WS - 262) with false; [rewrite andb_false_r; reflexivity|].
          symmetry. apply Z.leb_gt. rewrite wrap32_mod. change (2^32) with 4294967296.
          Z.div_mod_to_equations. lia. }
        rewrite EST in HK. rewrite ML2 in HK. eapply HK. exact SI.
      * assert (CND : sl_lm_cond s hh = true).
        { unfold sl_lm_cond. rewrite WSh.
          replace (hh =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
          replace (ds_prev_length s <? ds_max_lazy_match s) with true by (symmetry; apply Z.ltb_lt; lia).
          replace (wrap32 (ds_strstart s - hh) <=? WS - 262) with true; [reflexivity|].
          symmetry. apply Z.leb_le. rewrite wrap32_mod. change (2^32) with 4294967296.
          Z.div_mod_to_equations. lia. }
        pose proof (LMOK CND) as LM.
        assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -128)) = bv_unsigned (r_sp r) + -128) by (apply unsigned_lit; lia).
        pose proof SI as (DR0 & SZ0 & _). destruct DR0 as [_ ST0].
        name_mem mA.
        pose proof (munch_refl [(lo, bv_unsigned (r_sp r) + -128); (dl_As L, dl_As L + 212)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
        zs. zs.
        call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_lmatchG.longest_match_specG L WS HS LB s hh lo).
        1:{ exact ST0. } 1:{ exact SZ0. } 1:{ exact MI. } 1:{ rewrite ESP. exact STK. } 1:{ rewrite ESP. lia. } 1:{ unfold dlay_belowG. rewrite ESP. lia. }
        1:{ exact LM. } 1:{ reflexivity. } 1:{ reflexivity. }
        name_mem mB. rewrite ESP in PC.
        assert (Rrl : 0 <= snd (longest_match s hh) <= 258) by (unfold lm_ok in LM; decompose [and] LM; lia).
        destruct (longest_match_ms s hh) as (ms & Ems).
        pose proof (st_lm_true s hh CND) as EST. cbv zeta in EST. rewrite Ems in EST, POST.
        remember (snd (longest_match s hh)) as rl eqn:Erl. clear Erl Ems.
        rewrite sl_filter_eq in EST.
        destruct POST as [GA' GB' GC' GD' Glt' Gdt' Gbt' Gblc' Gheap' Gdep' Gwin' Gprev' Ghead' Gpend' LENS' LAY' GEO']. pose proof (geoG_ranges _ GEO') as (RgwP & RghP & RglP).
        open_A GA'. dsred in GA'.
        pose proof (munch_refl [(dl_As L, dl_As L + 212)] mB) as MUg. pose proof (wmono_refl usegs mB) as WMg.
        zs. name_mem mC.
        tr_groupsG MUg WMg.
        zs. zstep.
        if_cases KR; zify_cond KR; rewrite ?unsigned_lit in KR by lia.
        2: {
          cbv iota. zs. zs. zstep. if_cases KS; [ | zify_cond KS; rewrite ?unsigned_lit in KS by lia ].
          - assert (NE : ds_strategy s <> 1) by (intro E; rewrite E in KS; vm_compute in KS; discriminate KS).
            zstep. if_cases KE; zify_cond KE; rewrite ?unsigned_lit in KE by lia.
            + replace (rl <=? 5) with true in EST by (symmetry; apply Z.leb_le; lia).
              replace (ds_strategy s =? 1) with false in EST by (destruct (Z.eqb_spec (ds_strategy s) 1); [exfalso; apply NE; assumption | reflexivity]).
              replace (rl =? 3) with false in EST by (symmetry; apply Z.eqb_neq; lia).
              cbn [orb andb] in EST.
              rewrite EST in HK. eapply HK.
              tr_groupsG MUf WMf.
              assert (DOUTC : dout mC L rest0 (ds_strm s)) by (apply (dout_munch _ mA mC L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
              unfold SINVG. split.
              { split; [exact ZS|]. unfold set_match_length, set_match_start. constructor;
                  [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
                  | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
                  | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensG LENS' | exact LAY' | exact GEO'].
                all: try reflexivity.
              }
              { split; [first [exact SZ | exact SZ0 | (unfold dszG in *; dsred; repeat split; lia)]|]. split; [exact DOUTC|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
            + zs. zs. zs. zs. zstep. if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
              *
                pose proof (munch_refl [(dl_As L, dl_As L + 212)] mC) as MUh. pose proof (wmono_refl usegs mC) as WMh.
                zs. zs. zstep. name_mem mD.
                tr_groupsG MUh WMh.
                replace (rl <=? 5) with true in EST by (symmetry; apply Z.leb_le; lia).
                replace (ds_strategy s =? 1) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                replace (rl =? 3) with true in EST by (symmetry; apply Z.eqb_eq; lia).
                replace (4096 <? wrap32 (ds_strstart s - ms)) with true in EST by (symmetry; apply Z.ltb_lt; apply far_iffG; exact KF).
                cbn [orb andb] in EST.
                rewrite EST in HK. eapply HK.
                tr_groupsG MUf WMf.
                assert (DOUTC : dout mD L rest0 (ds_strm s)) by (apply (dout_munch _ mA mD L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
                unfold SINVG. split.
                { split; [exact ZS|]. unfold set_match_length, set_match_start. constructor;
                    [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
                    | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
                    | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensG LENS' | exact LAY' | exact GEO'].
                  all: try reflexivity.
                }
                { split; [first [exact SZ | exact SZ0 | (unfold dszG in *; dsred; repeat split; lia)]|]. split; [exact DOUTC|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
              * (* not far: li a0,3, no store *)
                zs.
                assert (Erl3 : rl = 3) by lia.
                replace (rl <=? 5) with true in EST by (symmetry; apply Z.leb_le; lia).
                replace (ds_strategy s =? 1) with false in EST by (symmetry; apply Z.eqb_neq; lia).
                replace (rl =? 3) with true in EST by (symmetry; apply Z.eqb_eq; lia).
                replace (4096 <? wrap32 (ds_strstart s - ms)) with false in EST by (symmetry; apply Z.ltb_ge; pose proof (far_iffG (ds_strstart s) ms) as FI; lia).
                subst rl. cbn [orb andb] in EST.
                rewrite EST in HK. eapply HK.
                tr_groupsG MUf WMf.
                assert (DOUTC : dout mC L rest0 (ds_strm s)) by (apply (dout_munch _ mA mC L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
                unfold SINVG. split.
                { split; [exact ZS|]. unfold set_match_length, set_match_start. constructor;
                    [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
                    | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
                    | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensG LENS' | exact LAY' | exact GEO'].
                  all: try reflexivity.
                }
                { split; [first [exact SZ | exact SZ0 | (unfold dszG in *; dsred; repeat split; lia)]|]. split; [exact DOUTC|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
          - (* strategy = 1 *)
            {
                pose proof (munch_refl [(dl_As L, dl_As L + 212)] mC) as MUh. pose proof (wmono_refl usegs mC) as WMh.
                zs. zs. zstep. name_mem mD.
                tr_groupsG MUh WMh.
                replace (rl <=? 5) with true in EST by (symmetry; apply Z.leb_le; lia).
                assert (Es1 : (ds_strategy s =? 1) = true) by (rewrite Z.eqb_eq; lia). rewrite Es1 in EST.


                cbn [orb andb] in EST.
                rewrite EST in HK. eapply HK.
                tr_groupsG MUf WMf.
                assert (DOUTC : dout mD L rest0 (ds_strm s)) by (apply (dout_munch _ mA mD L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
                unfold SINVG. split.
                { split; [exact ZS|]. unfold set_match_length, set_match_start. constructor;
                    [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
                    | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
                    | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensG LENS' | exact LAY' | exact GEO'].
                  all: try reflexivity.
                }
                { split; [first [exact SZ | exact SZ0 | (unfold dszG in *; dsred; repeat split; lia)]|]. split; [exact DOUTC|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
              }
        }
        replace (rl <=? 5) with false in EST by (symmetry; apply Z.leb_gt; lia). cbn [andb] in EST.
        rewrite EST in HK. eapply HK.
        tr_groupsG MUf WMf.
        assert (DOUTC : dout mC L rest0 (ds_strm s)) by (apply (dout_munch _ mA mC L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
        unfold SINVG. split.
        { split; [exact ZS|]. unfold set_match_length, set_match_start. constructor;
              [do 5 eexists; unfold dsA_cells; dsred; close_cells GA'
              | exact GB'| exact GC'| exact GD'| exact Glt'| exact Gdt'| exact Gbt'| exact Gblc'| exact Gheap'| exact Gdep'
              | exact Gwin'| exact Gprev'| exact Ghead'| exact Gpend'| close_lensG LENS' | exact LAY' | exact GEO'].
          all: try reflexivity.
        }
        { split; [first [exact SZ | exact SZ0 | (unfold dszG in *; dsred; repeat split; lia)]|]. split; [exact DOUTC|]. split; [exact ROOM|]. split; [exact FR|]. split; [exact PC|]. split; [exact MU|]. split; [exact WM| eassumption]. }
Qed.
End HASH.
