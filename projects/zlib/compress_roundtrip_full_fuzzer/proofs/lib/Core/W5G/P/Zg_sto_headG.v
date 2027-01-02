(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5G at G (                       , D6 at every geometry): from rtws1 W5R/P/Zg_sto_headG.v md5                                 ; module paths of live W5G's and this set's modules moved to W5G (                  ) *)
(** * W5R.P.Zg_sto_headG — deflate_stored's loop head (header room, len, the min_block break) at every deflateInit2
      geometry (mmap-port,           ; geometry pin, the stored family by hand; beside Zg_sto_head, which is unchanged)

    Zg_sto_head's walk over [sto_ctxG] / [STOINVG] / [TKG] / [TK10G]: the break test compares [len] with the spilled
    min_block [mbG WS LB] (old: 32768), and [strstart] is below [2 * WS].  The pure helpers ([sb_left_eq'],
    [sb_len1_mach], [eqb_swrap32], ...) carry no geometry and are Zg_sto_head's.  NEW. *)
(* W5G at zlib 1.4 (                       ,        1.4 round 5): the 1.4 text of W5R/P/Zg_sto_head.v (md5                                 ) with the 1.3.1 W5G wrap-2 edits merged from live W5G/P/Zg_sto_head.v md5                                  (base W5R/P/Zg_sto_head.v md5                                 ); the W5G modules' paths moved to W5G (                   ) *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Zg_sto_head.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt f2ed29831a9b85f11154e5e94cf2fb7d *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Zg_sto_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5G.P.Zg_sto_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored5 ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section HEADG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Definition KEMITG (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush ai0 1 rest0 lo r me X m' ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz (sb_len X)) y10 y11 y12 y13 y14 y15 y16 y17 (wz (sb_lastv X flush)) y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31)
                    F (wz Z_STO_EMIT) fc None m' (seg_rom psegs)).

Variables (Q : machine_state -> Prop) (X : deflate_state).
Hypothesis RBV : 0 <= ds_bi_valid X <= 16.
Hypothesis RAO : 0 <= cs_avail_out (ds_strm X) < 2^31.
Hypothesis RAI : 0 <= cs_avail_in (ds_strm X) < 2^31.
Hypothesis RBS : 0 <= ds_block_start X <= ds_strstart X.
Hypothesis RSTR : ds_strstart X <= 2 * WS.
Hypothesis KB : sb_broke X flush (mbG WS LB) = true -> TK10G L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_BREAK (dl_S L) X.
Hypothesis KB2 : sb_broke X flush (mbG WS LB) = true -> TK10G L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_BREAK2 (dl_S L) X.
Hypothesis KE : sb_broke X flush (mbG WS LB) = false -> KEMITG Q X.

Let v := ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X).
Let have := cs_avail_out (ds_strm X) - sb_hdr X.

Lemma sto_headG : TKG L WS HS LB flush ai0 1 rest0 lo r F fc me Q Z_STO_HEAD X.
Proof using have v KE KB KB2 RSTR RBS RAI RAO RBV HFL CTX inp.
  unfold TKG. intros until m'. intros INV.
  pose proof INV as (DR & SZ & DOUT & RM & (j0 & FR) & STK & MU & WM & MI). unfold sto_frameG in FR. unfold Z_STO_HEAD, stoR, stoR7.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  sto_geo DR SZ.
  destruct DR as [ZS ST]. open_DSTG ST. clear LAY. pose proof (tcg_lay _ _ _ _ _ _ _ _ _ CTX) as LAY0. lay_openG LAY0.
  pose proof (tcg_bel _ _ _ _ _ _ _ _ _ CTX) as BEL. below_openG BEL.
  open_A GA. open_D GD. open_zs ZS.
  pose proof (sb_hdr_eq X RBV) as [EH RH].
  zs. zs. zs. zs. zs.
  rewrite hdr_srlw by lia. change (Z.shiftr (ds_bi_valid X + 42) 3) with (sb_hdr X).
  zstep. br_cases K.
  { unfold TK10G in KB. eapply KB; [| exact INV]. rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with true by (symmetry; apply Z.ltb_lt; exact K). reflexivity. }
  assert (HH : sb_hdr X <= cs_avail_out (ds_strm X)) by lia.
  pose proof (sb_len_range X ltac:(lia) HH) as (RL1 & RL2 & RL3).
  pose proof (sb_len1_mach X RBS ltac:(lia) RAI) as EL1. pose proof (sb_len_mach X) as EL. fold v in EL1. fold have in EL.
  assert (EBROKE : sb_broke X flush (mbG WS LB) = sb_brk X flush (mbG WS LB)).
  { rewrite sb_broke_eq. replace (cs_avail_out (ds_strm X) <? sb_hdr X) with false by (symmetry; apply Z.ltb_ge; exact HH). reflexivity. }
  set (eqv := if sb_len X =? v then 1 else 0).
  assert (ELV : sb_lastv X flush = Z.land (if flush =? 4 then 1 else 0) eqv).
  { unfold sb_lastv, Z_FINISH, eqv. rewrite (sb_left_eq' X RBS ltac:(lia)). subst v. rewrite wrap32_mod, Z.mod_small by lia.
    destruct (flush =? 4), (sb_len X =? _); reflexivity. }
  assert (K20 : forall (a2v a3v a4v : word), sb_brk X flush (mbG WS LB) = false ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz (sb_len X)) (wz (dl_S L)) (wz eqv) a2v a3v a4v y15 y16 y17 y18 y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x1b0)%Z)) fc None m' (seg_rom psegs))).
  { intros a2v a3v a4v NB. unfold stoR, stoR7. zs. zs. rewrite <- ELV.
    unfold KEMITG in KE. eapply KE; solve [exact INV | rewrite EBROKE; exact NB]. }
  assert (EBRK : sb_len X < mbG WS LB ->
    sb_brk X flush (mbG WS LB) = negb (negb (flush =? 0) && ((flush =? 4) || (0 <? sb_len X)) && (eqv =? 1))).
  { intros HLT. unfold sb_brk, Z_FINISH, Z_NO_FLUSH. rewrite (sb_left_eq' X RBS ltac:(lia)), wrap32_mod, Z.mod_small by lia.
    replace (sb_len X <? mbG WS LB) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
    rewrite brk_bool by lia. reflexivity. }
  assert (K04 : forall (a2v a3v a4v : word), sb_len X < mbG WS LB ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz (sb_len X)) (wz (dl_S L)) (wz eqv) a2v a3v a4v y15 y16 y17 y18 y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x194)%Z)) fc None m' (seg_rom psegs))).
  { intros a2v a3v a4v HLT. unfold stoR, stoR7. zs. zs. zs. zs. zs. zs.
    rewrite (land_brk (flush =? 0) (flush =? 4) (0 <? sb_len X) eqv) by (unfold eqv; destruct (sb_len X =? v); [right|left]; reflexivity).
    pose proof (EBRK HLT) as EB.
    remember (negb (flush =? 0) && ((flush =? 4) || (0 <? sb_len X)) && (eqv =? 1)) as c eqn:EC.
    zstep. br_cases K4; destruct c; rewrite ?unsigned_lit in K4 by lia; try (exfalso; lia).
    - unfold TK10G in KB2. eapply KB2; [| exact INV]. rewrite EBROKE, EB. reflexivity.
    - eapply K20. rewrite EB. reflexivity. }
  assert (KCC : forall (a1v a2v a3v a4v : word), ds_strstart X - ds_block_start X <= sb_len X ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz (sb_len X)) (wz (dl_S L)) a1v a2v a3v a4v y15 y16 y17 y18 y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x15c)%Z)) fc None m' (seg_rom psegs))).
  { intros a1v a2v a3v a4v HGE. unfold stoR, stoR7. zs. zs. zs. zs.
    rewrite lxor_b2z by lia.
    replace (if sb_len X - (ds_strstart X - ds_block_start X) =? cs_avail_in (ds_strm X) then 1 else 0) with eqv
      by (unfold eqv; subst v; destruct (Z.eqb_spec (sb_len X - (ds_strstart X - ds_block_start X)) (cs_avail_in (ds_strm X)));
          destruct (Z.eqb_spec (sb_len X) (ds_strstart X - ds_block_start X + cs_avail_in (ds_strm X))); lia).
    zs. zstep. br_cases K5.
    - eapply K20. unfold sb_brk. replace (sb_len X <? mbG WS LB) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    - zstep. eapply K04. lia. }
  assert (KF8 : forall (a1v a2v a3v a4v : word), sb_len X < ds_strstart X - ds_block_start X ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 (wz (sb_len X)) (wz (dl_S L)) a1v a2v a3v a4v y15 y16 y17 y18 y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x188)%Z)) fc None m' (seg_rom psegs))).
  { intros a1v a2v a3v a4v HLT. unfold stoR, stoR7. zs.
    replace (wz 0) with (wz eqv) by (f_equal; unfold eqv; replace (sb_len X =? v) with false by (symmetry; apply Z.eqb_neq; subst v; lia); reflexivity).
    zs. zstep. br_cases K5.
    - eapply K20. unfold sb_brk. replace (sb_len X <? mbG WS LB) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
    - eapply K04. lia. }
  assert (KJ1 : forall (s1v a3v a4v : word), sb_len X = have ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 s1v (wz (dl_S L)) (wz (cs_avail_out (ds_strm X) - sb_hdr X)) (wz (sb_hdr X)) a3v a4v y15 y16 y17 y18 y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x154)%Z)) fc None m' (seg_rom psegs))).
  { intros s1v a3v a4v ELEN. unfold stoR, stoR7. zs.
    replace (wz (cs_avail_out (ds_strm X) - sb_hdr X)) with (wz (sb_len X)) by (f_equal; rewrite ELEN; reflexivity).
    zstep. br_cases K6.
    - eapply KF8. lia.
    - eapply KCC. lia. }
  assert (KJ2 : forall (s1v a3v a4v : word), s1v = wz (sb_len X) ->
    evt psegs Q (MS (stoR L r y1 y5 y6 y7 s1v (wz (dl_S L)) (wz (cs_avail_out (ds_strm X) - sb_hdr X)) (wz (sb_hdr X)) a3v a4v y15 y16 y17 y18 y19 y20
                        (wz (ds_strstart X - ds_block_start X)) (wz (ds_strstart X)) (wz (ds_block_start X)) y28 y29 y30 y31) F (wz (symaddr (Symbols.Plain.s_deflate_stored + 0x184)%Z)) fc None m' (seg_rom psegs))).
  { intros s1v a3v a4v ->. unfold stoR, stoR7.
    zstep. br_cases K6.
    - eapply KCC. lia.
    - eapply KF8. lia. }
  rd_lo4 GA 152%nat. zs. zs. zs. zs. zstep. br_cases K1.
  - assert (EL1' : sb_len1 X = 65535) by (rewrite EL1; destruct (Z.ltb_spec v 65535); subst v; lia).
    zs. zstep. br_cases K2.
    + eapply KJ2. f_equal. rewrite EL, EL1'. destruct (Z.ltb_spec have 65535); subst have; lia.
    + eapply KJ1. rewrite EL, EL1'. destruct (Z.ltb_spec have 65535); subst have; lia.
  - zs. zs. zstep. br_cases K2.
    + assert (EL1' : sb_len1 X = v) by (rewrite EL1; destruct (Z.ltb_spec v 65535); subst v; lia).
      zs. zs. zstep. br_cases K3.
      * eapply KJ1. rewrite EL, EL1'. destruct (Z.ltb_spec have v); subst have v; lia.
      * eapply KJ2. f_equal. rewrite EL, EL1'. destruct (Z.ltb_spec have v); subst have v; lia.
    + assert (EL1' : sb_len1 X = 65535) by (rewrite EL1; destruct (Z.ltb_spec v 65535); subst v; lia).
      zs. zs. zstep. br_cases K3.
      * eapply KJ2. f_equal. rewrite EL, EL1'. destruct (Z.ltb_spec have 65535); subst have; lia.
      * zstep. eapply KJ1. rewrite EL, EL1'. destruct (Z.ltb_spec have 65535); subst have; lia.
Qed.


End HEADG.
