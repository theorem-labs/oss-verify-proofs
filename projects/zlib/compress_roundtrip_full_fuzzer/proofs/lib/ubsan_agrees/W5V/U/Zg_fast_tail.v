(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                      md5                                  *)
(* w5u-carry (       ): U/Zg_fast_tail.v, source md5                                 , mover md5                                  *)
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel
  RefDeflFast1 RefDeflFastM RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Local Ltac zstep ::= ltac2:(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.StepFast.sf_core Ltac2.Init.true).
(* kr_t_Zg_fast_tail: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section FTAIL.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Local Notation FKq := (FK L flush rest0 lo r fj F fc me).
Local Notation FKr := (FKret L flush rest0 lo r fj F fc me).

Lemma fast_aexit : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  (cs_avail_out (ds_strm Z0) = 0 -> FKr Q 0 Z0) ->
  (cs_avail_out (ds_strm Z0) <> 0 -> FKq Q Z_FAST_HEAD Z0) ->
  FKq Q Z_FAST_AOUT Z0.
Proof using CTX inp.
  intros Q Z0 Rao KR KH0. unfold FKq, FK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ LAY1].
  open_zs ZS. open_A GA. unfold Z_FAST_AOUT. unfold fastR.
  unfold FKr, FKret, Z_FAST_EPI, fastR in KR. unfold FK, fastR, Z_FAST_HEAD in KH0.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. clear LOsp SP16 BEL IO RELRO DIN.
  lay_open LAY. pose proof (lo_S _ LAY) as LS.
  zs. zstep. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
  - exfalso. lia.
  - zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    + exfalso. replace 7 with (Z.ones 3) in KA by reflexivity. rewrite Z.land_ones in KA by lia.
      apply KA. change (2^3) with 8. lia.
    + zs. zstep. if_cases KB; zify_cond KB; rewrite ?unsigned_lit in KB by lia.
      * eapply (KH0 KB). exact SI.
      * assert (E0 : cs_avail_out (ds_strm Z0) = 0) by lia. rewrite E0. zs.
        exact (KR E0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
Qed.

Lemma fast_tail1 : forall (Q : machine_state -> Prop) (Y : deflate_state),
  0 <= ds_strstart Y <= 65536 -> 0 <= flush <= 5 ->
  (flush = Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     FINV L flush rest0 lo r fj me (tail_st Y) m' ->
     evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_FBB) fc None m' (seg_rom usegs))) ->
  (flush <> Z_FINISH -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     FINV L flush rest0 lo r fj me (tail_st Y) m' ->
     evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart (tail_st Y))) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_SYMC) fc None m' (seg_rom usegs))) ->
  FKq Q Z_FAST_TAIL Y.
Proof using CTX inp.
  intros Q Y Rss HFL HK HKD. unfold FK. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. clear SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_A GA. open_D GD.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold fastR, Z_FAST_TAIL. unfold fast_frame in FR. unfold slow_W in MU. unfold Z_FINISH in HK, HKD.
  unfold fastR, Z_FAST_FBB, Z_FAST_SYMC in HK, HKD.
  name_mem mA.
  pose proof (munch_refl [(dl_As L + 5881, dl_As L + 5968)] mA) as MUf. pose proof (wmono_refl usegs mA) as WMf.
  zs. zs. zs. zstep.
  eapply (evt_cut usegs (fun ms' => ms' = MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart Y)) (wz (if ds_strstart Y <? 2 then ds_strstart Y else 2)) (wz 4)
                                                  y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_fast + 0x610)%Z)) fc None mA (seg_rom usegs))).
  { if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
    - zs. apply evt_done. unfold fastR. replace (ds_strstart Y <? 2) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
    - zs. zs. apply evt_done. unfold fastR. replace (ds_strstart Y <? 2) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
  intros ms' ->. unfold fastR.
  zs. name_mem mB. zstep.
  assert (SI : FINV L flush rest0 lo r fj me (tail_st Y) mB).
  { tr_groups MUf WMf.
    split; [split|].
    - exact ZS.
    - unfold tail_st. change (MIN_MATCH - 1) with 2. constructor; [do 5 eexists; exact GA | exact GB| exact GC| do 5 eexists; unfold dsD_cells; dsred; close_cells GD
        | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep
        | exact Gwin| exact Gprev| exact Ghead| exact Gpend| close_lens LENS | exact LAY1].
    - split; [apply (dout_munch _ mA mB L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia|]. split; [exact ROOM|].
      split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption]. }
  replace (wz (ds_strstart Y)) with (wz (ds_strstart (tail_st Y))) by reflexivity.
  if_cases KF; zify_cond KF; rewrite ?unsigned_lit in KF by lia.
  - exact (HKD ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
  - exact (HK ltac:(lia) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
Qed.

Lemma fast_symC : forall (Q : machine_state -> Prop) (Z1 : deflate_state),
  0 <= ds_sym_next Z1 < 2^31 ->
  (ds_sym_next Z1 = 0 -> FKr Q 1 Z1) ->
  (ds_sym_next Z1 <> 0 -> forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
     FINV L flush rest0 lo r fj me Z1 m' ->
     evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_FBC) fc None m' (seg_rom usegs))) ->
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : mem),
    FINV L flush rest0 lo r fj me Z1 m' ->
    evt usegs Q (MS (fastR L flush r y1 y5 y6 y7 (wz (ds_strstart Z1)) y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz Z_FAST_SYMC) fc None m' (seg_rom usegs)).
Proof using.
  intros Q Z1 Rsn K0 KC. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [_ ST]. destruct ST as [GA _ _ GD _ _ _ _ _ _ _ _ _ _ _ LAY1]. open_D GD. unfold fastR, Z_FAST_SYMC.
  unfold FKr, FKret, Z_FAST_EPI in K0. unfold fastR, Z_FAST_FBC in KC.
  zs. zstep. if_cases KS; zify_cond KS; rewrite ?unsigned_lit in KS by lia.
  -
    zs. eapply (K0 ltac:(lia)). exact SI.
  - eapply (KC ltac:(lia)). exact SI.
Qed.

(* 1.4 (zl14-cmp): FLUSH_BLOCK(s, 1)'s finish test is `avail_out == 0 && (pending != 0 || wrap != 0)` for
   finish_started (2), else finish_done (3) (       ..       ; 1.3.1 computed `avail_out == 0 ? 2 : 3` branch-free).
   Under wrap <> 0 the two agree, so the statement keeps the code and takes wrap <> 0 as a premise (as the plain port). *)
Lemma fast_finB : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 -> ds_wrap Z0 <> 0 -> - 2^31 <= ds_wrap Z0 < 2^31 ->
  FKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 2 else 3) Z0 ->
  FKq Q Z_FAST_FINB Z0.
Proof using CTX inp.
  intros Q Z0 Rao W0 Rw KR. unfold FKq, FK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _].
  open_zs ZS. open_A GA. unfold Z_FAST_FINB. unfold fastR. unfold FKr, FKret, Z_FAST_EPI, fastR in KR.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. clear LOsp SP16 BEL IO RELRO DIN.
  lay_open LAY. pose proof (lo_S _ LAY) as LS.
  zs. zstep. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
  - exfalso. lia.
  - zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    + exfalso. replace 7 with (Z.ones 3) in KA by reflexivity. rewrite Z.land_ones in KA by lia.
      apply KA. change (2^3) with 8. lia.
    + zs. zstep. if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
      * replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
        zs. zs. zstep. if_cases K2; zify_cond K2; rewrite ?unsigned_lit in K2 by lia.
        -- exact (KR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
        -- zs. zstep. if_cases K3; zify_cond K3.
           ++ exact (KR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
           ++ exfalso. apply W0. Z.div_mod_to_equations. lia.
      * replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
        zs. zs. exact (KR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
Qed.

Lemma fast_finC : forall (Q : machine_state -> Prop) (Z0 : deflate_state),
  0 <= cs_avail_out (ds_strm Z0) < 2^31 ->
  FKr Q (if cs_avail_out (ds_strm Z0) =? 0 then 0 else 1) Z0 ->
  FKq Q Z_FAST_FINC Z0.
Proof using CTX inp.
  intros Q Z0 Rao KR. unfold FKq, FK. intros until m'. intros SI. pose proof SI as (DR & _).
  destruct DR as [ZS ST]. destruct ST as [GA _].
  open_zs ZS. open_A GA. unfold Z_FAST_FINC. unfold fastR. unfold FKr, FKret, Z_FAST_EPI, fastR in KR.
  pose proof CTX as CTX'. destruct CTX' as [LOsp SP16 LAY BEL IO RELRO DIN]. clear LOsp SP16 BEL IO RELRO DIN.
  lay_open LAY. pose proof (lo_S _ LAY) as LS.
  zs. zstep. if_cases KN; zify_cond KN; rewrite ?unsigned_lit in KN by lia.
  - exfalso. lia.
  - zs. zstep. if_cases KA; zify_cond KA; rewrite ?unsigned_lit in KA by lia.
    + exfalso. replace 7 with (Z.ones 3) in KA by reflexivity. rewrite Z.land_ones in KA by lia.
      apply KA. change (2^3) with 8. lia.
    + zs. zstep. if_cases KAO; zify_cond KAO; rewrite ?unsigned_lit in KAO by lia.
      * replace (cs_avail_out (ds_strm Z0) =? 0) with true in KR by (symmetry; apply Z.eqb_eq; lia).
        assert (E0 : cs_avail_out (ds_strm Z0) = 0) by lia. rewrite E0.
        exact (KR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
      * replace (cs_avail_out (ds_strm Z0) =? 0) with false in KR by (symmetry; apply Z.eqb_neq; lia).
        zs. exact (KR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SI).
Qed.
End FTAIL.
