(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU GzSkipWalkPfAU GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzSkipWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSkipLoopAU GzipReadWrapperStatusAU.
Import ListNotations. Local Open Scope Z_scope.

Module Gr := GzipReadFrameA.
Module N := GzSkipWalkPfAU.
Local Notation wz := (Z_to_bv 64).
Local Notation pc k := (AddrAUS.f_gz_skip+k).
Local Notation sh := shadow_of.
Definition registers p (s2:word) : sregsA :=
  mk_sregsA (wz p) (wz (p+112)) s2 (wz (p+16)) (wz (p+88)) (wz (p+144))
    (wz (sh p)) (wz (sh p+14)) (wz (sh p+11)) (wz (sh p+2)) (wz (sh p+18)) (wz (sh p+1)).
Definition loop p (_ _:word) := registers p (wz (p+8)).
Definition tail p (_ _:word) := registers p (wz SHB).
Definition frame (p:Z) (fr:list cell) : Prop :=
  exists junk s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
    length junk=8%nat /\ fr=N.gsk_spillAU junk++N.gsk_savedAU s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition failed p x1 x2 gp tp m top ms : Prop :=
  exists link t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    ms=sk_msA 144 (loop p x1 x2) (pc 648) link gp tp t0 t1 t2 (wz (-1)) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top.
Definition site := mk_skip_siteA 144 loop tail (pc 184) (pc 412) (pc 520) (pc 604) (pc 644)
  AddrAUS.d_gzread____str__3 failed frame.

Local Ltac code :=
  unfold site in *;cbn [ss_fs ss_loop ss_tail ss_head ss_retf ss_eof ss_rete ss_done ss_str ss_fail ss_fr] in *;
  unfold sk_msA,loop,tail,registers in *;cbn [r_s0 r_s1 r_s2 r_s3 r_s4 r_s5 r_s6 r_s7 r_s8 r_s9 r_s10 r_s11] in *;
  idtac.

Local Ltac unpack HF PRE :=
  destruct HF as (junk & c11 & c10 & c9 & c8 & c7 & c6 & c5 & c4 & c3 & c2 & c1 & c0 & link & LJ & ->);
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & (LO & SP16 & SPH & SPL & IL) & (RIMG & RSTK)) & APART & (FPB & FPS));
  unfold N.gsk_spillAU,N.gsk_savedAU,shadow_of in FR;cbn [app] in FR.

Local Ltac frame_shadow p SP AL SZ RV FPS SPL :=
  assert (SV1:Z.shiftr p 3+SHB+31<=SP-144)
    by (unfold amem_rng, SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia);
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia);
  unfold HIGHMEM_LO in SPL;GzipReadFieldsAU.gr_sv p AL SZ RV FPS.

Local Ltac read_counts p m have SZ SV :=
  pose proof (munch_refl [(p,p+4);(p+8,p+16);(p+16,p+24);(p+112,p+120)] m) as MU;
  pose proof (wmono_refl psegsAUS m) as WM;
  GzipReadFieldsAU.first_shadow SZ SV;
  zstep;zstep;if_false;zstep;rewrite (Gr.zx32_smallL have) by lia;
  zstep;(let live:=fresh "buffered" in brF_f live;clear live);GzWKitAU.shz_rd SZ 14;zstep;zstep;if_false;do 3 zstep.

Lemma sign_mod x : -2^63<=x<2^63 ->
  Z.lxor (x mod 2^64) (2^63) = x+2^63.
Proof. intros range. rewrite zb_lxor_sign by (apply Z.mod_pos_bound;lia).
  rewrite Z.add_mod_idemp_l by lia;apply Z.mod_small;lia. Qed.
Local Ltac signed_comparison :=
  try change 18446744073709551615 with (Z.ones 64);
  repeat match goal with |- context [Z.land ?x (Z.ones 64)] => rewrite (Z.land_ones x 64) by lia end;
  repeat first [match goal with |- context [Z.lxor (?x mod ?m) ?k] =>
                  change m with (2^64);change k with (2^63);rewrite (sign_mod x) by lia end
              |match goal with |- context [Z.lxor ?x ?k] =>
                 change k with (2^63);rewrite (zb_lxor_pow2_small x 63) by lia end];
  repeat match goal with |- context [?a <? ?b] =>
    first [replace (a<?b) with true by (symmetry;apply Z.ltb_lt;lia)|
           replace (a<?b) with false by (symmetry;apply Z.ltb_ge;lia)] end;cbn [Z.b2z].
Local Ltac advance SZ remaining :=
  zstep;zstep;if_false;zstep;rewrite (Gr.swrap32_smallL remaining) by lia;zstep;
  GzWKitAU.shz_rd SZ 1;zstep;zstep;if_false;do 3 zstep;Gr.zx32_id;zstep;
  zstep;(let room:=fresh "room" in brF_f room;clear room);do 3 zstep;signed_comparison;
  change (Z.lxor 1 0) with 1;zstep;if_false;zstep;zstep;if_false;zstep;
  GzWKitAU.shz_rd SZ 2;zstep;zstep;if_false;do 4 zstep;signed_comparison;zstep;if_false;zstep;zstep;if_false;
  do 3 zstep;signed_comparison;zstep;zstep;if_false;
  GzWKitAU.shz_rd SZ 14;zstep;zstep;if_false;zstep;zstep.

Local Ltac stored ESV SV CV CX CP CK MU FR MI ST WM :=
  unfold id in ESV;subst SV;apply evtF_done;unfold sk_st_postA,N.gsk_spillAU,N.gsk_savedAU;cbn [app];
  do 16 eexists;split;[reflexivity|];
  exact (conj CV (conj CX (conj CP (conj CK (conj MU (conj FR (conj MI (conj ST WM)))))))).

Local Ltac read_eof SZ SV ef :=
  GzipReadFieldsAU.first_shadow SZ SV;zstep;zstep;if_false;zstep;rewrite (Gr.zx32_smallL 0) by lia;zstep;if_true;
  GzWKitAU.shz_rd SZ 11;zstep;zstep;if_false;zstep;rewrite (sx32_small ef) by lia;zstep.

Local Ltac read_available SZ available :=
  GzWKitAU.shz_rd SZ 18;zstep;zstep;if_false;zstep;rewrite (sx32_small available) by lia;zstep.

Local Ltac read_mode p SZ SV ESV mode :=
  do 4 zstep;GzWKitAU.vsh p 72 SV ESV;GzWKitAU.shz_rd SZ 9;zstep;zstep;if_false;
  zstep;rewrite (sx32_small mode) by lia;do 2 zstep.

Local Ltac read_error p SZ SV ESV error :=
  do 3 zstep;GzWKitAU.vsh p 120 SV ESV;GzWKitAU.shz_rd SZ 15;do 2 zstep;if_false;
  zstep;rewrite (sx32_small error) by lia;zstep.

Lemma part : skp_partA site.
Proof.
  unfold skp_partA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP (NX & NXH & PS & PSH) HR KR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_counts p m hv SZ SV. Gr.lts_f. zstep.
  advance SZ (hv - hv). brF_t B2. clear B2.
  replace (hv - hv) with 0 in CV by lia.
  match type of CX with context [C8 (wz (?count+?cursor))] => rewrite (Z.add_comm count cursor) in CX end.
  stored ESV SV CV CX CP CK MU FR MI ST WM.
Qed.

Lemma fetch_noeof : skp_fetch_noeofA site.
Proof.
  unfold skp_fetch_noeofA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo fr
    HF PRE CV CE.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_eof SZ SV 0. if_true.
  zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. do 14 eexists. reflexivity.
Qed.

Lemma ret_ok : skp_ret_okA site.
Proof.
  unfold skp_ret_okA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CK KR.
  code.
  GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  zstep. zstep. if_true.
  GzWKitAU.shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep. brF_t B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. do 15 eexists. reflexivity.
Qed.

Lemma eof_end : skp_eof_endA site.
Proof.
  unfold skp_eof_endA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 sk F fc m p pa RNG SP lo fr
    HF PRE CK CP.
  code.
  unpack HF PRE.
  pose proof (munch_refl [(p + 112, p + 120); (p + 92, p + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  frame_shadow p SP AL SZ RV FPS SPL.
  GzWKitAU.shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep. GzWKitAU.vsh p 92 SV ESV. GzWKitAU.shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold sk_st_postA,N.gsk_spillAU,N.gsk_savedAU. cbn [app].
  do 16 eexists. split; [reflexivity|].
  split; [exact CK|]. split; [exact CP|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma done_lt : skp_done_ltA site.
Proof.
  unfold skp_done_ltA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP (NX & NXH & PS & PSH) KR HR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_counts p m hv SZ SV. Gr.lts_t.
  advance SZ (hv - sk). brF_f BZ. clear BZ. zstep.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  match type of CX with context [C8 (wz (?count+?cursor))] => rewrite (Z.add_comm count cursor) in CX end.
  stored ESV SV CV CX CP CK MU FR MI ST WM.
Qed.

Lemma done_eq : skp_done_eqA site.
Proof.
  unfold skp_done_eqA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP (NX & NXH & PS & PSH) KR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_counts p m sk SZ SV. Gr.lts_f. zstep.
  advance SZ (sk - sk). brF_f BZ. clear BZ. zstep.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  match type of CV with context [C4 (Z_to_bv 64 ?e)] => replace e with 0 in CV by lia end.
  match type of CX with context [C8 (wz (?count+?cursor))] => rewrite (Z.add_comm count cursor) in CX end.
  stored ESV SV CV CX CP CK MU FR MI ST WM.
Qed.

Lemma fetch_pend : skp_fetch_pendA site.
Proof.
  unfold skp_fetch_pendA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef ain RNG SP lo fr
    HF PRE CV CE CA ER EN AR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_eof SZ SV ef. rewrite (GzipReadWrapperStatusAU.distinct ef 0) by lia;cbv iota.
  read_available SZ ain.
  brF_f BA.
  zstep.
  zstep.
  unfold id in ESV;subst SV;apply evtF_done;do 14 eexists;reflexivity.
Qed.

Lemma at_eof : skp_endA site.
Proof.
  unfold skp_endA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef RNG SP lo fr
    HF PRE CV CE CA ER EN.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_eof SZ SV ef. rewrite (GzipReadWrapperStatusAU.distinct ef 0) by lia;cbv iota.
  read_available SZ 0.
  if_true.
  unfold id in ESV;subst SV;apply evtF_done;do 15 eexists;reflexivity.
Qed.

Lemma ret_have : skp_ret_haveA site.
Proof.
  unfold skp_ret_haveA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV CK HR KR.
  code.
  GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  zstep. zstep. if_false.
  GzipReadFieldsAU.first_shadow SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. brF_f B0. clear B0.
  GzWKitAU.shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep. brF_t B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. do 15 eexists. reflexivity.
Qed.

Lemma ret_none : skp_ret_noneA site.
Proof.
  unfold skp_ret_noneA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV.
  code.
  unfold failed. code.
  GzipReadFieldsAU.gr_sv p AL SZ RV FPS.
  zstep. zstep. if_false.
  GzipReadFieldsAU.first_shadow SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. split;[do 17 eexists;reflexivity|reflexivity].
Qed.

Lemma eof_err : skp_eof_errA site.
Proof.
  unfold skp_eof_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo fr
    HF PRE CH CR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_mode p SZ SV ESV 2. if_false.
  read_error p SZ SV ESV 0. if_false.
  zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. do 12 eexists. reflexivity.
Qed.

Lemma eof_plain_how : skp_eof_plain_howA site.
Proof.
  unfold skp_eof_plain_howA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw RNG SP lo fr
    HF PRE CH HR HN.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_mode p SZ SV ESV hw. rewrite (GzipReadWrapperStatusAU.distinct hw 2) by lia;cbv iota.
  unfold id in ESV;subst SV;apply evtF_done;do 15 eexists;reflexivity.
Qed.

Lemma eof_plain_err : skp_eof_plain_errA site.
Proof.
  unfold skp_eof_plain_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p er RNG SP lo fr
    HF PRE CH CR RR RN.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_mode p SZ SV ESV 2. if_false.
  read_error p SZ SV ESV er. rewrite (GzipReadWrapperStatusAU.distinct er 0) by lia;cbv iota.
  unfold id in ESV;subst SV;apply evtF_done;do 15 eexists;reflexivity.
Qed.

Lemma pieces : skip_piecesA site.
Proof.
  exact (conj part (conj done_lt (conj done_eq (conj fetch_noeof (conj fetch_pend
          (conj at_eof (conj ret_ok (conj ret_have (conj ret_none (conj eof_err
          (conj eof_plain_how (conj eof_plain_err eof_end)))))))))))).
Qed.

Lemma eof_literal : In (ss_str site,GzReadM.msg_unexpected_eof) RoLitSAU.gz_ro_lits.
Proof. unfold site,RoLitSAU.gz_ro_lits;cbn [ss_str];repeat first [left;reflexivity|right]. Qed.

Definition run {rc:runConstT} resv depth positive aligned refill n f p top lo base g d st layout footprint blocks lib fake mem
    x1 x2 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 parent float fc cells returned
    fuel turns pending spill size prepared represented owned handle frame_ locale finish fail :=
  GzipSkipLoopAU.run resv depth site positive aligned refill n f p top lo base g d st layout footprint blocks lib fake mem
    x1 x2 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 parent float fc cells returned
    pieces eq_refl eq_refl fuel turns pending spill size prepared represented owned handle frame_ locale eof_literal finish fail.
