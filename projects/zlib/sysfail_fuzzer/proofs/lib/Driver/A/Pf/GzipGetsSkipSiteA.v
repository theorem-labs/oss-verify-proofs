(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image AddrEval ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzCloseKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipGetsOneWalkA GzipGetsBufferedEntryA GzipGetsRefillStartA
  GzipGetsRefillWalkA GzipGetsSkipBufferA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSkipWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipSkipLoopA GzipReadWrapperStatusA.
Import ListNotations. Local Open Scope Z_scope.

Module Gr := GzipReadFrameA.
Module E := GzipGetsBufferedEntryA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc k := (AddrAS.f_gzgets+k).
Local Notation sh := shadow_of.
Definition registers p (s0:word) : sregsA :=
  mk_sregsA s0 (wz (sh p+11)) (wz p) (wz (p+8)) (wz (p+16)) (wz (sh p+18))
    (wz (p+112)) (wz (p+88)) (wz (p+144)) (wz (sh p)) (wz (sh p+2)) (wz (sh p+14)).
Definition loop p (_ _:word) := registers p (wz (sh p+1)).
Definition tail p (_ _:word) := registers p (wz SHB).
Definition frame (p:Z) (fr:list cell) : Prop :=
  exists junk len s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra,
    length junk=32%nat /\ fr=E.slots junk p len (p+120)++Gr.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra.
Definition failed p x1 x2 gp tp m top ms : Prop :=
  exists link t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    ms=sk_msA 176 (loop p x1 x2) (pc 1208) link gp tp t0 t1 t2 (wz 0) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top.
Definition site := mk_skip_siteA 176 loop tail (pc 408) (pc 572) (pc 676) (pc 756) (pc 796)
  AddrAS.d_gzread____str__3 failed frame.

Local Ltac code :=
  unfold site in *;cbn [ss_fs ss_loop ss_tail ss_head ss_retf ss_eof ss_rete ss_done ss_str ss_fail ss_fr] in *;
  unfold sk_msA,loop,tail,registers in *;cbn [r_s0 r_s1 r_s2 r_s3 r_s4 r_s5 r_s6 r_s7 r_s8 r_s9 r_s10 r_s11] in *;
  idtac.

Local Ltac unpack HF PRE :=
  destruct HF as (junk & len & c11 & c10 & c9 & c8 & c7 & c6 & c5 & c4 & c3 & c2 & c1 & c0 & link & LJ & ->);
  destruct PRE as ((AL & SZ & RV) & (FR & ST & MI & (LO & SP16 & SPH & SPL & IL) & (RIMG & RSTK)) & APART & (FPB & FPS));
  unfold E.slots,Gr.grd_savedA,shadow_of in FR;cbn [app] in FR.

Local Ltac frame_shadow p SP AL SZ RV FPS SPL :=
  assert (SV1:Z.shiftr p 3+SHB+31<=SP-176)
    by (unfold amem_rng, SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia);
  assert (SVP:Z.shiftr p 3+SHB+31<=p \/ p+248<=Z.shiftr p 3+SHB)
    by (unfold amem_rng,SHB,HIGHMEM_LO in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia);
  unfold HIGHMEM_LO in SPL;Gr.gr_sv p AL SZ RV FPS.

Local Ltac read_counts p m have SZ SV :=
  pose proof (munch_refl [(p,p+4);(p+8,p+16);(p+16,p+24);(p+112,p+120)] m) as MU;
  pose proof (wmono_refl psegsAS m) as WM;
  Gr.shz_rd0 SZ SV;
  zstep;zstep;if_false;zstep;rewrite (Gr.zx32_smallL have) by lia;
  zstep;(let live:=fresh "buffered" in brF_f live;clear live);Gr.shz_rd SZ 14;zstep;zstep;if_false;do 3 zstep.

Local Ltac advance SZ remaining :=
  zstep;zstep;if_false;zstep;rewrite (Gr.swrap32_smallL remaining) by lia;zstep;
  Gr.shz_rd SZ 1;zstep;zstep;if_false;do 3 zstep;Gr.zx32_id;do 2 zstep;
  Gr.shz_rd SZ 2;zstep;zstep;if_false;do 3 zstep;
  Gr.shz_rd SZ 14;zstep;zstep;if_false;do 4 zstep.

Local Ltac stored ESV SV CV CX CP CK MU FR MI ST WM :=
  unfold id in ESV;subst SV;apply evtF_done;unfold sk_st_postA,E.slots,Gr.grd_savedA;cbn [app];
  do 16 eexists;split;[reflexivity|];
  exact (conj CV (conj CX (conj CP (conj CK (conj MU (conj FR (conj MI (conj ST WM)))))))).

Local Ltac read_eof SZ SV ef :=
  Gr.shz_rd0 SZ SV;zstep;zstep;if_false;zstep;rewrite (Gr.zx32_smallL 0) by lia;zstep;if_true;
  Gr.shz_rd SZ 11;zstep;zstep;if_false;zstep;rewrite (sx32_small ef) by lia;zstep.

Local Ltac read_available SZ available :=
  Gr.shz_rd SZ 18;zstep;zstep;if_false;zstep;rewrite (sx32_small available) by lia;zstep.

Local Ltac read_mode p SZ SV ESV mode :=
  do 4 zstep;Gr.vsh p 72 SV ESV;Gr.shz_rd SZ 9;zstep;zstep;if_false;
  zstep;rewrite (sx32_small mode) by lia;do 2 zstep.

Local Ltac read_error SZ error :=
  Gr.shz_rd SZ 15;do 3 zstep;if_false;do 2 zstep;rewrite (sx32_small error) by lia;zstep.

Lemma part : skp_partA site.
Proof.
  unfold skp_partA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP HR KR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_counts p m hv SZ SV. Gr.lts_f. zstep.
  advance SZ (hv - hv). brF_f B2. clear B2.
  replace (hv - hv) with 0 in CV by lia.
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
  Gr.gr_sv p AL SZ RV FPS.
  zstep. zstep. if_true.
  Gr.shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. brF_f B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. do 15 eexists. reflexivity.
Qed.

Lemma eof_end : skp_eof_endA site.
Proof.
  unfold skp_eof_endA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 sk F fc m p pa RNG SP lo fr
    HF PRE CK CP.
  code.
  unpack HF PRE.
  pose proof (munch_refl [(p + 112, p + 120); (p + 92, p + 96)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  frame_shadow p SP AL SZ RV FPS SPL.
  Gr.shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep.
  zstep. zstep. zstep. Gr.vsh p 92 SV ESV. Gr.shz_rd SZ 11.
  zstep. zstep. if_false.
  zstep.
  zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. unfold sk_st_postA,E.slots,Gr.grd_savedA. cbn [app].
  do 16 eexists. split; [reflexivity|].
  split; [exact CK|]. split; [exact CP|].
  split; [exact MU|]. split; [exact FR|]. split; [exact MI|]. split; [exact ST| exact WM].
Qed.

Lemma done_lt : skp_done_ltA site.
Proof.
  unfold skp_done_ltA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP KR HR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_counts p m hv SZ SV. Gr.lts_t.
  advance SZ (hv - sk). brF_t BZ. clear BZ.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  stored ESV SV CV CX CP CK MU FR MI ST WM.
Qed.

Lemma done_eq : skp_done_eqA site.
Proof.
  unfold skp_done_eqA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk nx ps RNG SP lo fr
    HF PRE CV CK CX CP KR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_counts p m sk SZ SV. Gr.lts_f. zstep.
  advance SZ (sk - sk). brF_t BZ. clear BZ.
  match type of CK with context [C8 (Z_to_bv 64 ?e)] => replace e with 0 in CK by lia end.
  match type of CV with context [C4 (Z_to_bv 64 ?e)] => replace e with 0 in CV by lia end.
  stored ESV SV CV CX CP CK MU FR MI ST WM.
Qed.

Lemma fetch_pend : skp_fetch_pendA site.
Proof.
  unfold skp_fetch_pendA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef ain RNG SP lo fr
    HF PRE CV CE CA ER EN AR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_eof SZ SV ef. rewrite (GzipReadWrapperStatusA.distinct ef 0) by lia;cbv iota.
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
  read_eof SZ SV ef. rewrite (GzipReadWrapperStatusA.distinct ef 0) by lia;cbv iota.
  read_available SZ 0.
  if_true.
  unfold id in ESV;subst SV;apply evtF_done;do 15 eexists;reflexivity.
Qed.

Lemma ret_have : skp_ret_haveA site.
Proof.
  unfold skp_ret_haveA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV CK HR KR.
  code.
  Gr.gr_sv p AL SZ RV FPS.
  zstep. zstep. if_false.
  Gr.shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small hv) by lia.
  zstep. brF_f B0. clear B0.
  Gr.shz_rd SZ 14.
  zstep. zstep. if_false.
  zstep. zstep.
  zstep. brF_f B1. clear B1.
  unfold id in ESV. subst SV.
  apply evtF_done. do 15 eexists. reflexivity.
Qed.

Lemma ret_none : skp_ret_noneA site.
Proof.
  unfold skp_ret_noneA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP
    (AL & SZ & RV) (RIMG & RSTK) (FPB & FPS) CV.
  code.
  unfold failed. code.
  Gr.gr_sv p AL SZ RV FPS.
  zstep. zstep. if_false.
  Gr.shz_rd0 SZ SV.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small 0) by lia.
  zstep. if_true.
  unfold id in ESV. subst SV.
  apply evtF_done. split;[do 17 eexists;reflexivity|reflexivity].
Qed.

Lemma eof_err : skp_eof_errA site.
Proof.
  unfold skp_eof_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo fr
    HF PRE CH CR.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_mode p SZ SV ESV 2. if_false.
  read_error SZ 0. if_false.
  zstep. zstep. zstep. zstep. zstep.
  unfold id in ESV. subst SV.
  apply evtF_done. do 12 eexists. reflexivity.
Qed.

Lemma eof_plain_how : skp_eof_plain_howA site.
Proof.
  unfold skp_eof_plain_howA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw RNG SP lo fr
    HF PRE CH HR HN.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_mode p SZ SV ESV hw. rewrite (GzipReadWrapperStatusA.distinct hw 2) by lia;cbv iota.
  unfold id in ESV;subst SV;apply evtF_done;do 15 eexists;reflexivity.
Qed.

Lemma eof_plain_err : skp_eof_plain_errA site.
Proof.
  unfold skp_eof_plain_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p er RNG SP lo fr
    HF PRE CH CR RR RN.
  code. unpack HF PRE. frame_shadow p SP AL SZ RV FPS SPL.
  read_mode p SZ SV ESV 2. if_false.
  read_error SZ er. rewrite (GzipReadWrapperStatusA.distinct er 0) by lia;cbv iota.
  unfold id in ESV;subst SV;apply evtF_done;do 15 eexists;reflexivity.
Qed.

Lemma pieces : skip_piecesA site.
Proof.
  exact (conj part (conj done_lt (conj done_eq (conj fetch_noeof (conj fetch_pend
          (conj at_eof (conj ret_ok (conj ret_have (conj ret_none (conj eof_err
          (conj eof_plain_how (conj eof_plain_err eof_end)))))))))))).
Qed.

Lemma eof_literal : In (ss_str site,GzReadM.msg_unexpected_eof) RoLitSA.gz_ro_lits.
Proof. unfold site,RoLitSA.gz_ro_lits;cbn [ss_str];repeat first [left;reflexivity|right]. Qed.

Definition run {rc:runConstT} resv depth positive aligned refill n f p top lo base g d st layout footprint blocks lib fake mem
    x1 x2 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 parent float fc cells returned
    fuel turns pending spill size prepared represented owned handle frame_ locale finish fail :=
  GzipSkipLoopA.run resv depth site positive aligned refill n f p top lo base g d st layout footprint blocks lib fake mem
    x1 x2 link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 parent float fc cells returned
    pieces eq_refl eq_refl fuel turns pending spill size prepared represented owned handle frame_ locale eof_literal finish fail.
