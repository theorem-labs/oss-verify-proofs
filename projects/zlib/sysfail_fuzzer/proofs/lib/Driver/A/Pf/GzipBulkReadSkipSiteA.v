(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS RoLitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSkipWalkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFrameA GzipReadSkipA GzipReadSkipFetchA GzipReadSkipEofA GzipSkipLayoutLoopA.
Import ListNotations. Local Open Scope Z_scope.
Module Gr:=GzipReadFrameA. Local Notation wz:=(Z_to_bv 64). Local Notation pc k:=(AddrAS.f_gz_read+k).
Definition registers p (dest count:word) := mk_sregsA (wz p) (wz (shadow_of p+18)) (wz (shadow_of p)) dest
  (wz (shadow_of p+14)) count (wz (shadow_of p+1)) (wz (p+16)) (wz (p+112)) (wz (shadow_of p+11)) (wz SHB) (wz (shadow_of p+2)).
Definition frame (p:Z) (fr:list cell) := exists pad r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 link,
  fr=Gr.grd_spill1A pad p++Gr.grd_savedA r11 r10 r9 r8 r7 r6 r5 r4 r3 r2 r1 r0 link.
Definition failed p (dest count gp tp:word) m top ms : Prop :=
  exists link t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc,
    ms=Gr.grd_ms0A (pc 1928) p (wz (shadow_of p+18)) (wz (shadow_of p)) dest (wz (shadow_of p+14)) count
      (wz (shadow_of p+1)) (wz 0) (wz (shadow_of p+11)) (wz (shadow_of p+2)) link gp tp t0 t1 t2 (wz 0) (wz (-1))
      a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top.
Definition site:=mk_skip_siteA 272 registers registers (pc 260) (pc 436) (pc 548) (pc 628) (pc 668)
  AddrAS.d_gzread____str__3 failed frame.


Lemma part : skp_partA site.
Proof.
  unfold skp_partA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipA.gz_read_skip_part_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p hv sk nx ps RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last (b0 & b1 & b2 & b3 & b4 & mid & -> & changed).
    exists t0,t1,t2,b0,b1,b2,b3,b4,a5,a6,a7,t3,t4,t5,t6,mid. exact (conj eq_refl changed).
Qed.

Lemma done_lt : skp_done_ltA site.
Proof.
  unfold skp_done_ltA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk nx ps RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipA.gz_read_skip_done_lt_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p hv sk nx ps RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last (b0 & b1 & b2 & b3 & b4 & mid & -> & changed).
    exists t0,t1,t2,b0,b1,b2,b3,b4,a5,a6,a7,t3,t4,t5,t6,mid. exact (conj eq_refl changed).
Qed.

Lemma done_eq : skp_done_eqA site.
Proof.
  unfold skp_done_eqA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk nx ps RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipA.gz_read_skip_done_eq_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p sk nx ps RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last (b0 & b1 & b2 & b3 & b4 & mid & -> & changed).
    exists t0,t1,t2,b0,b1,b2,b3,b4,a5,a6,a7,t3,t4,t5,t6,mid. exact (conj eq_refl changed).
Qed.

Lemma fetch_noeof : skp_fetch_noeofA site.
Proof.
  unfold skp_fetch_noeofA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipFetchA.gz_read_skip_fetch_noeof_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last ->.
    exists t0,t1,t2,(wz 0),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma fetch_pend : skp_fetch_pendA site.
Proof.
  unfold skp_fetch_pendA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef ain RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipFetchA.gz_read_skip_fetch_pend_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p ef ain RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last (b1 & ->).
    exists t0,t1,t2,b1,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma at_end : skp_endA site.
Proof.
  unfold skp_endA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p ef RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipA.gz_read_skip_end_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p ef RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last ->.
    exists t0,t1,t2,(wz 0),(wz 0),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma ret_ok : skp_ret_okA site.
Proof.
  unfold skp_ret_okA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p sk RNG SP. intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipFetchA.gz_read_skip_fetch_ret_ok_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p sk RNG SP);assumption.
  - intros last ->.
    exists t0,t1,t2,(wz sk),(wz (-1)),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma ret_have : skp_ret_haveA site.
Proof.
  unfold skp_ret_haveA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hv sk RNG SP. intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipFetchA.gz_read_skip_fetch_ret_have_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p hv sk RNG SP);assumption.
  - intros last ->.
    exists t0,t1,t2,(wz sk),(wz (-1)),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma ret_none : skp_ret_noneA site.
Proof.
  unfold skp_ret_noneA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP. intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipFetchA.gz_read_skip_fetch_ret_none_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p RNG SP);assumption.
  - intros last ->.
    split;[|reflexivity]. exists ra,t0,t1,t2,a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,F,fc. reflexivity.
Qed.

Lemma eof_err : skp_eof_errA site.
Proof.
  unfold skp_eof_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipEofA.gz_read_skip_eof_err_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last ->.
    exists t0,t1,t2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma eof_plain_how : skp_eof_plain_howA site.
Proof.
  unfold skp_eof_plain_howA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p hw RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipEofA.gz_read_skip_eof_plain_how_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p hw RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last (b0 & b1 & b2 & ->).
    exists t0,t1,t2,b0,b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma eof_plain_err : skp_eof_plain_errA site.
Proof.
  unfold skp_eof_plain_errA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m p er RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipEofA.gz_read_skip_eof_plain_err_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      F fc m p er RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last (b0 & b1 & b2 & ->).
    exists t0,t1,t2,b0,b1,b2,a3,a4,a5,a6,a7,t3,t4,t5,t6. reflexivity.
Qed.

Lemma eof_end : skp_eof_endA site.
Proof.
  unfold skp_eof_endA. intros x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 sk F fc m p pa RNG SP lo fr
    (pad & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & link & ->). intros.
  eapply evtF_mono.
  - eapply (GzipReadSkipEofA.gz_read_skip_eof_end_walkA x1 x2 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6
      sk F fc m p pa RNG SP lo pad link r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11);assumption.
  - intros last (mid & -> & changed).
    exists t0,t1,t2,(wz (p+92)),(wz 1),a2,a3,a4,a5,a6,a7,t3,t4,t5,t6,mid. exact (conj eq_refl changed).
Qed.

Lemma pieces : skip_piecesA site.
Proof. exact (conj part (conj done_lt (conj done_eq (conj fetch_noeof (conj fetch_pend
  (conj at_end (conj ret_ok (conj ret_have (conj ret_none (conj eof_err (conj eof_plain_how (conj eof_plain_err eof_end)))))))))))). Qed.

Lemma literal : In (ss_str site,GzReadM.msg_unexpected_eof) RoLitSA.gz_ro_lits.
Proof. unfold site,RoLitSA.gz_ro_lits;cbn [ss_str];repeat first [left;reflexivity|right]. Qed.

Definition run {rc:runConstT} resv depth positive aligned refill n f p top lo B g d st L R lb lib fk m layout
    dest count link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ra fr fc slots Q
    fuel turns pending saved size parent represented owned inv prepared locale finish fail :=
  GzipSkipLayoutLoopA.run resv depth site positive aligned refill n f p top lo B g d st L R lb lib fk m layout
    dest count link gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ra fr fc slots Q
    pieces eq_refl eq_refl fuel turns pending saved size parent represented owned inv prepared locale literal finish fail.
