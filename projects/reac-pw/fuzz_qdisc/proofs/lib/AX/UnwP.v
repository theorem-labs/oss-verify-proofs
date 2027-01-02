(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFl4.v, with its module paths changed and its addresses moved to libreac/fuzz_knock's ASan build; AB1v's tfibsegs is A/AWalkFw0.v's. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/A/AFl4.v (donor image sha256 61768cf4739b), with its module paths changed and its addresses moved to reac-pw/fuzz_qdisc's ASan build. *)
(* Modified by Theorem Labs, 2026-12: made from projects/reac-pw/fuzz_qdisc/proofs/lib/A/AFl4.v at commit theorem-labs/oss-verify-proofs@eedd214b4ade: its walk over an image record (AX/Img.v) in place of tfibsegs and the image's constants, with each computation over the image replaced by a fact of the certificate of AX/UnwW.v. *)
(* Modified by Theorem Labs, 2026-12: in the slow lemmas lia is YM05.v's lf_lia_fast, which tries without the equations
   of quotients and remainders first; in three places the lia of YM05.v comes back before a lemma, so that its statement
   stays the same. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YN3v YI04 YO0d.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YG00 YG0a YG01 YG0f YG0v YG0n YG0d YCe5.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YL02 YL09.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AX Require Import Img Cert F0xG UnwW.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Ltac ceil := try (let H := fresh "CR" in let H2 := fresh "CR" in pose proof (proj1 (@YG0f.ASAN_CEIL_range _)) as H; pose proof H as H2; unfold YG0f.ASAN_CEIL in H2).
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.
Ltac numconst := ceil; unfold kHighMemBeg, kHighMemEnd, kLowShadowBeg, ASAN_CEIL, kThreadObjSize, kStackSpan, t_unwinding, UNW_STK, BST_SIZE, zcanon, M64 in *.
(* The walk of A/AFl4.v over the image record I, with the facts UF of the certificate unw_cert in place of each
   computation over the image. The kernel and unification are to unfold the names of the runs (runs) before the
   symbolic stepper, which cannot run over I. *)
Local Strategy opaque [sym_runN sym_run_toN].
Local Strategy expand [runs xpost].
Ltac urn HS F := lazymatch type of F with
| rX _ ?r = true => urun HS (proj1 (rX_e _ _ F)) r
| rQ _ ?r = true => urun HS (proj1 (rQ_e _ _ F)) r end.
Ltac urt HS stop F := lazymatch type of F with
| rX _ ?r = true => urunto HS stop (proj1 (rX_e _ _ F)) r
| rQ _ ?r = true => urunto HS stop (proj1 (rQ_e _ _ F)) r end.
Section e. Context (I : aimg) (IOK : aimg_ok I) (UF : UnwFacts I (runs I)) {fx : YK11.FPState} {rc : YM05.RunCeil}.
#[local] Abbreviation segs := (ai_segs I).
Section g.
Variables (W : world segs) (ly : alayout) (regs : bvmap 5 word) (mem : word -> option byte) (md : Model).
Variables (this pc0 bp ra0 nfp0 : Z) (ch : list (Z * Z * Z)).
#[local] Abbreviation Hd := (w_H W).
#[local] Abbreviation m0 := (mrestrict (w_H W) mem).
#[local] Abbreviation sp := (bv_unsigned (getr regs 2%bv)).
#[local] Abbreviation T := (ly_T ly).
#[local] Abbreviation C := (ly_C ly).
#[local] Abbreviation top := (ly_top ly).
Hypothesis LY : layout_ok ly.
Hypothesis IMG : img_coverI I ly.
Hypotheses (R10 : getr regs 10%bv = Z_to_bv 64 this) (R11 : getr regs 11%bv = Z_to_bv 64 pc0) (R12 : getr regs 12%bv = Z_to_bv 64 bp)
(R13 : getr regs 13%bv = Z_to_bv 64 0) (R14 : getr regs 14%bv = Z_to_bv 64 1) (R15 : getr regs 15%bv = Z_to_bv 64 30)
(R4 : getr regs 4%bv = Z_to_bv 64 (ai_sym I A_tp)) (Hra : YK0s.ret_ok (getr regs 1%bv)) (Hpc0 : 0 <= pc0 < 2 ^ 64).
Hypotheses (V_inited : val_mem segs m0 (ai_sym I A_inited) 1 1) (V_tsdk1 : val_mem segs m0 (ai_sym I A_tsdk) 1 1)
(V_tsdk2 : val_mem segs m0 (ai_sym I A_tsdk + 4) 4 0)
(V_tp : val_mem segs m0 (ai_sym I A_tp - 88) 8 (ai_sym I A_tsd)) (V_tsd : val_mem segs m0 (ai_sym I A_tsd) 8 C)
(V_ctx : val_mem segs m0 (C + 152) 8 T) (V_t40 : val_mem segs m0 (T + 40) 1 0)
(V_t8 : val_mem segs m0 (T + 8) 8 top) (V_t16 : val_mem segs m0 (T + 16) 8 (ly_bot ly))
(V_unw : val_mem segs m0 (T + t_unwinding) 1 0) (P_unw : apresent Hd mem (T + t_unwinding))
(V_psz1 : val_mem segs m0 (ai_sym I A_psz_ptr) 8 (ai_sym I A_psz)) (V_psz2 : val_mem segs m0 (ai_sym I A_psz) 8 4096).
Hypotheses (Hsp16 : sp mod 16 = 0) (Hsplo : ly_stk_lo ly <= sp - UNW_STK) (P_stk : forall a, sp - UNW_STK <= a < sp -> apresent Hd mem a)
(Hthis8 : this mod 8 = 0) (Hthislo : ly_stk_lo ly <= this) (Hthis_sp : this + BST_SIZE <= sp - UNW_STK \/ sp <= this)
(P_this : forall a, this <= a < this + BST_SIZE -> apresent Hd mem a)
(Hthis_bp : this + BST_SIZE <= bp - 16) (Hsp_bp : sp <= bp - 16) (Hbot_bp : ly_bot ly < bp) (Hbp_hi : bp <= ly_stk_hi ly) (Hbp8 : bp mod 8 = 0)
(Hra0 : rdword (aview segs Hd mem) (bp - 8) = Some ra0) (Hnfp0 : rdword (aview segs Hd mem) (bp - 16) = Some nfp0)
(Hra0_4096 : 4096 <= ra0).
Hypothesis Hch : if bp + 16 <? top
then (if bad_next bp top nfp0 then ch = [] else bp + 16 <= nfp0 /\ fpchain (rdword (aview segs Hd mem)) nfp0 top ch)
else ch = [].
Lemma syms_rng : 4096 <= ai_img_lo I <= ai_img_end I /\ ai_img_end I <= kLowShadowBeg /\
(forall s, ai_img_lo I <= ai_sym I s /\ ai_sym I s + 4096 <= ai_img_end I).
Proof. pose proof (ai_rng _ IOK). pose proof (ai_sym_rng _ IOK). tauto. Qed.
Ltac isyms := pose proof syms_rng as (IS0 & IS1 & ISs);
pose proof (ISs A_inited) as IS2; pose proof (ISs A_tsdk) as IS3; pose proof (ISs A_psz_ptr) as IS4;
pose proof (ISs A_psz) as IS5; pose proof (ISs A_tp) as IS6; pose proof (ISs A_tsd) as IS7; clear ISs.
Lemma T_high : in_app T kThreadObjSize.
Proof. pose proof (lo_app ly LY) as HH. unfold owned_extents in HH. do 2 apply Forall_inv_tail in HH. apply Forall_inv in HH. exact HH. Qed.
Lemma C_high : in_app C 256.
Proof. pose proof (lo_app ly LY) as HH. unfold owned_extents in HH. do 6 apply Forall_inv_tail in HH. apply Forall_inv in HH. exact HH. Qed.
Lemma TC_disj : (T + kThreadObjSize <= C \/ C + 256 <= T) /\ (T + kThreadObjSize <= ly_stk_lo ly \/ ly_stk_lo ly + (ly_stk_hi ly - ly_stk_lo ly) <= T) /\
(C + 256 <= ly_stk_lo ly \/ ly_stk_lo ly + (ly_stk_hi ly - ly_stk_lo ly) <= C).
Proof.
pose proof (lo_disj ly LY) as HD. unfold static_extents, owned_extents in HD. cbn [pairwise app] in HD.
destruct HD as (_ & _ & D3 & _ & _ & _ & D7 & _).
pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail D3)))) as X1.
pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail D3)))))) as X2.
pose proof (Forall_inv (Forall_inv_tail D7)) as X3. unfold zdisjoint in X1, X2, X3. cbn [fst snd] in X1, X2, X3.
split; [exact X1 | split; [exact X2 | exact X3]].
Qed.
Lemma top_facts : ly_stk_lo ly <= ly_bot ly /\ ly_bot ly < top <= ly_stk_hi ly /\ top mod 4096 = 0 /\ ly_stk_hi ly <= kHighMemEnd /\ kHighMemBeg <= ly_stk_lo ly.
Proof. pose proof (lo_top ly LY) as (A1 & A2 & A3 & A4 & A5 & A6 & A7). unfold page_aligned in A3. repeat split; try assumption; apply A2. Qed.
Lemma bot_eq : ly_bot ly = top - kStackSpan. Proof. reflexivity. Qed.
Lemma T_zone : zone3I I T kThreadObjSize.
Proof.
pose proof (lo_disj ly LY) as HD. unfold static_extents, owned_extents in HD. cbn [pairwise app] in HD.
destruct HD as (_ & _ & D3 & _).
pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail (Forall_inv_tail D3))))))) as X.
exact (zone3_introI I ly T kThreadObjSize IMG ltac:(unfold kThreadObjSize; lia) T_high X).
Qed.
Lemma C_zone : zone3I I C 256.
Proof.
pose proof (lo_disj ly LY) as HD. unfold static_extents, owned_extents in HD. cbn [pairwise app] in HD.
destruct HD as (_ & _ & _ & _ & _ & _ & D7 & _).
pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail D7))) as X.
exact (zone3_introI I ly C 256 IMG ltac:(lia) C_high X).
Qed.
Ltac zoneTC := pose proof T_zone as TZ; pose proof C_zone as CZ;
unfold zone3I, zone3casesI, kLowShadowBeg, kHighMemBeg, kThreadObjSize in TZ, CZ.
Lemma T_off : forall a, T <= a < T + kThreadObjSize -> off_imgI I a.
Proof. intros a Ha. exact (zone3_off_imgI I IOK T kThreadObjSize a T_zone Ha). Qed.
Lemma unw_off : off_imgI I (T + t_unwinding).
Proof. apply T_off. unfold t_unwinding, kThreadObjSize. lia. Qed.
Lemma zone_facts :
0x10007fff8000 <= ly_stk_lo ly /\ ly_stk_lo ly <= top - 8388608 /\ top <= ly_stk_hi ly /\ ly_stk_hi ly <= 0x800000000000 /\
4096 <= T /\ T + 4096 <= 140737479966720 /\ 4096 <= C /\ C + 256 <= 140737479966720 /\
(T + 4096 <= C \/ C + 256 <= T) /\ (T + 4096 <= ly_stk_lo ly \/ ly_stk_hi ly <= T) /\ (C + 256 <= ly_stk_lo ly \/ ly_stk_hi ly <= C) /\
ly_stk_lo ly <= sp - 144 /\ sp <= bp - 16 /\ ly_stk_lo ly <= this /\ this + 2064 <= bp - 16 /\ (this + 2064 <= sp - 144 \/ sp <= this) /\
top - 8388608 < bp /\ bp <= ly_stk_hi ly.
Proof.
pose proof T_high as [B1 B2]. pose proof C_high as [B3 B4]. pose proof TC_disj as (B5 & B6 & B7). pose proof top_facts as (B8 & B9 & B10 & B11 & B12).
pose proof Hsplo as C1. pose proof Hsp_bp as C2. pose proof Hthislo as C3. pose proof Hthis_bp as C4. pose proof Hthis_sp as C5.
pose proof Hbot_bp as C6. pose proof Hbp_hi as C7.
clear - B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11 B12 C1 C2 C3 C4 C5 C6 C7.
ceil; unfold in_app, ly_bot, kHighMemBeg, kHighMemEnd, kLowShadowBeg, ASAN_CEIL, kThreadObjSize, kStackSpan, UNW_STK, BST_SIZE in *.
repeat split; lia.
Qed.
Ltac zone := pose proof zone_facts as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13 & Z14 & Z15 & Z16 & Z17 & Z18).
Definition XW : list word := [Z_to_bv 64 T; Z_to_bv 64 C; Z_to_bv 64 top; Z_to_bv 64 nfp0; Z_to_bv 64 ra0].
Definition E0 : env := Ereg regs XW.
Lemma EaT : ew E0 aT = Z_to_bv 64 T. Proof. reflexivity. Qed.
Lemma EaC : ew E0 aC = Z_to_bv 64 C. Proof. reflexivity. Qed.
Lemma EaTOP : ew E0 aTOP = Z_to_bv 64 top. Proof. reflexivity. Qed.
Lemma EaNFP : ew E0 aNFP = Z_to_bv 64 nfp0. Proof. reflexivity. Qed.
Lemma EaRA : ew E0 aRA = Z_to_bv 64 ra0. Proof. reflexivity. Qed.
Lemma EaT' : ew E0 32 = Z_to_bv 64 T. Proof. reflexivity. Qed.
Lemma EaC' : ew E0 33 = Z_to_bv 64 C. Proof. reflexivity. Qed.
Lemma EaTOP' : ew E0 34 = Z_to_bv 64 top. Proof. reflexivity. Qed.
Lemma EaNFP' : ew E0 35 = Z_to_bv 64 nfp0. Proof. reflexivity. Qed.
Lemma EaRA' : ew E0 36 = Z_to_bv 64 ra0. Proof. reflexivity. Qed.
Lemma Er (k : nat) (r : bv 5) : Z.of_nat k = bv_unsigned r -> ew E0 k = getr regs r.
Proof. intros Hk. exact (ew_Ereg_nat regs XW k r Hk). Qed.
Lemma E1 : ew E0 1 = getr regs 1%bv. Proof. exact (Er 1 1%bv eq_refl). Qed.
Lemma E2 : ew E0 2 = getr regs 2%bv. Proof. exact (Er 2 2%bv eq_refl). Qed.
Lemma E10 : ew E0 10 = Z_to_bv 64 this. Proof. rewrite <- R10. exact (Er 10 10%bv eq_refl). Qed.
Lemma E11 : ew E0 11 = Z_to_bv 64 pc0. Proof. rewrite <- R11. exact (Er 11 11%bv eq_refl). Qed.
Lemma E12 : ew E0 12 = Z_to_bv 64 bp. Proof. rewrite <- R12. exact (Er 12 12%bv eq_refl). Qed.
Lemma nfp0_range : 0 <= nfp0 < 2 ^ 64. Proof. exact (rdword_range _ _ _ _ Hnfp0). Qed.
Lemma ra0_range : 0 <= ra0 < 2 ^ 64. Proof. exact (rdword_range _ _ _ _ Hra0). Qed.
Lemma sp_range : 0 <= sp < 2 ^ 64. Proof. apply u64_range. Qed.
Ltac evals := rewrite ?EaT, ?EaC, ?EaTOP, ?EaNFP, ?EaRA, ?E2, ?E10, ?E11, ?E12, ?E1.
#[local] Abbreviation msU0 :=(mkst regs (Z_to_bv 64 (ai_sym I F_UnwindImpl)) mem (seg_rom segs)).
(* up to the next such line: YM05.v's lia that tries without the equations of quotients and remainders first *)
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Lemma REG0_ok : Forall (region_ok segs E0 m0) (UMEM0 I).
Proof.
zone. isyms. pose proof nfp0_range as NR. pose proof ra0_range as RR. pose proof Hpc0 as PR. pose proof sp_range as SR.
unfold UMEM0, UCONST, R_S, R_O1a0, R_O1b0, R_O2, R_F, R_C, R_T1, R_T2, lit1, lit4, lit8. cbn [app].
apply Forall_cons. { apply (region_ok_stack segs E0 m0 2 sp (- UNW_STK)); [rewrite E2; reflexivity | clear - Z1 Z12; numconst; lia | clear - SR; lia |].
intros a Ha. apply apresent_writableI, P_stk; exact Ha. }
apply Forall_cons. { apply (region_ok_window E0 m0 10 this); [rewrite E10; apply unsigned_lit_small; clear - Z1 Z14 Z15 Z18 Z4; numconst; lia
| clear - Z1 Z14; numconst; lia | clear - Z15 Z18 Z4; numconst; lia |].
intros a Ha. apply apresent_writableI, P_this; clear - Ha; numconst; lia. }
apply Forall_cons. { apply (region_ok_window E0 m0 10 this); [rewrite E10; apply unsigned_lit_small; clear - Z1 Z14 Z15 Z18 Z4; numconst; lia
| clear - Z1 Z14; numconst; lia | clear - Z15 Z18 Z4; numconst; lia |].
intros a Ha. apply apresent_writableI, P_this; clear - Ha; numconst; lia. }
apply Forall_cons. { apply (region_ok_window E0 m0 10 this); [rewrite E10; apply unsigned_lit_small; clear - Z1 Z14 Z15 Z18 Z4; numconst; lia
| clear - Z1 Z14; numconst; lia | clear - Z15 Z18 Z4; numconst; lia |].
intros a Ha. apply apresent_writableI, P_this; clear - Ha; numconst; lia. }
apply Forall_cons. {   unfold region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite E12, unsigned_lit_small by (clear - Z1 Z2 Z17 Z18 Z4; numconst; lia).
split; [clear - Z1 Z2 Z17; numconst; lia|]. split; [clear - Z18 Z4; numconst; lia|]. split; [intros o Ho; lia|].
apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]].
- eapply (chunk_ok_val segs E0 m0 bp (-16) 8 (SOff aNFP 0) nfp0); [cbn [sv_denot]; rewrite EaNFP, unsigned_lit_small by exact NR; f_equal; lia | exact NR | clear; numconst; cbn; lia |].
replace (bp + -16) with (bp - 16) by lia. exact (val_mem_of_rdword segs _ _ _ _ Hnfp0).
- eapply (chunk_ok_val segs E0 m0 bp (-8) 8 (SOff aRA 0) ra0); [cbn [sv_denot]; rewrite EaRA, unsigned_lit_small by exact RR; f_equal; lia | exact RR | clear; numconst; cbn; lia |].
replace (bp + -8) with (bp - 8) by lia. exact (val_mem_of_rdword segs _ _ _ _ Hra0). }
apply Forall_cons. { apply (region_ok_lit E0 m0 (ai_sym I A_inited) 1 1 V_inited); clear - IS0 IS1 IS2; numconst; cbn; lia. }
apply Forall_cons. { apply (region_ok_lit E0 m0 (ai_sym I A_tsdk) 1 1 V_tsdk1); clear - IS0 IS1 IS3; numconst; cbn; lia. }
apply Forall_cons. { apply (region_ok_lit E0 m0 (ai_sym I A_tsdk + 4) 4 0 V_tsdk2); clear - IS0 IS1 IS3; numconst; cbn; lia. }
apply Forall_cons. { apply (region_ok_lit E0 m0 (ai_sym I A_tp - 88) 8 (ai_sym I A_tsd) V_tp); clear - IS0 IS1 IS6 IS7; numconst; cbn; lia. }
apply Forall_cons. { apply (region_ok_atom8 E0 m0 (ai_sym I A_tsd) aC C V_tsd EaC); clear - Z7 Z8 IS0 IS1 IS7; numconst; lia. }
apply Forall_cons. { apply (region_ok_lit E0 m0 (ai_sym I A_psz_ptr) 8 (ai_sym I A_psz) V_psz1); clear - IS0 IS1 IS4 IS5; numconst; cbn; lia. }
apply Forall_cons. { apply (region_ok_lit E0 m0 (ai_sym I A_psz) 8 4096 V_psz2); clear - IS0 IS1 IS5; numconst; cbn; lia. }
apply Forall_cons. {   unfold region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite EaC, unsigned_lit_small by (clear - Z7 Z8; numconst; lia).
split; [clear - Z7; numconst; lia|]. split; [clear - Z8; numconst; lia|]. split; [intros o Ho; lia|].
apply Forall_cons; [| apply Forall_nil].
eapply (chunk_ok_val segs E0 m0 C 152 8 (SOff aT 0) T); [cbn [sv_denot]; rewrite EaT, unsigned_lit_small by (clear - Z5 Z6; numconst; lia); f_equal; lia
| clear - Z5 Z6; numconst; lia | clear; numconst; cbn; lia | exact V_ctx]. }
apply Forall_cons. {   unfold region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite EaT, unsigned_lit_small by (clear - Z5 Z6; numconst; lia).
split; [clear - Z5; numconst; lia|]. split; [clear - Z6; numconst; lia|]. split; [intros o Ho; lia|].
apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]].
- eapply (chunk_ok_val segs E0 m0 T 8 8 (SOff aTOP 0) top); [cbn [sv_denot]; rewrite EaTOP, unsigned_lit_small by (clear - Z1 Z2 Z3 Z4; numconst; lia); f_equal; lia
| clear - Z1 Z2 Z3 Z4; numconst; lia | clear; numconst; cbn; lia | exact V_t8].
- eapply (chunk_ok_val segs E0 m0 T 16 8 (SOff aTOP (- kStackSpan)) (top - kStackSpan));
[cbn [sv_denot]; rewrite EaTOP, unsigned_lit_small by (clear - Z1 Z2 Z3 Z4; numconst; lia); f_equal; lia
| clear - Z1 Z2 Z3 Z4; numconst; lia | clear; numconst; cbn; lia | rewrite <- bot_eq; exact V_t16].
- eapply (chunk_ok_val segs E0 m0 T 40 1 (SLit 0) 0); [reflexivity | clear; numconst; cbn; lia | cbn; lia | exact V_t40]. }
apply Forall_cons; [| apply Forall_nil].
{   unfold region_ok. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite EaT, unsigned_lit_small by (clear - Z5 Z6; numconst; lia).
split; [clear - Z5; numconst; lia|]. split; [clear - Z6; numconst; lia|]. split.
{ intros o Ho. replace (T + o) with (T + t_unwinding) by (clear - Ho; lia). apply apresent_writableI; exact P_unw. }
apply Forall_cons; [| apply Forall_nil].
eapply (chunk_ok_val segs E0 m0 T t_unwinding 1 (SLit 0) 0); [reflexivity | clear; numconst; cbn; lia | cbn; lia | exact V_unw]. }
Qed.
Lemma PAIRS_ok : pairwise_disjoint E0 (UMEM0 I).
Proof.
zone. isyms. pose proof (uord_e I (f_uord _ _ UF)) as UO. pose proof sp_range as SR.
apply pairwise_disjoint_of_extents. unfold UMEM0, UCONST, R_S, R_O1a0, R_O1b0, R_O2, R_F, R_C, R_T1, R_T2, lit1, lit4, lit8, atom8, extent_of_region.
cbn [map app YP09.r_base YP09.r_lo YP09.r_hi base_val].
rewrite E2, E10, E12, EaT, EaC. rewrite !unsigned_lit_small by (clear - Z1 Z2 Z4 Z5 Z6 Z7 Z8 Z14 Z15 Z17 Z18; numconst; lia).
zoneTC.
clear - Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18 SR TZ CZ IS0 IS1 IS2 IS3 IS4 IS5 IS6 IS7 UO.
numconst. cbn [zpairwise_disjoint zall_disjoint]. unfold zdisj. cbn [fst snd].
repeat split; lia.
Qed.
Lemma FACTS_ok : facts_ok E0 UF0.
Proof.
zone. pose proof nfp0_range as NR. pose proof ra0_range as RR. pose proof Hpc0 as PR. pose proof sp_range as SR.
pose proof top_facts as (_ & _ & TA & _). pose proof (lo_T_al ly LY) as TAL. pose proof (lo_C_al ly LY) as CAL. unfold page_aligned in TAL.
pose proof Hsp16 as A16. pose proof Hthis8 as A8. pose proof Hbp8 as B8. pose proof Hra0_4096 as RA.
assert (AF : forall k X lo hi al, ew E0 k = Z_to_bv 64 X -> 0 <= X < 2 ^ 64 -> lo <= X <= hi -> X mod 2 ^ al = 0 -> 0 <= al <= 64 -> afact_ok E0 k (mkAF lo hi al)).
{ clear. intros k X lo hi al HE HX HB HM HA. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite HE. rewrite unsigned_lit_small by exact HX. repeat split; lia. }
assert (E2' : ew E0 2 = Z_to_bv 64 sp) by (rewrite E2; symmetry; apply Z_to_bv_bv_unsigned).
split; [| split; [| exact Logic.I]].
- unfold UF0, UF_atoms. cbn [f_atoms atoms_ok]. unfold aT, aC, aTOP, aNFP, aRA.
split. { apply (AF 2%nat sp _ _ _ E2'); clear - SR Z1 Z12 Z13 Z18 Z4 A16; [lia | numconst; lia | exact A16 | lia]. }
split. { apply (AF 10%nat this _ _ _ E10); clear - Z1 Z14 Z15 Z18 Z4 A8; [numconst; lia | numconst; lia | exact A8 | lia]. }
split. { apply (AF 11%nat pc0 _ _ _ E11); clear - PR; [lia | lia | apply Z.mod_1_r | lia]. }
split. { apply (AF 12%nat bp _ _ _ E12); clear - Z1 Z2 Z17 Z18 Z4 B8; [numconst; lia | numconst; lia | exact B8 | lia]. }
split. { apply (AF 32%nat T _ _ _ EaT); clear - Z5 Z6 TAL; [numconst; lia | numconst; lia | exact TAL | lia]. }
split. { apply (AF 33%nat C _ _ _ EaC); clear - Z7 Z8 CAL; [numconst; lia | numconst; lia | exact CAL | lia]. }
split. { apply (AF 34%nat top _ _ _ EaTOP); clear - Z1 Z2 Z3 Z4 TA; [numconst; lia | numconst; lia | exact TA | lia]. }
split. { apply (AF 35%nat nfp0 _ _ _ EaNFP); clear - NR; [lia | lia | apply Z.mod_1_r | lia]. }
split; [| exact Logic.I]. { apply (AF 36%nat ra0 _ _ _ EaRA); clear - RR RA; [lia | lia | apply Z.mod_1_r | lia]. }
-   unfold UF0, UF_conds. cbn [f_conds conds_ok]. split; [| exact Logic.I].
unfold acond_ok. cbn [ac_c ac_a ac_b]. unfold branch_taken, bv_ltu. rewrite !denot_SOff, EaTOP, E12.
rewrite !unsigned_lit_small by (clear - Z1 Z2 Z3 Z4 Z17 Z18; numconst; lia). unfold zcanon.
rewrite !Z.mod_small by (clear - Z1 Z2 Z3 Z4 Z17 Z18; numconst; lia).
apply Z.ltb_lt. clear - Z17. numconst. lia.
Qed.
Lemma SEED_ok : st_ok segs E0 (SS_U0 I) (restrict Hd msU0).
Proof.
rewrite restrict_mkst_fx. unfold SS_U0, UREGS0. apply (entry_st_ok_full segs).
- apply regs_ok_pin; [| intros X; discriminate | cbn [sv_denot]; exact R15].
apply regs_ok_pin; [| intros X; discriminate | cbn [sv_denot]; exact R14].
apply regs_ok_pin; [| intros X; discriminate | cbn [sv_denot]; exact R13].
apply regs_ok_pin; [apply regs_ok_Ereg | intros X; discriminate | cbn [sv_denot]; exact R4].
- exact (f_seed _ _ UF).
- cbn [ms_mem mkst]. exact REG0_ok.
- exact PAIRS_ok.
- exact FACTS_ok.
Qed.
Definition WINX (a : Z) : Prop :=
(sp - UNW_STK <= a < sp) \/ (this + 8 <= a < this + 12) \/ (this + 16 <= a < this + 24) \/ (this + 2056 <= a < this + BST_SIZE) \/
(T + t_unwinding <= a < T + t_unwinding + 1).
Definition WINQ (q a : Z) : Prop := WINX a \/ (q <= a < q + 8).
Definition WIN (a : Z) : Prop := WINX a \/ (this + 24 <= a < this + 16 + 8 * 30).
Definition envU (E : env) : Prop := forall k, (k < 35)%nat -> ew E k = ew E0 k.
(* the lia of YM05.v again, so that the next lemma takes the same hypotheses of the section as before *)
Local Ltac Lia.lia ::= YM05.lf_lia_div.
Lemma windows_WINQ : forall E rs a, envU E -> wsk_ok WSK rs = true -> in_wrange E rs a -> WINQ (bv_unsigned (ew E aQ)) a.
Proof.
intros E rs a HE Hb Hw. zone.
destruct (in_wrange_windows E rs a Hw) as (b & lo & hi & Hin & Hr).
pose proof (proj1 (forallb_forall _ _) Hb _ Hin) as Ht. cbn beta in Ht. apply Bool.orb_prop in Ht as [Ht|Ht].
2:{ cbn [fst snd] in Ht. apply Z.leb_le in Ht. exfalso. clear - Hr Ht. lia. }
unfold WSK, WSKX in Ht. cbn [existsb app] in Ht. unfold WINQ, WINX.
repeat (apply Bool.orb_prop in Ht as [Ht|Ht]);
try (apply win_eqb_eq in Ht; injection Ht as -> -> ->; cbn [fst snd base_val] in Hr).
- rewrite (HE 2%nat ltac:(lia)), E2 in Hr. clear - Hr. lia.
- rewrite (HE 10%nat ltac:(lia)), E10, unsigned_lit_small in Hr by (clear - Z1 Z14 Z15 Z18 Z4; numconst; lia). clear - Hr. lia.
- rewrite (HE 10%nat ltac:(lia)), E10, unsigned_lit_small in Hr by (clear - Z1 Z14 Z15 Z18 Z4; numconst; lia). clear - Hr. lia.
- rewrite (HE 10%nat ltac:(lia)), E10, unsigned_lit_small in Hr by (clear - Z1 Z14 Z15 Z18 Z4; numconst; lia). clear - Hr. numconst. lia.
- unfold aT in Hr. rewrite (HE 32%nat ltac:(lia)) in Hr. change (ew E0 32) with (ew E0 aT) in Hr. rewrite EaT, unsigned_lit_small in Hr by (clear - Z5 Z6; numconst; lia).
clear - Hr. lia.
- unfold aQ in Hr |- *. clear - Hr. lia.
- discriminate Ht.
Qed.
Lemma windows_WINX : forall E rs a, envU E -> wsk_ok WSKX rs = true -> in_wrange E rs a -> WINX a.
Proof.
intros E rs a HE Hb Hw. zone.
destruct (in_wrange_windows E rs a Hw) as (b & lo & hi & Hin & Hr).
pose proof (proj1 (forallb_forall _ _) Hb _ Hin) as Ht. cbn beta in Ht. apply Bool.orb_prop in Ht as [Ht|Ht].
2:{ cbn [fst snd] in Ht. apply Z.leb_le in Ht. exfalso. clear - Hr Ht. lia. }
unfold WSKX in Ht. cbn [existsb] in Ht. unfold WINX.
repeat (apply Bool.orb_prop in Ht as [Ht|Ht]);
try (apply win_eqb_eq in Ht; injection Ht as -> -> ->; cbn [fst snd base_val] in Hr).
- rewrite (HE 2%nat ltac:(lia)), E2 in Hr. clear - Hr. lia.
- rewrite (HE 10%nat ltac:(lia)), E10, unsigned_lit_small in Hr by (clear - Z1 Z14 Z15 Z18 Z4; numconst; lia). clear - Hr. lia.
- rewrite (HE 10%nat ltac:(lia)), E10, unsigned_lit_small in Hr by (clear - Z1 Z14 Z15 Z18 Z4; numconst; lia). clear - Hr. lia.
- rewrite (HE 10%nat ltac:(lia)), E10, unsigned_lit_small in Hr by (clear - Z1 Z14 Z15 Z18 Z4; numconst; lia). clear - Hr. numconst. lia.
- unfold aT in Hr. rewrite (HE 32%nat ltac:(lia)) in Hr. change (ew E0 32) with (ew E0 aT) in Hr. rewrite EaT, unsigned_lit_small in Hr by (clear - Z5 Z6; numconst; lia).
clear - Hr. lia.
- discriminate Ht.
Qed.
Lemma WINQ_WIN : forall q a, this + 24 <= q -> q + 8 <= this + 16 + 8 * 30 -> WINQ q a -> WIN a.
Proof. intros q a HQ1 HQ2 [Hx | Hq]; [left; exact Hx | right]. clear - HQ1 HQ2 Hq. lia. Qed.
Lemma WINX_WIN : forall a, WINX a -> WIN a.
Proof. intros a Hx. left. exact Hx. Qed.
Lemma WIN_off : forall a, WIN a -> off_imgI I a.
Proof.
intros a Ha. destruct (Z.eq_dec a (T + t_unwinding)) as [->|Hne]; [exact unw_off|]. right.
zone. pose proof sp_range as SR. pose proof (ai_rng _ IOK) as AR. unfold WIN, WINX in Ha. clear - Ha Hne Z1 Z12 Z13 Z14 Z15 Z4 Z18 SR AR. numconst. lia.
Qed.
Lemma pres_after_run_off : forall E ss' rs (ms ms' : machine_state),
st_ok segs E ss' (restrict Hd ms') -> frame_of E rs (ms_mem ms) (ms_mem ms') -> windows (ss_mem ss') = windows rs ->
(forall a, in_wrange E rs a -> off_imgI I a) ->
forall a, apresent Hd (ms_mem ms) a -> apresent Hd (ms_mem ms') a.
Proof.
clear - W IOK. intros E ss' rs ms ms' HS HF Hws Hhi a Ha.
set (x := Z_to_bv 64 a). assert (Ex : Z_to_bv 64 (bv_unsigned x) = x) by apply Z_to_bv_bv_unsigned.
destruct (in_wrangeb E (ss_mem ss') (bv_unsigned x)) eqn:Hb.
- destruct (in_wrangeb_true E _ _ Hb) as (i & r & Hi & Hr).
assert (P : apresent Hd (ms_mem ms') (bv_unsigned x)).
{ apply (st_ok_window_apresent_offI I IOK Hd E ss' ms' i r _ HS Hi Hr). apply Hhi.
apply (in_wrange_of_windows E (ss_mem ss') rs); [symmetry; exact Hws|]. exists r. split; [exact (nth_error_In _ _ Hi) | exact Hr]. }
unfold apresent in P |- *. rewrite Ex in P. exact P.
- apply (apresent_same Hd (ms_mem ms)); [| exact Ha]. apply (HF x). intros Hw.
exact (in_wrangeb_false E _ _ Hb (in_wrange_of_windows E rs (ss_mem ss') _ Hws Hw)).
Qed.
Lemma frame_WINQ : forall E rs (m m' : word -> option byte),
envU E -> wsk_ok WSK rs = true -> frame_of E rs m m' -> forall x : word, ~ WINQ (bv_unsigned (ew E aQ)) (bv_unsigned x) -> m' x = m x.
Proof. intros E rs m m' HE Hb HF x Hx. apply HF. intros Hw. apply Hx. exact (windows_WINQ E rs _ HE Hb Hw). Qed.
Lemma frame_WINX : forall E rs (m m' : word -> option byte),
envU E -> wsk_ok WSKX rs = true -> frame_of E rs m m' -> forall x : word, ~ WINX (bv_unsigned x) -> m' x = m x.
Proof. intros E rs m m' HE Hb HF x Hx. apply HF. intros Hw. apply Hx. exact (windows_WINX E rs _ HE Hb Hw). Qed.
Lemma pres_runQ : forall E ss' rs (ms ms' : machine_state),
envU E -> this + 24 <= bv_unsigned (ew E aQ) -> bv_unsigned (ew E aQ) + 8 <= this + 16 + 8 * 30 -> wsk_ok WSK rs = true ->
st_ok segs E ss' (restrict Hd ms') -> frame_of E rs (ms_mem ms) (ms_mem ms') -> windows (ss_mem ss') = windows rs ->
forall a, apresent Hd (ms_mem ms) a -> apresent Hd (ms_mem ms') a.
Proof.
intros E ss' rs ms ms' HE HQ1 HQ2 Hb HS HF Hws. apply (pres_after_run_off E ss' rs ms ms' HS HF Hws).
intros a Ha. apply WIN_off. apply (WINQ_WIN _ a HQ1 HQ2). exact (windows_WINQ E _ a HE Hb Ha).
Qed.
Lemma pres_runX : forall E ss' rs (ms ms' : machine_state),
envU E -> wsk_ok WSKX rs = true ->
st_ok segs E ss' (restrict Hd ms') -> frame_of E rs (ms_mem ms) (ms_mem ms') -> windows (ss_mem ss') = windows rs ->
forall a, apresent Hd (ms_mem ms) a -> apresent Hd (ms_mem ms') a.
Proof.
intros E ss' rs ms ms' HE Hb HS HF Hws. apply (pres_after_run_off E ss' rs ms ms' HS HF Hws).
intros a Ha. apply WIN_off. apply WINX_WIN. exact (windows_WINX E _ a HE Hb Ha).
Qed.
Definition TR : list Z := if bp + 16 <? top then unwind_of_chain pc0 ((bp, ra0, nfp0) :: ch) else [pc0].
Definition UPOST : world segs -> config -> Prop := fun W' c' =>
W' = W /\ exists regs' mem' mat,
c' = mkCfg (mkst regs' (getr regs 1%bv) mem' (seg_rom segs)) (with_vm_backing (m_vm_lazy md) mat md) /\
regs_preserved regs regs' /\
(forall x : word, ~ (sp - UNW_STK <= bv_unsigned x < sp) -> ~ (this + 8 <= bv_unsigned x < this + 12) ->
~ (this + 16 <= bv_unsigned x < this + 16 + 8 * 30) -> ~ (this + 2056 <= bv_unsigned x < this + BST_SIZE) ->
mem' x = mem x) /\
(forall a, apresent Hd mem a -> apresent Hd mem' a) /\
val_mem segs (mrestrict Hd mem') (this + 8) 4 (Z.of_nat (length TR)) /\
(forall i, (i < length TR)%nat -> val_mem segs (mrestrict Hd mem') (this + 16 + 8 * Z.of_nat i) 8 (nth i TR 0)) /\
val_mem segs (mrestrict Hd mem') (this + 2056) 8 bp.
Definition INV (m : word -> option byte) (acc : list Z) : Prop :=
(forall x : word, ~ WIN (bv_unsigned x) -> m x = mem x) /\
(forall a, apresent Hd mem a -> apresent Hd m a) /\
(1 <= length acc <= 30)%nat /\ nth 0 acc 0 = pc0 /\
(forall i, (1 <= i < length acc)%nat -> val_mem segs (mrestrict Hd m) (this + 16 + 8 * Z.of_nat i) 8 (nth i acc 0)).
Lemma unw_byte_same : forall (m' : word -> option byte),
val_mem segs (mrestrict Hd m') (T + t_unwinding) 1 0 -> m' (Z_to_bv 64 (T + t_unwinding)) = mem (Z_to_bv 64 (T + t_unwinding)).
Proof.
intros m' Hv. zone. pose proof P_unw as [Hh _].
pose proof (V_unw 0%nat ltac:(lia)) as A. pose proof (Hv 0%nat ltac:(lia)) as B. rewrite Z.add_0_r in A, B.
unfold mbyte in A, B. unfold mrestrict in A, B. rewrite Hh in A, B.
rewrite (ai_rom_off _ IOK (T + t_unwinding) unw_off) in A, B.
destruct (m' (Z_to_bv 64 (T + t_unwinding))) as [b'|]; [|discriminate B].
destruct (mem (Z_to_bv 64 (T + t_unwinding))) as [b|]; [|discriminate A]. congruence.
Qed.
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Lemma exit_ok : forall E ms mat acc,
st_ok segs E (S_X I) (restrict Hd ms) -> envU E -> INV (ms_mem ms) acc -> bv_unsigned (ew E aZ) = Z.of_nat (length acc) -> acc = TR ->
SRr segs W (mkCfg ms (with_vm_backing (m_vm_lazy md) mat md)) UPOST.
Proof.
intros E ms mat acc HS HE HI IL Hacc. pose proof (ai_nowrap _ IOK) as Hwx. zone. symmetry in IL.
pose proof HE as HEk. pose proof HI as (IF & IP & IL2 & I0 & IT).
pose proof (f_xp _ _ UF) as XCs. unfold xpost in XCs. csplit XCs. destruct (rX_e _ _ (f_x1 _ _ UF)) as (_ & WOK & WE).
urn HS (f_x1 _ _ UF).
eapply (SRr_ret_c segs (ai_rtA I) (ai_tbl_ok _ IOK) Hwx W); [exact HS | eassumption |].
intros mat'. rewrite wvb_collapse. split; [reflexivity|].
lazymatch goal with |- context [mkst (ms_regs ?msf) _ (ms_mem _) _] =>
exists (ms_regs msf), (ms_mem msf), mat' end.
rreg_c HS (1%bv : bv 5) Q1. rewrite (HEk 1%nat ltac:(lia)), E1 in Q1.
split. { rewrite Q1. unfold YK0s.ret_ok in Hra. rewrite Hra. reflexivity. }
split. { apply regs_preserved_intro.
- rreg_c HS (2%bv : bv 5) Q. rewrite Q, (HEk 2%nat ltac:(lia)). exact E2.
- rreg_c HS (3%bv : bv 5) Q. rewrite Q, (HEk 3%nat ltac:(lia)). exact (Er 3 3%bv eq_refl).
- rreg_c HS (4%bv : bv 5) Q. rewrite Q. symmetry. exact R4.
- rreg_c HS (8%bv : bv 5) Q. rewrite Q, (HEk 8%nat ltac:(lia)). exact (Er 8 8%bv eq_refl).
- rreg_c HS (9%bv : bv 5) Q. rewrite Q, (HEk 9%nat ltac:(lia)). exact (Er 9 9%bv eq_refl).
- rreg_c HS (18%bv : bv 5) Q. rewrite Q, (HEk 18%nat ltac:(lia)). exact (Er 18 18%bv eq_refl).
- rreg_c HS (19%bv : bv 5) Q. rewrite Q, (HEk 19%nat ltac:(lia)). exact (Er 19 19%bv eq_refl).
- rreg_c HS (20%bv : bv 5) Q. rewrite Q, (HEk 20%nat ltac:(lia)). exact (Er 20 20%bv eq_refl).
- rreg_c HS (21%bv : bv 5) Q. rewrite Q, (HEk 21%nat ltac:(lia)). exact (Er 21 21%bv eq_refl).
- rreg_c HS (22%bv : bv 5) Q. rewrite Q, (HEk 22%nat ltac:(lia)). exact (Er 22 22%bv eq_refl).
- rreg_c HS (23%bv : bv 5) Q. rewrite Q, (HEk 23%nat ltac:(lia)). exact (Er 23 23%bv eq_refl).
- rreg_c HS (24%bv : bv 5) Q. rewrite Q, (HEk 24%nat ltac:(lia)). exact (Er 24 24%bv eq_refl).
- rreg_c HS (25%bv : bv 5) Q. rewrite Q, (HEk 25%nat ltac:(lia)). exact (Er 25 25%bv eq_refl).
- rreg_c HS (26%bv : bv 5) Q. rewrite Q, (HEk 26%nat ltac:(lia)). exact (Er 26 26%bv eq_refl).
- rreg_c HS (27%bv : bv 5) Q. rewrite Q, (HEk 27%nat ltac:(lia)). exact (Er 27 27%bv eq_refl). }
pose proof (frame_WINX E _ _ _ HE WOK HF) as FR.
lazymatch type of HS with st_ok _ _ _ (restrict _ ?msf) =>
assert (UNW : val_mem segs (mrestrict Hd (ms_mem msf)) (T + t_unwinding) 1 0);
[ memv_c HS 13%nat 0%nat; [unfold aT; rewrite (HEk 32%nat ltac:(lia)); change (ew E0 32) with (ew E0 aT); rewrite EaT, unsigned_lit_small by (clear - Z5 Z6; numconst; lia); reflexivity
| reflexivity | clear; lia] |] end.
assert (THIS : bv_unsigned (ew E 10) = this).
{ rewrite (HEk 10%nat ltac:(lia)), E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
split.
{   intros x N1 N2 N3 N4.
destruct (Z.eq_dec (bv_unsigned x) (T + t_unwinding)) as [Ex | Nx].
- rewrite <- (Z_to_bv_bv_unsigned 64 x), Ex. apply unw_byte_same. exact UNW.
- rewrite FR by (unfold WINX; clear - N1 N2 N3 N4 Nx; numconst; lia).
apply IF. unfold WIN, WINX. clear - N1 N2 N3 N4 Nx. numconst. lia. }
split.
{   intros a Ha. lazymatch type of HS with st_ok _ _ ?ssf (restrict _ ?msf) =>
apply (pres_runX E ssf (ss_mem (S_X I)) ms msf HE WOK HS HF WE) end. apply IP. exact Ha. }
rewrite <- Hacc. split.
{   memv_c HS 0%nat 0%nat; [rewrite THIS; reflexivity | cbn [sv_denot]; unfold aZ in IL; rewrite <- IL, Z.add_0_r; reflexivity | clear - IL2; lia]. }
split.
{   intros i Hi. destruct i as [|i].
- memv_c HS 2%nat 0%nat; [rewrite THIS; clear; lia | cbn [sv_denot]; rewrite (HEk 11%nat ltac:(lia)), E11, unsigned_lit_small, Z.add_0_r, I0 by exact Hpc0; reflexivity | rewrite I0; exact Hpc0].
- eapply val_mem_frame; [| exact (IT (S i) ltac:(clear - Hi; lia))].
intros k Hk. apply FR. rewrite unsigned_lit_small by (clear - Hi Hk IL2 Z1 Z14 Z15 Z18 Z4; numconst; lia).
unfold WINX. clear - Hi Hk IL2 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18. numconst. lia. }
memv_c HS 3%nat 0%nat; [rewrite THIS; reflexivity | cbn [sv_denot]; rewrite (HEk 12%nat ltac:(lia)), E12, unsigned_lit_small, Z.add_0_r by (clear - Z1 Z2 Z17 Z18 Z4; numconst; lia); reflexivity
| clear - Z1 Z2 Z17 Z18 Z4; numconst; lia].
Qed.
(* the lia of YM05.v again, so that the next lemma takes the same hypotheses of the section as before *)
Local Ltac Lia.lia ::= YM05.lf_lia_div.
Lemma envU_havoc : forall E k ws, envU E -> (35 <= k)%nat -> envU (havoc E k ws).
Proof. intros E k ws HE Hk n Hn. rewrite ew_havoc_old by lia. exact (HE n Hn). Qed.
Lemma agree_pd_havoc : forall E k ws, (35 <= k)%nat -> env_agree_pd LT35 PT E (havoc E k ws).
Proof.
intros E k ws Hk. split; [| intros d _; rewrite ed_havoc; reflexivity].
intros n Hn. unfold LT35 in Hn. apply Nat.ltb_lt in Hn. rewrite ew_havoc_old by lia. reflexivity.
Qed.
Lemma LFIX_mem_ok : forall E E' ss (m : word -> option byte),
mem_ok segs E m (ss_mem ss) -> submem (LFIX I) (ss_mem ss) -> (forall n, (n < 35)%nat -> ew E' n = ew E n) -> ed E' = ed E ->
mem_ok segs E' m (LFIX I).
Proof.
intros E E' ss m HM Hsub HEE HED.
apply (mem_ok_agree segs 35 E E'); [split; [exact HEE | exact HED] | exact (f_lfa _ _ UF) |].
apply (mem_ok_sub segs E m (ss_mem ss) (LFIX I) Hsub); [exact (f_lfw _ _ UF) | exact HM].
Qed.
Lemma O1a_disj : forall E z, envU E -> all_disjoint E (R_O1a z) (LFIX I).
Proof.
intros E z HE. zone. isyms. pose proof sp_range as SR.
apply all_disjoint_of_extents. unfold LFIX, UCONST, R_O1a, R_S', R_O1b, R_O2', R_C, R_T1, R_T2', lit1, lit4, lit8, atom8, extent_of_region.
cbn [map app YP09.r_base YP09.r_lo YP09.r_hi base_val].
rewrite (HE 10%nat ltac:(lia)), (HE 2%nat ltac:(lia)), E2, E10. unfold aC, aT. rewrite (HE 33%nat ltac:(lia)), (HE 32%nat ltac:(lia)).
change (ew E0 33) with (ew E0 aC). change (ew E0 32) with (ew E0 aT). rewrite EaT, EaC.
rewrite !unsigned_lit_small by (clear - Z1 Z2 Z4 Z5 Z6 Z7 Z8 Z14 Z15 Z17 Z18; numconst; lia).
clear - Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18 SR IS0 IS1 IS2 IS3 IS4 IS5 IS6 IS7.
numconst. cbn [zall_disjoint]. unfold zdisj. cbn [fst snd]. repeat split; lia.
Qed.
Definition EX (E : env) (sz : Z) (rg : bvmap 5 word) : env :=
havoc E 38 [Z_to_bv 64 sz; Z_to_bv 64 0; getr rg 12%bv; getr rg 15%bv; getr rg 16%bv; getr rg 17%bv; getr rg 14%bv].
Lemma reabs_X : forall E ss ms sz idx e,
st_ok segs E ss (restrict Hd ms) -> envU E -> xs I ss idx e = true ->
val_mem segs (mrestrict Hd (ms_mem ms)) (this + 8) 4 sz -> 1 <= sz <= 30 ->
(forall a, this + 8 <= a < this + 12 -> apresent Hd (ms_mem ms) a) ->
st_ok segs (EX E sz (ms_regs ms)) (S_X I) (restrict Hd ms) /\ envU (EX E sz (ms_regs ms)) /\ bv_unsigned (ew (EX E sz (ms_regs ms)) aZ) = sz.
Proof.
intros E ss ms sz idx e HS HE Hx Hsz Hszr Hpres. destruct (xs_e _ _ _ _ Hx) as (Hpc & Hck & Hsub & _). zone.
set (E' := EX E sz (ms_regs ms)).
assert (HE' : envU E') by (apply envU_havoc; [exact HE | lia]).
assert (EZ : ew E' aZ = Z_to_bv 64 sz) by reflexivity.
assert (THIS : bv_unsigned (ew E' 10) = this).
{ rewrite (HE' 10%nat ltac:(lia)), E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
split; [| split; [exact HE' | rewrite EZ; apply unsigned_lit_small; clear - Hszr; lia]].
unfold S_X, XMEM. rewrite <- Hpc.
apply (st_ok_add_region E' (mkSS (ss_pc ss) (XREGS I) (LFIX I) None XF) (restrict Hd ms) (R_O1a (SOff aZ 0))).
- apply (st_ok_reabs segs LT35 E E' ss (restrict Hd ms) (XREGS I) (LFIX I) XF HS (agree_pd_havoc E 38 _ ltac:(lia)) Hck).
+ cbn [ms_regs restrict]. apply Forall_forall. intros [r j] Hin. cbv in Hin. cbn [fst snd].
assert (OB : forall (r' : bv 5) k (w : word), ew E' k = w -> getr (ms_regs ms) r' = w -> bv_unsigned r = bv_unsigned r' -> ew E' k = getr (ms_regs ms) r).
{ clear. intros r' k w H1 H2 H3. rewrite H1, <- H2. f_equal. symmetry. apply bv_eq. exact H3. }
destruct Hin as [H | [H | [H | [H | [H | []]]]]]; injection H as <- <-.
* apply (OB 12%bv 40%nat (getr (ms_regs ms) 12%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
* apply (OB 14%bv 44%nat (getr (ms_regs ms) 14%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
* apply (OB 15%bv 41%nat (getr (ms_regs ms) 15%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
* apply (OB 16%bv 42%nat (getr (ms_regs ms) 16%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
* apply (OB 17%bv 43%nat (getr (ms_regs ms) 17%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
+ assert (FO : fact_obls LT35 XF = [(aZ, mkAF 1 30 0); (aHAV, mkAF 0 (2 ^ 64 - 1) 0); (S aHAV, mkAF 0 (2 ^ 64 - 1) 0);
(S (S aHAV), mkAF 0 (2 ^ 64 - 1) 0); (S (S (S aHAV)), mkAF 0 (2 ^ 64 - 1) 0); (44%nat, mkAF 0 (2 ^ 64 - 1) 0)])
by (clear; vm_compute; reflexivity).
rewrite FO. clear FO.
assert (JK : forall k (r : bv 5), ew E' k = getr (ms_regs ms) r -> afact_ok E' k (mkAF 0 (2 ^ 64 - 1) 0)).
{ clear. intros k r Hk. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite Hk. pose proof (u64_range (getr (ms_regs ms) r)).
split; [lia|]. split; [apply Z.mod_1_r | lia]. }
apply Forall_cons. { cbn [fst snd]. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite EZ, unsigned_lit_small by (clear - Hszr; lia).
clear - Hszr. split; [lia|]. split; [apply Z.mod_1_r | lia]. }
apply Forall_cons; [apply (JK _ 12%bv); reflexivity|].
apply Forall_cons; [apply (JK _ 15%bv); reflexivity|].
apply Forall_cons; [apply (JK _ 16%bv); reflexivity|].
apply Forall_cons; [apply (JK _ 17%bv); reflexivity|].
apply Forall_cons; [apply (JK _ 14%bv); reflexivity|]. apply Forall_nil.
+ cbn [ms_mem restrict]. apply (LFIX_mem_ok E E' ss); [exact (st_ok_mem_ok segs E ss _ HS) | exact Hsub | | reflexivity].
intros n Hn. subst E'. unfold EX. rewrite ew_havoc_old by lia. reflexivity.
- vm_compute. reflexivity.
- cbn [ms_mem restrict]. unfold region_ok, R_O1a. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite THIS. split; [clear - Z1 Z14; numconst; lia|]. split; [clear - Z15 Z18 Z4; numconst; lia|]. split.
{ intros o Ho. apply apresent_writableI, Hpres; clear - Ho; lia. }
apply Forall_cons; [| apply Forall_nil].
eapply (chunk_ok_val segs E' _ this 8 4 (SOff aZ 0) sz); [cbn [sv_denot]; rewrite EZ, unsigned_lit_small by (clear - Hszr; lia); f_equal; lia | clear - Hszr; cbn; lia | clear; cbn; lia | exact Hsz].
- cbn [ss_mem]. apply O1a_disj. exact HE'.
Qed.
Lemma INV_start : INV mem [pc0].
Proof.
split; [intros x _; reflexivity|]. split; [intros a Ha; exact Ha|]. split; [cbn; lia|]. split; [reflexivity|].
intros i Hi. exfalso. cbn in Hi. lia.
Qed.
Lemma INV_run : forall E s0 r (ms ms' : machine_state) acc,
INV (ms_mem ms) acc -> envU E -> rX s0 r = true ->
st_ok segs E (fst r) (restrict Hd ms') -> frame_of E (ss_mem s0) (ms_mem ms) (ms_mem ms') ->
INV (ms_mem ms') acc.
Proof.
intros E s0 r ms ms' acc (IF & IP & IL2 & I0 & IT) HE HR HS HF. destruct (rX_e _ _ HR) as (_ & Hb & Hws). zone.
pose proof (frame_WINX E _ _ _ HE Hb HF) as FR.
split. { intros x Hx. rewrite FR by (intros Hw; apply Hx; left; exact Hw). exact (IF x Hx). }
split. { intros a Ha. apply (pres_runX E _ _ ms ms' HE Hb HS HF Hws). exact (IP a Ha). }
split; [exact IL2|]. split; [exact I0|].
intros i Hi. eapply val_mem_frame; [| exact (IT i Hi)].
intros k Hk. apply FR. rewrite unsigned_lit_small by (clear - Hi Hk IL2 Z1 Z14 Z15 Z18 Z4; numconst; lia).
unfold WINX. clear - Hi Hk IL2 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18. numconst. lia.
Qed.
Lemma INV_pres_obj : forall m acc a, INV m acc -> this <= a < this + BST_SIZE -> apresent Hd m a.
Proof. intros m acc a (_ & IP & _) Ha. apply IP. apply P_this. exact Ha. Qed.
Lemma alias_denot : forall E sz, bv_unsigned (ew E 10) = this -> ew E aZ = Z_to_bv 64 sz -> 0 <= sz <= 30 ->
ew E aQ = Z_to_bv 64 (this + 16 + 8 * sz) ->
sv_denot E (fst LALIAS) = sv_denot E (snd LALIAS).
Proof.
intros E sz H10 HZ Hsz HQ. zone. unfold LALIAS. cbn [fst snd sv_denot]. rewrite H10, HQ. unfold aZ, aQ in *. rewrite HZ.
rewrite alu_sll. unfold v_sll. rewrite (unsigned_lit_small sz) by (clear - Hsz; lia). rewrite Z.add_0_r. rewrite (unsigned_lit_small sz) by (clear - Hsz; lia).
rewrite (unsigned_lit_small 3) by (clear; lia). change (3 mod 64) with 3.
rewrite (unsigned_lit_small (this + 16 + 8 * sz)) by (clear - Hsz Z1 Z14 Z15 Z18 Z4; numconst; lia). rewrite Z.add_0_r.
rewrite Z.shiftl_mul_pow2 by (clear; lia). change (2 ^ 3) with 8.
change (alu64 ALU_ADD (Z_to_bv 64 (this + 16)) (Z_to_bv 64 (sz * 8))) with (Z_to_bv 64 (this + 16) + Z_to_bv 64 (sz * 8))%bv.
apply bv_eq. rewrite bv_add_unsigned. rewrite !unsigned_lit_small by (clear - Hsz Z1 Z14 Z15 Z18 Z4; numconst; lia).
unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z.mod_small by (clear - Hsz Z1 Z14 Z15 Z18 Z4; numconst; lia).
clear - Hsz. f_equal. lia.
Qed.
Lemma F_disj : forall E z b, envU E -> bv_unsigned (ew E aB) = b -> bp <= b -> b + 16 <= top -> all_disjoint E (R_F aB) (R_O1a z :: (LFIX I)).
Proof.
intros E z b HE HB Hb1 Hb2. zone. isyms. pose proof sp_range as SR.
apply all_disjoint_of_extents. unfold LFIX, UCONST, R_F, R_O1a, R_S', R_O1b, R_O2', R_C, R_T1, R_T2', lit1, lit4, lit8, atom8, extent_of_region.
cbn [map app YP09.r_base YP09.r_lo YP09.r_hi base_val]. rewrite HB.
rewrite (HE 10%nat ltac:(lia)), (HE 2%nat ltac:(lia)), E2, E10. unfold aC, aT. rewrite (HE 33%nat ltac:(lia)), (HE 32%nat ltac:(lia)), EaT', EaC'.
rewrite !unsigned_lit_small by (clear - Z1 Z2 Z4 Z5 Z6 Z7 Z8 Z14 Z15 Z17 Z18; numconst; lia).
clear - Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18 SR Hb1 Hb2 IS0 IS1 IS2 IS3 IS4 IS5 IS6 IS7.
numconst. cbn [zall_disjoint]. unfold zdisj. cbn [fst snd]. repeat split; lia.
Qed.
Lemma rdword_above : forall (m : word -> option byte) a v,
(forall x : word, ~ WIN (bv_unsigned x) -> m x = mem x) -> bp - 16 <= a -> a + 8 <= top ->
rdword (aview segs Hd mem) a = Some v -> rdword (aview segs Hd m) a = Some v.
Proof.
intros m a v HF Ha1 Ha2 Hv. zone. eapply rdword_ext; [| exact Hv]. intros i Hi. apply aview_same. apply HF.
rewrite unsigned_lit_small by (clear - Hi Ha1 Ha2 Z1 Z2 Z3 Z4 Z13 Z14 Z15; numconst; lia).
unfold WIN, WINX. clear - Hi Ha1 Ha2 Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18. numconst. lia.
Qed.
Definition EL (E : env) (nfp ra b sz : Z) (rg : bvmap 5 word) : env :=
havoc E 35 [Z_to_bv 64 nfp; Z_to_bv 64 ra; Z_to_bv 64 b; Z_to_bv 64 sz; Z_to_bv 64 (this + 16 + 8 * sz); getr rg 16%bv; getr rg 17%bv].
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Lemma reabs_L : forall E ss ms (m : word -> option byte) nfp ra b sz idx e e12 e15,
st_ok segs E ss (restrict Hd ms) -> envU E -> ls I ss LF0 idx e e12 e15 = true -> ms_mem ms = m ->
getr (ms_regs ms) 12%bv = Z_to_bv 64 b -> getr (ms_regs ms) 15%bv = Z_to_bv 64 sz ->
val_mem segs (mrestrict Hd m) (this + 8) 4 sz -> 1 <= sz <= 30 ->
(forall a, this + 8 <= a < this + 12 -> apresent Hd m a) ->
(forall x : word, ~ WIN (bv_unsigned x) -> m x = mem x) ->
bp <= b -> b + 16 <= top -> b mod 8 = 0 ->
rdword (aview segs Hd mem) (b - 8) = Some ra -> rdword (aview segs Hd mem) (b - 16) = Some nfp -> 4096 <= ra ->
let E' := EL E nfp ra b sz (ms_regs ms) in
st_ok segs E' (S_L I) (restrict Hd ms) /\ envU E' /\
ew E' aNFP = Z_to_bv 64 nfp /\ ew E' aRA = Z_to_bv 64 ra /\ ew E' aB = Z_to_bv 64 b /\ ew E' aZ = Z_to_bv 64 sz /\
ew E' aQ = Z_to_bv 64 (this + 16 + 8 * sz).
Proof.
intros E ss ms m nfp ra b sz idx e e12 e15 HS HE Hl Hm G12 G15 Hsz Hszr Hpres HFR Hb1 Hb2 Hb8 Hrd Hnfp Hra4.
destruct (ls_e _ _ _ _ _ _ _ Hl) as (Hpc & Hck & Hsub & _). zone.
pose proof (rdword_range _ _ _ _ Hrd) as RR. pose proof (rdword_range _ _ _ _ Hnfp) as NR.
cbn zeta. set (E' := EL E nfp ra b sz (ms_regs ms)).
assert (HE' : envU E') by (apply envU_havoc; [exact HE | lia]).
assert (ENFP : ew E' aNFP = Z_to_bv 64 nfp) by reflexivity. assert (ERA : ew E' aRA = Z_to_bv 64 ra) by reflexivity.
assert (EB : ew E' aB = Z_to_bv 64 b) by reflexivity. assert (EZ : ew E' aZ = Z_to_bv 64 sz) by reflexivity.
assert (EQ : ew E' aQ = Z_to_bv 64 (this + 16 + 8 * sz)) by reflexivity.
assert (THIS : bv_unsigned (ew E' 10) = this).
{ rewrite (HE' 10%nat ltac:(lia)), E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
assert (UB : bv_unsigned (ew E' aB) = b) by (rewrite EB; apply unsigned_lit_small; clear - Hb1 Hb2 Z1 Z2 Z3 Z4 Z17; numconst; lia).
split; [| split; [exact HE' | split; [exact ENFP | split; [exact ERA | split; [exact EB | split; [exact EZ | exact EQ]]]]]].
unfold S_L, LMEM, LF. rewrite <- Hpc.
apply (st_ok_add_alias E' (mkSS (ss_pc ss) (LREGS I) (R_F aB :: R_O1a (SOff aZ 0) :: (LFIX I)) None LF0) (restrict Hd ms) (fst LALIAS) (snd LALIAS));
[| exact (alias_denot E' sz THIS EZ ltac:(clear - Hszr; lia) EQ)].
apply (st_ok_add_region E' (mkSS (ss_pc ss) (LREGS I) (R_O1a (SOff aZ 0) :: (LFIX I)) None LF0) (restrict Hd ms) (R_F aB)).
1: apply (st_ok_add_region E' (mkSS (ss_pc ss) (LREGS I) (LFIX I) None LF0) (restrict Hd ms) (R_O1a (SOff aZ 0))).
- apply (st_ok_reabs segs LT35 E E' ss (restrict Hd ms) (LREGS I) (LFIX I) LF0 HS (agree_pd_havoc E 35 _ ltac:(lia)) Hck).
+ cbn [ms_regs restrict]. apply Forall_forall. intros [r j] Hin. cbv in Hin. cbn [fst snd].
assert (OB : forall (r' : bv 5) k (w : word), ew E' k = w -> getr (ms_regs ms) r' = w -> bv_unsigned r = bv_unsigned r' -> ew E' k = getr (ms_regs ms) r).
{ clear. intros r' k w H1 H2 H3. rewrite H1, <- H2. f_equal. symmetry. apply bv_eq. exact H3. }
destruct Hin as [H | [H | [H | [H | []]]]]; injection H as <- <-.
* apply (OB 12%bv 37%nat (Z_to_bv 64 b)); [reflexivity | exact G12 | vm_compute; reflexivity].
* apply (OB 15%bv 38%nat (Z_to_bv 64 sz)); [reflexivity | exact G15 | vm_compute; reflexivity].
* apply (OB 16%bv 40%nat (getr (ms_regs ms) 16%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
* apply (OB 17%bv 41%nat (getr (ms_regs ms) 17%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
+ assert (FO : fact_obls LT35 LF0 = [(aNFP, mkAF 0 (2 ^ 64 - 1) 0); (aRA, mkAF 4096 (2 ^ 64 - 1) 0); (aB, mkAF kHighMemBeg kHighMemEnd 3); (aZ, mkAF 1 30 0);
(aQ, mkAF kHighMemBeg kHighMemEnd 3); (aHAV, mkAF 0 (2 ^ 64 - 1) 0); (S aHAV, mkAF 0 (2 ^ 64 - 1) 0)])
by (clear; vm_compute; reflexivity).
rewrite FO. clear FO.
assert (AF : forall k X lo hi al, ew E' k = Z_to_bv 64 X -> 0 <= X < 2 ^ 64 -> lo <= X <= hi -> X mod 2 ^ al = 0 -> 0 <= al <= 64 -> afact_ok E' k (mkAF lo hi al)).
{ clear. intros k X lo hi al HEq HX HB HM HA. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite HEq. rewrite unsigned_lit_small by exact HX. repeat split; lia. }
assert (JK : forall k (r : bv 5), ew E' k = getr (ms_regs ms) r -> afact_ok E' k (mkAF 0 (2 ^ 64 - 1) 0)).
{ clear. intros k r Hk. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite Hk. pose proof (u64_range (getr (ms_regs ms) r)).
split; [lia|]. split; [apply Z.mod_1_r | lia]. }
apply Forall_cons. { apply (AF _ nfp _ _ _ ENFP); clear - NR; [lia | lia | apply Z.mod_1_r | lia]. }
apply Forall_cons. { apply (AF _ ra _ _ _ ERA); clear - RR Hra4; [lia | lia | apply Z.mod_1_r | lia]. }
apply Forall_cons. { apply (AF _ b _ _ _ EB); clear - Hb1 Hb2 Hb8 Z1 Z2 Z3 Z4 Z17; [numconst; lia | numconst; lia | exact Hb8 | lia]. }
apply Forall_cons. { apply (AF _ sz _ _ _ EZ); clear - Hszr; [lia | lia | apply Z.mod_1_r | lia]. }
apply Forall_cons. { apply (AF _ (this + 16 + 8 * sz) _ _ _ EQ); clear - Hszr Hthis8 Z1 Z14 Z15 Z18 Z4; [numconst; lia | numconst; lia | | lia].
change (2 ^ 3) with 8. apply Z.mod_divide in Hthis8 as [q Hq]; [|lia]. rewrite Hq. apply Z.mod_divide; [lia|]. exists (q + 2 + sz). lia. }
apply Forall_cons; [apply (JK _ 16%bv); reflexivity|].
apply Forall_cons; [apply (JK _ 17%bv); reflexivity|]. apply Forall_nil.
+ cbn [ms_mem restrict]. apply (LFIX_mem_ok E E' ss); [exact (st_ok_mem_ok segs E ss _ HS) | exact Hsub | | reflexivity].
intros n Hn. subst E'. unfold EL. rewrite ew_havoc_old by lia. reflexivity.
- vm_compute. reflexivity.
- cbn [ms_mem restrict]. rewrite Hm. unfold region_ok, R_O1a. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite THIS. split; [clear - Z1 Z14; numconst; lia|]. split; [clear - Z15 Z18 Z4; numconst; lia|]. split.
{ intros o Ho. apply apresent_writableI, Hpres; clear - Ho; lia. }
apply Forall_cons; [| apply Forall_nil].
eapply (chunk_ok_val segs E' _ this 8 4 (SOff aZ 0) sz); [cbn [sv_denot]; rewrite EZ, unsigned_lit_small by (clear - Hszr; lia); f_equal; lia | clear - Hszr; cbn; lia | clear; cbn; lia | exact Hsz].
- cbn [ss_mem]. apply O1a_disj. exact HE'.
- vm_compute. reflexivity.
- cbn [ms_mem restrict]. rewrite Hm. unfold region_ok, R_F. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite UB. split; [clear - Hb1 Z1 Z2 Z17; numconst; lia|]. split; [clear - Hb2 Z3 Z4; numconst; lia|]. split; [intros o Ho; exfalso; clear - Ho; lia|].
apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]].
+ eapply (chunk_ok_val segs E' _ b (-16) 8 (SOff aNFP 0) nfp); [cbn [sv_denot]; rewrite ENFP, unsigned_lit_small by exact NR; f_equal; lia | exact NR | clear; cbn; lia |].
replace (b + -16) with (b - 16) by lia. apply (val_mem_of_rdword segs). apply (rdword_above m); [exact HFR | clear - Hb1; lia | clear - Hb2; lia | exact Hnfp].
+ eapply (chunk_ok_val segs E' _ b (-8) 8 (SOff aRA 0) ra); [cbn [sv_denot]; rewrite ERA, unsigned_lit_small by exact RR; f_equal; lia | exact RR | clear; cbn; lia |].
replace (b + -8) with (b - 8) by lia. apply (val_mem_of_rdword segs). apply (rdword_above m); [exact HFR | clear - Hb1; lia | clear - Hb2; lia | exact Hrd].
- cbn [ss_mem]. apply (F_disj E' _ b HE' UB Hb1 Hb2).
Qed.
Lemma Fb_disj : forall E z b, envU E -> bv_unsigned (ew E aB) = b -> bp <= b -> b + 16 <= top -> all_disjoint E (R_Fb aB) (R_O1a z :: (LFIX I)).
Proof.
intros E z b HE HB Hb1 Hb2. zone. isyms. pose proof sp_range as SR.
apply all_disjoint_of_extents. unfold LFIX, UCONST, R_Fb, R_O1a, R_S', R_O1b, R_O2', R_C, R_T1, R_T2', lit1, lit4, lit8, atom8, extent_of_region.
cbn [map app YP09.r_base YP09.r_lo YP09.r_hi base_val]. rewrite HB.
rewrite (HE 10%nat ltac:(lia)), (HE 2%nat ltac:(lia)), E2, E10. unfold aC, aT. rewrite (HE 33%nat ltac:(lia)), (HE 32%nat ltac:(lia)), EaT', EaC'.
rewrite !unsigned_lit_small by (clear - Z1 Z2 Z4 Z5 Z6 Z7 Z8 Z14 Z15 Z17 Z18; numconst; lia).
clear - Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18 SR Hb1 Hb2 IS0 IS1 IS2 IS3 IS4 IS5 IS6 IS7.
numconst. cbn [zall_disjoint]. unfold zdisj. cbn [fst snd]. repeat split; lia.
Qed.
Definition ELB (E : env) (r b sz : Z) (rg : bvmap 5 word) : env :=
havoc E 35 [Z_to_bv 64 0; Z_to_bv 64 r; Z_to_bv 64 b; Z_to_bv 64 sz; Z_to_bv 64 (this + 16 + 8 * sz); getr rg 16%bv; getr rg 17%bv].
Lemma reabs_LB : forall E ss ms (m : word -> option byte) r b sz idx e e12 e15,
st_ok segs E ss (restrict Hd ms) -> envU E -> ls I ss LFB idx e e12 e15 = true -> ms_mem ms = m ->
getr (ms_regs ms) 12%bv = Z_to_bv 64 b -> getr (ms_regs ms) 15%bv = Z_to_bv 64 sz ->
val_mem segs (mrestrict Hd m) (this + 8) 4 sz -> 1 <= sz <= 30 ->
(forall a, this + 8 <= a < this + 12 -> apresent Hd m a) ->
(forall x : word, ~ WIN (bv_unsigned x) -> m x = mem x) ->
bp <= b -> b + 16 <= top -> b mod 8 = 0 ->
rdword (aview segs Hd mem) (b - 8) = Some r -> 0 <= r < 4096 ->
let E' := ELB E r b sz (ms_regs ms) in
st_ok segs E' (S_LB I) (restrict Hd ms) /\ envU E' /\ ew E' aZ = Z_to_bv 64 sz.
Proof.
intros E ss ms m r b sz idx e e12 e15 HS HE Hl Hm G12 G15 Hsz Hszr Hpres HFR Hb1 Hb2 Hb8 Hrd Hr4.
destruct (ls_e _ _ _ _ _ _ _ Hl) as (Hpc & Hck & Hsub & _). zone.
pose proof (rdword_range _ _ _ _ Hrd) as RR.
cbn zeta. set (E' := ELB E r b sz (ms_regs ms)).
assert (HE' : envU E') by (apply envU_havoc; [exact HE | lia]).
assert (ERA : ew E' aRA = Z_to_bv 64 r) by reflexivity.
assert (EB : ew E' aB = Z_to_bv 64 b) by reflexivity. assert (EZ : ew E' aZ = Z_to_bv 64 sz) by reflexivity.
assert (EQ : ew E' aQ = Z_to_bv 64 (this + 16 + 8 * sz)) by reflexivity.
assert (THIS : bv_unsigned (ew E' 10) = this).
{ rewrite (HE' 10%nat ltac:(lia)), E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
assert (UB : bv_unsigned (ew E' aB) = b) by (rewrite EB; apply unsigned_lit_small; clear - Hb1 Hb2 Z1 Z2 Z3 Z4 Z17; numconst; lia).
split; [| split; [exact HE' | exact EZ]].
unfold S_LB, LMEMB. rewrite <- Hpc.
apply (st_ok_add_region E' (mkSS (ss_pc ss) (LREGS I) (R_O1a (SOff aZ 0) :: (LFIX I)) None LFB) (restrict Hd ms) (R_Fb aB)).
1: apply (st_ok_add_region E' (mkSS (ss_pc ss) (LREGS I) (LFIX I) None LFB) (restrict Hd ms) (R_O1a (SOff aZ 0))).
- apply (st_ok_reabs segs LT35 E E' ss (restrict Hd ms) (LREGS I) (LFIX I) LFB HS (agree_pd_havoc E 35 _ ltac:(lia)) Hck).
+ cbn [ms_regs restrict]. apply Forall_forall. intros [rr j] Hin. cbv in Hin. cbn [fst snd].
assert (OB : forall (r' : bv 5) k (w : word), ew E' k = w -> getr (ms_regs ms) r' = w -> bv_unsigned rr = bv_unsigned r' -> ew E' k = getr (ms_regs ms) rr).
{ clear. intros r' k w H1 H2 H3. rewrite H1, <- H2. f_equal. symmetry. apply bv_eq. exact H3. }
destruct Hin as [H | [H | [H | [H | []]]]]; injection H as <- <-.
* apply (OB 12%bv 37%nat (Z_to_bv 64 b)); [reflexivity | exact G12 | vm_compute; reflexivity].
* apply (OB 15%bv 38%nat (Z_to_bv 64 sz)); [reflexivity | exact G15 | vm_compute; reflexivity].
* apply (OB 16%bv 40%nat (getr (ms_regs ms) 16%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
* apply (OB 17%bv 41%nat (getr (ms_regs ms) 17%bv)); [reflexivity | reflexivity | vm_compute; reflexivity].
+ assert (FO : fact_obls LT35 LFB = [(aRA, mkAF 0 4095 0); (aB, mkAF kHighMemBeg kHighMemEnd 3); (aZ, mkAF 1 30 0);
(aQ, mkAF kHighMemBeg kHighMemEnd 3); (aHAV, mkAF 0 (2 ^ 64 - 1) 0); (S aHAV, mkAF 0 (2 ^ 64 - 1) 0)])
by (clear; vm_compute; reflexivity).
rewrite FO. clear FO.
assert (AF : forall k X lo hi al, ew E' k = Z_to_bv 64 X -> 0 <= X < 2 ^ 64 -> lo <= X <= hi -> X mod 2 ^ al = 0 -> 0 <= al <= 64 -> afact_ok E' k (mkAF lo hi al)).
{ clear. intros k X lo hi al HEq HX HB HM HA. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite HEq. rewrite unsigned_lit_small by exact HX. repeat split; lia. }
assert (JK : forall k (r' : bv 5), ew E' k = getr (ms_regs ms) r' -> afact_ok E' k (mkAF 0 (2 ^ 64 - 1) 0)).
{ clear. intros k r' Hk. unfold afact_ok. cbn [af_lo af_hi af_al2]. rewrite Hk. pose proof (u64_range (getr (ms_regs ms) r')).
split; [lia|]. split; [apply Z.mod_1_r | lia]. }
apply Forall_cons. { apply (AF _ r _ _ _ ERA); clear - RR Hr4; [lia | lia | apply Z.mod_1_r | lia]. }
apply Forall_cons. { apply (AF _ b _ _ _ EB); clear - Hb1 Hb2 Hb8 Z1 Z2 Z3 Z4 Z17; [numconst; lia | numconst; lia | exact Hb8 | lia]. }
apply Forall_cons. { apply (AF _ sz _ _ _ EZ); clear - Hszr; [lia | lia | apply Z.mod_1_r | lia]. }
apply Forall_cons. { apply (AF _ (this + 16 + 8 * sz) _ _ _ EQ); clear - Hszr Hthis8 Z1 Z14 Z15 Z18 Z4; [numconst; lia | numconst; lia | | lia].
change (2 ^ 3) with 8. apply Z.mod_divide in Hthis8 as [q Hq]; [|lia]. rewrite Hq. apply Z.mod_divide; [lia|]. exists (q + 2 + sz). lia. }
apply Forall_cons; [apply (JK _ 16%bv); reflexivity|].
apply Forall_cons; [apply (JK _ 17%bv); reflexivity|]. apply Forall_nil.
+ cbn [ms_mem restrict]. apply (LFIX_mem_ok E E' ss); [exact (st_ok_mem_ok segs E ss _ HS) | exact Hsub | | reflexivity].
intros n Hn. subst E'. unfold ELB. rewrite ew_havoc_old by lia. reflexivity.
- vm_compute. reflexivity.
- cbn [ms_mem restrict]. rewrite Hm. unfold region_ok, R_O1a. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite THIS. split; [clear - Z1 Z14; numconst; lia|]. split; [clear - Z15 Z18 Z4; numconst; lia|]. split.
{ intros o Ho. apply apresent_writableI, Hpres; clear - Ho; lia. }
apply Forall_cons; [| apply Forall_nil].
eapply (chunk_ok_val segs E' _ this 8 4 (SOff aZ 0) sz); [cbn [sv_denot]; rewrite EZ, unsigned_lit_small by (clear - Hszr; lia); f_equal; lia | clear - Hszr; cbn; lia | clear; cbn; lia | exact Hsz].
- cbn [ss_mem]. apply O1a_disj. exact HE'.
- vm_compute. reflexivity.
- cbn [ms_mem restrict]. rewrite Hm. unfold region_ok, R_Fb. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite UB. split; [clear - Hb1 Z1 Z2 Z17; numconst; lia|]. split; [clear - Hb2 Z3 Z4; numconst; lia|]. split; [intros o Ho; exfalso; clear - Ho; lia|].
apply Forall_cons; [| apply Forall_nil].
eapply (chunk_ok_val segs E' _ b (-8) 8 (SOff aRA 0) r); [cbn [sv_denot]; rewrite ERA, unsigned_lit_small by exact RR; f_equal; lia | exact RR | clear; cbn; lia |].
replace (b + -8) with (b - 8) by lia. apply (val_mem_of_rdword segs). apply (rdword_above m); [exact HFR | clear - Hb1; lia | clear - Hb2; lia | exact Hrd].
- cbn [ss_mem]. apply (Fb_disj E' _ b HE' UB Hb1 Hb2).
Qed.
Lemma Q_disj : forall E z b sz, envU E -> bv_unsigned (ew E aB) = b -> bp <= b ->
bv_unsigned (ew E aQ) = this + 16 + 8 * sz -> 1 <= sz <= 29 ->
all_disjoint E R_Q (R_F aB :: R_O1a z :: (LFIX I)).
Proof.
intros E z b sz HE HB Hb1 HQ Hsz. zone. isyms. pose proof sp_range as SR.
apply all_disjoint_of_extents. unfold LFIX, UCONST, R_Q, R_F, R_O1a, R_S', R_O1b, R_O2', R_C, R_T1, R_T2', lit1, lit4, lit8, atom8, extent_of_region.
cbn [map app YP09.r_base YP09.r_lo YP09.r_hi base_val]. rewrite HB, HQ.
rewrite (HE 10%nat ltac:(lia)), (HE 2%nat ltac:(lia)), E2, E10. unfold aC, aT. rewrite (HE 33%nat ltac:(lia)), (HE 32%nat ltac:(lia)), EaT', EaC'.
rewrite !unsigned_lit_small by (clear - Z1 Z2 Z4 Z5 Z6 Z7 Z8 Z14 Z15 Z17 Z18; numconst; lia).
clear - Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18 SR Hb1 Hsz IS0 IS1 IS2 IS3 IS4 IS5 IS6 IS7.
numconst. cbn [zall_disjoint]. unfold zdisj. cbn [fst snd]. repeat split; lia.
Qed.
Lemma st_ok_add_Q : forall E ss ms z b sz acc,
st_ok segs E ss (restrict Hd ms) -> ss_mem ss = R_F aB :: R_O1a z :: (LFIX I) -> envU E ->
bv_unsigned (ew E aB) = b -> bp <= b -> bv_unsigned (ew E aQ) = this + 16 + 8 * sz -> 1 <= sz <= 29 -> INV (ms_mem ms) acc ->
st_ok segs E (addQ ss) (restrict Hd ms).
Proof.
intros E ss ms z b sz acc HS Hm HE HB Hb1 HQ Hsz HI. zone. unfold addQ.
apply st_ok_add_region; [exact HS | vm_compute; reflexivity | | rewrite Hm; exact (Q_disj E z b sz HE HB Hb1 HQ Hsz)].
cbn [ms_mem restrict]. unfold region_ok, R_Q. cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
rewrite HQ. split; [clear - Z1 Z14 Hsz; numconst; lia|]. split; [clear - Z15 Z18 Z4 Hsz; numconst; lia|]. split; [| apply Forall_nil].
intros o Ho. apply apresent_writableI. apply (INV_pres_obj _ _ _ HI). clear - Ho Hsz. numconst. lia.
Qed.
Lemma INV_runQ : forall E s0 r (ms ms' : machine_state) acc acc' ra,
(INV (ms_mem ms) acc \/ INV (ms_mem ms) acc') -> acc' = acc ++ [ra] -> (1 <= length acc <= 29)%nat -> envU E ->
bv_unsigned (ew E aQ) = this + 16 + 8 * Z.of_nat (length acc) -> rQ s0 r = true ->
st_ok segs E (fst r) (restrict Hd ms') -> frame_of E (ss_mem s0) (ms_mem ms) (ms_mem ms') ->
val_mem segs (mrestrict Hd (ms_mem ms')) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra ->
INV (ms_mem ms') acc'.
Proof.
intros E s0 r ms ms' acc acc' ra HI Hacc Hlen HE HQ HR HS HF Hnew. destruct (rQ_e _ _ HR) as (_ & Hb & Hws & _). zone.
assert (HQ1 : this + 24 <= bv_unsigned (ew E aQ)) by (rewrite HQ; clear - Hlen; lia).
assert (HQ2 : bv_unsigned (ew E aQ) + 8 <= this + 16 + 8 * 30) by (rewrite HQ; clear - Hlen; lia).
pose proof (frame_WINQ E _ _ _ HE Hb HF) as FR. rewrite HQ in FR.
assert (CORE : (forall x : word, ~ WIN (bv_unsigned x) -> ms_mem ms x = mem x) -> (forall a, apresent Hd mem a -> apresent Hd (ms_mem ms) a) ->
nth 0 acc 0 = pc0 ->
(forall i, (1 <= i < length acc)%nat -> val_mem segs (mrestrict Hd (ms_mem ms)) (this + 16 + 8 * Z.of_nat i) 8 (nth i acc 0)) ->
INV (ms_mem ms') acc').
{ intros IF IP I0 IT. split.
{ intros x Hx. rewrite FR by (intros Hw; apply Hx; apply (WINQ_WIN (this + 16 + 8 * Z.of_nat (length acc))); [clear - Hlen; lia | clear - Hlen; lia | exact Hw]). exact (IF x Hx). }
split. { intros a Ha. apply (pres_runQ E _ _ ms ms' HE HQ1 HQ2 Hb HS HF Hws). exact (IP a Ha). }
rewrite Hacc, length_app. cbn [length]. split; [clear - Hlen; lia|]. split; [rewrite app_nth1 by lia; exact I0|].
intros i Hi. destruct (Nat.eq_dec i (length acc)) as [->|Hne].
- rewrite nth_middle. exact Hnew.
- rewrite app_nth1 by (clear - Hi Hne; lia). eapply val_mem_frame; [| exact (IT i ltac:(clear - Hi Hne; lia))].
intros k Hk. apply FR. rewrite unsigned_lit_small by (clear - Hi Hk Hne Hlen Z1 Z14 Z15 Z18 Z4; numconst; lia).
unfold WINQ, WINX. clear - Hi Hk Hne Hlen Z1 Z2 Z3 Z4 Z5 Z6 Z7 Z8 Z9 Z10 Z11 Z12 Z13 Z14 Z15 Z16 Z17 Z18. numconst. lia. }
destruct HI as [(IF & IP & IL2 & I0 & IT) | (IF & IP & IL2 & I0 & IT)].
- exact (CORE IF IP I0 IT).
- apply (CORE IF IP).
+ rewrite Hacc, app_nth1 in I0 by lia. exact I0.
+ intros i Hi. rewrite Hacc in IT. rewrite <- (app_nth1 acc [ra] 0) by (clear - Hi; lia). apply IT. rewrite length_app. cbn. clear - Hi. lia.
Qed.
Definition Fr (r : Z * Z * Z) : list Z := match r with (_, ra, _) => if ra =? pc0 then [] else [ra] end.
(* the lia of YM05.v again, so that the next lemma takes the same hypotheses of the section as before *)
Local Ltac Lia.lia ::= YM05.lf_lia_div.
Lemma firstn_full : forall (acc l : list Z), (length acc = 30)%nat -> firstn 30 (acc ++ l) = acc.
Proof. intros acc l H. rewrite firstn_app, H, Nat.sub_diag. cbn. rewrite app_nil_r. apply firstn_all2. lia. Qed.
Lemma firstn_short : forall (acc : list Z), (length acc <= 30)%nat -> firstn 30 (acc ++ []) = acc.
Proof. intros acc H. rewrite app_nil_r. apply firstn_all2. exact H. Qed.
Lemma condZ : forall E (c : branch_cond) n1 k1 n2 k2 (r : bool),
branch_taken c (sv_denot E (SOff n1 k1)) (sv_denot E (SOff n2 k2)) = r ->
0 <= bv_unsigned (ew E n1) + k1 < 2 ^ 64 -> 0 <= bv_unsigned (ew E n2) + k2 < 2 ^ 64 ->
match c with
| BC_EQ => (bv_unsigned (ew E n1) + k1 =? bv_unsigned (ew E n2) + k2) = r
| BC_NE => negb (bv_unsigned (ew E n1) + k1 =? bv_unsigned (ew E n2) + k2) = r
| BC_LTU => (bv_unsigned (ew E n1) + k1 <? bv_unsigned (ew E n2) + k2) = r
| BC_GEU => negb (bv_unsigned (ew E n1) + k1 <? bv_unsigned (ew E n2) + k2) = r
| _ => True
end.
Proof.
intros E c n1 k1 n2 k2 r Hc H1 H2. unfold branch_taken, bv_ltu, bv_eqb in Hc. rewrite !denot_SOff in Hc. unfold zcanon, M64 in Hc.
rewrite !Z.mod_small in Hc by assumption. destruct c; first [exact Hc | exact Logic.I].
Qed.
Lemma condZ_lit : forall E (c : branch_cond) n1 k1 z (r : bool),
branch_taken c (sv_denot E (SOff n1 k1)) (sv_denot E (SLit z)) = r ->
0 <= bv_unsigned (ew E n1) + k1 < 2 ^ 64 -> 0 <= z < 2 ^ 64 ->
match c with
| BC_LTU => (bv_unsigned (ew E n1) + k1 <? z) = r
| BC_GEU => negb (bv_unsigned (ew E n1) + k1 <? z) = r
| _ => True
end.
Proof.
intros E c n1 k1 z r Hc H1 H2. unfold branch_taken, bv_ltu in Hc. rewrite denot_SOff in Hc. cbn [sv_denot] in Hc. unfold zcanon, M64 in Hc.
rewrite unsigned_lit_small in Hc by exact H2. rewrite !Z.mod_small in Hc by assumption. destruct c; first [exact Hc | exact Logic.I].
Qed.
Lemma cond_and7 : forall E n (r : bool),
branch_taken BC_EQ (sv_denot E (SAlu ALU_AND (SOff n 0) (SLit 7))) (sv_denot E (SLit 0)) = r ->
(bv_unsigned (ew E n) mod 8 =? 0) = r.
Proof.
intros E n r Hc. unfold branch_taken, bv_eqb in Hc. cbn [sv_denot] in Hc. rewrite Z.add_0_r, Z_to_bv_bv_unsigned in Hc.
change (alu64 ALU_AND (ew E n) (Z_to_bv 64 7)) with (bv_and (ew E n) (Z_to_bv 64 7)) in Hc.
rewrite bv_and_unsigned in Hc. rewrite !unsigned_lit_small in Hc by (clear; lia).
change 7 with (Z.ones 3) in Hc. rewrite Z.land_ones in Hc by (clear; lia). exact Hc.
Qed.
Ltac do_exit HS HE INVa THIS F acc Hlen :=
lazymatch type of HS with st_ok _ ?E ?ssA (restrict _ ?msA) =>
let SZ := fresh "SZ" in
assert (SZ : val_mem segs (mrestrict Hd (ms_mem msA)) (this + 8) 4 (Z.of_nat (length acc)));
[ memv_f HS (proj2 (proj2 (proj2 (xs_e _ _ _ _ F)))); [rewrite THIS; reflexivity | | clear - Hlen; lia]
| let HSX := fresh "HSX" in let HEX := fresh "HEX" in let HZX := fresh "HZX" in
destruct (reabs_X E ssA msA (Z.of_nat (length acc)) _ _ HS HE F SZ ltac:(clear - Hlen; lia)
(fun a Ha => INV_pres_obj _ _ a INVa ltac:(clear - Ha; numconst; lia))) as (HSX & HEX & HZX);
eapply (exit_ok _ _ _ acc HSX HEX INVa); [exact HZX |] ]
end.
Lemma break_ok : forall acc E ms mat,
st_ok segs E (S_LB I) (restrict Hd ms) -> envU E -> INV (ms_mem ms) acc ->
bv_unsigned (ew E aZ) = Z.of_nat (length acc) -> TR = acc ->
SRr segs W (mkCfg ms (with_vm_backing (m_vm_lazy md) mat md)) UPOST.
Proof.
intros acc E ms mat HS HE HI EZ HTR. pose proof (ai_nowrap _ IOK) as Hwx. zone. pose proof HI as (IF & IP & IL2 & I0 & IT).
assert (THIS : bv_unsigned (ew E 10) = this).
{ rewrite (HE 10%nat ltac:(lia)), E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
pose proof (u64_range (ew E 38)) as U38. unfold aZ in EZ.
ubranch HS constr:(cZ).
-
urt HS (A_EXIT I) (f_bA _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ssA (restrict _ ?msA) =>
lazymatch type of HF with frame_of _ ?rsA _ _ =>
assert (INVa : INV (ms_mem msA) acc)
by (apply (INV_run E _ _ ms msA acc HI HE (f_bA _ _ UF) HS HF))
end end.
do_exit HS HE INVa THIS (f_bAs _ _ UF) acc IL2.
{ cbn [sv_denot]. rewrite EZ, Z.add_0_r. reflexivity. }
symmetry. exact HTR.
-
urt HS (A_EXIT I) (f_bB _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ssA (restrict _ ?msA) =>
lazymatch type of HF with frame_of _ ?rsA _ _ =>
assert (INVa : INV (ms_mem msA) acc)
by (apply (INV_run E _ _ ms msA acc HI HE (f_bB _ _ UF) HS HF))
end end.
do_exit HS HE INVa THIS (f_bBs _ _ UF) acc IL2.
{ cbn [sv_denot]. rewrite EZ, Z.add_0_r. reflexivity. }
symmetry. exact HTR.
Qed.
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Lemma loop_ok : forall rem acc E ms mat,
st_ok segs E (S_L I) (restrict Hd ms) -> envU E -> INV (ms_mem ms) acc ->
bv_unsigned (ew E aZ) = Z.of_nat (length acc) -> bv_unsigned (ew E aQ) = this + 16 + 8 * Z.of_nat (length acc) ->
bp <= bv_unsigned (ew E aB) -> bv_unsigned (ew E aB) + 16 < top ->
fpchain (rdword (aview segs Hd mem)) (bv_unsigned (ew E aB)) top rem ->
match rem with [] => False | (_, ra, nfp) :: _ => bv_unsigned (ew E aRA) = ra /\ bv_unsigned (ew E aNFP) = nfp end ->
TR = firstn 30 (acc ++ flat_map Fr rem) ->
SRr segs W (mkCfg ms (with_vm_backing (m_vm_lazy md) mat md)) UPOST.
Proof.
induction rem as [| [[b' ra] nfp] rest IH]; intros acc E ms mat HS HE HI EZ EQ Hb1 Hb2 HCH HX HTR; [destruct HX|].
destruct HX as [ERA ENFP]. cbn [fpchain] in HCH. destruct HCH as (Hbb & Hb8 & Hrd1 & Hrd2 & Hra4 & Hrest).
pose proof (ai_nowrap _ IOK) as Hwx. zone. pose proof HI as (IF & IP & IL2 & I0 & IT).
set (b := bv_unsigned (ew E aB)) in *.
assert (THIS : bv_unsigned (ew E 10) = this).
{ rewrite (HE 10%nat ltac:(lia)), E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
assert (UTOP : bv_unsigned (ew E 34) = top).
{ rewrite (HE 34%nat ltac:(lia)), EaTOP'. apply unsigned_lit_small. clear - Z1 Z2 Z3 Z4; numconst; lia. }
pose proof (u64_range (ew E 38)) as U38. pose proof (u64_range (ew E 37)) as U37. pose proof (u64_range (ew E 36)) as U36. pose proof (u64_range (ew E 35)) as U35.
unfold aZ in EZ. unfold aQ in EQ. unfold aB in b. unfold aRA in ERA. unfold aNFP in ENFP. subst b'.
ubranch HS constr:(cZ).
-
apply (condZ_lit E BC_GEU 38 0 30 true) in Hc; [| clear - U38; lia | clear; lia]. cbn beta iota in Hc.
urt HS (A_EXIT I) (f_l1x _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ssA (restrict _ ?msA) =>
lazymatch type of HF with frame_of _ ?rsA _ _ =>
assert (INVa : INV (ms_mem msA) acc)
by (apply (INV_run E _ _ ms msA acc HI HE (f_l1x _ _ UF) HS HF))
end end.
do_exit HS HE INVa THIS (f_l1xs _ _ UF) acc IL2.
{ cbn [sv_denot]. rewrite EZ, Z.add_0_r. reflexivity. }
rewrite HTR. symmetry. apply firstn_full. clear - Hc EZ IL2. apply Bool.negb_true_iff in Hc. apply Z.ltb_ge in Hc. lia.
-
apply (condZ_lit E BC_GEU 38 0 30 false) in Hc; [| clear - U38; lia | clear; lia]. cbn beta iota in Hc. rename Hc into Hsz.
assert (Hlen : (1 <= length acc <= 29)%nat) by (clear - Hsz EZ IL2; apply Bool.negb_false_iff in Hsz; apply Z.ltb_lt in Hsz; lia). clear Hsz.
urn HS (f_l1 _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss1 (restrict _ ?ms1) => lazymatch type of HF with frame_of _ ?rs1 _ _ =>
assert (INV1 : INV (ms_mem ms1) acc) by (apply (INV_run E _ _ ms ms1 acc HI HE (f_l1 _ _ UF) HS HF));
clear HF end end.
ubranch HS constr:(cRA).
+
apply (condZ E BC_EQ 36 0 11 0 true) in Hc; [| clear - U36; lia | pose proof (u64_range (ew E 11)); clear - H; lia]. cbn beta iota in Hc.
rewrite (HE 11%nat ltac:(lia)), E11, unsigned_lit_small, !Z.add_0_r, ERA in Hc by exact Hpc0. apply Z.eqb_eq in Hc. rename Hc into Hrapc.
urn HS (f_l2 _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss2 (restrict _ ?ms2) => lazymatch type of HF with frame_of _ ?rs2 (ms_mem ?ms1) _ =>
assert (INV2 : INV (ms_mem ms2) acc) by (apply (INV_run E _ _ ms1 ms2 acc INV1 HE (f_l2 _ _ UF) HS HF));
clear HF INV1 end end.
assert (TRX : bad_next b top nfp = true -> acc = TR).
{ intros Hbn. rewrite Hbn in Hrest. rewrite HTR, Hrest. cbn [flat_map Fr app]. rewrite Hrapc, Z.eqb_refl. cbn [app]. symmetry. apply firstn_short. clear - Hlen; lia. }
ubranch HS constr:(cNB).
*
apply (condZ E BC_GEU 37 0 35 0 true) in Hc; [| clear - U37; lia | clear - U35; lia]. cbn beta iota in Hc. rewrite !Z.add_0_r, ENFP in Hc. fold b in Hc.
urt HS (A_EXIT I) (f_l3x _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss3 (restrict _ ?ms3) => lazymatch type of HF with frame_of _ ?rs3 (ms_mem ?ms2) _ =>
assert (INVa : INV (ms_mem ms3) acc) by (apply (INV_run E _ _ ms2 ms3 acc INV2 HE (f_l3x _ _ UF) HS HF));
clear HF INV2 end end.
do_exit HS HE INVa THIS (f_l3xs _ _ UF) acc IL2.
{ cbn [sv_denot]. rewrite EZ, Z.add_0_r. reflexivity. }
apply TRX. unfold bad_next. apply Bool.negb_true_iff in Hc. apply Z.ltb_ge in Hc. replace (nfp <=? b) with true by (symmetry; apply Z.leb_le; clear - Hc; lia). reflexivity.
* apply (condZ E BC_GEU 37 0 35 0 false) in Hc; [| clear - U37; lia | clear - U35; lia]. cbn beta iota in Hc. rewrite !Z.add_0_r, ENFP in Hc. fold b in Hc.
apply Bool.negb_false_iff in Hc. apply Z.ltb_lt in Hc. rename Hc into Hn1.
urn HS (f_l3 _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss3 (restrict _ ?ms3) => lazymatch type of HF with frame_of _ ?rs3 (ms_mem ?ms2) _ =>
assert (INV3 : INV (ms_mem ms3) acc) by (apply (INV_run E _ _ ms2 ms3 acc INV2 HE (f_l3 _ _ UF) HS HF));
clear HF INV2 end end.
ubranch HS constr:(cTOP).
--
apply (condZ E BC_GEU 35 0 34 (-16) true) in Hc; [| clear - U35; lia | rewrite UTOP; clear - Z1 Z2 Z3 Z4; numconst; lia]. cbn beta iota in Hc.
rewrite !Z.add_0_r, ENFP, UTOP in Hc.
urt HS (A_EXIT I) (f_l4x _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss4 (restrict _ ?ms4) => lazymatch type of HF with frame_of _ ?rs4 (ms_mem ?ms3) _ =>
assert (INVa : INV (ms_mem ms4) acc) by (apply (INV_run E _ _ ms3 ms4 acc INV3 HE (f_l4x _ _ UF) HS HF));
clear HF INV3 end end.
do_exit HS HE INVa THIS (f_l4xs _ _ UF) acc IL2.
{ cbn [sv_denot]. rewrite EZ, Z.add_0_r. reflexivity. }
apply TRX. unfold bad_next. apply Bool.negb_true_iff in Hc. apply Z.ltb_ge in Hc.
replace (top - 16 <=? nfp) with true by (symmetry; apply Z.leb_le; clear - Hc; lia). rewrite Bool.orb_true_r. reflexivity.
-- apply (condZ E BC_GEU 35 0 34 (-16) false) in Hc; [| clear - U35; lia | rewrite UTOP; clear - Z1 Z2 Z3 Z4; numconst; lia]. cbn beta iota in Hc.
rewrite !Z.add_0_r, ENFP, UTOP in Hc. apply Bool.negb_false_iff in Hc. apply Z.ltb_lt in Hc. rename Hc into Hn2.
urn HS (f_l4 _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss4 (restrict _ ?ms4) => lazymatch type of HF with frame_of _ ?rs4 (ms_mem ?ms3) _ =>
assert (INV4 : INV (ms_mem ms4) acc) by (apply (INV_run E _ _ ms3 ms4 acc INV3 HE (f_l4 _ _ UF) HS HF));
clear HF INV3 end end.
ubranch HS constr:(cAL).
++
apply cond_and7 in Hc. rewrite ENFP in Hc. apply Z.eqb_eq in Hc. rename Hc into Hn3.
assert (Hbn : bad_next b top nfp = false).
{ unfold bad_next. rewrite Hn3. replace (nfp <=? b) with false by (symmetry; apply Z.leb_gt; exact Hn1).
replace (top - 16 <=? nfp) with false by (symmetry; apply Z.leb_gt; exact Hn2). reflexivity. }
rewrite Hbn in Hrest. clear TRX Hbn.
destruct rest as [| [[f ra'] n'] rest'].
{
cbn [fpchain] in Hrest. destruct Hrest as (rS & HlS & HrS).
urt HS (A_LOOP I) (f_l5L _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss5 (restrict _ ?ms5) => lazymatch type of HF with frame_of _ ?rs5 (ms_mem ?ms4) _ =>
assert (INV5 : INV (ms_mem ms5) acc) by (apply (INV_run E _ _ ms4 ms5 acc INV4 HE (f_l5L _ _ UF) HS HF));
clear HF INV4 end end.
destruct (ls_e _ _ _ _ _ _ _ (f_l5Lb _ _ UF)) as (_ & _ & _ & LC & L12 & L15). rreg_f HS (12%bv : bv 5) G12 L12. rreg_f HS (15%bv : bv 5) G15 L15.
lazymatch type of HS with st_ok _ _ ?ss5 (restrict _ ?ms5) =>
assert (SZ : val_mem segs (mrestrict Hd (ms_mem ms5)) (this + 8) 4 (Z.of_nat (length acc)))
by (memv_f HS LC; [rewrite THIS; reflexivity | cbn [sv_denot]; rewrite EZ, Z.add_0_r; reflexivity | clear - Hlen; lia]);
destruct (reabs_LB E ss5 ms5 (ms_mem ms5) rS nfp (Z.of_nat (length acc)) _ _ _ _ HS HE (f_l5Lb _ _ UF) eq_refl
ltac:(rewrite G12, <- ENFP; symmetry; apply Z_to_bv_bv_unsigned)
ltac:(rewrite G15, <- EZ; symmetry; apply Z_to_bv_bv_unsigned)
SZ ltac:(clear - Hlen; lia) (fun a Ha => INV_pres_obj _ _ a INV5 ltac:(clear - Ha; numconst; lia)) (proj1 INV5)
ltac:(clear - Hb1 Hn1; lia) ltac:(clear - Hn2; lia) Hn3 HlS HrS)
as (HSB & HEB & EZB)
end.
lazymatch type of HSB with st_ok _ ?E' _ (restrict _ ?ms5) => apply (break_ok acc E' ms5 _ HSB HEB INV5) end.
- rewrite EZB. apply unsigned_lit_small. clear - Hlen; lia.
- rewrite HTR. cbn [flat_map Fr app]. rewrite Hrapc, Z.eqb_refl. cbn [app]. apply firstn_short. clear - Hlen; lia. }
pose proof Hrest as HR2. cbn [fpchain] in HR2. destruct HR2 as (Hf & _ & Hl1 & Hl2 & H4096' & _). subst f.
urt HS (A_LOOP I) (f_l5L _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss5 (restrict _ ?ms5) => lazymatch type of HF with frame_of _ ?rs5 (ms_mem ?ms4) _ =>
assert (INV5 : INV (ms_mem ms5) acc) by (apply (INV_run E _ _ ms4 ms5 acc INV4 HE (f_l5L _ _ UF) HS HF));
clear HF INV4 end end.
destruct (ls_e _ _ _ _ _ _ _ (f_l5Ll _ _ UF)) as (_ & _ & _ & LC & L12 & L15). rreg_f HS (12%bv : bv 5) G12 L12. rreg_f HS (15%bv : bv 5) G15 L15.
lazymatch type of HS with st_ok _ _ ?ss5 (restrict _ ?ms5) =>
assert (SZ : val_mem segs (mrestrict Hd (ms_mem ms5)) (this + 8) 4 (Z.of_nat (length acc)))
by (memv_f HS LC; [rewrite THIS; reflexivity | cbn [sv_denot]; rewrite EZ, Z.add_0_r; reflexivity | clear - Hlen; lia]);
destruct (reabs_L E ss5 ms5 (ms_mem ms5) n' ra' nfp (Z.of_nat (length acc)) _ _ _ _ HS HE (f_l5Ll _ _ UF) eq_refl
ltac:(rewrite G12, <- ENFP; symmetry; apply Z_to_bv_bv_unsigned)
ltac:(rewrite G15, <- EZ; symmetry; apply Z_to_bv_bv_unsigned)
SZ ltac:(clear - Hlen; lia) (fun a Ha => INV_pres_obj _ _ a INV5 ltac:(clear - Ha; numconst; lia)) (proj1 INV5)
ltac:(clear - Hb1 Hn1; lia) ltac:(clear - Hn2; lia) Hn3 Hl1 Hl2 H4096')
as (HSL & HEL & EN' & ER' & EB' & EZ' & EQ')
end.
pose proof (rdword_range _ _ _ _ Hl1) as RR'. pose proof (rdword_range _ _ _ _ Hl2) as NR'.
lazymatch type of HSL with st_ok _ ?E' _ (restrict _ ?ms5) =>
apply (IH acc E' ms5 _ HSL HEL INV5) end.
** rewrite EZ'. apply unsigned_lit_small. clear - Hlen; lia.
** rewrite EQ'. apply unsigned_lit_small. clear - Hlen Z1 Z14 Z15 Z18 Z4; numconst; lia.
** rewrite EB', unsigned_lit_small by (clear - Hb1 Hn1 Hn2 Z1 Z2 Z3 Z4 Z17; numconst; lia). clear - Hb1 Hn1; lia.
** rewrite EB', unsigned_lit_small by (clear - Hb1 Hn1 Hn2 Z1 Z2 Z3 Z4 Z17; numconst; lia). clear - Hn2; lia.
** rewrite EB', unsigned_lit_small by (clear - Hb1 Hn1 Hn2 Z1 Z2 Z3 Z4 Z17; numconst; lia). exact Hrest.
** rewrite EN', ER', !unsigned_lit_small by first [exact RR' | exact NR']. split; reflexivity.
** rewrite HTR. cbn [flat_map]. unfold Fr at 1. rewrite Hrapc, Z.eqb_refl. reflexivity.
++
apply cond_and7 in Hc. rewrite ENFP in Hc.
urt HS (A_EXIT I) (f_l5x _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss5 (restrict _ ?ms5) => lazymatch type of HF with frame_of _ ?rs5 (ms_mem ?ms4) _ =>
assert (INVa : INV (ms_mem ms5) acc) by (apply (INV_run E _ _ ms4 ms5 acc INV4 HE (f_l5x _ _ UF) HS HF));
clear HF INV4 end end.
do_exit HS HE INVa THIS (f_l5xs _ _ UF) acc IL2.
{ cbn [sv_denot]. rewrite EZ, Z.add_0_r. reflexivity. }
apply TRX. unfold bad_next. rewrite Hc. cbn [negb]. rewrite !Bool.orb_true_r. reflexivity.
+
apply (condZ E BC_EQ 36 0 11 0 false) in Hc; [| clear - U36; lia | pose proof (u64_range (ew E 11)); clear - H; lia]. cbn beta iota in Hc.
rewrite (HE 11%nat ltac:(lia)), E11, unsigned_lit_small, !Z.add_0_r, ERA in Hc by exact Hpc0. apply Z.eqb_neq in Hc. rename Hc into Hrapc.
urn HS (f_q1 _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss2 (restrict _ ?ms2) => lazymatch type of HF with frame_of _ ?rs2 (ms_mem ?ms1) _ =>
assert (INV2 : INV (ms_mem ms2) acc) by (apply (INV_run E _ _ ms1 ms2 acc INV1 HE (f_q1 _ _ UF) HS HF));
clear HF INV1 end end.
apply (st_ok_add_Q E _ _ (SOff 38%nat 1) b (Z.of_nat (length acc)) acc) in HS;
[| exact (sm_eqb_eq _ _ (f_q1m _ _ UF)) | exact HE | reflexivity | exact Hb1 | exact EQ | clear - Hlen; lia | exact INV2].
urn HS (f_q2 _ _ UF). clear HFr.
set (acc' := acc ++ [ra]).
assert (Hlen' : (1 <= length acc' <= 30)%nat) by (subst acc'; rewrite length_app; cbn; clear - Hlen; lia).
assert (EZ1 : sv_denot E (SOff 38 1) = Z_to_bv 64 (Z.of_nat (length acc'))).
{ subst acc'. rewrite length_app. cbn [sv_denot length]. rewrite EZ. f_equal. clear; lia. }
lazymatch type of HS with st_ok _ _ ?ss3 (restrict _ ?ms3) => lazymatch type of HF with frame_of _ ?rs3 (ms_mem ?ms2) _ =>
assert (NEW3 : val_mem segs (mrestrict Hd (ms_mem ms3)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q2 _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INV3 : INV (ms_mem ms3) acc')
by (apply (INV_runQ E _ _ ms2 ms3 acc acc' ra (or_introl INV2) eq_refl Hlen HE EQ (f_q2 _ _ UF) HS HF NEW3));
clear HF INV2 NEW3 end end.
assert (TRX : bad_next b top nfp = true -> acc' = TR).
{ intros Hbn. rewrite Hbn in Hrest. rewrite HTR, Hrest. cbn [flat_map Fr app]. replace (ra =? pc0) with false by (symmetry; apply Z.eqb_neq; exact Hrapc).
subst acc'. rewrite ?app_nil_r. symmetry. apply firstn_all2. clear - Hlen. rewrite length_app. cbn. lia. }
ubranch HS constr:(cNB).
*
apply (condZ E BC_GEU 37 0 35 0 true) in Hc; [| clear - U37; lia | clear - U35; lia]. cbn beta iota in Hc. rewrite !Z.add_0_r, ENFP in Hc. fold b in Hc.
urt HS (A_EXIT I) (f_q3x _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss4 (restrict _ ?ms4) => lazymatch type of HF with frame_of _ ?rs4 (ms_mem ?ms3) _ =>
assert (NEW4 : val_mem segs (mrestrict Hd (ms_mem ms4)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q3x _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INVa : INV (ms_mem ms4) acc')
by (apply (INV_runQ E _ _ ms3 ms4 acc acc' ra (or_intror INV3) eq_refl Hlen HE EQ (f_q3x _ _ UF) HS HF NEW4));
clear HF INV3 NEW4 end end.
do_exit HS HE INVa THIS (f_q3xs _ _ UF) acc' Hlen'.
{ exact EZ1. }
apply TRX. unfold bad_next. apply Bool.negb_true_iff in Hc. apply Z.ltb_ge in Hc. replace (nfp <=? b) with true by (symmetry; apply Z.leb_le; clear - Hc; lia). reflexivity.
* apply (condZ E BC_GEU 37 0 35 0 false) in Hc; [| clear - U37; lia | clear - U35; lia]. cbn beta iota in Hc. rewrite !Z.add_0_r, ENFP in Hc. fold b in Hc.
apply Bool.negb_false_iff in Hc. apply Z.ltb_lt in Hc. rename Hc into Hn1.
urn HS (f_q3 _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss4 (restrict _ ?ms4) => lazymatch type of HF with frame_of _ ?rs4 (ms_mem ?ms3) _ =>
assert (NEW4 : val_mem segs (mrestrict Hd (ms_mem ms4)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q3 _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INV4 : INV (ms_mem ms4) acc')
by (apply (INV_runQ E _ _ ms3 ms4 acc acc' ra (or_intror INV3) eq_refl Hlen HE EQ (f_q3 _ _ UF) HS HF NEW4));
clear HF INV3 NEW4 end end.
ubranch HS constr:(cTOP).
--
apply (condZ E BC_GEU 35 0 34 (-16) true) in Hc; [| clear - U35; lia | rewrite UTOP; clear - Z1 Z2 Z3 Z4; numconst; lia]. cbn beta iota in Hc.
rewrite !Z.add_0_r, ENFP, UTOP in Hc.
urt HS (A_EXIT I) (f_q4x _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss5 (restrict _ ?ms5) => lazymatch type of HF with frame_of _ ?rs5 (ms_mem ?ms4) _ =>
assert (NEW5 : val_mem segs (mrestrict Hd (ms_mem ms5)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q4x _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INVa : INV (ms_mem ms5) acc')
by (apply (INV_runQ E _ _ ms4 ms5 acc acc' ra (or_intror INV4) eq_refl Hlen HE EQ (f_q4x _ _ UF) HS HF NEW5));
clear HF INV4 NEW5 end end.
do_exit HS HE INVa THIS (f_q4xs _ _ UF) acc' Hlen'.
{ exact EZ1. }
apply TRX. unfold bad_next. apply Bool.negb_true_iff in Hc. apply Z.ltb_ge in Hc.
replace (top - 16 <=? nfp) with true by (symmetry; apply Z.leb_le; clear - Hc; lia). rewrite Bool.orb_true_r. reflexivity.
-- apply (condZ E BC_GEU 35 0 34 (-16) false) in Hc; [| clear - U35; lia | rewrite UTOP; clear - Z1 Z2 Z3 Z4; numconst; lia]. cbn beta iota in Hc.
rewrite !Z.add_0_r, ENFP, UTOP in Hc. apply Bool.negb_false_iff in Hc. apply Z.ltb_lt in Hc. rename Hc into Hn2.
urn HS (f_q4 _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss5 (restrict _ ?ms5) => lazymatch type of HF with frame_of _ ?rs5 (ms_mem ?ms4) _ =>
assert (NEW5 : val_mem segs (mrestrict Hd (ms_mem ms5)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q4 _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INV5 : INV (ms_mem ms5) acc')
by (apply (INV_runQ E _ _ ms4 ms5 acc acc' ra (or_intror INV4) eq_refl Hlen HE EQ (f_q4 _ _ UF) HS HF NEW5));
clear HF INV4 NEW5 end end.
ubranch HS constr:(cAL).
++
apply cond_and7 in Hc. rewrite ENFP in Hc. apply Z.eqb_eq in Hc. rename Hc into Hn3.
assert (Hbn : bad_next b top nfp = false).
{ unfold bad_next. rewrite Hn3. replace (nfp <=? b) with false by (symmetry; apply Z.leb_gt; exact Hn1).
replace (top - 16 <=? nfp) with false by (symmetry; apply Z.leb_gt; exact Hn2). reflexivity. }
rewrite Hbn in Hrest. clear TRX Hbn.
destruct rest as [| [[f ra'] n'] rest'].
{
cbn [fpchain] in Hrest. destruct Hrest as (rS & HlS & HrS).
urt HS (A_LOOP I) (f_q5L _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss6 (restrict _ ?ms6) => lazymatch type of HF with frame_of _ ?rs6 (ms_mem ?ms5) _ =>
assert (NEW6 : val_mem segs (mrestrict Hd (ms_mem ms6)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q5L _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INV6 : INV (ms_mem ms6) acc')
by (apply (INV_runQ E _ _ ms5 ms6 acc acc' ra (or_intror INV5) eq_refl Hlen HE EQ (f_q5L _ _ UF) HS HF NEW6));
clear HF INV5 NEW6 end end.
destruct (ls_e _ _ _ _ _ _ _ (f_q5Lb _ _ UF)) as (_ & _ & _ & LC & L12 & L15). rreg_f HS (12%bv : bv 5) G12 L12. rreg_f HS (15%bv : bv 5) G15 L15.
lazymatch type of HS with st_ok _ _ ?ss6 (restrict _ ?ms6) =>
assert (SZ : val_mem segs (mrestrict Hd (ms_mem ms6)) (this + 8) 4 (Z.of_nat (length acc')))
by (memv_f HS LC; [rewrite THIS; reflexivity | exact EZ1 | clear - Hlen'; lia]);
destruct (reabs_LB E ss6 ms6 (ms_mem ms6) rS nfp (Z.of_nat (length acc')) _ _ _ _ HS HE (f_q5Lb _ _ UF) eq_refl
ltac:(rewrite G12, <- ENFP; symmetry; apply Z_to_bv_bv_unsigned)
ltac:(rewrite G15; exact EZ1)
SZ ltac:(clear - Hlen'; lia) (fun a Ha => INV_pres_obj _ _ a INV6 ltac:(clear - Ha; numconst; lia)) (proj1 INV6)
ltac:(clear - Hb1 Hn1; lia) ltac:(clear - Hn2; lia) Hn3 HlS HrS)
as (HSB & HEB & EZB)
end.
lazymatch type of HSB with st_ok _ ?E' _ (restrict _ ?ms6) => apply (break_ok acc' E' ms6 _ HSB HEB INV6) end.
- rewrite EZB. apply unsigned_lit_small. clear - Hlen'; lia.
- rewrite HTR. cbn [flat_map]. unfold Fr at 1. replace (ra =? pc0) with false by (symmetry; apply Z.eqb_neq; exact Hrapc).
cbn [app]. subst acc'. rewrite <- (app_nil_r (acc ++ [ra])) at 1. apply firstn_short. rewrite length_app. cbn [length]. clear - Hlen; lia. }
pose proof Hrest as HR2. cbn [fpchain] in HR2. destruct HR2 as (Hf & _ & Hl1 & Hl2 & H4096' & _). subst f.
urt HS (A_LOOP I) (f_q5L _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss6 (restrict _ ?ms6) => lazymatch type of HF with frame_of _ ?rs6 (ms_mem ?ms5) _ =>
assert (NEW6 : val_mem segs (mrestrict Hd (ms_mem ms6)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q5L _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INV6 : INV (ms_mem ms6) acc')
by (apply (INV_runQ E _ _ ms5 ms6 acc acc' ra (or_intror INV5) eq_refl Hlen HE EQ (f_q5L _ _ UF) HS HF NEW6));
clear HF INV5 NEW6 end end.
destruct (ls_e _ _ _ _ _ _ _ (f_q5Ll _ _ UF)) as (_ & _ & _ & LC & L12 & L15). rreg_f HS (12%bv : bv 5) G12 L12. rreg_f HS (15%bv : bv 5) G15 L15.
lazymatch type of HS with st_ok _ _ ?ss6 (restrict _ ?ms6) =>
assert (SZ : val_mem segs (mrestrict Hd (ms_mem ms6)) (this + 8) 4 (Z.of_nat (length acc')))
by (memv_f HS LC; [rewrite THIS; reflexivity | exact EZ1 | clear - Hlen'; lia]);
destruct (reabs_L E ss6 ms6 (ms_mem ms6) n' ra' nfp (Z.of_nat (length acc')) _ _ _ _ HS HE (f_q5Ll _ _ UF) eq_refl
ltac:(rewrite G12, <- ENFP; symmetry; apply Z_to_bv_bv_unsigned)
ltac:(rewrite G15; exact EZ1)
SZ ltac:(clear - Hlen'; lia) (fun a Ha => INV_pres_obj _ _ a INV6 ltac:(clear - Ha; numconst; lia)) (proj1 INV6)
ltac:(clear - Hb1 Hn1; lia) ltac:(clear - Hn2; lia) Hn3 Hl1 Hl2 H4096')
as (HSL & HEL & EN' & ER' & EB' & EZ' & EQ')
end.
pose proof (rdword_range _ _ _ _ Hl1) as RR'. pose proof (rdword_range _ _ _ _ Hl2) as NR'.
lazymatch type of HSL with st_ok _ ?E' _ (restrict _ ?ms6) =>
apply (IH acc' E' ms6 _ HSL HEL INV6) end.
** rewrite EZ'. apply unsigned_lit_small. clear - Hlen'; lia.
** rewrite EQ'. apply unsigned_lit_small. clear - Hlen' Z1 Z14 Z15 Z18 Z4; numconst; lia.
** rewrite EB', unsigned_lit_small by (clear - Hb1 Hn1 Hn2 Z1 Z2 Z3 Z4 Z17; numconst; lia). clear - Hb1 Hn1; lia.
** rewrite EB', unsigned_lit_small by (clear - Hb1 Hn1 Hn2 Z1 Z2 Z3 Z4 Z17; numconst; lia). clear - Hn2; lia.
** rewrite EB', unsigned_lit_small by (clear - Hb1 Hn1 Hn2 Z1 Z2 Z3 Z4 Z17; numconst; lia). exact Hrest.
** rewrite EN', ER', !unsigned_lit_small by first [exact RR' | exact NR']. split; reflexivity.
** rewrite HTR. cbn [flat_map]. unfold Fr at 1. replace (ra =? pc0) with false by (symmetry; apply Z.eqb_neq; exact Hrapc).
subst acc'. rewrite <- app_assoc. reflexivity.
++
apply cond_and7 in Hc. rewrite ENFP in Hc.
urt HS (A_EXIT I) (f_q5x _ _ UF). clear HFr.
lazymatch type of HS with st_ok _ _ ?ss6 (restrict _ ?ms6) => lazymatch type of HF with frame_of _ ?rs6 (ms_mem ?ms5) _ =>
assert (NEW6 : val_mem segs (mrestrict Hd (ms_mem ms6)) (this + 16 + 8 * Z.of_nat (length acc)) 8 ra)
by (memv_f HS (proj2 (proj2 (proj2 (rQ_e _ _ (f_q5x _ _ UF))))); [rewrite EQ; clear; lia | cbn [sv_denot]; rewrite ERA, Z.add_0_r; reflexivity | pose proof (rdword_range _ _ _ _ Hrd1); clear - H; lia]);
assert (INVa : INV (ms_mem ms6) acc')
by (apply (INV_runQ E _ _ ms5 ms6 acc acc' ra (or_intror INV5) eq_refl Hlen HE EQ (f_q5x _ _ UF) HS HF NEW6));
clear HF INV5 NEW6 end end.
do_exit HS HE INVa THIS (f_q5xs _ _ UF) acc' Hlen'.
{ exact EZ1. }
apply TRX. unfold bad_next. rewrite Hc. cbn [negb]. rewrite !Bool.orb_true_r. reflexivity.
Qed.
Lemma unw_main : forall mat, SRr segs W (mkCfg msU0 (with_vm_backing (m_vm_lazy md) mat md)) UPOST.
Proof.
intros mat. pose proof (ai_nowrap _ IOK) as Hwx. pose proof SEED_ok as HS. zone.
assert (HE0 : envU E0) by (intros k Hk; reflexivity).
urn HS (f_m1 _ _ UF). rename HF into HF1. clear HFr.
lazymatch type of HS with st_ok _ _ ?ss1 (restrict _ ?ms1) =>
assert (INV1 : INV (ms_mem ms1) [pc0])
by (apply (INV_run E0 _ _ msU0 ms1 [pc0] INV_start HE0 (f_m1 _ _ UF) HS HF1))
end.
clear HF1. ubranch HS constr:(cM).
-
urt HS (A_EXIT I) (f_mX _ _ UF). rename HF into HF2. clear HFr.
lazymatch type of HS with st_ok _ _ ?ssA (restrict _ ?msA) =>
lazymatch type of HF2 with frame_of _ ?rs2 (ms_mem ?ms1) _ =>
assert (INVa : INV (ms_mem msA) [pc0])
by (apply (INV_run E0 _ _ ms1 msA [pc0] INV1 HE0 (f_mX _ _ UF) HS HF2));
clear INV1 HF2
end end.
assert (THIS : bv_unsigned (ew E0 10) = this).
{ rewrite E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
lazymatch type of HS with st_ok _ _ ?ssA (restrict _ ?msA) =>
assert (SZ : val_mem segs (mrestrict Hd (ms_mem msA)) (this + 8) 4 1)
by (memv_f HS (proj2 (proj2 (proj2 (xs_e _ _ _ _ (f_mXs _ _ UF))))); [rewrite THIS; reflexivity | reflexivity | clear; lia]);
destruct (reabs_X E0 ssA msA 1 _ _ HS HE0 (f_mXs _ _ UF)
SZ ltac:(clear; lia) (fun a Ha => INV_pres_obj _ _ a INVa ltac:(clear - Ha; numconst; lia))) as (HSX & HEX & HZX)
end.
eapply (exit_ok _ _ _ [pc0] HSX HEX INVa); [rewrite HZX; reflexivity|].
unfold TR. destruct (bp + 16 <? top) eqn:Hlt; [| reflexivity]. exfalso.
apply Z.ltb_lt in Hlt. unfold branch_taken, bv_ltu in Hc. rewrite !denot_SOff, E12, EaTOP' in Hc.
rewrite !unsigned_lit_small in Hc by (clear - Z1 Z2 Z3 Z4 Z17 Z18; numconst; lia). unfold zcanon in Hc.
rewrite !Z.mod_small in Hc by (clear - Z1 Z2 Z3 Z4 Z17 Z18; numconst; lia).
apply Bool.negb_true_iff in Hc. apply Z.ltb_ge in Hc. clear - Hc Hlt. lia.
-
apply (condZ E0 BC_GEU 12 0 34 (-16) false) in Hc;
[| rewrite E12, unsigned_lit_small by (clear - Z1 Z2 Z17 Z18 Z4; numconst; lia); clear - Z1 Z2 Z17 Z18 Z4; numconst; lia
| rewrite EaTOP', unsigned_lit_small by (clear - Z1 Z2 Z3 Z4; numconst; lia); clear - Z1 Z2 Z3 Z4; numconst; lia].
cbn beta iota in Hc. rewrite E12, EaTOP', !unsigned_lit_small in Hc by (clear - Z1 Z2 Z3 Z4 Z17 Z18; numconst; lia).
apply Bool.negb_false_iff in Hc. apply Z.ltb_lt in Hc. rewrite Z.add_0_r in Hc.
assert (Hc' : bp + 16 < top) by (clear - Hc; lia). clear Hc. rename Hc' into Hc.
urt HS (A_LOOP I) (f_mL _ _ UF). rename HF into HF2. clear HFr.
lazymatch type of HS with st_ok _ _ ?ssL (restrict _ ?msL) =>
lazymatch type of HF2 with frame_of _ ?rs2 (ms_mem ?ms1) _ =>
assert (INVL : INV (ms_mem msL) [pc0])
by (apply (INV_run E0 _ _ ms1 msL [pc0] INV1 HE0 (f_mL _ _ UF) HS HF2));
clear INV1 HF2
end end.
assert (THIS : bv_unsigned (ew E0 10) = this).
{ rewrite E10. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia. }
destruct (ls_e _ _ _ _ _ _ _ (f_mLs _ _ UF)) as (_ & _ & _ & LC & L12 & L15).
rreg_f HS (12%bv : bv 5) G12 L12. rewrite E12 in G12. rreg_f HS (15%bv : bv 5) G15 L15.
lazymatch type of HS with st_ok _ _ ?ssL (restrict _ ?msL) =>
assert (SZ : val_mem segs (mrestrict Hd (ms_mem msL)) (this + 8) 4 1) by (memv_f HS LC; [rewrite THIS; reflexivity | reflexivity | clear; lia]);
destruct (reabs_L E0 ssL msL (ms_mem msL) nfp0 ra0 bp 1 _ _ _ _ HS HE0 (f_mLs _ _ UF) eq_refl
G12 G15 SZ ltac:(clear; lia) (fun a Ha => INV_pres_obj _ _ a INVL ltac:(clear - Ha; numconst; lia)) (proj1 INVL)
ltac:(clear; lia) ltac:(clear - Hc; lia) Hbp8 Hra0 Hnfp0 Hra0_4096)
as (HSL & HEL & EN' & ER' & EB' & EZ' & EQ')
end.
pose proof nfp0_range as NR. pose proof ra0_range as RR.
lazymatch type of HSL with st_ok _ ?E' _ (restrict _ ?msL) =>
apply (loop_ok ((bp, ra0, nfp0) :: ch) [pc0] E' msL _ HSL HEL INVL) end.
+ rewrite EZ'. vm_compute. reflexivity.
+ rewrite EQ'. cbn [length Z.of_nat Pos.of_succ_nat]. apply unsigned_lit_small. clear - Z1 Z14 Z15 Z18 Z4; numconst; lia.
+ rewrite EB', unsigned_lit_small by (clear - Z1 Z2 Z17 Z18 Z4; numconst; lia). clear; lia.
+ rewrite EB', unsigned_lit_small by (clear - Z1 Z2 Z17 Z18 Z4; numconst; lia). exact Hc.
+ rewrite EB', unsigned_lit_small by (clear - Z1 Z2 Z17 Z18 Z4; numconst; lia). cbn [fpchain].
split; [reflexivity|]. split; [exact Hbp8|]. split; [exact Hra0|]. split; [exact Hnfp0|]. split; [exact Hra0_4096|].
pose proof Hch as HC. replace (bp + 16 <? top) with true in HC by (symmetry; apply Z.ltb_lt; exact Hc).
destruct (bad_next bp top nfp0); [exact HC | exact (proj2 HC)].
+ rewrite EN', ER', !unsigned_lit_small by first [exact RR | exact NR]. split; reflexivity.
+ unfold TR. replace (bp + 16 <? top) with true by (symmetry; apply Z.ltb_lt; exact Hc). reflexivity.
Qed.
Theorem unw_spec_ok : SRr segs W (mkCfg msU0 md) UPOST.
Proof.
rewrite (same_but_materialized_wvb md md (same_but_materialized_refl md)). apply unw_main.
Qed.
End g.
Theorem unw_ok : unw_spec I.
Proof.
intros W ly regs mem md this pc0 bp ra0 nfp0 ch Hh m sp T. intros.
eapply unw_spec_ok; eassumption.
Qed.
End e.
