(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFh0.v (donor image sha256 7093581aab04), with its module paths changed and its addresses moved to libreac/fuzz_scene's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_scene/lib/A/AFh0.v (donor image sha256 43654a025fd0), with its module paths changed and its addresses moved to reac-pw/fuzz_role's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/reac-pw/fuzz_role/lib/A/AFh0.v (image sha256 614cffc0864c), with its module paths changed and its addresses moved to reac-pw/fuzz_headamp's ASan build (image sha256 f3e0669d2819) by alreloc a5c53bb2bed4; comments kept as the source has them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/reac-pw/fuzz_headamp/lib/A/AFh0.v (image sha256 f3e0669d2819), with its module names changed (A.Axyz -> AU.Yxyz) and its addresses moved to reac-pw/fuzz_headamp's ASan+UBSan build (image sha256 53edda9bdeeb) by derive_y.py b7b132fb12a7; the Modified-by lines above describe how lib/A/AFh0.v was made and quote its ASan-build values. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: in the slow lemmas lia is YM05.v's lf_lia_fast, which tries without the equations
   of quotients and remainders first; the tactics tV, tR and reg_zev give each case only the facts that it needs, and tV
   and tR try the frequent case first. *)
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s YO0d.

From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.

From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YK04 YA0i YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YG00 YG0a YG01 YG0f YG0v YG0n YG0d YG0s.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.AU Require Import YB1v YB1q YB1t YF0l YF0m YF0x YFl0 YFl1.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YO0a.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.AU Require Import YB1w YFeq YFew YFeu YFgl.
From OSSVerify.Proofs.reac_pw.fuzz_headamp.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Ltac ceil := try (let H := fresh "CR" in let H2 := fresh "CR" in pose proof (proj1 (@YG0f.ASAN_CEIL_range _)) as H; pose proof H as H2; unfold YG0f.ASAN_CEIL in H2).
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.
Set Printing Depth 100. Set Printing Width 200.
Ltac numconst := ceil; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, kHighMemBeg, kHighMemEnd, ASAN_CEIL, kThreadObjSize, kSpaceSize, kPrimResvSize, kNodesBlockSize, kStoreBlockSize, t_qc, t_cache, t_cache_stats, t_unwinding, t_stats, ASTACK, QSTACK, RSTACK, DSTACK, DRSTACK, LFRAME, TFIB_IMG_END, kBatchBytes, kBatchSlots, SHADOW_OFF, TFIB_TP, TFIB_TSD, A_QUAR, A_ALLOCATOR, o_quar, kQuarantineMax, kQuarantineMin, kQuarantineCacheMax in *.
Definition lB : nat := 32.
Definition lNX : nat := 33.
Definition lBS : nat := 34.
Definition lQB : nat := 35.
Definition lNR : nat := 36.
Definition lNP : nat := 37.
Definition lLP : nat := 38.
Definition lTBY : nat := 39.
Definition lTFI : nat := 40.
Definition lGL : nat := 41.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section WK.
Variables (W : world tfibsegs) (ly : alayout).
Variables (regs0 : bvmap 5 word) (mem0 : word -> option byte) (md0 : Model).
Variables (b nx bs qb nr np lp tby tfi gl : Z).
Variable mat0 : list word.
Let sp0 : Z := bv_unsigned (getr regs0 2).
Let T : Z := ly_T ly.
Let SB : Z := ly_space ly.
Let m0 := mrestrict (w_H W) mem0.
Let H0 := w_H W.
Let cfg0 : config := mkCfg (mkst regs0 (w64 0x33650) mem0 (seg_rom tfibsegs)) (with_vm_backing (m_vm_lazy md0) mat0 md0).
Hypothesis FH : free_hyps W ly regs0 mem0 b nx bs qb nr np lp tby tfi gl.
Local Notation XW := (YFgl.XW b nx bs qb nr np lp tby tfi gl).
Local Notation E0 := (YFgl.E0 regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation Er := (YFgl.Er regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation E2 := (YFgl.E2 regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation E1 := (YFgl.E1 regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqB := (YFgl.EqB regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqNX := (YFgl.EqNX regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqBS := (YFgl.EqBS regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqQB := (YFgl.EqQB regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqNR := (YFgl.EqNR regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqNP := (YFgl.EqNP regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqLP := (YFgl.EqLP regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqTBY := (YFgl.EqTBY regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqTFI := (YFgl.EqTFI regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation EqGL := (YFgl.EqGL regs0 b nx bs qb nr np lp tby tfi gl).
Local Notation R_STK := YFgl.R_STK.
Local Notation R_QW := YFgl.R_QW.
Local Notation R_QG := YFgl.R_QG.
Local Notation R_B := YFgl.R_B.
Local Notation REG0 := YFgl.REG0.
Local Notation R_LPN := YFgl.R_LPN.
Local Notation FFL := YFgl.FFL.
Local Notation SR0 := YFgl.SR0.
Local Notation SS0 := YFgl.SS0.
Local Notation LYB := (YFgl.LYB W ly regs0 mem0 b nx bs qb nr np lp tby tfi gl FH).
Local Notation derived_ranges := (YFgl.derived_ranges W ly regs0 mem0 b nx bs qb nr np lp tby tfi gl FH).
Local Notation WINF := (YFgl.WINF b).
Local Notation WINA := (YFgl.WINA np lp).
Local Notation WIN := (YFgl.WIN regs0 b np lp).
Local Notation win_sub := YFgl.win_sub.
Local Notation win_sub_sound := (YFgl.win_sub_sound ly regs0).
Local Notation WSK0 := YFgl.WSK0.
Local Notation WSKL := YFgl.WSKL.
Local Notation sk_ok := (YFgl.sk_ok regs0 b np lp).
Local Notation WSK0_ok := (YFgl.WSK0_ok W ly regs0 mem0 b nx bs qb nr np lp tby tfi gl FH).
Local Notation WSKL_ok := (YFgl.WSKL_ok W ly regs0 mem0 b nx bs qb nr np lp tby tfi gl FH).
Local Notation windows_WIN := (YFgl.windows_WIN ly regs0 b np lp).
Local Notation WIN_cases := (YFgl.WIN_cases W ly regs0 mem0 b nx bs qb nr np lp tby tfi gl FH).
Local Notation MEQ := (YFgl.MEQ regs0 mem0 b np lp).
Local Notation MEQ_frame := (YFgl.MEQ_frame ly regs0 mem0 b np lp).
Local Notation MEQ_0 := (YFgl.MEQ_0 regs0 mem0 b np lp).
Local Notation WIN0 := (YFgl.WIN0 regs0 b).
Local Notation WIN0_WIN := (YFgl.WIN0_WIN regs0 b np lp).
Local Notation sk_ok0 := (YFgl.sk_ok0 regs0 b).
Local Notation WSK0_ok0 := (YFgl.WSK0_ok0 W ly regs0 mem0 b nx bs qb nr np lp tby tfi gl FH).
Local Notation MEQ0 := (YFgl.MEQ0 regs0 mem0 b).
Local Notation MEQ0_frame := (YFgl.MEQ0_frame W ly regs0 mem0 b).
Local Notation MEQ0_0 := (YFgl.MEQ0_0 regs0 mem0 b).
Local Notation MEQ0_MEQ := (YFgl.MEQ0_MEQ regs0 mem0 b np lp).
Local Notation SREGS := YFgl.SREGS.
Local Notation GLn := (YFgl.GLn nx gl).
Local Notation TFIn := (YFgl.TFIn b np tfi).
Local Notation at_CONT := (YFgl.at_CONT W regs0 mem0 md0 b nx bs qb nr np lp tby tfi gl).
Local Notation at_EXIT := (YFgl.at_EXIT W regs0 mem0 md0 b nx bs qb nr np lp tby tfi gl).
Local Notation postL := (YFgl.postL W regs0 mem0 md0 b nx bs qb nr np lp tby tfi gl).
Ltac open_FH := pose proof FH as FH_; destruct FH_ as [LY Htp Hra Hsp Hsp_al Hpres Hb Hnx Hcnt Hby Hgl Htfi Hlp SEED].
Ltac off_by tac :=
first [ apply off_img_high; tac | unfold off_img; unfold TFIB_IMG_LO; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; tac ].
Ltac meq0_acc SKOK :=
match goal with
| M : MEQ0 ?ma, HFx : frame_of ?E ?rs ?ma ?mb |- _ =>
let M2 := fresh "MQ" in
pose proof (MEQ0_frame E _ rs ma mb SKOK ltac:(vm_compute; reflexivity) HFx M) as M2;
clear M HFx; try match goal with HFr : frame_of E rs (mrestrict _ ma) (mrestrict _ mb) |- _ => clear HFr end; rename M2 into M
end.
Ltac meq_acc SKOK :=
match goal with
| M : MEQ ?ma, HFx : frame_of ?E ?rs ?ma ?mb |- _ =>
let M2 := fresh "MQ" in
pose proof (MEQ_frame E _ rs ma mb SKOK ltac:(vm_compute; reflexivity) HFx M) as M2;
clear M HFx; try match goal with HFr : frame_of E rs (mrestrict _ ma) (mrestrict _ mb) |- _ => clear HFr end; rename M2 into M
end.
Ltac dbg HS := lazymatch type of HS with st_ok _ _ ?ss _ => let pc := eval vm_compute in (ss_pc ss) in idtac "PC" pc;
let m1 := eval vm_compute in (ss_mem ss) in idtac "MEM" m1;
let r := eval vm_compute in (sym_step_sh tfibsegs tfibtbl_rtG ss) in lazymatch r with SStop ?why => idtac "WHY" why | _ => idtac "notstuck" end end.
Ltac chunk_index cs off k :=
lazymatch cs with
| (YP09.mkChunk ?o _) :: ?t => let e := eval vm_compute in (o =? off) in
lazymatch e with true => k | false => chunk_index t off (S k) end
end.
Ltac memvo HS i off :=
lazymatch type of HS with st_ok _ _ ?ss _ =>
let r := eval vm_compute in (nth_error (ss_mem ss) i) in
lazymatch r with Some ?rg =>
let cs := eval cbv in (YP09.r_chunks rg) in
let j := chunk_index cs off 0%nat in memv HS i j end end.
Ltac zbranch Hc :=
first [ rewrite branch_geu_U in Hc | rewrite branch_ltu_U in Hc | rewrite branch_eq_U in Hc | rewrite branch_ne_U in Hc ];
revert Hc; rewrite !U_zev by reflexivity; cbn [zev zalu_raw zmd_raw]; unfold zalu_raw, zmd_raw;
rewrite ?Z.add_0_r;
repeat match goal with R : rho_of _ ?k = _ |- context [rho_of _ ?k] => rewrite R end;
numconst; zcanon_simp; repeat (rewrite zcanon_negadd; [ | zlia | unfold M64; zlia ]); zcanon_simp; land_lits; rewrite ?Z.shiftl_mul_pow2, ?Z.shiftr_div_pow2 by zlia;
repeat match goal with |- context [2 ^ ?k] => is_zlit k; let c := eval vm_compute in (2 ^ k) in change (2 ^ k) with c end;
zcanon_simp; intros Hc.
Ltac tA := cbn [base_val YP09.r_base]; rewrite ?Z.add_0_l;
first [ reflexivity | zlia | numconst; zlia
| match goal with B : bv_unsigned (ew _ 32) = _ |- _ => rewrite B end; numconst; zlia
| match goal with B : bv_unsigned (ew _ 2) = _ |- _ => rewrite B end; numconst; zlia
| match goal with B : bv_unsigned (ew _ 38) = _ |- _ => rewrite B end; numconst; zlia ].
Ltac tV EGL ETFI := first
[ reflexivity
| cbn [sv_denot]; rewrite ?YFgl.EqB, ?YFgl.EqNX, ?YFgl.EqBS, ?YFgl.EqQB, ?YFgl.EqNR, ?YFgl.EqNP,
?YFgl.EqLP, ?YFgl.EqTBY, ?YFgl.EqTFI, ?YFgl.EqGL; unfold w64; rewrite ?Zbv_add_unsigned;
first [ reflexivity | first [ rewrite (YFgl.Er _ _ _ _ _ _ _ _ _ _ _ 1 1%bv eq_refl) | rewrite
(YFgl.Er _ _ _ _ _ _ _ _ _ _ _ 2 2%bv eq_refl)
| rewrite (YFgl.Er _ _ _ _ _ _ _ _ _ _ _ 12 12%bv eq_refl) | rewrite (YFgl.Er _ _ _ _ _ _ _ _ _ _ _ 13 13%bv eq_refl) ];
rewrite ?Z.add_0_r; first [ reflexivity | apply Z_to_bv_bv_unsigned | f_equal; zlia ]
| f_equal; rewrite ?EGL, ?ETFI; match goal with DR : kHighMemBeg <= _ /\ _ + kBatchBytes <= ASAN_CEIL /\ _, HB : 0 <= _
/\ _ <= _ /\ _ <= 2 ^ 31 /\ _ |- _ => clear - DR HB end; zlia
]
| apply denot_by_zev; [ reflexivity | rewrite ?EGL, ?ETFI; match goal with DR : kHighMemBeg <= _ /\ _ + kBatchBytes <=
ASAN_CEIL /\ _, HB : 0 <= _ /\ _ <= _ /\ _ <= 2 ^ 31 /\ _ |- _ => clear - DR HB end; numconst; zlia
| cbn [zev zalu_raw zmd_raw]; unfold zalu_raw, zmd_raw; rewrite ?Z.add_0_r;
repeat match goal with R : rho_of _ ?k = _ |- context [rho_of _ ?k] => rewrite R end;
rewrite ?EGL, ?ETFI; match goal with DR : kHighMemBeg <= _ /\ _ + kBatchBytes <= ASAN_CEIL /\ _, HB : 0 <= _ /\ _ <= _
/\ _ <= 2 ^ 31 /\ _ |- _ => clear - DR HB end; land_lits; numconst; zcanon_simp; repeat
(rewrite zcanon_negadd; [ | zlia | unfold M64; zlia ]); zcanon_simp; zlia ] ].
Ltac tR EGL ETFI := first [ clear; lia | apply u64_range | rewrite ?EGL, ?ETFI; match goal with DR : kHighMemBeg <= _ /\
_ + kBatchBytes <= ASAN_CEIL /\ _, HB : 0 <= _ /\ _ <= _ /\ _ <= 2 ^ 31 /\ _ |- _ => clear - DR HB end; numconst; zlia |
zlia | rewrite ?EGL, ?ETFI; numconst; zlia | apply u64_range
].
Ltac reg_lit HS r := let Q := fresh "Q" in rreg HS r Q; rewrite Q; reflexivity.
Ltac reg_entry HS r k := let Q := fresh "Q" in rreg HS r Q; rewrite Q; first [ apply Er; reflexivity | cbn [sv_denot]; rewrite (Er k r eq_refl), Z.add_0_r; apply Z_to_bv_bv_unsigned ].
Ltac reg_zev HS r EGL ETFI :=
let Q := fresh "Q" in
pose proof (st_ok_reg_denot (w_H W) E0 _ _ r HS) as Q; cbn [ms_regs restrict] in Q;
lazymatch type of Q with _ = sv_denot _ (sr_get ?sr ?rr) => let t := eval vm_compute in (sr_get sr rr) in change (sr_get sr rr) with t in Q end;
rewrite Q; clear Q;
apply denot_by_zev; [ reflexivity | rewrite ?EGL, ?ETFI; numconst; zlia
| cbn [zev zalu_raw zmd_raw]; unfold zalu_raw, zmd_raw; rewrite ?Z.add_0_r;
repeat match goal with R : rho_of _ ?k = _ |- context [rho_of _ ?k] => rewrite R end;
rewrite ?EGL, ?ETFI; match goal with DR : kHighMemBeg <= _ /\ _ + kBatchBytes <= ASAN_CEIL /\ _, HB : 0 <= _ /\ _ <= _
/\ _ <= 2 ^ 31 /\ _ |- _ => clear - DR HB end; land_lits; numconst; zcanon_simp; repeat
(rewrite zcanon_negadd; [ | zlia | unfold M64; zlia ]); zcanon_simp; zlia ].
Ltac reg_val HS r EGL ETFI := first [ let Q := fresh "Q" in rreg HS r Q; rewrite Q; tV EGL ETFI | reg_zev HS r EGL ETFI ].
Ltac sregs HS Htp :=
intros r Hr; cbn [YFgl.SREGS In] in Hr;
destruct Hr as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]];
first [ reg_entry HS (3%bv : bv 5) 3%nat | let Q := fresh "Q" in rreg HS (4%bv : bv 5) Q; rewrite Q, Htp; reflexivity
| reg_entry HS (8%bv : bv 5) 8%nat | reg_entry HS (9%bv : bv 5) 9%nat | reg_entry HS (18%bv : bv 5) 18%nat
| reg_entry HS (19%bv : bv 5) 19%nat | reg_entry HS (20%bv : bv 5) 20%nat | reg_entry HS (21%bv : bv 5) 21%nat
| reg_entry HS (22%bv : bv 5) 22%nat | reg_entry HS (23%bv : bv 5) 23%nat | reg_entry HS (24%bv : bv 5) 24%nat
| reg_entry HS (25%bv : bv 5) 25%nat | reg_entry HS (26%bv : bv 5) 26%nat | reg_entry HS (27%bv : bv 5) 27%nat ].
Ltac presL HS iS iB BV2 BV32 BV38 DR Usp tLPH :=
intros a Ha Hh; unfold YFgl.WIN, YFgl.WINF, YFgl.WINA in Ha;
destruct Ha as [Ha|[[Ha|[Ha|Ha]]|[Hne Ha]]];
[ eapply (st_ok_window_apresent_off (w_H W) E0 _ _ iS _ a HS); [reflexivity | cbn [base_val YP09.r_base YP09.r_wlo YP09.r_whi]; rewrite BV2; clear - Ha; zlia | off_by ltac:(clear - Ha Hh Usp DR; numconst; zlia) ]
| exfalso; clear - Ha Hh; numconst; zlia | exfalso; clear - Ha Hh; numconst; zlia
| eapply (st_ok_window_apresent_off (w_H W) E0 _ _ iB _ a HS); [reflexivity | cbn [base_val YP09.r_base YP09.r_wlo YP09.r_whi]; rewrite BV32; clear - Ha; zlia | off_by ltac:(clear - Ha DR; numconst; zlia) ]
| tLPH Hne Ha ].
Ltac fin_CONT HS EGL ETFI Htp iS iW iG iB tPRES tLP :=
lazymatch type of HS with st_ok _ _ _ (restrict _ ?msx) =>
let HshR := fresh "HshR" in
pose proof (st_ok_restrict_mkst tfibsegs (w_H W) E0 _ _ HS eq_refl) as HshR; cbn [ss_pc] in HshR;
apply SRr_ret; split; [reflexivity|]; split; [assumption|];
eexists (ms_regs msx), (ms_mem msx), _;
split; [rewrite HshR at 1; reflexivity|];
split; [reg_entry HS (2%bv : bv 5) 2%nat|];
split; [reg_lit HS (10%bv : bv 5)|];
split; [let Q := fresh "Q" in rreg HS (11%bv : bv 5) Q; rewrite Q; reflexivity|];
split; [reg_entry HS (12%bv : bv 5) 12%nat|];
split; [reg_entry HS (13%bv : bv 5) 13%nat|];
split; [reg_val HS (14%bv : bv 5) EGL ETFI|];
split; [reg_val HS (15%bv : bv 5) EGL ETFI|];
split; [reg_val HS (16%bv : bv 5) EGL ETFI|];
split; [reg_val HS (5%bv : bv 5) EGL ETFI|];
split; [reg_entry HS (1%bv : bv 5) 1%nat|];
split; [sregs HS Htp|];
split; [assumption|];
split; [tPRES|];
cbv zeta;
split; [memvo HS iW (A_QUAR + 152); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iW (A_QUAR + 153); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [intros a Ha; eapply (st_ok_chunk_zero (w_H W) E0 _ msx iW _ 2 _ _ a HS); [reflexivity | reflexivity | cbn [base_val YP09.r_base]; clear - Ha; numconst; zlia]|];
split; [memvo HS iG (A_QUAR + 160); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iG (A_QUAR + 168); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iG (A_QUAR + 176); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iG (A_QUAR + 184); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iB 0; [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [tLP|];
split; [memvo HS iS 8; [tA | tV EGL ETFI | tR EGL ETFI]|];
memvo HS iS 24; [tA | tV EGL ETFI | tR EGL ETFI]
end.
Ltac fin_EXIT HS EGL ETFI Htp iS iW iG iB tPRES tLP :=
lazymatch type of HS with st_ok _ _ _ (restrict _ ?msx) =>
let HshR := fresh "HshR" in
pose proof (st_ok_restrict_mkst tfibsegs (w_H W) E0 _ _ HS eq_refl) as HshR; cbn [ss_pc] in HshR;
apply SRr_ret; split; [reflexivity|]; split; [assumption|];
eexists (ms_regs msx), (ms_mem msx), _;
split; [rewrite HshR at 1; reflexivity|];
split; [reg_entry HS (2%bv : bv 5) 2%nat|];
split; [reg_lit HS (10%bv : bv 5)|];
split; [reg_entry HS (11%bv : bv 5) 2%nat|];
split; [reg_entry HS (12%bv : bv 5) 12%nat|];
split; [reg_entry HS (13%bv : bv 5) 13%nat|];
split; [reg_lit HS (1%bv : bv 5)|];
split; [sregs HS Htp|];
split; [assumption|];
split; [tPRES|];
cbv zeta;
split; [intros a Ha;
let C := fresh "C" in
assert (C : a = A_QUAR + 152 \/ a = A_QUAR + 153 \/ A_QUAR + 154 <= a < A_QUAR + 156) by (clear - Ha; zlia);
destruct C as [-> |[-> |C]];
[ let V := fresh "V" in
assert (V : val_mem tfibsegs (mrestrict (w_H W) (ms_mem msx)) (A_QUAR + 152) 1 0) by (memvo HS iW (A_QUAR + 152); [tA | reflexivity | zlia]);
apply (proj1 (val_mem1_byte _ _ _)) in V; exact V
| let V := fresh "V" in
assert (V : val_mem tfibsegs (mrestrict (w_H W) (ms_mem msx)) (A_QUAR + 153) 1 0) by (memvo HS iW (A_QUAR + 153); [tA | reflexivity | zlia]);
apply (proj1 (val_mem1_byte _ _ _)) in V; exact V
| eapply (st_ok_chunk_zero (w_H W) E0 _ msx iW _ 2 _ _ a HS); [reflexivity | reflexivity | cbn [base_val YP09.r_base]; clear - C; numconst; zlia] ]|];
split; [memvo HS iG (A_QUAR + 160); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iG (A_QUAR + 168); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iG (A_QUAR + 176); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iG (A_QUAR + 184); [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iB 0; [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [tLP|];
split; [memvo HS iS 0; [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iS 8; [tA | tV EGL ETFI | tR EGL ETFI]|];
split; [memvo HS iS 16; [tA | tV EGL ETFI | tR EGL ETFI]|];
memvo HS iS 24; [tA | tV EGL ETFI | tR EGL ETFI]
end.
Ltac iter_tail HS HNP SKW Htp iS iW iG iB tPRES tLP DR R33 R34 R35 R37 HBY :=
srr_branch_sh tfibtbl_rtG_ok HS;
[
let Hn := fresh "HNX" in
match goal with Hb0 : branch_taken _ _ _ = true |- _ =>
assert (Hn : nx <> 0) by (clear - Hb0 DR R33; zbranch Hb0; apply Bool.negb_true_iff in Hb0; apply Z.eqb_neq in Hb0; exact Hb0); clear Hb0 end;
let EGL := fresh "EGL" in
assert (EGL : GLn = gl) by (unfold YFgl.GLn; destruct (Z.eqb_spec nx 0); [exfalso; zlia | reflexivity]);
unfold YP06.add_cond in HS; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts f_atoms f_conds f_alias] in HS;
srr_run_sh tfibtbl_rtG_ok HS; meq_acc SKW;
iter_tail2 HS HNP SKW Htp iS iW iG iB tPRES tLP DR R33 R34 R35 R37 HBY EGL
|
let Hn := fresh "HNX" in
match goal with Hb0 : branch_taken _ _ _ = false |- _ =>
assert (Hn : nx = 0) by (clear - Hb0 DR R33; zbranch Hb0; apply Bool.negb_false_iff in Hb0; apply Z.eqb_eq in Hb0; exact Hb0); clear Hb0 end;
let EGL := fresh "EGL" in
assert (EGL : GLn = 0) by (unfold YFgl.GLn; rewrite Hn, Z.eqb_refl; reflexivity);
unfold YP06.add_cond in HS; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts f_atoms f_conds f_alias] in HS;
srr_run_sh tfibtbl_rtG_ok HS; meq_acc SKW;
iter_tail2 HS HNP SKW Htp iS iW iG iB tPRES tLP DR R33 R34 R35 R37 HBY EGL ]
with iter_tail2 HS HNP SKW Htp iS iW iG iB tPRES tLP DR R33 R34 R35 R37 HBY EGL :=
srr_branch_sh tfibtbl_rtG_ok HS;
[ first [ exfalso; match goal with Hb0 : branch_taken _ _ _ = true |- _ =>
clear - Hb0 DR R37 HNP; zbranch Hb0; apply Bool.negb_true_iff in Hb0; apply Z.eqb_neq in Hb0; exact (Hb0 HNP) end
| match goal with Hb0 : branch_taken _ _ _ = true |- _ => clear Hb0 end;
let ETFI := fresh "ETFI" in
assert (ETFI : TFIn = tfi) by (unfold YFgl.TFIn; destruct (Z.eqb_spec np 0); [exfalso; zlia | reflexivity]);
unfold YP06.add_cond in HS; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts f_atoms f_conds f_alias] in HS;
srr_run_sh tfibtbl_rtG_ok HS; meq_acc SKW;
iter_tail3 HS SKW Htp iS iW iG iB tPRES tLP DR R34 R35 HBY EGL ETFI ]
| first [ exfalso; match goal with Hb0 : branch_taken _ _ _ = false |- _ =>
clear - Hb0 DR R37 HNP; zbranch Hb0; apply Bool.negb_false_iff in Hb0; apply Z.eqb_eq in Hb0; exact (HNP Hb0) end
| match goal with Hb0 : branch_taken _ _ _ = false |- _ => clear Hb0 end;
let ETFI := fresh "ETFI" in
assert (ETFI : TFIn = b) by (unfold YFgl.TFIn; rewrite HNP, Z.eqb_refl; reflexivity);
unfold YP06.add_cond in HS; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts f_atoms f_conds f_alias] in HS;
srr_run_sh tfibtbl_rtG_ok HS; meq_acc SKW;
iter_tail3 HS SKW Htp iS iW iG iB tPRES tLP DR R34 R35 HBY EGL ETFI ] ]
with iter_tail3 HS SKW Htp iS iW iG iB tPRES tLP DR R34 R35 HBY EGL ETFI :=
srr_branch_sh tfibtbl_rtG_ok HS;
[
match goal with Hb0 : branch_taken _ _ _ = true |- _ =>
assert (qb - bs <= kQuarantineMin) by (clear - Hb0 DR R34 R35 HBY; zbranch Hb0; apply Bool.negb_true_iff in Hb0; apply Z.ltb_ge in Hb0; zlia); clear Hb0 end;
unfold YFgl.postL; destruct (Z.ltb_spec kQuarantineMin (qb - bs)); [exfalso; zlia|];
unfold YP06.add_cond in HS; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts f_atoms f_conds f_alias] in HS;
srr_run_to_sh tfibtbl_rtG_ok HS 0x338bc; meq_acc SKW;
fin_EXIT HS EGL ETFI Htp iS iW iG iB tPRES tLP
|
match goal with Hb0 : branch_taken _ _ _ = false |- _ =>
assert (kQuarantineMin < qb - bs) by (clear - Hb0 DR R34 R35 HBY; zbranch Hb0; apply Bool.negb_false_iff in Hb0; apply Z.ltb_lt in Hb0; zlia); clear Hb0 end;
unfold YFgl.postL; destruct (Z.ltb_spec kQuarantineMin (qb - bs)); [|exfalso; zlia];
unfold YP06.add_cond in HS; cbn [ss_pc ss_regs ss_mem ss_resv ss_facts f_atoms f_conds f_alias] in HS;
srr_run_to_sh tfibtbl_rtG_ok HS 0x33650; meq_acc SKW;
fin_CONT HS EGL ETFI Htp iS iW iG iB tPRES tLP ].
(* to the end of this section: YM05.v's lia that tries without the equations of quotients and remainders first *)
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Lemma segL : SRr tfibsegs W cfg0 postL.
Proof.
open_FH. pose proof Hwx_tfa as Hwx. pose proof SEED as HS. destruct Hsp as [Hlo Hhi]. pose proof LYB as LB. pose proof derived_ranges as DR.
lazymatch type of HS with st_ok _ _ ?ss _ => let ss' := eval vm_compute in ss in change ss with ss' in HS end.
assert (Usp : 0 <= sp0 < 2 ^ 64) by (unfold sp0; apply u64_range).
pose proof MEQ0_0 as MQ.
assert (HE0 : forall k, (k < aHAVf)%nat -> ew E0 k = ew E0 k) by (intros; reflexivity).
pose proof (WSK0_ok0 E0 HE0) as SK0.
assert (R32 : rho_of E0 32%nat = b) by (unfold rho_of; rewrite EqB; unfold w64; apply unsigned_lit_small; clear - DR; numconst; zlia).
assert (R33 : rho_of E0 33%nat = nx) by (unfold rho_of; rewrite EqNX; unfold w64; apply unsigned_lit_small; clear - DR; numconst; zlia).
assert (R34 : rho_of E0 34%nat = bs) by (unfold rho_of; rewrite EqBS; unfold w64; apply unsigned_lit_small; clear - DR; zlia).
assert (R35 : rho_of E0 35%nat = qb) by (unfold rho_of; rewrite EqQB; unfold w64; apply unsigned_lit_small; clear - DR; zlia).
assert (R36 : rho_of E0 36%nat = nr) by (unfold rho_of; rewrite EqNR; unfold w64; apply unsigned_lit_small; clear - DR; zlia).
assert (R37 : rho_of E0 37%nat = np) by (unfold rho_of; rewrite EqNP; unfold w64; apply unsigned_lit_small; clear - DR; zlia).
assert (R38 : rho_of E0 38%nat = lp) by (unfold rho_of; rewrite EqLP; unfold w64; apply unsigned_lit_small; clear - DR; numconst; zlia).
assert (R39 : rho_of E0 39%nat = tby) by (unfold rho_of; rewrite EqTBY; unfold w64; apply unsigned_lit_small; clear - DR; zlia).
assert (R40 : rho_of E0 40%nat = tfi) by (unfold rho_of; rewrite EqTFI; unfold w64; apply unsigned_lit_small; clear - DR; numconst; zlia).
assert (R41 : rho_of E0 41%nat = gl) by (unfold rho_of; rewrite EqGL; unfold w64; apply unsigned_lit_small; clear - DR; numconst; zlia).
assert (BV32 : bv_unsigned (ew E0 32) = b) by exact R32.
assert (BV38 : bv_unsigned (ew E0 38) = lp) by exact R38.
assert (BV2 : bv_unsigned (ew E0 2) = sp0) by (rewrite E2; reflexivity).
assert (VMQ : forall m a (n : nat) v, MEQ0 m -> (forall i, 0 <= i < Z.of_nat n -> ~ WIN0 (a + i) /\ 0 <= a + i < 2 ^ 64) ->
val_mem tfibsegs m0 a n v -> val_mem tfibsegs (mrestrict (w_H W) m) a n v).
{ intros m a n v HMq Hn Hv. eapply val_mem_frame; [|exact Hv]. intros k Hk. destruct (Hn (Z.of_nat k) ltac:(zlia)) as [N1 N2].
apply HMq. rewrite unsigned_lit_small by exact N2. exact N1. }
assert (PRQ : forall m a, MEQ0 m -> ~ WIN0 a -> 0 <= a < 2 ^ 64 -> apresent (w_H W) mem0 a -> apresent (w_H W) m a).
{ intros m a HMq Hn Ha Hp. apply (apresent_same (w_H W) mem0); [|exact Hp]. apply HMq. rewrite unsigned_lit_small by exact Ha. exact Hn. }
assert (NW0 : forall a, ~ (sp0 <= a < sp0 + 32) -> ~ (A_QUAR + 152 <= a < A_QUAR + 156) -> ~ (A_QUAR + 160 <= a < A_QUAR + 192) ->
~ (b <= a < b + 8) -> ~ WIN0 a).
{ intros a N0 N1 N2 N3 [X|X]; [exact (N0 X)|]. unfold YFgl.WINF in X. clear - X N1 N2 N3. zlia. }
destruct (Z.eq_dec np 0) as [HNP|HNP].
-
pose proof (MEQ0_MEQ _ MQ) as MQ1. clear MQ. rename MQ1 into MQ. pose proof (WSK0_ok E0 HE0) as SKW.
srr_run_sh tfibtbl_rtG_ok HS. meq_acc SKW.
iter_tail HS HNP SKW Htp 0%nat 1%nat 2%nat 3%nat
ltac:(presL HS 0%nat 3%nat BV2 BV32 BV38 DR Usp ltac:(fun Hne Ha => exfalso; exact (Hne HNP)))
ltac:(intros X; exfalso; exact (X HNP)) DR R33 R34 R35 R37 Hby.
-
destruct Hlp as (P1 & P2 & P3). destruct (P3 HNP) as (L1 & L2 & L3 & L4).
apply (st_ok_add_region _ _ _ R_LPN) in HS;
[ | reflexivity
| unfold YFgl.R_LPN, YP09.region_ok; cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val ms_mem restrict]; rewrite BV38;
split; [clear - L1 LB; numconst; zlia|]; split; [clear - L1 L2 LB; numconst; zlia|];
split; [intros o Ho; apply apresent_writable_off; [off_by ltac:(clear - L1 L2 LB Ho; numconst; zlia) | apply PRQ; [exact MQ | apply NW0; clear - Ho L1 L2 L3 LB DR Hlo Hhi; numconst; zlia | clear - Ho L1 L2 LB; numconst; zlia | apply L4; zlia]] |];
apply Forall_nil
| unfold YFgl.R_LPN; cbn [YP09.all_disjoint ss_mem]; repeat split; unfold YP09.extent_disjoint;
cbn [YP09.r_base YP09.r_lo YP09.r_hi base_val]; rewrite ?BV32, ?BV38, ?BV2; clear - LB DR L1 L2 L3 Hlo Hhi; numconst; zlia ].
cbn [ss_pc ss_regs ss_mem ss_resv ss_facts] in HS.
pose proof (MEQ0_MEQ _ MQ) as MQ1. clear MQ. rename MQ1 into MQ. pose proof (WSKL_ok E0 HE0 HNP) as SKW.
srr_run_sh tfibtbl_rtG_ok HS. meq_acc SKW.
iter_tail HS HNP SKW Htp 1%nat 2%nat 3%nat 4%nat
ltac:(presL HS 1%nat 4%nat BV2 BV32 BV38 DR Usp
ltac:(fun Hne Ha => eapply (st_ok_window_apresent_off (w_H W) E0 _ _ 0 _ a HS); [reflexivity | cbn [base_val YP09.r_base YP09.r_wlo YP09.r_whi]; rewrite BV38; clear - Ha; zlia | off_by ltac:(clear - Ha L1 L2 LB; numconst; zlia) ]))
ltac:(intros _; memvo HS 0%nat 0; [tA | tV HNP HNP | tR HNP HNP]) DR R33 R34 R35 R37 Hby.
Qed.
End WK.
End d.
