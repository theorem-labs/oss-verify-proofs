(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: adapted from cgif's lib/A/ACgq.v and lib/A/ACk8.v (file header, walk tactic forms) for reac_ctrl_parse of libreac's fuzz_grant. *)
(* Modified by Theorem Labs, 2026-10: copied by path from a Theorem Labs lane's proofs/libreac/fuzz_grant/lib/A/Prog/CtrlParseNone.v (a working branch) for libreac/fuzz_scene's asan-ubsan walk; the module paths and the listing's names changed (Grant* -> Scene*, grant_listing -> scene_listing, KindOfLink1 -> P_kind_of_link1; MERGE-GATES 6o: YCbq from lib.AU), the sink head is passed by name to the cut predicates (gate 6h), and every pc in a comment is fuzz_scene.asan-ubsan's (sha256 e98b1ed286c1aa5c3d558cb2069011d2413d58b2122f741531364382a528833f): reac_ctrl_parse = 0x84028, cut M = 0x84168, cut J = 0x84448. The donor's proof carries over: the UBSan guards on these paths (G01 @0x84170, G02 @0x84178, G03 @0x841a0, G14 @0x84444) are decided by the symbolic engine from cut M's atom facts, see the comment below. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* reac_ctrl_parse, the walk from cut M (0x84168) to cut J on the three paths the header check rejects
   (len < 50, frame[12] <> 0x88, frame[13] <> 0x19): the return code 0, the out struct all zero.
   The three reject branches go to 0x84440: andi a0,s3,3; bnez a0 -> unimp 0x84824 (guard G14); cut J at 0x84448.
   The return code is a0 = s3 & 3, not the donor's li a0,0.
   UBSan guards on these paths, each a branch to the trap unimp @0x84824 (f = atom 10 = s5, o = atom 12 = s3):
     G01 beqz s5 @0x84170, G02 bgeu s5,a0 (a0 = -12) @0x84178, both before the load of frame[12];
     G03 bltu a0,s5 (a0 = -14) @0x841a0, before the load of frame[13];
     G14 bnez a0 (a0 = s3 & 3) @0x84444, on all three reject paths.
   No step of the proof names them. Cut M's facts give atoms 10 and 12 the fact mkAF 4096 0x7fffff800000 3
   (CtrlParseLib.ss_cutM). With them the engine (PaSym, a Branch step) decides G01..G03 by decide_cond2:
   the unsigned range [4096, 0x7fffff800000] of f is disjoint from 0 and lies below 2^64 - 14 and 2^64 - 12,
   so G01..G03 are not taken. For the andi it computes s_alu ALU_AND (SOff 12 0) (SLit 3): s_and_ptr (YP0m) makes it
   SLit 0, because o is 2^3-aligned and 3 < 2^3. So G14 is decided not taken, and a0 = 0 at cut J (the value
   pzN_join reads). Every pzN_run is a run to the next undecided branch or to cut J: it goes past these
   branches, and soundness of the decision is the engine's (decide_cond2_sound, s_alu2_sound under facts_ok).
   G04 (bnez @0x841c8) lies on the accepting path after step 3, which the proof closes by contradiction
   before any run reaches it. *)
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require Import
YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require Import
YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YCbn.
From OSSVerify.Proofs.libreac.fuzz_scene.lib Require Import A.Prog.PaTable A.Prog.PaSym.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require Import YN3v YI04 YI09 YI08.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require Import YK04 YA0i YA0n YA0o YCbm YA0q.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require Import
YG00 YG0a YG01 YG0f YG0n YG0d.
From OSSVerify.Proofs.libreac.fuzz_scene.lib Require Import Reusable.YCbq.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Reusable Require Import YG0s YM05.
From OSSVerify.Proofs.libreac.fuzz_scene.lib Require Import A.Prog.PaRun A.Prog.PaShadow AU.Prog.PaJournal AU.Prog.SceneSyms AU.Prog.SceneList AU.Prog.ScenePa AU.Prog.ScenePaLib.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.AU.Prog Require Import SceneBase YC81 YC4b YC1g YC1h YC45 YC85 SceneFrame YC88.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.Prog Require Import RcKind RcParse.
From OSSVerify.Proofs.libreac.fuzz_scene.lib Require Import AU.Prog.P_reac_ctrl_parse AU.Prog.CtrlParseLib AU.Prog.P_kind_of_link1 A.Prog.SceneRo AU.Prog.ACj1 AU.Prog.SceneACja.
From OSSVerify.Proofs.libreac.fuzz_scene.lib.AU.Prog Require Import CtrlParseCut.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Open Scope bv_scope.
Open Scope Z_scope.
(* The windows of a run lie in the stack below the entry sp, the out struct or the own frame. *)
Local Ltac pzN_win :=
let b := fresh "b" in let wlo := fresh "wlo" in let whi := fresh "whi" in let a := fresh "a" in
let Hin := fresh "Hin" in let Ha := fresh "Ha" in let Hq := fresh "Hq" in
intros b wlo whi a Hin Ha;
lazymatch type of Hin with In _ ?l => let l' := eval vm_compute in l in change (In (b, wlo, whi) l') in Hin end; cbn [In] in Hin;
repeat (destruct Hin as [Hq | Hin]; [injection Hq as <- <- <-; cbn [base_val] in Ha; revert Ha; pz_bases; intro Ha; cbv beta;
unfold pz_nf, SHADOW_OFF, SB in *; lia |]); destruct Hin.
Section b. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Context {SK : YI16.sink_head}.
Section d.
Context {PI : PAImg scene_listing}.
Context {RO : ro_below_ofl (@pa_segs _ scene_listing PI) (@pa_relro_lo _ scene_listing PI) (@pa_relro_hi _ scene_listing PI)}.
#[local] Notation SEGS := (@pa_segs _ scene_listing PI).
#[local] Notation VAL := (@pa_val _ scene_listing PI).
#[local] Notation SIGMA := (@pa_sigma _ scene_listing PI).
#[local] Notation BASE := (@pa_val _ scene_listing PI A_TEXT).
(* The caller's memory after a run: the run wrote only its windows (the stack below sp, the out struct). *)
Local Ltac pzN_kp :=
lazymatch goal with
| HFr : frame_of ?Ef ?rsf (mrestrict _ ?mA) (mrestrict _ ?mB), HF : frame_of _ _ (ms_mem _) (ms_mem _), HG : mem_grows _ _,
  KP : acall_kept _ ?B ?lyc ?Sc ?W ?memc _ _ ?slo ?sp (fun a => ?o <= a < ?o + 36),
  HAR : AR _ ?B ?lyc ?Sc ?W ?memc ?mdc,
  Hfrs2 : frames ?S2 = (1, ?fpos) :: frames ?Sc,
  HARc : AR _ ?B ?lyc ?S2 ?W _ _,
  Eab : ablocks ?B ?lyc ?S2 = ablocks ?B ?lyc ?Sc,
  EF : ?F = frame_addr ?lyc 1 ?fpos, EFL : ?FL = flag_addr ?lyc 1 ?fpos,
  FFL : frame_flag_lawP _ ?B, LAWS : AR_laws _ ?B,
  Hoin : In (?co, ?po) (frames ?Sc), Holo : frame_addr ?lyc ?co ?po <= ?o,
  Hohi : ?o + 36 <= frame_addr ?lyc ?co ?po + _,
  B33 : bv_unsigned (ew _ 33) = ?sp1 |- _ =>
  let Hw := fresh "Hw" in let KP' := fresh "KP" in
  assert (Hw : forall b wlo whi a, In (b, wlo, whi) (windows rsf) -> base_val Ef b + wlo <= a < base_val Ef b + whi ->
  (fun a => (sp1 <= a < sp) \/ (o <= a < o + 36) \/ pz_nf F FL a) a) by pzN_win;
  pose proof (pz_kept_own B LAWS lyc Sc S2 W memc mdc _ _ mA mB slo sp o fpos F FL
  (fun a => (sp1 <= a < sp) \/ (o <= a < o + 36) \/ pz_nf F FL a) co po HAR HARc Hfrs2 Eab EF EFL FFL
  ltac:(lia) ltac:(lia) Hoin Holo Hohi ltac:(intros a [Ha|[Ha|Ha]]; [left; lia | right; left; exact Ha | right; right; exact Ha]) KP
  (kept_of_frame _ _ _ _ _ _ HFr Hw) (fun a Ha => apresent_grows _ _ _ a HG Ha)) as KP';
  clear KP Hw HF HFr HG; rename KP' into KP
end.
(* One run to the next branch or to cut J, and the caller's memory after it. *)
Local Ltac pzN_run :=
lazymatch goal with
| RUNTO : context [sym_run_toN_pi_tok _ _ _ _ _ _ _ _ _], HS : st_ok_pi _ _ _ _ _,
  HJ2 : ajournal _ _ _ _ _ _ _ _ _ _ ((1, ?fpos) :: _) _ _ _ _ _ _, SHOK : sh_ok _ _ _ _ _,
  AG : forall n0, (n0 < 33)%nat -> _, EF : ?F = frame_addr _ 1 ?fpos |- _ =>
  paj_run_to_tok RUNTO HS HJ2 SHOK PZspan AF_JOIN; [ awrFL_with ltac:(idtac; pz_awr_hd) AG fpos F I | pzN_kp ]
end.
(* The 36 bytes of the out struct are zero: region 12 still holds the zero chunk of cut M. *)
Local Ltac pzN_zero HZ :=
lazymatch goal with
| HS : st_ok_pi _ _ ?Ex ?ssx (restrict (w_H ?W) ?msv),
  KP : acall_kept _ _ _ _ _ _ _ _ _ _ (fun a => ?o <= a < ?o + 36) |- _ =>
  let rs := eval vm_compute in (ss_mem ssx) in
  let ix := idx_of_base rs 12%nat in let ix := eval vm_compute in ix in
  let r := eval vm_compute in (nth ix rs got_regionP) in
  let R12 := fresh "R12" in
  pose proof (st_ok_pi_region_nth Ex ssx (restrict (w_H W) msv) ix r HS ltac:(vm_compute; reflexivity)) as R12;
  cbn [ms_mem restrict] in R12;
  assert (HZ : forall j, (j < 36)%nat -> aview SEGS (w_H W) (ms_mem msv) (o + Z.of_nat j) = Some (bv_unsigned cp_z));
  [ let j := fresh "j" in let Hj := fresh "Hj" in let Hb := fresh "Hb" in let Hv := fresh "Hv" in
    intros j Hj;
    assert (Hb : pz_chunk_at Ex (base_val Ex (Some 12%nat)) [YP09.mkChunk 0 (CZero 36)] (Z.of_nat j) = Some (Z_to_bv 8 0))
    by (cbn [pz_chunk_at YP09.c_off YP09.c_len YP09.cv_len YP09.c_val];
        replace ((0 <=? Z.of_nat j) && (Z.of_nat j <? 0 + 36)) with true
        by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia);
        reflexivity);
    pose proof (pz_region_byte Ex (w_H W) (ms_mem msv) _ (Z.of_nat j) _ R12 Hb) as Hv;
    revert Hv; cbn [YP09.r_base base_val]; pz_bases; intros Hv; exact Hv
  | clear R12 ]
end.
(* The frame (516) and its shadow (529) become writable again (cut J's windows). *)
Local Ltac pzN_rw :=
lazymatch goal with
| HS : st_ok_pi _ _ ?Ex ?ssx ?msx, E529 : ew ?Ex 529 = _, HJ2 : ajournal _ _ _ _ _ _ _ _ _ _ ((1, _) :: _) _ _ _ _ _ _,
  HFSp : forall m md', AR _ _ _ _ _ m md' -> forall a, _ <= a < _ + 16 -> apresent _ m a |- _ =>
  let rs := eval vm_compute in (ss_mem ssx) in
  let ix := idx_of_base rs 529%nat in let ix := eval vm_compute in ix in
  let r := eval vm_compute in (nth ix rs got_regionP) in
  let HS' := fresh "HS" in
  pose proof (ast_ok_pi_set_region Ex ssx msx ix r (set_window r 0 16) HS ltac:(vm_compute; reflexivity) eq_refl ltac:(vm_compute; reflexivity)
  (region_ok_rewindow _ Ex _ r 0 16 (st_ok_pi_region_nth Ex ssx msx ix r HS ltac:(vm_compute; reflexivity))
  ltac:(cbn [YP09.r_base base_val ms_mem restrict mkst]; rewrite E529, unsigned_lit_small by (unfold SB; lia);
  let o0 := fresh "o0" in let Ho0 := fresh "Ho0" in
  intros o0 Ho0; apply (apresent_writable _); apply (HFSp _ _ (proj1 HJ2)); lia))) as HS';
  clear HS; rename HS' into HS; pz_norm HS
end;
lazymatch goal with
| HS : st_ok_pi _ _ ?Ex ?ssx ?msx, RF : ew ?Ex 516 = _, HJ2 : ajournal _ _ _ _ _ _ _ _ _ _ ((1, _) :: _) _ _ _ _ _ _,
  HFp : forall m md', AR _ _ _ _ _ m md' -> forall a, _ <= a < _ + 128 -> apresent _ m a |- _ =>
  let rs := eval vm_compute in (ss_mem ssx) in
  let ix := idx_of_base rs 516%nat in let ix := eval vm_compute in ix in
  let r := eval vm_compute in (nth ix rs got_regionP) in
  let HS' := fresh "HS" in
  pose proof (ast_ok_pi_set_region Ex ssx msx ix r (set_window r 0 128) HS ltac:(vm_compute; reflexivity) eq_refl ltac:(vm_compute; reflexivity)
  (region_ok_rewindow _ Ex _ r 0 128 (st_ok_pi_region_nth Ex ssx msx ix r HS ltac:(vm_compute; reflexivity))
  ltac:(cbn [YP09.r_base base_val ms_mem restrict mkst]; rewrite RF, unsigned_lit_small by lia;
  let o0 := fresh "o0" in let Ho0 := fresh "Ho0" in
  intros o0 Ho0; apply (apresent_writable _); apply (HFp _ _ (proj1 HJ2)); lia))) as HS';
  clear HS; rename HS' into HS; pz_norm HS
end.
(* At cut J (0x84448) with a0 = 0: the state is joined to ss_cutJ and the cut J hypothesis applies. *)
Local Ltac pzN_join :=
let HZ := fresh "HZ" in let R0 := fresh "R0" in let E700 := fresh "E700" in
pzN_zero HZ; pzN_rw;
lazymatch goal with HS : st_ok_pi _ _ _ _ _ |- _ =>
  prreg HS (10%bv : bv 5) R0;
  ra_join HS ss_cutJ 700%nat pz_deadJ ltac:(idtac);
  ra_join_val HS 700%nat 0%nat R0 E700;
  lazymatch goal with AGX : forall n0, (n0 < 512)%nat -> _ |- _ => pz_rebase HS AGX end
end;
lazymatch goal with
| HS : st_ok_pi _ _ ?Ev _ (restrict _ ?msv), Hh : cp_hdr ?n ?fr = false,
  HJc : forall (E : env) (ms : machine_state) (md : Model), _ -> st_ok_pi _ _ E ss_cutJ _ -> _,
  AGX : forall n0, (n0 < 512)%nat -> ew ?Ev n0 = _, RF : ew ?Ev 516 = _, E528 : ew ?Ev 528 = _, E529 : ew ?Ev 529 = _,
  HJ2 : ajournal _ _ _ _ _ _ _ _ _ _ ((1, _) :: _) _ _ _ (ms_mem ?msv) _ _,
  KP : acall_kept _ _ _ _ _ _ _ (ms_mem ?msv) _ _ _ |- _ =>
  apply (HJc Ev msv);
  [ split; [assumption|]; split; [exact AGX|]; split; [exact RF|]; split; [exact E528|]; split; [exact E529|];
    split; [exact HJ2 | exact KP]
  | exact HS
  | unfold ctrlparse; rewrite Hh; cbn [fst]; exact E700
  | let j := fresh "j" in let Hj := fresh "Hj" in
    intros j Hj; rewrite (ctrlparse_bytes_none n fr Hh), nth_repeat; exact (HZ j Hj) ]
end.
Lemma pz_segN : forall B G, pz_rt (SK := SK) B G -> forall c, pz_ok (SK := SK) B c -> pz_cutJ_spec (SK := SK) B c ->
pz_cutM_case (SK := SK) B c (cp_hdr (cx_n c) (cx_fr c) = false).
Proof.
intros B G RT c Hok HJc E ms md Hcur HS SHOK Hh.
pz_open c Hok. pz_open_rt RT. pz_open_cur Hcur. pz_std.
pose proof (paj_run_to (SK := SK) B LAWS) as RUNTO. pose proof (paj_run (SK := SK) B LAWS) as RUN.
pose proof (paj_branch (PI := PI)) as BR.
lazymatch type of AGX with forall n0, _ -> ew _ n0 = ew ?E0 n0 =>
assert (AG : forall n0, (n0 < 33)%nat -> ew E n0 = ew E0 n0) by (intros; apply AGX; lia) end.
assert (HFp : forall m md', AR SEGS B lyc S2 W m md' -> forall a, F <= a < F + 128 -> apresent (w_H W) m a).
{ intros m md' HA a Ha. destruct (al_frames _ _ LAWS _ _ _ _ _ 1 fpos HA Hfin2) as (_ & _ & Hp & _).
rewrite <- EF in Hp. change (fs_frame_bytes 1) with 128 in Hp. exact (proj1 (Hp a Ha)). }
assert (HFSp : forall m md', AR SEGS B lyc S2 W m md' -> forall a, SB + F / 8 <= a < SB + F / 8 + 16 -> apresent (w_H W) m a).
{ intros m md' HA a Ha. destruct (al_frames _ _ LAWS _ _ _ _ _ 1 fpos HA Hfin2) as (_ & _ & _ & Hp).
rewrite <- EF in Hp. unfold shadow_addr in Hp. change (fs_frame_bytes 1 / 8) with 16 in Hp.
replace a with (SHADOW_OFF + F / 8 + (a - (SB + F / 8))) by (unfold SHADOW_OFF, SB; lia).
assert (Hi : 0 <= a - (SB + F / 8) < 16) by (unfold SB in *; lia).
apply (proj1 (Hp (a - (SB + F / 8)) Hi)). }
(* 1. 0x84168 li a0,50; 0x8416c bltu s6,a0 -> 0x84440: len < 50. *)
pzN_run.
psrr_branch_tok RUN BR HS SHOK PZspan.
{ (* len < 50: 0x84440 andi a0,s3,3 (= 0), G14 not taken, to cut J. *)
clear Hc. pzN_run. pzN_join. }
rename Hc into Hc1.
(* 2. G01 @0x84170, G02 @0x84178 (decided), the shadow check of frame[12] (0x8418c bnez -> 0x84828),
   0x84198 bne frame[12],0x88 -> 0x84440. *)
pzN_run.
psrr_branch_tok RUN BR HS SHOK PZspan.
{ (* frame[12] <> 0x88: 0x84440, G14 not taken, to cut J. *)
clear Hc. pzN_run. pzN_join. }
rename Hc into Hc2.
(* 3. G03 @0x841a0 (decided), the shadow check of frame[13] (0x841b4 bnez -> 0x84834),
   0x841c0 bne frame[13],0x19 -> 0x84440. *)
pzN_run.
psrr_branch_tok RUN BR HS SHOK PZspan.
{ (* frame[13] <> 0x19: 0x84440, G14 not taken, to cut J. *)
clear Hc. pzN_run. pzN_join. }
rename Hc into Hc3.
(* 4. The accepting path (to G04 @0x841c8 and the memcpy call at 0x841e4): len >= 50, frame[12] = 0x88, frame[13] = 0x19 is the
   header cp_hdr accepts (cp_hdr_spec), against the case hypothesis. *)
exfalso.
rewrite branch_ltu_U in Hc1. rewrite branch_ne_U in Hc2, Hc3.
assert (A11 : ew E 11 = Z_to_bv 64 n) by (rewrite AGX by lia; exact E11).
assert (A52 : ew E 52 = Z_to_bv 64 (cp_v fr 12)) by (rewrite AGX by lia; exact (EFB 12%nat ltac:(lia))).
assert (A53 : ew E 53 = Z_to_bv 64 (cp_v fr 13)) by (rewrite AGX by lia; exact (EFB 13%nat ltac:(lia))).
pose proof (cp_v_range fr 12) as R12. pose proof (cp_v_range fr 13) as R13.
rewrite (U_atom E 11 n A11 ltac:(lia)), U_lit in Hc1 by lia.
rewrite (U_atom E 52 _ A52 ltac:(lia)), U_lit in Hc2 by lia.
rewrite (U_atom E 53 _ A53 ltac:(lia)), U_lit in Hc3 by lia.
apply Z.ltb_ge in Hc1. apply negb_false_iff, Z.eqb_eq in Hc2. apply negb_false_iff, Z.eqb_eq in Hc3.
assert (Hacc : cp_hdr n fr = true) by (apply cp_hdr_spec; lia).
congruence.
Qed.
End d.
End b.
