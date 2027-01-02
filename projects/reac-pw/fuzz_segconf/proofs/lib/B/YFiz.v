(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFiz.v, with its module paths changed, names TfibSyms -> CmdBSyms and its addresses moved to plugin-hostd/fuzz_command's ASan build. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/plugin-hostd/fuzz_command/lib/A/AFiz.v (donor image sha256 c0661b96b5bd), with its module paths changed, names CmdBSyms -> SegBSyms and its addresses moved to reac-pw/fuzz_segconf's ASan build. *)
(* Modified by Theorem Labs, 2026-10: the image-B copy (fuzz_segconf.asan-ubsan, pin c3796c0b38f3, twin 80e82127e8ca) of lib/A/AFiz.v, derived mechanically (derive_y.py b7b132fb12a7; every changed numeral checked against alreloc.py a5c53bb2bed4 and against image B), with its module paths changed (lib/A to lib/B) and its addresses moved to reac-pw/fuzz_segconf's ASan+UBSan build. The comments are the A file's. *)
(* Modified by Theorem Labs, 2026-12: in the slow lemmas lia is YM05.v's lf_lia_fast, which tries without the equations
   of quotients and remainders first; the tactic off_by tries off_T, the lemma that mostly fits, first and with only the
   facts that it needs. *)
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK1a YK15 YK18 YK0s YO0d.

From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YP04 YP0g YP01 YP0i YP0j.

From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YN3v YI04.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YK04 YA0i.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YA0n YA0o YA0p YA0q.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG00 YG0a YG01 YG04 YG06 YG07 YG03.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0f.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YG0v.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YG0n YG0d YG0s YG0q.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YB1v YB1q YF0l YF0m YF0x YFl0.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YO0a.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B Require Import YB1w YE3d YFhy YFis YFiy.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.B.Rt Require Import RtDDefs.
From OSSVerify.Proofs.reac_pw.fuzz_segconf.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Ltac ceil := try (let H := fresh "CR" in let H2 := fresh "CR" in pose proof (proj1 (@YG0f.ASAN_CEIL_range _)) as H; pose proof H as H2; unfold YG0f.ASAN_CEIL in H2).
Local Set Warnings "-abstract-large-number".
Local Set Warnings "-notation-for-abbreviation".
Open Scope Z_scope.
Set Printing Depth 50. Set Printing Width 180.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Ltac zlia := first [ lia | ceil; unfold zone3, zone3cases, in_app, app_addr, in_band_rw, TFIB_IMG_LO, TFIB_IMG_END, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd, kHighMemBeg, ASAN_CEIL in *; lia ].
Ltac zcanon_simp :=
repeat match goal with
| |- context [zcanon ?x] =>
lazymatch x with
| context [zcanon _] => fail
| context [Z.shiftl _ _] => fail | context [Z.shiftr _ _] => fail | context [Z.land _ _] => fail
| context [Z.lor _ _] => fail | context [Z.lxor _ _] => fail
| _ => rewrite (zcanon_id x) by (unfold M64; lia)
end
end.
Ltac is_zlit a := lazymatch a with Z0 => idtac | Zpos _ => idtac | Zneg _ => idtac end.
Ltac land_lits :=
repeat match goal with
| |- context [Z.land ?a ?b] => is_zlit a; is_zlit b; let c := eval vm_compute in (Z.land a b) in change (Z.land a b) with c
end.
Ltac numconst := ceil; unfold zone3, kHighMemBeg, kHighMemEnd, ASAN_CEIL, kThreadObjSize, kSpaceSize, kPrimResvSize, kNodesBlockSize, kStoreBlockSize,
t_cache, t_unwinding, t_stats, MALLOC_IN_STK, IFRAME, TFIB_IMG_END, TFIB_IMG_LO, kLowShadowBeg, UNW_STK, BST_SIZE, DEP_STK in *.
Ltac pin_zev :=
lazymatch goal with |- U _ _ = U _ (sr_get ?sr ?r) => let t := eval vm_compute in (sr_get sr r) in change (sr_get sr r) with t end;
apply U_eq_by_zev; [reflexivity | reflexivity |]; cbn [zev zalu_raw zmd_raw]; unfold rho_of.
Ltac memv HS i j :=
lazymatch goal with |- val_mem _ _ ?a ?n ?v =>
let nn := lazymatch n with 1%nat => constr:(1%N) | 2%nat => constr:(2%N) | 4%nat => constr:(4%N) | _ => constr:(8%N) end in
lazymatch type of HS with st_ok _ ?E ?ss (restrict ?H ?ms) =>
eapply (chunk_val_at H E ss ms i j _ _ nn _ v a HS);
[ reflexivity | reflexivity | cbn [base_val YP09.r_base]
| | lazymatch goal with |- _ <= _ < ?p => let q := eval vm_compute in p in change p with q end
| cbn; lia ]
end
end.
Ltac forget_regs HS k clob :=
lazymatch type of HS with st_ok _ ?E ?ss (restrict ?H ?ms) =>
let ss' := eval vm_compute in (ss_after_stretch ss (ss_mem ss) k clob (ss_pc ss)) in
let HS2 := fresh "HSf" in
pose proof (st_ok_forget2 k E ss ss' H ms clob HS eq_refl
ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
eq_refl eq_refl ltac:(vm_compute; reflexivity)) as HS2; clear HS; rename HS2 into HS
end.
Section e.
Variables (W : world tfibsegs) (ly : alayout).
Variables (regs0 : bvmap 5 word) (mem0 : word -> option byte) (md0 : Model) (n : Z) (ch : list Z).
Variables (cl cnt v csz j0 jb j1 j2 j3 j4 : Z).
Variable kz : Z.
Let sp0 : Z := bv_unsigned (getr regs0 2).
Let pT : Z := bv_unsigned (getr regs0 11).
Let T : Z := ly_T ly.
Let SB : Z := ly_space ly.
Local Abbreviation RZ := (@YFis.RZ kz).
Local Abbreviation R8v := (@YFis.R8v n).
Local Abbreviation N8D := (@YFis.N8D n).
Local Abbreviation Pv := (@YFis.Pv ly cl).
Local Abbreviation PVv := (@YFis.PVv ly cl cnt).
Local Abbreviation Kv := (@YFis.Kv ly cl v).
Local Abbreviation SHBv := (@YFis.SHBv).
Local Abbreviation SKv := (@YFis.SKv ly cl v).
Local Abbreviation SSLOTv := (@YFis.SSLOTv ly cl).
Local Abbreviation PBv := (@YFis.PBv ly n cl v kz).
Local Abbreviation Uv := (@YFis.Uv ly cl v kz).
Local Abbreviation SUv := (@YFis.SUv ly cl v kz).
Local Abbreviation FILv := (@YFis.FILv n).
Local Abbreviation NDv := (@YFis.NDv n kz).
Local Abbreviation tr := (@YFis.tr ch).
Local Abbreviation XW := (@YFis.XW ly n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation E0 := (@YFis.E0 ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaT := (@YFis.EaT ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaC := (@YFis.EaC ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaSB := (@YFis.EaSB ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaTOP := (@YFis.EaTOP ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation Er := (@YFis.Er ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation E2 := (@YFis.E2 ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation E1 := (@YFis.E1 ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation E8 := (@YFis.E8 ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation E10 := (@YFis.E10 ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation E4 := (@YFis.E4 ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaP := (@YFis.EaP ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaK := (@YFis.EaK ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaSK := (@YFis.EaSK ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaSSLOT := (@YFis.EaSSLOT ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaPB := (@YFis.EaPB ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaPV := (@YFis.EaPV ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaKL := (@YFis.EaKL ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaRZ := (@YFis.EaRZ ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaU := (@YFis.EaU ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaSU := (@YFis.EaSU ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaFIL := (@YFis.EaFIL ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation EaND := (@YFis.EaND ly regs0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation WINT := (@YFis.WINT ly cl).
Local Abbreviation PBW := (@YFis.PBW ly n cl v kz).
Local Abbreviation WIN := (@YFis.WIN ly regs0 n cl v kz).
Local Abbreviation win_in_WIN := (@YFis.win_in_WIN ly regs0 n cl v kz).
Hypotheses (Hcl : 1 <= cl <= 31) (Hv : 0 <= v /\ 16 * v + 2 ^ 16 <= 2 ^ 32) (Hcnt : 1 <= cnt <= 16) (Hjb : 0 <= jb <= 255).
Hypothesis Hv2 : v mod 2 = 0.
Hypothesis LY : layout_ok ly.
Hypothesis IMG : img_cover ly.
Hypothesis Hn : getr regs0 10 = w64 n.
Hypothesis Htp : getr regs0 4 = w64 TFIB_TP.
Hypothesis Hra : YK0s.ret_ok (getr regs0 1).
Hypothesis Hra4096 : 4096 <= bv_unsigned (getr regs0 1).
Hypothesis Hsp : ly_stk_lo ly + MALLOC_IN_STK <= sp0 /\ sp0 - IFRAME <= pT /\ sp0 <= ly_stk_hi ly /\ sp0 mod 16 = 0.
(* the caller's trace object at p = a1 (RtDDefs.v amalloc_inner_realizes) *)
Hypothesis Hch : (1 <= length ch <= 30)%nat /\ pT mod 8 = 0 /\ pT + 16 + 8 * 30 <= ly_stk_hi ly /\ astrace_at tfibsegs W mem0 pT ch.
Local Abbreviation HCdisj := (@YFis.HCdisj _ W ly regs0 mem0 ch v Hv LY Hch).
Local Abbreviation DZONE := (@YFis.DZONE ly).
Variable DPOST : Z -> (word -> option byte) -> Prop.
Local Abbreviation HC_NB := (@YFis.HC_NB _ ly LY).
Hypothesis HKpres : forall a, Kv <= a < Kv + RZ + R8v -> apresent (w_H W) mem0 a.
Hypothesis HSKpres : forall a, SKv <= a < SKv + (RZ + R8v) / 8 -> apresent (w_H W) mem0 a.
Hypothesis HPB250 : n mod 8 <> 0 -> val_mem tfibsegs (mrestrict (w_H W) mem0) PBv 1 250.
Local Abbreviation HCX := (@YFis.HCX _ ly LY).
Local Abbreviation tr_length := (@YFis.tr_length W ly regs0 mem0 ch Hch).
Local Abbreviation trace_obj := (@YFis.trace_obj W ly regs0 mem0 n ch v kz Hch DPOST).
Local Abbreviation Kv_range := (@YFis.Kv_range W ly regs0 mem0 n ch cl v kz Hcl Hv Hv2 Hch DPOST).
Local Abbreviation high_facts := (@YFis.high_facts _ W ly regs0 mem0 n ch v kz Hv LY IMG Hch DPOST).
Local Abbreviation blocks_facts := (@YFis.blocks_facts _ ly LY IMG).
Local Abbreviation off_T := (@YFis.off_T _ W ly regs0 mem0 n ch v kz Hv LY IMG Hch DPOST).
Local Abbreviation off_C := (@YFis.off_C _ W ly regs0 mem0 n ch v kz Hv LY IMG Hch DPOST).
Local Abbreviation off_NB := (@YFis.off_NB _ ly LY IMG).
Local Abbreviation off_SB := (@YFis.off_SB _ ly LY IMG).
Ltac off_by tac :=
first [ apply off_T; match goal with H : _ <= _ < _, D : _ /\ _ + 2 ^ 16 <= _ /\ _ mod 16 = 0 /\ _ |- _ => clear - D H
end; unfold kThreadObjSize; lia
| apply off_img_high; tac
| apply off_T; unfold kThreadObjSize; tac
| apply off_C; tac
| apply off_NB; unfold kNodesBlockSize; tac
| apply off_SB; unfold kStoreBlockSize; tac
| unfold off_img; unfold TFIB_IMG_LO; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; tac ].
Hypothesis Hkz : 1 <= kz <= 6.
Hypothesis Nrange : rz_lo kz <= n <= rz_hi kz.
Local Abbreviation kz_cases := (@YFis.kz_cases kz Hkz).
Local Abbreviation RZ_facts := (@YFis.RZ_facts n kz Hkz Nrange).
Local Abbreviation RZ_num := (@YFis.RZ_num n kz Hkz Nrange).
Ltac numconst ::= (ceil; unfold zone3, kHighMemBeg, kHighMemEnd, ASAN_CEIL, kThreadObjSize, kSpaceSize, kPrimResvSize, kNodesBlockSize, kStoreBlockSize,
t_cache, t_unwinding, t_stats, MALLOC_IN_STK, IFRAME, TFIB_IMG_END, TFIB_IMG_LO, kLowShadowBeg, UNW_STK, BST_SIZE, DEP_STK in * ); try pose proof RZ_num as RZN.
Local Abbreviation derived_ranges := (@YFis.derived_ranges _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hch DPOST Hkz Nrange).
Hypothesis Hcl_def : cl = class_id (R8v + RZ).
Local Abbreviation NDv_facts := (@YFis.NDv_facts W ly regs0 mem0 n ch v kz Hch DPOST Hkz Nrange).
Local Abbreviation CL_hi_E := (@YFis.CL_hi_E W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hch DPOST Hkz Nrange Hcl_def).
Local Abbreviation CL_lo_E := (@YFis.CL_lo_E W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hch DPOST Hkz Nrange Hcl_def).
Local Abbreviation WIN1 := (@YFis.WIN1 ly regs0 n cl v kz).
Local Abbreviation WIN1_WIN := (@YFis.WIN1_WIN W ly regs0 mem0 n ch cl v kz Hch DPOST).
Local Abbreviation WIN_odd := (@YFis.WIN_odd W ly regs0 mem0 n ch cl cnt v jb kz Hcl Hv Hcnt Hjb Hsp Hch DPOST Hkz Nrange).
Local Abbreviation WIN1_odd := (@YFis.WIN1_odd W ly regs0 mem0 n ch cl cnt v jb kz Hcl Hv Hcnt Hjb Hsp Hch DPOST Hkz Nrange).
Local Abbreviation WSKEL := (@YFis.WSKEL).
Local Abbreviation WSKEL1 := (@YFis.WSKEL1).
Local Abbreviation win_sub := (@YFis.win_sub).
Local Abbreviation win_sub_sound := (@YFis.win_sub_sound W ly regs0 mem0 n ch v kz Hv Hch DPOST).
Local Abbreviation WSKEL_WIN := (@YFis.WSKEL_WIN _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hcl Hv Hcnt Hv2 LY IMG Hch DPOST Hkz Nrange).
Local Abbreviation WSKEL1_WIN1 := (@YFis.WSKEL1_WIN1 _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hcl Hv Hcnt Hv2 LY IMG Hch DPOST Hkz Nrange).
Local Abbreviation windows_WIN := (@YFis.windows_WIN _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hcl Hv Hcnt Hv2 LY IMG Hch DPOST Hkz Nrange).
Local Abbreviation windows_WIN1 := (@YFis.windows_WIN1 _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hcl Hv Hcnt Hv2 LY IMG Hch DPOST Hkz Nrange).
Local Abbreviation frame_WIN1 := (@YFis.frame_WIN1 _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hcl Hv Hcnt Hv2 LY IMG Hch DPOST Hkz Nrange).
Local Abbreviation WIN_not_high := (@YFis.WIN_not_high _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Variables (mat0 : list word).
Let H0 := w_H W.
Variables (regsI : bvmap 5 word).
(* the run starts with regsI: regs0 with sp = sp0 - IFRAME *)
Hypotheses (RIo : forall r : bv 5, r <> 2%bv -> getr regsI r = getr regs0 r) (RI2 : getr regsI 2 = w64 (sp0 - IFRAME)).
Let cfg0 : config := mkCfg (mkst regsI (w64 PC_asan_malloc) mem0 (seg_rom tfibsegs)) (with_vm_backing (m_vm_lazy md0) mat0 md0).
Hypothesis SEED : st_ok tfibsegs E0 SS0 (restrict (w_H W) (mkst regsI (w64 PC_asan_malloc) mem0 (seg_rom tfibsegs))).
Local Abbreviation all_disjoint_of_forall := (@YFis.all_disjoint_of_forall).
Local Abbreviation kept_of_frame := (@YFis.kept_of_frame W ly regs0 mem0 n ch v kz Hch DPOST).
Local Abbreviation SKEL_TAIL := (@YFis.SKEL_TAIL).
Local Abbreviation stack_ivs := (@YFis.stack_ivs _ W ly regs0 mem0 n ch v kz Hv LY Hsp Hch DPOST).
Local Abbreviation stack_ivs2 := (@YFis.stack_ivs2 _ W ly regs0 mem0 n ch v kz Hv LY Hsp Hch DPOST).
Local Abbreviation DZONE_disj := (@YFis.DZONE_disj _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Local Abbreviation RFACTS := (@YFis.RFACTS ly regs0 n cl v kz).
Local Abbreviation zone_lit := (@YFis.zone_lit _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Local Abbreviation zone_T := (@YFis.zone_T _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Local Abbreviation zone_C := (@YFis.zone_C _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Local Abbreviation zone_K := (@YFis.zone_K _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Local Abbreviation zone_SH := (@YFis.zone_SH _ W ly regs0 mem0 n ch cl cnt v kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Local Abbreviation tail_ext_ok := (@YFis.tail_ext_ok _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hcl Hv Hcnt Hv2 LY IMG Hsp Hch DPOST Hkz Nrange).
Local Abbreviation at_ST := (@YFis.at_ST _ W ly regs0 mem0 md0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz).
Local Abbreviation at_ST2 := (@YFis.at_ST2 _ W ly regs0 mem0 md0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz DPOST).
Local Abbreviation at_S2 := (@YFis.at_S2 _ W ly regs0 mem0 md0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz DPOST).
Local Abbreviation at_RET := (@YFis.at_RET _ W ly regs0 mem0 md0 n cl cnt v jb kz DPOST).
Ltac frame_acc HE :=
match goal with
| MEQ : (forall x : word, ~ WIN1 ?odd (bv_unsigned x) -> ?m1 x = ?mb x), HFx : frame_of ?E ?rs ?m1 ?m2 |- _ =>
let MEQ' := fresh "MEQ" in
assert (MEQ' : forall x : word, ~ WIN1 odd (bv_unsigned x) -> m2 x = mb x)
by (intros x Hx; transitivity (m1 x); [exact (frame_WIN1 odd E rs m1 m2 HE ltac:(vm_compute; reflexivity) HFx x Hx) | exact (MEQ x Hx)]);
clear MEQ HFx; rename MEQ' into MEQ
end.
Local Abbreviation memset_stretch := (@YFis.memset_stretch _ W ly regs0 mem0 n ch cl cnt v jb kz Hcl Hv Hcnt Hjb Hsp Hch DPOST Hkz Nrange).
Variables (B : asyms) (S : astate) (l : list Z) (off : Z).
Hypothesis TS : SegBSyms B.
Hypothesis HTSD : ly_tsd ly = TFIB_TSD.
Hypothesis HARm : ARm B ly S (aview tfibsegs (w_H W) mem0).
Hypothesis Hgp : getr regs0 3 = w64 (as_gp B).
Hypothesis Hpres0 : forall a, sp0 - MALLOC_IN_STK <= a < sp0 - IFRAME -> apresent (w_H W) mem0 a.
Hypothesis Hinited : st_cache_inited S = true.
Hypothesis Hcache : pc_chunks (cache S cl) = l ++ [off].
Hypothesis Hcl_class : cl = chunk_class n.
Hypothesis Hcnt_def : cnt = Z.of_nat (length (l ++ [off])).
Hypothesis Hoff_def : off = 16 * v.
Hypothesis Hcsz_def : csz = class_size cl.
Hypothesis Hj0 : val_mem tfibsegs (mrestrict (w_H W) mem0) (T + 2784) 8 j0.
Hypothesis Hj1 : val_mem tfibsegs (mrestrict (w_H W) mem0) (T + 2800) 8 j1.
Hypothesis Hj2 : val_mem tfibsegs (mrestrict (w_H W) mem0) (T + 2808) 8 j2.
Hypothesis Hj3 : val_mem tfibsegs (mrestrict (w_H W) mem0) (T + 2816) 8 j3.
Hypothesis Hj4 : val_mem tfibsegs (mrestrict (w_H W) mem0) SSLOTv 8 j4.
Hypothesis Hjb_def : val_mem tfibsegs (mrestrict (w_H W) mem0) (Kv + RZ - 15) 1 jb.
Hypothesis HQT : qmeter S.
Local Abbreviation casek_sizes := (@YFis.casek_sizes n kz Hkz Nrange).
Local Abbreviation Kv_is_sptr := (@YFis.Kv_is_sptr ly cl v Hcl B off Hoff_def).
Local Abbreviation cl_range := (@YFiy.cl_range W ly regs0 mem0 n ch cl v kz Hch DPOST Hkz Nrange l off Hcl_class).
Local Abbreviation cls_geom := (@YFiy.cls_geom W ly regs0 mem0 n ch cl v kz Hch DPOST Hkz Nrange l off Hcl_class).
Local Abbreviation cls_wf := (@YFiy.cls_wf _ W ly regs0 mem0 n ch cl v kz Hch DPOST Hkz Nrange B S l off HARm Hcl_class).
Local Abbreviation off_facts := (@YFiy.off_facts _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation Kv_base := (@YFiy.Kv_base W ly regs0 mem0 n ch cl v kz Hch DPOST Hkz Nrange l off Hcl_class Hoff_def).
Local Abbreviation Kv_geom := (@YFiy.Kv_geom _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation Hcl' := (@YFiy.Hcl' ly regs0 mem0 n cl v kz DPOST Hkz Nrange l off Hcl_class).
Local Abbreviation Hcnt' := (@YFiy.Hcnt' _ W ly regs0 mem0 n cl cnt v kz Hv2 Hsp DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation Hv' := (@YFiy.Hv' _ W ly regs0 mem0 n cl cnt v kz Hv2 DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation cached_vs_chunk := (@YFiy.cached_vs_chunk _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation find_chunk_at_none := (@YFiy.find_chunk_at_none _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation shadow250 := (@YFiy.shadow250 _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation shadow_present := (@YFiy.shadow_present _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY IMG Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation vis_present := (@YFiy.vis_present _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation KPRES := (@YFiy.KPRES _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation SKPRES := (@YFiy.SKPRES _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY IMG Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation PB250 := (@YFiy.PB250 _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY IMG Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation in_thread_junk := (@YFiy.in_thread_junk _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation junk_word := (@YFiy.junk_word _ W ly regs0 mem0 n ch cl cnt v kz Hv2 LY IMG Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation junk_byte := (@YFiy.junk_byte _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation junk_values := (@YFiy.junk_values _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY IMG Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation cell_sym := (@YFiy.cell_sym _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off TS HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation cell_lit := (@YFiy.cell_lit _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off TS HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation cell_state := (@YFiy.cell_state _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation In_acells_cache := (@YFiy.In_acells_cache _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation In_combine_seq_last := (@YFiy.In_combine_seq_last _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation cache_vals := (@YFiy.cache_vals _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation unwinding_val := (@YFiy.unwinding_val _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation sk_val := (@YFiy.sk_val _ W ly regs0 mem0 n ch cl cnt v csz kz Hv2 LY IMG Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def Hcsz_def).
Local Abbreviation val_mem_mod8 := (@YFiy.val_mem_mod8 _ W ly regs0 mem0 n ch cl cnt v kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation chunk_lit := (@YFiy.chunk_lit _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation chunk_lit_at := (@YFiy.chunk_lit_at _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Abbreviation chunk_atom := (@YFiy.chunk_atom _ W ly regs0 mem0 n ch cl cnt v csz j0 jb j1 j2 j3 j4 kz Hv2 Hsp Hch DPOST Hkz Nrange B S l off HARm Hinited Hcache Hcl_class Hcnt_def Hoff_def).
Local Ltac addr_tac :=
cbn [base_val YP09.r_base YP09.r_wlo YP09.r_whi];
rewrite ?EaT, ?EaC, ?EaTOP, ?EaSB, ?E2; ceil; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, w64, ly_bot, kStackSpan, t_unwinding, t_cache, t_stats, TFIB_IMG_END, UNW_STK, BST_SIZE, MALLOC_IN_STK, IFRAME, kHighMemBeg, kHighMemEnd, ASAN_CEIL in *;
rewrite ?unsigned_lit_small by zlia; zlia.
Local Ltac denot_tac :=
cbn [sv_denot]; rewrite ?EaT, ?EaC, ?EaTOP, ?EaSB, ?E2; unfold w64, ly_bot, kStackSpan in *;
first [ rewrite Z.add_0_r, Z_to_bv_bv_unsigned; reflexivity
| rewrite Zbv_add_unsigned; f_equal; zlia
| rewrite unsigned_lit_small by zlia; f_equal; zlia
| reflexivity ].
Let m0 := mrestrict (w_H W) mem0.
Local Ltac reg_intro := unfold region_ok; cbn [YP09.r_base YP09.r_lo YP09.r_hi YP09.r_wlo YP09.r_whi YP09.r_chunks base_val].
Local Ltac lit_region :=
reg_intro; split; [zlia|]; split; [zlia|]; split; [intros o Ho; zlia|];
repeat (apply Forall_cons; [apply chunk_lit; [apply cell_lit; vm_compute; reflexivity | cbn; zlia | cbn; zlia] |]); apply Forall_nil.
(* to the end of this section: YM05.v's lia that tries without the equations of quotients and remainders first *)
Local Ltac Lia.lia ::= YM05.lf_lia_fast.
Lemma REG0_ok : Forall (region_ok tfibsegs E0 m0) REG0.
Proof.
pose proof high_facts as (hf1 & hf2 & hf3 & hf4 & hf5 & hf6 & hf7 & hf8 & hf9). pose proof derived_ranges as DR. pose proof Kv_range as HKR.
pose proof (lo_top ly LY) as (T1 & T2 & T3 & T4 & T5 & T6 & T7). destruct Hsp as (S1 & S2 & S3 & S4).
pose proof cache_vals as (CV1 & CV2 & CV3). pose proof off_facts as (O1 & O2 & O3 & O4 & O5 & NI & C1 & C2 & PM). pose proof cls_geom as (K1 & K2 & K3 & K4 & K5 & K6).
ceil; unfold zone3, TFIB_IMG_LO, kLowShadowBeg, kHighMemBeg, kHighMemEnd, ASAN_CEIL, kThreadObjSize, kSpaceSize, kPrimResvSize, t_cache, t_unwinding in hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, DR, HKR, T2, T4, T7.
unfold REG0, R_bst, R_scr1, R_nofr, lit1, lit4, lit8, lits8, atom8, CTZ_TABLE. cbn [map combine seq length Z.of_nat Pos.of_succ_nat Pos.succ fst snd Z.mul Z.add Pos.mul Pos.add].
unfold aSB, aSHB, aC, aT, aTOP, aJ0, aJ1, aJ2, aJ3, aJ4, aCNT, aCSZ, aV, aJB, aSK, aP, aPV, aK, aSSLOT.
pose proof (u64_range (getr regs0 11)) as U11. pose proof Hch as (_ & _ & Hpt & _). pose proof tr_length as LEN. pose proof trace_obj as (OB0 & OB8 & _).
(* the caller's trace object at p = a1 *)
apply Forall_cons.
{   reg_intro. rewrite (Er 11 11%bv eq_refl). unfold pT in *.
split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|].
apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
- eapply (chunk_ok_val tfibsegs E0 m0 _ 0 8 (SOff 11 16) (bv_unsigned (getr regs0 11) + 16));
[cbn [sv_denot]; rewrite (Er 11 11%bv eq_refl); reflexivity | zlia | cbn; zlia | eapply val_mem_addr; [exact OB0 | zlia]].
- eapply (chunk_ok_val tfibsegs E0 m0 _ 8 8 (SOff aLEN 0) (Z.of_nat (length tr)));
[cbn [sv_denot]; unfold aLEN; rewrite (eq_refl : ew E0 36 = w64 (Z.of_nat (length tr))); unfold w64; rewrite unsigned_lit_small by zlia; f_equal; zlia
| change (2 ^ (8 * Z.of_N 8)) with (2 ^ 64); zlia | cbn; zlia | eapply val_mem_addr; [exact OB8 | zlia]]. }
(* asan_malloc's scratch *)
apply Forall_cons.
{   reg_intro. rewrite E2. fold sp0. unfold MALLOC_IN_STK, IFRAME in *. split; [zlia|]. split; [zlia|]. split; [|apply Forall_nil].
intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END in *; zlia) | apply Hpres0; zlia]. }
(* the empty slot of the interceptor's frame *)
apply Forall_cons.
{   reg_intro. rewrite E2. fold sp0. unfold MALLOC_IN_STK, IFRAME in *. split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia | apply Forall_nil]. }
do 8 (apply Forall_cons; [lit_region|]).
apply Forall_cons. {   reg_intro. split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom 0 _ 8 34%nat 0 SB); [rewrite EaSB; unfold w64; f_equal; zlia | unfold SB; zlia | | unfold SB; cbn; zlia | cbn; zlia].
rewrite Z.add_0_l. replace 692600 with (aeval B ly (AInst o_space)) by (cbn; rewrite (ts_inst B TS); reflexivity).
replace SB with (aeval B ly (ASp 0)) by (cbn; unfold SB; zlia). apply cell_sym. vm_compute. reflexivity. }
do 14 (apply Forall_cons; [lit_region|]).
apply Forall_cons. {   reg_intro. split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom 0 _ 8 47%nat 0 SHBv); [reflexivity | unfold SHBv; zlia | | unfold SHBv; cbn; zlia | cbn; zlia].
rewrite Z.add_0_l. apply cell_lit. vm_compute. reflexivity. }
do 7 (apply Forall_cons; [lit_region|]).
apply Forall_cons. {   reg_intro. split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply chunk_lit; [| cbn; zlia | cbn; zlia]. pose proof (cell_lit 0x5df808 8 0 ltac:(vm_compute; reflexivity)) as H8.
intros k Hk. rewrite (H8 k ltac:(zlia)). rewrite !le_byte_zero. reflexivity. }
apply Forall_cons; [lit_region|].
apply Forall_cons. {   reg_intro. unfold TFIB_TP. split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply chunk_lit; [| unfold TFIB_TSD; cbn; zlia | cbn; zlia].
replace (6158328 - 88) with (aeval B ly (ATp (-88))) by (cbn; rewrite (ts_tp B TS); reflexivity).
replace TFIB_TSD with (aeval B ly (ATsd 0)) by (cbn; rewrite HTSD; unfold TFIB_TSD; zlia). apply cell_sym. vm_compute. reflexivity. }
apply Forall_cons. {   reg_intro. unfold TFIB_TSD. split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom 0 _ 8 33%nat 0 (ly_C ly)); [rewrite EaC; unfold w64; f_equal; zlia | zlia | | cbn; zlia | cbn; zlia].
rewrite Z.add_0_l. replace 6294432 with (aeval B ly (ATsd 0)) by (cbn; rewrite HTSD; reflexivity).
replace (ly_C ly) with (aeval B ly (AC 0)) by (cbn; zlia). apply cell_sym. vm_compute. reflexivity. }
apply Forall_cons. {   reg_intro. rewrite EaC. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]].
- apply chunk_lit_at; [| cbn; zlia | cbn; zlia]. replace (ly_C ly + 8) with (aeval B ly (AC 8)) by reflexivity. apply (cell_sym (AC 8) 4 (ANum 0)). vm_compute. reflexivity.
- apply (chunk_atom _ _ 8 32%nat 0 T); [rewrite EaT; unfold w64; f_equal; zlia | zlia | | cbn; zlia | cbn; zlia].
replace (ly_C ly + 152) with (aeval B ly (AC 152)) by reflexivity. replace T with (aeval B ly (AT 0)) by (cbn; unfold T; zlia).
apply cell_sym. vm_compute. reflexivity. }
apply Forall_cons. {   reg_intro. rewrite EaT. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|].
apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]]].
- apply (chunk_atom _ _ 8 33%nat 0 (ly_C ly)); [rewrite EaC; unfold w64; f_equal; zlia | zlia | | cbn; zlia | cbn; zlia].
replace (ly_T ly + 0) with (aeval B ly (AT 0)) by (cbn; zlia). replace (ly_C ly) with (aeval B ly (AC 0)) by (cbn; zlia). apply cell_sym. vm_compute. reflexivity.
- apply (chunk_atom _ _ 8 35%nat 0 (ly_top ly)); [rewrite EaTOP; unfold w64; f_equal; zlia | zlia | | cbn; zlia | cbn; zlia].
replace (ly_T ly + 8) with (aeval B ly (AT 8)) by (cbn; zlia). replace (ly_top ly) with (aeval B ly (ATop 0)) by (cbn; zlia). apply cell_sym. vm_compute. reflexivity.
- apply (chunk_atom _ _ 8 35%nat (- kStackSpan) (ly_top ly - kStackSpan)); [rewrite EaTOP; unfold w64; f_equal; zlia | unfold kStackSpan; zlia | | unfold kStackSpan; cbn; zlia | cbn; zlia].
replace (ly_T ly + 16) with (aeval B ly (AT 16)) by (cbn; zlia). replace (ly_top ly - kStackSpan) with (aeval B ly (ATop (- kStackSpan))) by (cbn; zlia).
apply cell_sym. vm_compute. reflexivity.
- apply chunk_lit_at; [| cbn; zlia | cbn; zlia]. replace (ly_T ly + 40) with (aeval B ly (AT 40)) by (cbn; zlia). apply (cell_sym (AT 40) 1 (ANum 0)). vm_compute. reflexivity. }
apply Forall_cons. {   reg_intro. rewrite EaT. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split.
{ intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |].
apply (vis_present (AT t_cache_stats) (t_stats - t_cache_stats)); [left; apply in_thread_junk; right; left; reflexivity | cbn; unfold t_cache_stats, t_stats, T in *; zlia | off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia)]. }
apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom _ _ 8 37%nat 0 (j0 mod 2 ^ 64)); [rewrite Z.sub_0_r; apply Z_to_bv64_eq_mod; rewrite Z.mod_mod by zlia; reflexivity
| pose proof (Z.mod_pos_bound j0 (2 ^ 64)); zlia | apply val_mem_mod8; exact Hj0 | cbn; pose proof (Z.mod_pos_bound j0 (2 ^ 64)); zlia | cbn; zlia]. }
apply Forall_cons. {   reg_intro. rewrite EaT. unfold w64. rewrite unsigned_lit_small by zlia. unfold t_unwinding.
split; [zlia|]. split; [zlia|]. split.
{ intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |]. replace (ly_T ly + o) with (ly_T ly + 3168) by zlia.
pose proof unwinding_val as U.
eapply mbyte_off_apresent; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |]. unfold T, t_unwinding in U. rewrite <- (Z.add_0_r (ly_T ly + 3168)). exact (U 0%nat ltac:(zlia)). }
apply Forall_cons; [|apply Forall_nil]. apply chunk_lit_at; [| cbn; zlia | cbn; zlia]. exact unwinding_val. }
apply Forall_cons. {   reg_intro. rewrite EaT. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split.
{ intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |].
apply (vis_present (AT t_stats) (t_unwinding - t_stats)); [left; apply in_thread_junk; right; right; left; reflexivity | cbn; unfold t_stats, t_unwinding, T in *; zlia | off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia)]. }
apply Forall_cons; [|apply Forall_cons; [|apply Forall_cons; [|apply Forall_nil]]].
- apply (chunk_atom _ _ 8 49%nat 0 (j1 mod 2 ^ 64)); [rewrite Z.sub_0_r; apply Z_to_bv64_eq_mod; rewrite Z.mod_mod by zlia; reflexivity
| pose proof (Z.mod_pos_bound j1 (2 ^ 64)); zlia | apply val_mem_mod8; exact Hj1 | cbn; pose proof (Z.mod_pos_bound j1 (2 ^ 64)); zlia | cbn; zlia].
- apply (chunk_atom _ _ 8 50%nat 0 (j2 mod 2 ^ 64)); [rewrite Z.sub_0_r; apply Z_to_bv64_eq_mod; rewrite Z.mod_mod by zlia; reflexivity
| pose proof (Z.mod_pos_bound j2 (2 ^ 64)); zlia | apply val_mem_mod8; exact Hj2 | cbn; pose proof (Z.mod_pos_bound j2 (2 ^ 64)); zlia | cbn; zlia].
- apply (chunk_atom _ _ 8 51%nat 0 (j3 mod 2 ^ 64)); [rewrite Z.sub_0_r; apply Z_to_bv64_eq_mod; rewrite Z.mod_mod by zlia; reflexivity
| pose proof (Z.mod_pos_bound j3 (2 ^ 64)); zlia | apply val_mem_mod8; exact Hj3 | cbn; pose proof (Z.mod_pos_bound j3 (2 ^ 64)); zlia | cbn; zlia]. }
apply Forall_cons. {   reg_intro. rewrite EaSSLOT. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split.
{ intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |].
apply (vis_present (AT t_stats) (t_unwinding - t_stats)); [left; apply in_thread_junk; right; right; left; reflexivity | cbn; unfold SSLOTv, t_stats, t_unwinding, T in *; zlia | off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia)]. }
apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom _ _ 8 53%nat 0 (j4 mod 2 ^ 64)); [rewrite Z.sub_0_r; apply Z_to_bv64_eq_mod; rewrite Z.mod_mod by zlia; reflexivity
| pose proof (Z.mod_pos_bound j4 (2 ^ 64)); zlia | apply val_mem_mod8; rewrite Z.add_0_r; exact Hj4 | cbn; pose proof (Z.mod_pos_bound j4 (2 ^ 64)); zlia | cbn; zlia]. }
apply Forall_cons. {   reg_intro. rewrite EaP. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split.
{ intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |]. destruct (Z.eq_dec o 0) as [->|]; [|destruct (Z.eq_dec o 1) as [->|]; [|destruct (Z.eq_dec o 2) as [->|]; [|replace o with 3 by zlia]]];
[ eapply mbyte_off_apresent; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) | rewrite <- (eq_refl : Pv + Z.of_nat 0 = Pv + 0); exact (CV1 0%nat ltac:(zlia))]
| eapply mbyte_off_apresent; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) | rewrite <- (eq_refl : Pv + Z.of_nat 1 = Pv + 1); exact (CV1 1%nat ltac:(zlia))]
| eapply mbyte_off_apresent; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) | rewrite <- (eq_refl : Pv + Z.of_nat 2 = Pv + 2); exact (CV1 2%nat ltac:(zlia))]
| eapply mbyte_off_apresent; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) | rewrite <- (eq_refl : Pv + Z.of_nat 3 = Pv + 3); exact (CV1 3%nat ltac:(zlia))] ]. }
apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom _ _ 4 41%nat 0 cnt); [rewrite Z.sub_0_r; reflexivity | zlia | rewrite Z.add_0_r; exact CV1 | cbn; zlia | cbn; zlia]. }
apply Forall_cons. {   reg_intro. rewrite EaP. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom _ _ 8 43%nat 0 (csz mod 2 ^ 64)); [rewrite Z.sub_0_r; apply Z_to_bv64_eq_mod; rewrite Z.mod_mod by zlia; reflexivity
| pose proof (Z.mod_pos_bound csz (2 ^ 64)); zlia | apply val_mem_mod8; exact CV2 | cbn; pose proof (Z.mod_pos_bound csz (2 ^ 64)); zlia | cbn; zlia]. }
apply Forall_cons. {   reg_intro. rewrite EaPV. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom _ _ 4 42%nat 0 v); [rewrite Z.sub_0_r; reflexivity | zlia | rewrite Z.add_0_r; exact CV3 | cbn; zlia | cbn; zlia]. }
apply Forall_cons. {   reg_intro. rewrite EaK. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split.
{ intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |]. apply KPRES. zlia. }
apply Forall_nil. }
apply Forall_cons. {   reg_intro. unfold aU. rewrite EaU. unfold w64. pose proof derived_ranges as DR'. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split.
{ intros o Ho. apply apresent_writable_off; [off_by ltac:(unfold zone3, TFIB_IMG_LO, kLowShadowBeg, TFIB_IMG_END; zlia) |]. apply KPRES. zlia. }
apply Forall_cons; [|apply Forall_nil].
apply (chunk_atom _ _ 1 46%nat 0 jb); [rewrite Z.sub_0_r; reflexivity | zlia | | cbn; zlia | cbn; zlia].
replace (Uv + -15) with (Kv + RZ - 15) by zlia. exact Hjb_def. }
apply Forall_cons; [|apply Forall_nil]. {   reg_intro. rewrite EaSK. unfold w64. rewrite unsigned_lit_small by zlia.
split; [zlia|]. split; [zlia|]. split; [intros o Ho; zlia|]. apply Forall_cons; [|apply Forall_nil].
apply chunk_lit_at; [| cbn; zlia | cbn; zlia]. rewrite Z.add_0_r. exact sk_val. }
Qed.
End e.
End d.
