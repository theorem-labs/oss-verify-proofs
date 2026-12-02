(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AD1y.v (theorem-labs/oss-verify-proofs@6b32741d849a), with its module paths changed, names TfibSyms -> PcapSyms and its addresses moved to libreac/fuzz_pcap's ASan build; the image end is pcap_img_end (Reusable/PcapImgEnd.v). ADAPTED (porter a Theorem Labs lane ruling 4): the relocated driver window (0x5dca90, 0x631bb8) (donor AD1y.v:16 (0x6359d0, 0x6362b8)) holds fuzz_pcap's two harness globals g_file_len / g_file and their ASan redzones, [0x5d3f40, 0x5d3f80); DRV_IVS splits that window around it into (0x5dca90, 0x5d3f40) and (0x5d3f80, 0x631bb8), both MEASURED (unstripped twin x/unstripped/fuzz_pcap/fuzz_pcap.asan: g_file_len 0x5d3f40 size 0x20, g_file 0x5d3f60 size 0x20; AF0m Tfib_owned_static (0x5d3f48, 0x18), (0x5d3f68, 0x18) are the redzones). DRV_IVS_not_G / DRVW_not_G check that the windows and the hull [DRV_G_LO, DRV_G_HI) are disjoint (lib/A/PcapDrvG.v ties the hull to PcapEntry.v's G_HARNESS); DRV_IVS_split_exact checks the two windows are the old window less the hull. DRVW_cases has five cases. *)
(* Modified by Theorem Labs, 2026-11: made from A/AD1y.v for the ASan run at the 16 GiB limit (lib/BudgetWit/AW), with the modules it imports from that set renamed to their twins (suffix _w). *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: the carried line above that says copied from cgif_file_fuzzer's A/AD1y.v describes libreac/fuzz_pcap's file: the harness globals g_file_len and g_file, their hull [0x5d3f40, 0x5d3f80), their measured sizes and their redzones in AF0m's Tfib_owned_static are fuzz_pcap's, lib/A/PcapDrvG.v and PcapEntry.v are files this library lacks, and of its windows the copy to this library moved some numbers and kept others: the relocated window (0x5dca90, 0x631bb8) is this library's, where fuzz_pcap's line has (0x5d3f10, 0x5d4838), the two windows it gives as DRV_IVS's split are not this twin's, and the donor window it gives, (0x6359d0, 0x6362b8), is (0x5d8650, 0x5d8f38) in the DRV_IVS of cgif/cgif_file_fuzzer's lib/A/AD1y.v. The addresses of this twin's code, which the line says were moved to libreac/fuzz_pcap's ASan build, are fuzz_link.asan's: in this twin, as in A/AD1y.v, the hull [DRV_G_LO, DRV_G_HI) is link's harness globals, g_nl to g_say with their redzones, and DRV_IVS splits that window around it into (0x5dca90, 0x5dcac0) and (0x631300, 0x631bb8). Of the declarations the line names, this twin keeps DRV_G_LO, DRV_G_HI and DRV_IVS, with DRVW, and not DRV_IVS_not_G, DRVW_not_G, DRV_IVS_split_exact or DRVW_cases; the comment on the hull now names link's globals. *)
(* Theorem Labs, 2026-11: cut to the declarations the usage path at 16 GiB uses. *)
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.reac_pw.fuzz_link.images Require Import Asan.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK11 YK00 YK15.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YK18_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YP0n YP0m YP09 YP0l YP06 YP08 YP03 YN3q YN3v YI04 YK04 YA0i.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YA0n_w YA0o_w YA0p_w YA0q_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YK09.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YA0e_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YG00 YG01 YG0f.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import YG0n_w YG0d_w YCe5_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB1v AB12.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import AB1h_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.A Require Import AB13 AF0m AD2j.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.BudgetWit.AW Require Import AD2i_w AD1t_w AE22_w.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import PcapImgEnd YImgTop.
From OSSVerify.Proofs.reac_pw.fuzz_link.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.
(* The harness globals' hull: link's g_nl, g_names, msg_build.long_alias, g_sink, g_said and g_say with their ASan redzones, back to back from g_nl at 0x5dcac0 to the end of g_say at 0x631300 (A/Prog/link_aaddr.v LA_G_NL .. LA_G_SAY, st_size 32). *)
Definition DRV_G_LO : Z := 0x5dcac0.
Definition DRV_G_HI : Z := 0x631300.
Definition DRV_IVS : list (Z * Z) := [(0xa5f58, 0xa62a0); (0xa6d88, 0xa6dd0); (0x5dca90, 0x5dcac0); (0x631300, 0x631bb8); (0x651c60, 0x651e80)].
Definition DRVW (a : Z) : bool := existsb (fun iv => (fst iv <=? a) && (a <? snd iv))%bool DRV_IVS.
Lemma DRVW_not_owned : forall a, DRVW a = true -> ~ Exists (in_zr a) Tfib_owned_static.
Proof.
intros a H X. unfold DRVW, DRV_IVS in H. cbn [existsb fst snd] in H. unfold Tfib_owned_static in X.
repeat (apply Exists_cons in X; destruct X as [X|X]; [unfold in_zr in X; cbn [fst snd] in X;
repeat (apply orb_prop in H; destruct H as [H|H]); try discriminate H; apply andb_prop in H; destruct H as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; lia|]).
inversion X.
Qed.
Lemma DRVW_rw : forall a, DRVW a = true -> 0xa1000 <= a < pcap_img_end.
Proof.
intros a H. unfold DRVW, DRV_IVS in H. cbn [existsb fst snd] in H. unfold pcap_img_end, YImgTop.IMG_TOP.
repeat (apply orb_prop in H; destruct H as [H|H]); try discriminate H; apply andb_prop in H; destruct H as [H1 H2]; apply Z.leb_le in H1; apply Z.ltb_lt in H2; lia.
Qed.
Definition drv_win_ok (r : YP09.region) : bool :=
((r_whi r <=? r_wlo r)
|| match r_base r with
| Some 0%nat => (- 65536 <=? r_wlo r) && (r_whi r <=? 0)
| None => existsb (fun iv => (fst iv <=? r_wlo r) && (r_whi r <=? snd iv))%bool DRV_IVS
| _ => false
end)%bool.
Lemma in_wrange_drv : forall E rs a, forallb drv_win_ok rs = true -> in_wrange E rs a ->
(bv_unsigned (ew E 0) - 65536 <= a < bv_unsigned (ew E 0)) \/ DRVW a = true.
Proof.
intros E rs a Hok (r & Hin & Ha). pose proof (proj1 (forallb_forall _ _) Hok r Hin) as Hr. unfold drv_win_ok in Hr.
apply orb_prop in Hr as [Hr|Hr]; [apply Z.leb_le in Hr; lia|].
destruct (r_base r) as [[|n]|]; try discriminate Hr; cbn [base_val] in Ha.
- left. apply andb_prop in Hr as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
- right. apply existsb_exists in Hr as (iv & Hiv & Hb). apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
unfold DRVW. apply existsb_exists. exists iv. split; [exact Hiv|]. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section e.
Variable B : asyms.
Hypothesis HB : PcapSyms B.
Hypothesis ARL : AR_laws tfibsegs B.
Lemma in_img_rw : forall a, 0xa1000 <= a < pcap_img_end -> in_img tfibsegs a.
Proof.
intros a Ha. unfold in_img. unfold pcap_img_end, YImgTop.IMG_TOP in Ha.
assert (E : tfibsegs = [Asan_segment_000; Asan_segment_001;
Asan_segment_002; Asan_segment_003]) by reflexivity.
destruct (Z.lt_ge_cases a 0xa3000).
- exists Asan_segment_002. split; [rewrite E; cbn; tauto | cbn; lia].
- exists Asan_segment_003. split; [rewrite E; cbn; tauto | cbn; lia].
Qed.
Lemma drv_not_owned : forall ly S W mem md a sp0,
AR tfibsegs B ly S W mem md -> sp_window_lo <= sp0 -> YM05.ceil_of_top (sp0 - stack_max_size) ->
(sp0 - 65536 <= a < sp0) \/ DRVW a = true -> ~ aowned B ly S a.
Proof.
intros ly S W mem md a sp0 HAR Hsp HCT Ha Ho.
destruct Ha as [Ha|Ha].
- pose proof (al_owned_low _ _ ARL ly S W mem md a HAR Ho) as L. pose proof (YM05.ceil_le_top _ HCT) as LT.
unfold sp_window_lo, stack_max_size in *. lia.
- pose proof (DRVW_rw a Ha) as R.
apply (DRVW_not_owned a Ha). rewrite <- (ts_owned B HB).
exact (proj1 (al_owned_image _ _ ARL ly S W mem md a HAR (in_img_rw a R)) Ho).
Qed.
Definition in_wrangeb (E : YP0m.env) (rs : smem) (a : Z) : bool :=
existsb (fun r => (base_val E (r_base r) + r_wlo r <=? a) && (a <? base_val E (r_base r) + r_whi r))%bool rs.
Lemma in_wrangeb_false : forall E rs a, in_wrangeb E rs a = false -> ~ in_wrange E rs a.
Proof.
intros E rs a H (r & Hin & Ha). unfold in_wrangeb in H.
assert (X : existsb (fun r => (base_val E (r_base r) + r_wlo r <=? a) && (a <? base_val E (r_base r) + r_whi r))%bool rs = true).
{ apply existsb_exists. exists r. split; [exact Hin|]. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
rewrite X in H. discriminate H.
Qed.
Lemma in_wrangeb_true : forall E rs a, in_wrangeb E rs a = true -> in_wrange E rs a.
Proof.
intros E rs a H. unfold in_wrangeb in H. apply existsb_exists in H as (r & Hin & Hb).
apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. exists r. split; [exact Hin | lia].
Qed.
Lemma AR_after_run : forall ly S W E rs (mem mem' : word -> option byte) md mat,
AR tfibsegs B ly S W mem md ->
forallb drv_win_ok rs = true -> sp_window_lo <= bv_unsigned (ew E 0) -> YM05.ceil_of_top (bv_unsigned (ew E 0) - stack_max_size) ->
frame_of E rs mem mem' ->
(forall a, bv_unsigned (ew E 0) - 65536 <= a < bv_unsigned (ew E 0) -> mem' (Z_to_bv 64 a) <> None) ->
AR tfibsegs B ly S W mem' (with_vm_backing (m_vm_lazy md) mat md).
Proof.
intros ly S W E rs mem mem' md mat HAR Hok Hsp HCT HF Hpres.
apply (al_frame _ _ ARL ly S W mem md mem' (with_vm_backing (m_vm_lazy md) mat md) HAR).
- intros a Ha Ho. unfold aview, mbyte, mrestrict.
assert (Hx : mem' (Z_to_bv 64 a) = mem (Z_to_bv 64 a)).
{ apply HF. intros Hw. apply (drv_not_owned ly S W mem md a (bv_unsigned (ew E 0)) HAR Hsp HCT); [|exact Ho].
rewrite u64_lit in Hw by lia. exact (in_wrange_drv E rs a Hok Hw). }
rewrite Hx. reflexivity.
- intros a Hv. unfold aview, mbyte, mrestrict in *. destruct (w_H W (Z_to_bv 64 a)) eqn:Hh; [exact Hv|].
destruct (mem' (Z_to_bv 64 a)) as [b'|] eqn:Em'; [cbn; discriminate|].
destruct (in_wrangeb E rs (bv_unsigned (Z_to_bv 64 a))) eqn:Hw.
+ apply in_wrangeb_true in Hw. destruct (in_wrange_drv E rs _ Hok Hw) as [Hs|Hd].
* exfalso. pose proof (Hpres (bv_unsigned (Z_to_bv 64 a)) Hs) as P. rewrite Z_to_bv_bv_unsigned in P. exact (P Em').
* destruct (seg_rom tfibsegs (Z_to_bv 64 a)) as [b|] eqn:Es; [cbn; discriminate|].
exfalso. pose proof (tfib_rw_rom (bv_unsigned (Z_to_bv 64 a)) (DRVW_rw _ Hd)) as R. rewrite Z_to_bv_bv_unsigned in R. exact (R Es).
+ apply in_wrangeb_false in Hw. rewrite (HF _ Hw) in Em'. rewrite Em' in Hv. exact Hv.
- reflexivity.
- rewrite m_vm_lazy_wvb. reflexivity.
- unfold eager_used. rewrite m_vm_lazy_wvb. reflexivity.
-
intros a Ha _. apply (HF (w64 a)). intros Hw. unfold w64 in Hw.
unfold in_band_rw, kLowShadowBeg, kLowShadowEnd, kHighShadowBeg, kHighShadowEnd in Ha.
rewrite u64_lit in Hw by lia.
destruct (in_wrange_drv E rs a Hok Hw) as [Hs|Hd].
+ clear - Ha Hs Hsp. unfold sp_window_lo, stack_max_size in *. lia.
+ pose proof (DRVW_rw a Hd) as X. unfold pcap_img_end, YImgTop.IMG_TOP in X. clear - Ha X. lia.
Qed.
Lemma apresent_of_writable : forall (H : word -> bool) m a,
pcap_img_end <= a < 2 ^ 64 -> writable_at tfibsegs (mrestrict H m) a -> apresent H m a.
Proof.
intros H m a Ha Hw. unfold writable_at, wview in Hw. unfold apresent.
destruct (mrestrict H m (Z_to_bv 64 a)) as [b|] eqn:Em.
- unfold mrestrict in Em. destruct (H (Z_to_bv 64 a)); [discriminate Em|]. split; [reflexivity | exists b; exact Em].
- exfalso. rewrite (find_segment1_none_outside TSEGS (APC.img_lo TFIB) (APC.img_hi TFIB)) in Hw; [exact (Hw eq_refl) | exact tfib_segs_in_hull |].
right. unfold pcap_img_end, YImgTop.IMG_TOP in Ha. rewrite u64_lit by lia. cbn. lia.
Qed.
Definition ext_avoids (lo hi : Z) (h : Z * Z) : bool := (fst h + snd h <=? lo) || (hi <=? fst h).
Definition shared_const_chunk (c : YP09.chunk) : bool :=
((YP09.c_off c =? A_GOT_CANARY) && match YP09.c_val c with CImg l => l =? 8 | _ => false end)%bool.
Definition chunk_avoids (l : list (Z * Z)) (c : YP09.chunk) : bool :=
shared_const_chunk c || forallb (ext_avoids (YP09.c_off c) (YP09.c_off c + c_len c)) l.
Definition drv_keep_ok (spo : Z) (r : YP09.region) : bool :=
match r_base r with
| Some 0%nat => (spo <=? r_lo r) && ((r_whi r <=? r_wlo r) || ((spo <=? r_wlo r) && (r_whi r <=? r_hi r)))
| Some 6%nat => (0 <=? r_lo r) && (r_whi r <=? r_wlo r)
| Some _ => false
| None => (0x10000 <=? r_lo r) && (r_hi r <=? pcap_img_end)
&& (ext_avoids (r_lo r) (r_hi r) (TFIB_ERRNO, 4) && forallb (chunk_avoids Tfib_owned_static) (r_chunks r))
&& ((r_whi r <=? r_wlo r) || ((0xa1000 <=? r_wlo r) && (r_whi r <=? pcap_img_end)))
end%bool.
End e.
Lemma tid_of_st_ok : forall E ss ms, st_ok tfibsegs E ss ms ->
atom_lookup (f_atoms (ss_facts ss)) 8%nat = Some (mkAF 1 4194303 0) -> 1 <= bv_unsigned (ew E 8) <= 4194303.
Proof.
intros E ss ms HS Hl. pose proof (st_ok_facts_ok tfibsegs E ss ms HS) as (HA & _).
exact (proj1 (atom_lookup_ok E _ _ _ HA Hl)).
Qed.
End d.
