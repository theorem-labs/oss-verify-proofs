(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: the proof of tfib_hdr_cf_B of lib/AU/PresetD2runB.v (fuzz_preset's asan-ubsan image),
   ported from proofs/cgif/cgif_file_fuzzer/lib/YD2g.v (relocated here as lib/Reusable/YD2g.v):
     YD2g.v:86-125  tail_after   -> tail_after_cf (its result is CwSites' tail_at_pinv_B, lib/AU/PresetD1sitesB.v)
     YD2g.v:126-233 tfib_hdr_at  -> tfib_hdr_at_cf, tfib_hdr -> tfib_hdr_cf.
   The asan twin is lib/A/PresetD2runAPfH.v (lane CwRunqA); this file is its text through port/a2b.py
   (sha256 b9c3f16342596f93d7e64903139a40399c87c0b7440f92e288113ad664f5a77c, --lib, --map 0x10000=0x10000: IMG_LO,
   the same in both images): 0 code lines differ. Lane CwPinvB's finv_run_pinv_B is PROVED (finv_run_pinv_B_holds,
   lib/AU/PresetPinvBPf.v at a working branch), cited as a Let, so the result takes no
   premise beyond its statement's.
   The changes are the statement file's (PresetD2runB.v header (1)-(6)): AR -> ARcf at Hp = [] with a8's proved laws
   AR_laws_ok_cf (lib/Reusable/YG0lawscf.v); the event bound is dropped; the header path makes no allocator call, so
   the header state's non-primary room iface_room_np S, its xs_placed_cf and its drv_minv_cf pass unchanged into
   the tail; FINV -> PINV at 0 0, kept across a driver run by CwPinvB's PROVED finv_run_pinv_B_holds
   (lib/AU/PresetPinvBPf.v:117). The donor's AR-free lemmas (EL6, S_HDR_hlo, list_len2) are cited from YD2g.v; its
   four runs short_run / h1_run / ovr_run / p_run are their memnorm twins (lib/Reusable/YD2mnSeg.v, at
   P := YAkMemnorm.memnorm tfibsegs with YSRrMemnorm.srr_inv_laws_memnorm_k), so the memnorm of the full overlay that
   hdr_tfa_cf takes is carried into tail_at_pinv_B's last conjunct (lane MnPrefix).
   Nothing in this file is a proof of a function (rule 24: the driver layer of a port). *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the revision's launch (CONFIG_RSEQ-sized auxv, execfn, group id, launch premises); the model's channel reader that fdchan asks for beside the descriptor (cs_ok's co_rdr, proved at the launch)). *)
(* Modified by Theorem Labs, 2026-12: 4 line numbers in comments corrected. *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.omx_clap_core.fuzz_preset.images Require Import AsanUbsan.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YO0d YO0f.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YK11 YK00 YK0h YK14 YK1b YK15 YK18 YK0p YP0n YK0s YM02 YP0m YP09 YP02 YP0l YP0k YP06 YP08 YP03 YP0g YP0e YN3q YN3v YI04 YL0a YL09 YL02 YL04 YK04 YA0i YA0n YA0o YA0p YA0m YK09 YA0e YG00 YG01 YG0f YG0v YG0n YG0d YCe5.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YB1v YB12 YF0l YB1h YB13 YF0m YD2j YD2i YD1t YD20 YD1v YD1y YD26 YD24.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YM05.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YD21 YD25 YD23 YD2h YD1w YD2g.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import YO05 YO09 YO06 YO01.
(* (YE2k / YD1u are not imported: no name of theirs is used, and YD1u is gated; the twin drops them too.) *)
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require Import
YGcfNames YG01cf YG00cf YG0ncf YG0dcf YG0lawscf YGcfRoomPre YGcfTok YG07cf YGcfXs.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU Require Import PresetD1sitesB PresetD1preB PresetD2runB PresetD1rBx PresetPinvB.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU Require Import PresetPinvBPf.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YAkMemnorm YSRrMemnorm.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YD2mnSeg.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.Reusable Require YGcallStackUp.
From OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU Require PresetStkUpB.
(* the leaves' room is the interface's iface_room_np (PresetD2runB.v header (2)); no headroom number *)
Require OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PresetCfnB.
Module PCB := OSSVerify.Proofs.omx_clap_core.fuzz_preset.lib.AU.PresetCfnB.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Open Scope Z_scope.

Section pf.
(* lane CwPinvB's proved finv_run_pinv_B (lib/AU/PresetPinvBPf.v) *)
Let Hfinv_run : finv_run_pinv_B := finv_run_pinv_B_holds.

Section c. Context {fx : YK11.FPState} {rc : YM05.RunCeil} {LS : lib_shape} {ci : CfImg} {cp : CfParams}.
Section d.
Variable B : asyms.
Hypothesis HB : TfibSyms B.
Let ARL : AR_laws_cf tfibsegs B := AR_laws_ok_cf tfibsegs B.
Variable iface_room_np : astate -> Prop.
Variable NR : ProcInput -> Prop.
Hypothesis SHORT : short_leaf_tfa_cf B iface_room_np.
Hypothesis OVERRUN : overrun_leaf_tfa_cf B iface_room_np.
Hypothesis POSTP : post_P_tfa_cf (LS := LS) B iface_room_np NR.
(* the entry draw and the launch premises, as the core's YD2g.v Section (727298f3) *)
Variables (sp brk mbase : word) (inp : ProcInput) (xw : nat -> word) (xd : nat -> list byte) (a0 p : list byte) (rnd : EntryDraw).
Hypothesis Hargv : in_argv inp = [a0; p].
Hypothesis Hsp : valid_sp sp.
Hypothesis Hva : valid_argv (in_argv inp).
Hypothesis Hve : valid_envp (in_envp inp).
Hypothesis Hvl : valid_launch inp.
Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp.
Hypothesis Hvi : valid_input inp.
Hypothesis Hvfs : valid_fs (in_fs inp).
Hypothesis HNR : NR inp.
#[local] Notation EL := (YP08.E0 sp (ed_top rnd) (kb_rseq (in_kernel inp)) [a0; p] (in_envp inp) (in_execfn inp) xw xd).
#[local] Notation usp := (bv_unsigned sp).
#[local] Notation envp := (in_envp inp).

(* YD2g.v:58 EL6, restated over this Section's names *)
Lemma EL6_h : usp <= bv_unsigned (ew EL 6).
Proof.
change (ew EL 6) with (Z_to_bv 64 (z_rand usp (kb_rseq (in_kernel inp)) [a0; p] envp)).
assert (Hz : z_rand usp (kb_rseq (in_kernel inp)) (in_argv inp) envp + 16 < 2 ^ 63)
by exact (YP08.z_rand_end TSEGS TPH inp mbase AsanUbsan.M.init_pc sp brk rnd Hsp Hva Hve Hvl Hlau).
rewrite Hargv in Hz. pose proof (u64_range sp).
unfold z_rand in *. rewrite u64_lit by lia. lia.
Qed.

(* YD2g.v:87 *)
Lemma tail_after_cf : forall ss rs E (W : world tfibsegs) ms md ly S (pb : sptr) cap data ms' mat,
forallb drv_win_ok rs = true -> wr_below_sp (ss_facts ss) rs = true ->
(exists c1 c2 rest, ss_mem ss = YP09.mkRegion (Some 0%nat) (-65536) (-128) (-65536) (-128) c1
:: YP09.mkRegion (Some 0%nat) (-128) 0 (-128) 0 c2 :: rest) ->
bv_unsigned (ew E 0) = usp ->
st_ok tfibsegs E ss (restrict (w_H W) ms') ->
frame_of E rs (ms_mem ms) (ms_mem ms') -> frame_of E rs (mrestrict (w_H W) (ms_mem ms)) (mrestrict (w_H W) (ms_mem ms')) ->
bv_unsigned (ew E A_BUF) = sptr_addr B ly pb -> bv_unsigned (ew E A_LEN) = dlen data ->
(* the runs_at conjunct of tail_at_pinv_B is existential in the entry draw (PresetD1sitesB.v, as the core's
   AD1w.tail_at): tail_after_cf takes and returns it in that form, as the core's AD2g.tail_after does *)
(exists rnd0 : EntryDraw, runs_at usp (mrestrict (w_H W) (ms_mem ms))
(runs_main_tfa true sp (ed_top rnd0) [a0; p] envp (in_execfn inp))) ->
AI tfibsegs (w_H W) (w_A W) (with_vm_backing (m_vm_lazy md) mat md) -> ARcf tfibsegs B ly S [] W (ms_mem ms) md ->
iface_room_np S -> top_ok usp ly ->
blocks S = [(pb, cap)] -> 65536 <= cap <= 2 ^ 26 -> dlen data < cap ->
blk (w_H W) (ms_mem ms) (sptr_addr B ly pb) (dlen data) data ->
m_fs md = in_fs inp -> m_fds md = APSG.fds_std -> m_channel_reader md = true -> drv_minv_cf B S cap (dlen data) ->
PCB.PINV (aview tfibsegs (w_H W) (ms_mem ms)) 0 0 -> xs_placed_cf ly S ->
(* memnorm of the END memory: the run's memnorm twin gives it *)
YAkMemnorm.memnorm tfibsegs (ms_mem ms') ->
tail_at_pinv_B B iface_room_np ss E sp inp a0 p data W ms' (with_vm_backing (m_vm_lazy md) mat md) ly S pb cap.
Proof.
intros ss rs E W ms md ly S pb cap data ms' mat Hok Hwbs (c1 & c2 & rest & Hm) E0' HS HF HFr E41 E42 HR HAI HAR HRK HTOP Hbl Hcap HLc HBLK Hfs Hfds Hcr Hminv HPI HXS HMN.
pose proof Hsp as (Ulo & Uhi & U16). pose proof (u64_range sp) as Usp. pose proof (top_ok_ceil _ _ HTOP) as HCT.
pose proof (YM05.ceil_le_top _ HCT) as CLE. unfold stack_max_size in CLE.
assert (Hin : In (sptr_addr B ly pb, cap) (ablocks B ly S)) by (unfold ablocks; rewrite Hbl; left; reflexivity).
pose proof (alc_blocks _ _ ARL ly S [] W (ms_mem ms) md _ _ HAR Hin) as (_ & Hb4096 & Hbce & _).
assert (Hcap' : cap <= req_size cap) by (unfold req_size; destruct (Z.eqb_spec cap 0); lia). unfold dlen in *.
assert (NIMG : forall a, sptr_addr B ly pb <= a < sptr_addr B ly pb + cap -> ~ in_img tfibsegs a).
{ intros a Ha. assert (Ha' : sptr_addr B ly pb <= a < sptr_addr B ly pb + req_size cap) by lia.
exact (proj2 (alc_client_img _ _ ARL ly S [] W (ms_mem ms) md a HAR (or_introl (ex_intro _ _ (ex_intro _ cap (conj Hin Ha')))))). }
pose proof (st_ok_mem_ok tfibsegs E ss _ HS) as HM. cbn [restrict ms_mem] in HM. rewrite Hm in HM.
assert (Hwin : forall a, usp - 65536 <= a < usp -> apresent (w_H W) (ms_mem ms') a).
{ intros a Ha. destruct (Z.lt_ge_cases a (usp - 128)).
- eapply (win_present sp Hsp E (w_H W) (ms_mem ms')); [exact HM | left; reflexivity | exact E0' | lia | lia | lia].
- eapply (win_present sp Hsp E (w_H W) (ms_mem ms')); [exact HM | right; left; reflexivity | exact E0' | lia | lia | lia]. }
split; [exact HS|]. split; [exact E41|]. split; [exact E42|]. split.
{ destruct HR as (rnd0 & HR0). exists rnd0.
eapply (runs_at_frame E (ss_facts ss) rs); [exact (st_ok_facts_ok tfibsegs E ss _ HS) | exact Hwbs | exact HFr | rewrite E0'; lia | exact HR0]. }
split; [exact HAI|]. split.
{ apply (AR_after_run_cf B HB ARL ly S [] W E rs (ms_mem ms) (ms_mem ms') md mat HAR Hok); [rewrite E0'; exact Ulo | rewrite E0'; exact HCT | exact HF |].
rewrite E0'. intros a Ha. exact (apresent_some' _ _ _ (Hwin a Ha)). }
split; [exact HRK|]. split; [exact HTOP|]. split; [exact Hbl|]. split; [exact Hcap|]. split; [unfold dlen; lia|]. split.
{ unfold dlen. apply (blk_of_frame_r _ _ _ _ _ (sptr_addr B ly pb) (Z.of_nat (length data)) data usp HFr Hok E0' Ulo); [intros a Ha; apply NIMG; lia | lia | lia | exact HBLK]. }
split; [rewrite wvb_fs'; exact Hfs |]. split; [rewrite wvb_fds'; exact Hfds |]. split; [exact Hminv|]. (* tail_at_pinv_A's last conjunct, the channel reader [fdchan] asks for at LPS 727298f3 *)
split; [| split; [exact HXS | split; [exact HMN | exact Hcr]]].
exact (Hfinv_run (w_H W) E rs (ms_mem ms) (ms_mem ms') usp 0 0 HFr Hok E0' Ulo HPI).
Qed.

(* YD2g.v:127 *)
Theorem tfib_hdr_at_cf : forall ws (W : world tfibsegs) ms md ly S data (pb : sptr) cap,
fs_lookup (in_fs inp) p = Some data -> dlen data < cap ->
st_ok tfibsegs (havoc EL K_M1 ws) S_HDR (restrict (w_H W) ms) ->
runs_at usp (mrestrict (w_H W) (ms_mem ms))
(runs_main_tfa true sp (ed_top rnd) [a0; p] envp (in_execfn inp)) ->
AI tfibsegs (w_H W) (w_A W) md -> ARcf tfibsegs B ly S [] W (ms_mem ms) md -> iface_room_np S ->
xs_placed_cf ly S -> top_ok usp ly ->
blocks S = [(pb, cap)] -> sptr_addr B ly pb = bv_unsigned (ew (havoc EL K_M1 ws) A_BUF) ->
bv_unsigned (ew (havoc EL K_M1 ws) A_LEN) = dlen data -> 65536 <= cap <= 2 ^ 26 ->
drv_minv_cf B S cap (dlen data) ->
YP03.bytes_at (mrestrict (w_H W) (ms_mem ms)) (sptr_addr B ly pb) data ->
PCB.PINV (aview tfibsegs (w_H W) (ms_mem ms)) 0 0 ->
YAkMemnorm.memnorm tfibsegs (ms_mem ms) ->
YGcallStackUp.astack_up_x tfibsegs ly W usp (ms_mem ms) ->
m_fs md = in_fs inp -> m_fds md = APSG.fds_std -> m_channel_reader md = true ->
srealizes tfibsegs (mkCfg ms md) (POSTX (LS := LS) data (in_fs inp)).
Proof.
intros ws W ms md ly S data pb cap Hlk HLc HS HR HAI HAR HRK HXS HTOP Hbl Hpb H42 Hcap Hminv Hbytes HPI HMN HUP0 Hfs Hfds Hcr.
pose proof (ex_intro (fun rnd0 : EntryDraw => runs_at usp (mrestrict (w_H W) (ms_mem ms))
(runs_main_tfa true sp (ed_top rnd0) [a0; p] envp (in_execfn inp))) rnd HR) as HRx.
pose proof (YSRrMemnorm.srr_inv_laws_memnorm_k tfibsegs) as PLAW.
pose proof Hsp as (Ulo & Uhi & U16). pose proof (u64_range sp) as Usp. pose proof (top_ok_ceil _ _ HTOP) as HCT.
pose proof (YM05.ceil_le_top _ HCT) as CLE. unfold stack_max_size in CLE.
set (ER := havoc EL K_M1 ws) in *.
assert (E0' : bv_unsigned (ew ER 0) = usp) by (subst ER; rewrite ew_havoc_old by (unfold K_M1; lia); reflexivity).
assert (Hin : In (sptr_addr B ly pb, cap) (ablocks B ly S)) by (unfold ablocks; rewrite Hbl; left; reflexivity).
pose proof (alc_blocks _ _ ARL ly S [] W (ms_mem ms) md _ _ HAR Hin) as (_ & Hb4096 & Hbce & _ & Hpres0 & _).
assert (NIMG : forall a, sptr_addr B ly pb <= a < sptr_addr B ly pb + cap -> ~ in_img tfibsegs a).
{ intros a Ha. assert (Ha' : sptr_addr B ly pb <= a < sptr_addr B ly pb + req_size cap) by (unfold req_size; destruct (Z.eqb_spec cap 0); lia).
exact (proj2 (alc_client_img _ _ ARL ly S [] W (ms_mem ms) md a HAR (or_introl (ex_intro _ _ (ex_intro _ cap (conj Hin Ha')))))). }
assert (Hcap' : cap <= req_size cap) by (unfold req_size; destruct (Z.eqb_spec cap 0); lia).
assert (HBLK : blk (w_H W) (ms_mem ms) (sptr_addr B ly pb) (dlen data) data).
{ intros i Hi. unfold dlen in Hi. rewrite <- (Hbytes (Z.to_nat i)) by lia. rewrite Z2Nat.id by lia. reflexivity. }
unfold POSTX, HDR_MIN. unfold dlen in *.
destruct (Z.lt_ge_cases (Z.of_nat (length data)) 6) as [Hsh | Hge].
-
rewrite (proj2 (Z.ltb_lt _ _) Hsh).
assert (HS1 : st_ok tfibsegs ER (add_cond S_HDR cond_SH) (restrict (w_H W) ms)).
{ apply (st_ok_add_cond tfibsegs ER S_HDR _ BC_GEU (SLit 5) (SOff A_LEN 0) HS).
rewrite branch_geu_U, U_SLit, U_SOff, H42, Z.add_0_r, !zcanon_id by (unfold M64; lia). apply Bool.negb_true_iff. apply Z.ltb_ge. lia. }
apply (SRr_srealizes tfibsegs W (mkCfg ms md) _ _ (YD2mnSeg.short_run_mn _ PLAW ER W ms md HS1 HMN) HAI).
intros W0 c' _ HAI' [(-> & ms' & mat & -> & HS' & HF & HFr) (msA & mdA & EcA & HMN')]. injection EcA as <- <-. cbn [cfg_model] in HAI'.
apply (SHORT sp brk mbase inp xw xd ws W ms' _ ly S a0 p data pb cap rnd Hsp Hargv Hva Hve Hvl Hlau Hvi Hvfs Hlk ltac:(unfold dlen; lia)).
apply (tail_after_cf S_SHORT (ss_mem S_HDR) ER W ms md ly S pb cap data ms' mat S_HDR_win_ok wbs_SHORT ltac:(do 3 eexists; reflexivity)
E0' HS' HF HFr (eq_sym Hpb) H42 HRx HAI' HAR HRK HTOP Hbl Hcap ltac:(unfold dlen; lia) HBLK Hfs Hfds Hcr Hminv HPI HXS HMN').
-
assert (Hltb : (Z.of_nat (length data) <? 6) = false) by (apply Z.ltb_ge; lia). rewrite Hltb.
destruct (list_len2 data ltac:(lia)) as (d0 & d1 & rest & Ed).
pose proof (config_len_bound data) as Hcl.
assert (HS1 : st_ok tfibsegs ER S_H0c (restrict (w_H W) ms)).
{ change S_H0c with (add_cond S_HDR cond_H6).
apply (st_ok_add_cond tfibsegs ER S_HDR _ BC_LTU (SLit 5) (SOff A_LEN 0) HS).
rewrite branch_ltu_U, U_SLit, U_SOff, H42, Z.add_0_r, !zcanon_id by (unfold M64; lia). apply Z.ltb_lt. lia. }
set (E' := edset ER 2 data).
assert (HS2 : st_ok tfibsegs E' S_H0c (restrict (w_H W) ms)) by (apply (st_ok_edset tfibsegs ER 2 data S_H0c _ HS1 S_H0c_data2)).
assert (E'0 : bv_unsigned (ew E' 0) = usp) by exact E0'.
assert (E'41 : bv_unsigned (ew E' A_BUF) = sptr_addr B ly pb) by exact (eq_sym Hpb).
assert (E'42 : bv_unsigned (ew E' A_LEN) = Z.of_nat (length data)) by exact H42.
assert (Hd : ed E' 2 = d0 :: d1 :: rest) by (rewrite <- Ed; reflexivity).
assert (HS3 : st_ok tfibsegs E' S_H6 (restrict (w_H W) ms)).
{ pose proof S_H1_regs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Hrv0 & _).
unfold S_H6. rewrite <- Hrv0.
apply (st_ok_app_regions E' S_H0c (restrict (w_H W) ms) [blkreg6] HS2 blkreg6_wf).
- constructor; [| constructor]. cbn [ms_mem restrict].
split; [cbn [base_val r_base r_lo blkreg6]; rewrite E'41; lia|].
split; [cbn [base_val r_base r_hi blkreg6]; rewrite E'41; lia|].
split; [cbn [r_wlo r_whi blkreg6]; intros o Ho; lia|].
constructor; [| constructor]. intros i Hi. cbn in Hi. cbn [c_off c_val c_len cv_len blkreg6 base_val r_base r_chunks]. rewrite E'41.
pose proof (HBLK i ltac:(lia)) as Hb. rewrite Z.add_0_r.
destruct (nth_error data (Z.to_nat i)) as [b|] eqn:En; [| apply nth_error_None in En; lia].
exists b. split; [unfold cbyte; change (ed E' 2) with data; rewrite ?Z.add_0_l; exact En|].
unfold mbyte. rewrite ?Z.add_0_r in Hb. rewrite ?Z.add_0_r. rewrite Hb. reflexivity.
- cbn. exact (conj I I).
- intros r1 r2 Hr1 [<-|[]].
pose proof S_H1_regs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hm0). rewrite Hm0 in Hr1.
pose proof (proj1 (forallb_forall _ _) S_HDR_hext r1 Hr1) as Y. unfold hext_chk in Y.
pose proof (proj1 (forallb_forall _ _) S_HDR_hlo r1 Hr1) as Y2. cbn beta in Y2.
unfold extent_disjoint. cbn [base_val r_base r_lo r_hi blkreg6]. rewrite E'41.
destruct (r_base r1) as [[|[|[|[|[|[|[|n]]]]]]]|]; try discriminate Y; cbn [base_val].
+ apply Z.leb_le in Y. rewrite E'0. unfold sp_window_lo in Ulo. right. lia.
+ apply Z.leb_le in Y. change (ew E' 6) with (ew ER 6). subst ER. rewrite ew_havoc_old by (unfold K_M1; lia).
pose proof EL6_h as R6.
unfold sp_window_lo in Ulo. right. lia.
+ apply Z.leb_le in Y. apply Z.leb_le in Y2.
destruct (Z.le_gt_cases (r_hi r1) (sptr_addr B ly pb)) as [|Hgt]; [left; lia|].
destruct (Z.le_gt_cases (sptr_addr B ly pb + 6) (r_lo r1)) as [|Hgt2]; [right; lia|].
exfalso. apply (NIMG (Z.max (sptr_addr B ly pb) 0x10000)); [lia|]. apply in_img_hull. lia. }
apply (SRr_srealizes tfibsegs W (mkCfg ms md) _ _ (YD2mnSeg.h1_run_mn _ PLAW E' W ms md HS3 HMN) HAI).
intros W0 c' _ HAI' [(-> & ms' & mat & -> & HS4 & HF & HFr) (msA & mdA & EcA & HMN')]. injection EcA as <- <-. cbn [cfg_model] in HAI'.
pose proof (tail_after_cf S_H1 (ss_mem S_H6) E' W ms md ly S pb cap data ms' mat S_H6_win_ok wbs_H1 ltac:(do 3 eexists; reflexivity)
E'0 HS4 HF HFr E'41 E'42 HRx HAI' HAR HRK HTOP Hbl Hcap ltac:(unfold dlen; lia) HBLK Hfs Hfds Hcr Hminv HPI HXS HMN')
as (_ & _ & _ & HR4 & _ & HAR4 & _ & _ & _ & _ & _ & HBLK4 & Hfs4 & Hfds4 & _ & HPI4 & _ & _ & Hcr4).
set (md4 := with_vm_backing (m_vm_lazy md) mat md) in *.
assert (UC6 : U E' sv_cl6 = config_len data + 6).
{ transitivity (config_len (d0 :: d1 :: rest) + 6); [exact (U_cl6 E' d0 d1 rest Hd) | rewrite <- Ed; reflexivity]. }
assert (U42 : U E' (SOff A_LEN 0) = Z.of_nat (length data)) by (rewrite U_SOff, E'42, Z.add_0_r; apply zcanon_id; unfold M64; lia).
destruct (Z.lt_ge_cases (Z.of_nat (length data)) (6 + config_len data)) as [Hov | Hok].
+
assert (Hovb : (Z.of_nat (length data) <? 6 + config_len data) = true) by (apply Z.ltb_lt; exact Hov). rewrite Hovb.
assert (HS5 : st_ok tfibsegs E' (add_cond S_H1 cond_OV) (restrict (w_H W) ms')).
{ apply (st_ok_add_cond tfibsegs E' S_H1 _ BC_LTU (SOff A_LEN 0) sv_cl6 HS4). rewrite branch_ltu_U, UC6, U42. apply Z.ltb_lt. lia. }
apply (SRr_srealizes tfibsegs W (mkCfg ms' md4) _ _ (YD2mnSeg.ovr_run_mn _ PLAW E' W ms' md4 HS5 HMN') HAI').
intros W1 c1 _ HAI5 [(-> & ms5 & mat5 & -> & HS6 & HF5 & HFr5) (msB & mdB & EcB & HMN5)]. injection EcB as <- <-. cbn [cfg_model] in HAI5.
apply (OVERRUN sp brk mbase inp xw xd ws W ms5 _ ly S a0 p data pb cap rnd Hsp Hargv Hva Hve Hvl Hlau Hvi Hvfs Hlk ltac:(unfold dlen; lia)).
apply (tail_after_cf S_OVR (ss_mem S_H6) E' W ms' md4 ly S pb cap data ms5 mat5 S_H6_win_ok wbs_OVR ltac:(do 3 eexists; reflexivity)
E'0 HS6 HF5 HFr5 E'41 E'42 HR4 HAI5 HAR4 HRK HTOP Hbl Hcap ltac:(unfold dlen; lia) HBLK4 Hfs4 Hfds4 Hcr4 Hminv HPI4 HXS HMN5).
+
assert (Hokb : (Z.of_nat (length data) <? 6 + config_len data) = false) by (apply Z.ltb_ge; exact Hok). rewrite Hokb.
assert (HS5 : st_ok tfibsegs E' (add_cond S_H1 cond_OK) (restrict (w_H W) ms')).
{ apply (st_ok_add_cond tfibsegs E' S_H1 _ BC_GEU (SOff A_LEN 0) sv_cl6 HS4). rewrite branch_geu_U, UC6, U42. apply Bool.negb_true_iff. apply Z.ltb_ge. lia. }
apply (SRr_srealizes tfibsegs W (mkCfg ms' md4) _ _ (YD2mnSeg.p_run_mn _ PLAW E' W ms' md4 HS5 HMN') HAI').
intros W1 c1 _ HAI5 [(-> & ms5 & mat5 & -> & HS6 & HF5 & HFr5) (msB & mdB & EcB & HMN5)]. injection EcB as <- <-. cbn [cfg_model] in HAI5.
(* #102 (lane StackDrv): the live stack above usp across h1_run and p_run (their frames are below usp) *)
assert (HUP5 : YGcallStackUp.astack_up_x tfibsegs ly W usp (ms_mem ms5)).
{ apply (PresetStkUpB.stk_up_frame E' (ss_mem S_H6) ly W (ms_mem ms') (ms_mem ms5) usp S_H6_win_ok E'0 ltac:(lia) HTOP HF5).
  exact (PresetStkUpB.stk_up_frame E' (ss_mem S_H6) ly W (ms_mem ms) (ms_mem ms') usp S_H6_win_ok E'0 ltac:(lia) HTOP HF HUP0). }
apply (POSTP sp brk mbase inp xw xd ws W ms5 _ ly S a0 p data pb cap rnd Hsp Hargv Hva Hve Hvl Hlau Hvi Hvfs HNR Hlk ltac:(unfold dlen; lia)); [| exact HUP5].
apply (tail_after_cf S_P (ss_mem S_H6) E' W ms' md4 ly S pb cap data ms5 mat5 S_H6_win_ok wbs_P ltac:(do 3 eexists; reflexivity)
E'0 HS6 HF5 HFr5 E'41 E'42 HR4 HAI5 HAR4 HRK HTOP Hbl Hcap ltac:(unfold dlen; lia) HBLK4 Hfs4 Hfds4 Hcr4 Hminv HPI4 HXS HMN5).
Qed.
End d.

(* YD2g.v:236 *)
Theorem tfib_hdr_cf (B : asyms) (iface_room_np : astate -> Prop) (NR : ProcInput -> Prop) (HB : TfibSyms B)
(SHORT : short_leaf_tfa_cf B iface_room_np) (OVERRUN : overrun_leaf_tfa_cf B iface_room_np)
(POSTP : post_P_tfa_cf (LS := LS) B iface_room_np NR) : hdr_tfa_cf (LS := LS) B iface_room_np NR.
Proof.
intros sp brk mbase inp xw xd ws W ms md ly S a0 p data pb cap rnd
Hsp Hargv Hva Hve Hvl Hlau Hvi Hvfs HNR Hlk HLc HS HR HAI HAR HRK HXS HTOP Hbl Hpb H42 Hcap Hminv Hbytes HPI HMN HUP0 Hfs Hfds Hcr.
exact (tfib_hdr_at_cf B HB iface_room_np NR SHORT OVERRUN POSTP sp brk mbase inp xw xd a0 p rnd Hargv Hsp Hva Hve Hvl Hlau Hvi Hvfs HNR
ws W ms md ly S data pb cap
Hlk HLc HS HR HAI HAR HRK HXS HTOP Hbl Hpb H42 Hcap Hminv Hbytes HPI HMN HUP0 Hfs Hfds Hcr).
Qed.
End c.

Theorem tfib_hdr_cf_B_holds : tfib_hdr_cf_B.
Proof.
intros fx rc LS ci cp B iface_room_np NR HB SHORT OVERRUN POSTP.
exact (tfib_hdr_cf (LS := LS) B iface_room_np NR HB SHORT OVERRUN POSTP).
Qed.
End pf.

Print Assumptions tfib_hdr_cf_B_holds.
