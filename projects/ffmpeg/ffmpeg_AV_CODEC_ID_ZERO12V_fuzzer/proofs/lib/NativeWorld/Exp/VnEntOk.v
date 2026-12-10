(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvPEntOk.v (the ANULL run dir's tmp/t) for VNULL's kit.  VNULL's
   entries VnEnt.v_* (DrvPEnt.p_entryG V_RELRO) follow from lib_pre_x and the image bytes of the contract's read
   globals: the premise p_hrV is exactly the contract's in_hr src0_msyms (HX_hr), which lib_pre_x's rodata_ok gives,
   in place of DrvPEntOk.p_hr (all of relro).  The proof is DrvPEntOk.entry_invP_gen's, with relro's chunks one per
   interval of V_RELRO. *)
(* zero12v-pipe3 SCRATCH (B155 link 3; PLAYBOOK rule 9): ported from runs/aura2-walks2-root/theories/Harness/NativeExecution/VnEntOk.v by the installed
   retarget_decoder_next.py --add (tag Aura2=ZERO12V; literal decisions runs/zero12v-pipe3/port/a2-z12-decisions2.json) and
   runs/zero12v-pipe3/scripts/fix_names.py (AURA2 rule-table modules -> Codec.Rule.Z12Check / Z12Inst; a2_ -> z12_).  Run
   names 'zero12v-skel*', 'zero12v-walks*', 'zero12v-entry*' in the comments below are AURA2's runs (aura2-...), renamed by
   the tag pass; AURA2 job / certificate names in comments describe AURA2's data, not ZERO12V's. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafWr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YI5c.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0i.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0s.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation E0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPost.E0 native_image_ctx) (only parsing).
Local Notation E11 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0m.E11 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hlen := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hlen native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Inv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv native_image_ctx) (only parsing).
Local Notation PayloadInv := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.PayloadInv native_image_ctx) (only parsing).
Local Notation errno_r := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r native_image_ctx) (only parsing).
Local Notation errno_v := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_v native_image_ctx) (only parsing).
Local Notation img_chunk := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafEnt.img_chunk native_image_ctx) (only parsing).
Local Notation img_defined := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafEnt.img_defined native_image_ctx) (only parsing).
Local Notation l_chunk_cval := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafEnt.l_chunk_cval native_image_ctx) (only parsing).
Local Notation p_facts := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0l.p_facts native_image_ctx) (only parsing).
Local Notation ro_bytes := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafEnt.ro_bytes native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).


From Stdlib Require Import ZArith NArith List Lia Bool Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YM05 YO10 YI16 YK02 YK0o YK0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0i YL0s.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YI14 YI5b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YI5c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO05 YH03 YL00 YI06 YO09 YO0j YO0m YO0o YO0l YO0k.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YN2e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmSiteA DrvDefs DrvGen DrvSound Drv2PmSite Drv2Defs Drv2Sound LeafWr LeafRel LeafDefs LeafSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LeafIv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import LeafEnt DrvPDefs DrvPPay DrvPEnt VnEnt.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Definition p_hrV (a : Z) : Prop := exists q, In q src0_hr /\ fst q <= a < snd q.
Lemma V_RELRO_hr : forall q, In q V_RELRO -> In q src0_hr.
Proof. intros q Hq. rewrite V_RELRO_eq in Hq. apply filter_In in Hq. exact (proj1 Hq). Qed.
Lemma V_RELRO_rng : forall q, In q V_RELRO -> 0x10000 <= fst q /\ snd q <= AX_page_end.
Proof.
intros q Hq. assert (Hb : forallb (fun q => (0x10000 <=? fst q) && (snd q <=? AX_page_end)) V_RELRO = true) by (vm_compute; reflexivity).
rewrite forallb_forall in Hb. apply Hb in Hq. apply andb_prop in Hq as [H1 H2]. apply Z.leb_le in H1, H2. lia.
Qed.
Lemma in_hr_b : forall lo hi, existsb (fun q => (fst q =? lo) && (snd q =? hi)) src0_hr = true -> In (lo, hi) src0_hr.
Proof.
intros lo hi H. apply existsb_exists in H as ([x y] & Hin & He). apply andb_prop in He as [E1 E2].
apply Z.eqb_eq in E1, E2. cbn in E1, E2. subst. exact Hin.
Qed.
Definition p_imemV (c lvl : sv) : smem :=
  [l_ro 0x10000 AX_page_text [l_img 0x10000 L_TDEB_LO; l_img TDEB AX_page_text];
   l_ro AX_page_text AX_page_relro [l_img AX_page_text AX_page_relro];
   l_ro AX_page_relro AX_page_data (map (fun q => l_img (fst q) (snd q)) V_RELRO);
   l_ro AX_page_data AX_reset_cpu_flags_default_cpu_flags [];
   l_rw AX_reset_cpu_flags_default_cpu_flags (AX_cpu_flags + 4) [mkChunk AX_reset_cpu_flags_default_cpu_flags (CVal 4 (SOff 40 0)); mkChunk AX_cpu_flags (CVal 4 (SOff 41 0))];
   l_ro (AX_cpu_flags + 4) AX_av_log_level [l_img CA_export_av_log_callback (CA_export_av_log_callback + 8)];
   l_rw AX_av_log_level AX_av_log_level_end [mkChunk AX_av_log_level (CVal 4 lvl)];
   l_ro AX_av_log_level_end AX_c [l_img CA_max_alloc_size (CA_max_alloc_size + 8)];
   l_rw AX_c AX_av_cpu_count_printed [mkChunk AX_c (CVal 8 c)];
   l_ro AX_av_cpu_count_printed AX_codec_list [];
   l_rw AX_codec_list AX_codec_list_8 [];
   l_ro AX_codec_list_8 L_ERRNO [];
   l_rw L_ERRNO (L_ERRNO + 4) [];
   l_ro (L_ERRNO + 4) AX_page_end [l_img REPL_A (REPL_A + 4)]].
Lemma p_imemV_eq : forall c lvl, p_imem V_RELRO c lvl = p_imemV c lvl.
Proof. intros c lvl. reflexivity. Qed.
Lemma p_entryV_eq : forall lo hi c lvl, p_entryG V_RELRO lo hi c lvl =
  mkSST L_ENTRY l_regs0 (map (fun r => SOff (100 + r) 0) (seq 0 32)) (l_stack :: p_imemV c lvl) None (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.p_facts lo hi).
Proof. intros lo hi c lvl. unfold p_entryG. rewrite p_imemV_eq. reflexivity. Qed.
Lemma pimemV_wr : forall E c lvl a, in_wrange E (p_imemV c lvl) a -> hw4 a \/ errno_r a.
Proof.
intros E c lvl a (r & Hin & Ha). unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafRel.errno_r, hw4. rewrite errno_v.
repeat (destruct Hin as [<-|Hin]; [cbn [r_base r_wlo r_whi base_val l_ro l_rw] in Ha; unfold L_ERRNO in Ha; lia|]).
destruct Hin.
Qed.
Definition l_envP (regs fregs : bvmap 5 word) (v40 v41 v43 : Z) (pl : list byte) : env :=
  mkEnv (ew (l_env regs fregs v40 v41 v43)) (fun d => if Nat.eqb d 0 then pl else []).

Section e. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).

Theorem entry_invPV_gen : forall L0 A0 regs0 mem0 md0 p n pl b c lvl v40 v41 v43 lo hi,
lib_pre_x (SH:=src0_sink_head) (SK:=src0_sink) B API LIB_STACK EMPTY L0 A0 regs0 mem0 md0 RA_LIB p n pl b ->
frm_zero fp_csr -> lo <= n <= hi -> 0 <= lo -> hi <= 1024 ->
(forall a, p_hrV a -> mbyte zsegs mem0 a = seg_rom zsegs (Z_to_bv 64 a)) ->
0 <= v40 < 2 ^ 32 -> 0 <= v41 < 2 ^ 32 ->
(forall k, (k < 4)%nat -> mbyte zsegs mem0 (AX_reset_cpu_flags_default_cpu_flags + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v40 4 k))) ->
(forall k, (k < 4)%nat -> mbyte zsegs mem0 (AX_cpu_flags + Z.of_nat k) = Some (Z_to_bv 8 (le_byte v41 4 k))) ->
(forall E, chunk_ok zsegs E mem0 0 (mkChunk AX_c (CVal 8 c))) ->
chunk_ok zsegs (l_envP regs0 fp_regs v40 v41 v43 pl) mem0 0 (mkChunk AX_av_log_level (CVal 4 lvl)) ->
let E0 := l_envP regs0 fp_regs v40 v41 v43 pl in
Inv API E0 (p_entryG V_RELRO lo hi c lvl) (mkst regs0 (Z_to_bv 64 LIBPC) mem0 (seg_rom zsegs)) md0 L0 A0 [] K0 /\ st_init_done A0 = true /\
(0 < n -> PayloadInv E0 L0 A0 mem0 []) /\
bv_unsigned (ew E0 0) = spZ regs0 /\
(forall r, In r L_SAVED -> sv_denot E0 (nth (Z.to_nat r) l_regs0 (SLit 0)) = getr regs0 (Z_to_bv 5 r)).
Proof.
intros L0 A0 regs0 mem0 md0 p n pl b c lvl v40 v41 v43 lo hi HP Hfrm Hn Hlo0 Hhi1 HR R40 R41 B40 B41 Hc Hl E0.
pose proof HP as HP'. destruct HP' as [HP0 [Hlen [HD [Hres0 [Hroom [HSink [Hfd [Hsorted Hsp47]]]]]]]].
destruct HP0 as [HM [HW [HB [Hid [Hra [Hal [Hsp [HspHi [HWstack [Htp [HWerrno [Hptr [Hsize [Hlive Hro]]]]]]]]]]]]]].
pose proof alloc_ceiling_val as ACV. pose proof ceil_v as CV. pose proof errno_v as EV.
assert (E00 : ew E0 0 = getr regs0 (Z_to_bv 5 2)) by reflexivity.
assert (Hsp0 : bv_unsigned (ew E0 0) = spZ regs0) by (rewrite E00; reflexivity).
assert (Hspr : 0 <= spZ regs0 < 2 ^ 64) by (unfold spZ; apply bvu64).
(* registers *)
assert (HRG : regs_ok E0 l_regs0 regs0).
{ intros r. pose proof (u5_range r) as Hr.
  remember (Z.to_nat (bv_unsigned r)) as m eqn:Hidx.
  assert (Hlt : (m < 32)%nat) by lia.
  assert (Rr : r = Z_to_bv 5 (Z.of_nat m)).
  { apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 5 (Z.of_nat m)) with (Z.of_nat m mod 32).
    rewrite Z.mod_small by lia. lia. }
  subst r.
  do 32 (destruct m as [|m]; [
    lazymatch goal with |- getr ?rr ?r = _ =>
      let v := eval vm_compute in (sr_get l_regs0 r) in
      change (getr rr r = sv_denot E0 v)
    end;
    first [reflexivity | rewrite l_denot_off0; reflexivity | exact Hra | exact Htp
          | cbn [sv_denot]; rewrite <- Hra; reflexivity | cbn [sv_denot]; rewrite Htp; reflexivity] |]).
  lia. }
assert (HFR : fregs_ok E0 (map (fun r => SOff (100 + r) 0) (seq 0 32)) fp_regs).
{ intros r. pose proof (u5_range r) as Hr.
  remember (Z.to_nat (bv_unsigned r)) as m eqn:Hidx.
  assert (Hlt : (m < 32)%nat) by lia.
  assert (Rr : r = Z_to_bv 5 (Z.of_nat m)).
  { apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 5 (Z.of_nat m)) with (Z.of_nat m mod 32).
    rewrite Z.mod_small by lia. lia. }
  subst r.
  do 32 (destruct m as [|m]; [
    lazymatch goal with |- reg_get ?rr ?r = _ =>
      let v := eval vm_compute in (sfr_get (map (fun j => SOff (100 + j) 0) (seq 0 32)) r) in
      change (reg_get rr r = sv_denot E0 v)
    end; rewrite l_denot_off0; reflexivity |]).
  lia. }
(* the sp, n and p facts *)
assert (Hp : 4096 <= p <= 2 ^ 47).
{ destruct Hlive as [(_ & ->)|(Hn0 & q & Hq & <-)]; [unfold EMPTY; lia|].
  destruct (mr_blocks B MR LAWS L0 A0 mem0 md0 q n 0 HM Hq ltac:(lia)) as (_ & H1 & H2 & _). lia. }
assert (E11 : bv_unsigned (ew E0 11) = n).
{ change (ew E0 11) with (getr regs0 (Z_to_bv 5 (Z.of_nat 11))).
  change (getr regs0 (Z_to_bv 5 (Z.of_nat 11))) with (getr regs0 11). rewrite Hsize.
  assert (0 <= n) by (rewrite Hlen; lia). rewrite u64_id by lia. reflexivity. }
assert (E10 : bv_unsigned (ew E0 10) = p).
{ change (ew E0 10) with (getr regs0 (Z_to_bv 5 (Z.of_nat 10))).
  change (getr regs0 (Z_to_bv 5 (Z.of_nat 10))) with (getr regs0 10). rewrite Hptr. rewrite u64_id by lia. reflexivity. }
assert (HF : facts_ok E0 (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.p_facts lo hi)).
{ split; [|split; exact I]. cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.p_facts f_atoms atoms_ok]. unfold afact_ok. cbn [af_lo af_hi af_al2].
  split; [rewrite Hsp0; change (2 ^ 4) with 16; unfold LIB_STACK in *; lia|].
  split; [rewrite E11; change (2 ^ 0) with 1; rewrite Z.mod_1_r; lia|].
  split; [|exact I]. rewrite E10. change (2 ^ 0) with 1. rewrite Z.mod_1_r. lia. }
assert (HSA : stack_anchored E0 (ss_facts (p_entryG V_RELRO lo hi c lvl))).
{ unfold stack_anchored.
  assert (HlC : (CEIL_MIN <=? lo) = false) by (apply Z.leb_gt; lia).
  assert (Hc1 : (CEIL_MIN <=? CEIL_MIN + LIB_STACK) = true) by (vm_compute; reflexivity).
  assert (Hc2 : (CEIL_MIN <=? 4096) = false) by (vm_compute; reflexivity).
  replace (anchored_atoms (ss_facts (p_entryG V_RELRO lo hi c lvl))) with [(0%nat, LIB_STACK)].
  2:{ rewrite p_entryV_eq. unfold anchored_atoms. cbn [ss_facts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPEnt.p_facts f_atoms List.filter snd af_lo].
      rewrite Hc1, HlC, Hc2. cbn [map fst snd]. repeat f_equal; try lia. }
  constructor; [|constructor]. cbn [fst snd]. rewrite Hsp0. unfold LIB_STACK in *. lia. }
(* memory *)
assert (HRGN : forall r, In r (p_imemV c lvl) -> r_base r = None) by (intros r Hin; repeat (destruct Hin as [<-|Hin]; [reflexivity|]); destruct Hin).
assert (HROK : Forall (region_ok zsegs E0 mem0) (l_stack :: p_imemV c lvl)).
{ assert (RO : forall lo hi cs, 0 <= lo -> hi <= 2 ^ 64 -> Forall (chunk_ok zsegs E0 mem0 0) cs -> region_ok zsegs E0 mem0 (l_ro lo hi cs)).
  { intros lo1 hi1 cs H1 H2 H3. unfold region_ok, l_ro. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
    split; [lia|]. split; [lia|]. split; [intros o Ho; lia | exact H3]. }
  assert (RW : forall lo hi cs, rw_check B lo (Z.to_nat (hi - lo)) = true -> 0 <= lo <= hi -> hi <= 2 ^ 64 ->
    Forall (chunk_ok zsegs E0 mem0 0) cs -> region_ok zsegs E0 mem0 (l_rw lo hi cs)).
  { intros lo1 hi1 cs Hck H1 H2 H3. unfold region_ok, l_rw. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val].
    split; [lia|]. split; [lia|]. split; [| exact H3].
    intros o Ho. exact (proj1 (rw_check_sound B _ lo1 Hck ltac:(lia) ltac:(rewrite Z2Nat.id; lia) mem0 (0 + o) ltac:(rewrite Z2Nat.id; lia))). }
  assert (HRI : forall lo hi : Z, (forall a, lo <= a < hi -> p_hrV a) -> 0x10000 <= lo -> hi <= AX_page_end -> chunk_ok zsegs E0 mem0 0 (l_img lo hi))
    by (intros lo' hi' H1 H2 H3; apply img_chunk; [exact H2 | exact H3 | intros a Ha; apply HR, H1, Ha]).
  assert (HIN : forall q, In q src0_hr -> forall a, fst q <= a < snd q -> p_hrV a) by (intros q Hq a Ha; exists q; auto).
  constructor.
  { unfold region_ok, l_stack. cbn [r_base r_lo r_hi r_wlo r_whi r_chunks base_val]. rewrite Hsp0. unfold LIB_STACK in *.
    split; [lia|]. split; [lia|]. split; [| constructor]. intros o Ho. apply HWstack. unfold LIB_STACK. lia. }
  unfold p_imemV. repeat apply Forall_cons.
  - apply RO; [lia | lia|]. constructor; [| constructor; [| constructor]].
    + apply img_chunk; [unfold L_TDEB_LO, TDEB; lia | unfold L_TDEB_LO, TDEB; lia |]. intros a Ha. apply (ro_bytes mem0 Hro). left. exact Ha.
    + intros i Hi. unfold l_img in Hi |- *. cbn [c_off c_val c_len cv_len cbyte] in Hi |- *. rewrite !Z.add_0_l.
      destruct (Z.lt_ge_cases i TLEN) as [Hlt|Hge].
      * destruct (TABS L0 A0 mem0 md0 E0 HM i ltac:(cbn; unfold TLEN in *; lia)) as (b0 & Hb0 & Hm0).
        exists b0. cbn [c_off c_val cbyte] in Hb0, Hm0. rewrite Z.add_0_l in Hb0, Hm0. split; assumption.
      * destruct (seg_rom zsegs (Z_to_bv 64 (TDEB + i))) as [b0|] eqn:Eb;
          [| exfalso; exact (img_defined (TDEB + i) ltac:(unfold TDEB in *; lia) Eb)].
        exists b0. split; [unfold img_byte; exact Eb|]. rewrite (ro_bytes mem0 Hro) by (right; unfold TDEB, TLEN in *; lia). exact Eb.
  - apply RO; [lia | lia|]. constructor; [| constructor].
    apply img_chunk; [lia | lia|]. intros a Ha. apply (ro_bytes mem0 Hro). right. unfold TDEB, TLEN. lia.
  - apply RO; [lia | lia|]. apply Forall_forall. intros ch Hch. apply in_map_iff in Hch as (q & <- & Hq).
    destruct (V_RELRO_rng q Hq) as (Hq1 & Hq2).
    apply HRI; [| exact Hq1 | exact Hq2]. intros a Ha. exact (HIN q (V_RELRO_hr q Hq) a Ha).
  - apply RO; [lia | lia | constructor].
  - apply RW; [vm_compute; reflexivity | lia | lia |]. constructor; [| constructor; [| constructor]].
    + apply (l_chunk_cval E0 mem0 _ 4 _ v40); [rewrite l_denot_off0; reflexivity | lia | exact B40].
    + apply (l_chunk_cval E0 mem0 _ 4 _ v41); [rewrite l_denot_off0; reflexivity | lia | exact B41].
  - apply RO; [lia | lia|]. constructor; [| constructor].
    apply HRI; [| lia | lia]. intros a Ha. apply (HIN (CA_export_av_log_callback, (CA_export_av_log_callback + 8))); [apply in_hr_b; vm_compute; reflexivity | exact Ha].
  - apply RW; [vm_compute; reflexivity | lia | lia |]. constructor; [exact Hl | constructor].
  - apply RO; [lia | lia|]. constructor; [| constructor].
    apply HRI; [| lia | lia]. intros a Ha. apply (HIN (CA_max_alloc_size, (CA_max_alloc_size + 8))); [apply in_hr_b; vm_compute; reflexivity | exact Ha].
  - apply RW; [vm_compute; reflexivity | lia | lia |]. constructor; [exact (Hc E0) | constructor].
  - apply RO; [lia | lia | constructor].
  - apply RW; [vm_compute; reflexivity | lia | lia | constructor].
  - apply RO; [unfold L_ERRNO; lia | unfold L_ERRNO; lia | constructor].
  - apply RW; [vm_compute; reflexivity | unfold L_ERRNO; lia | unfold L_ERRNO; lia | constructor].
  - apply RO; [unfold L_ERRNO; lia | lia|]. constructor; [| constructor].
    apply HRI; [| unfold REPL_A; lia | unfold REPL_A; lia]. intros a Ha.
    apply (HIN (REPL_A, REPL_A + 4)); [apply in_hr_b; vm_compute; reflexivity | exact Ha].
  - apply Forall_nil. }
assert (HMO : mem_ok zsegs E0 mem0 (l_stack :: p_imemV c lvl)).
{ split; [vm_compute; reflexivity|]. split; [exact HROK|]. split.
  - apply stack_disj; [vm_compute; reflexivity|]. rewrite Hsp0. unfold LIB_STACK in *. lia.
  - apply abs_pw; vm_compute; reflexivity. }
assert (HS : st_okF zsegs E0 (p_entryG V_RELRO lo hi c lvl) (mkst regs0 (Z_to_bv 64 LIBPC) mem0 (seg_rom zsegs))).
{ unfold st_okF. rewrite p_entryV_eq. cbn [ms_fregs ms_pc_val ms_svc_pending ms_resv ms_fcsr ms_rom ms_regs ms_mem mkst ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts].
  split; [exact HFR|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exact Hfrm|]. split; [reflexivity|]. split; [exact HRG|]. split; [exact HMO | exact HF]. }
split; [split; [exact HS|]|].
{ split; [exact HSA|]. split; [exact HM|]. split; [exact HW|]. split; [exact HB|].
  split; [intros a s []|]. split; [constructor | intros a1 s1 a2 s2 []]. }
split; [exact Hid|]. split.
{ intros Hn0. destruct Hlive as [(X & _)|(_ & q & Hq & Hqa)]; [lia|]. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPPay.PayloadInv, A_PN, A_PIN. change (ed E0 0) with pl.
  split; [rewrite E11; exact Hn0|]. split; [rewrite E11; lia|].
  split; [exists q; rewrite E11, E10; split; [exact Hq | exact Hqa]|].
  split; [| intros a s []].
  intros i Hi. rewrite E10. rewrite E11 in Hi. apply HD. lia. }
split; [exact Hsp0|]. intros r Hin. rewrite (HRG (Z_to_bv 5 r)).
repeat (destruct Hin as [<-|Hin]; [reflexivity|]). destruct Hin.
Qed.
End e.
Print Assumptions entry_invPV_gen.

End NativeWorldImage.
