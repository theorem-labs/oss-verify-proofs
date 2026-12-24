(* SCRATCH; runtime receipt pending. Conditional entry lift; tag/packet separation is explicit and OPEN. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtBDef ExtBSnd ExtBLoop ExtBFrame.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngBase ZdenBase FnBaseH LibEntry.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZImpl1.
Import ListNotations.
Open Scope Z_scope.

Definition xs5 (w ht d sz t : Z) : nat -> word :=
 fun i => match i with 0 => Z_to_bv 64 w | 1 => Z_to_bv 64 ht | 2 => Z_to_bv 64 d
 | 3 => Z_to_bv 64 sz | 4 => Z_to_bv 64 t | _ => Z_to_bv 64 0 end%nat.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section e. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Variables GBS PAD : Z.
Lemma ent_lift_a {fx : FPState} : forall L A regs mem md c f g p sz w ht d t stk,
  frm_zero fp_csr -> arg_regs regs [c; f; g; p] -> call_pre_k B MR stk L A regs mem md -> 176 <= stk ->
  (forall x, (y216_cells c g p x \/ c + 28 <= x < c + 32) -> ~ scratch_k B stk regs x) ->
  0 <= t < 2 ^ 32 -> h4 (HS L A mem md) (c + 28) t ->
  (c + 32 <= p + 24 \/ p + 36 <= c + 28) ->
  0 <= PAD ->
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF PAD GBS (HS L A mem md) (c, f, g, p, sz, w, ht, d) ->
  st_okB zsegs (h_env regs fp_regs (xs5 w ht d sz t)) ent_inv (mkst regs (Z_to_bv 64 ENTRY) mem (seg_rom zsegs)).
Proof.
intros L A regs mem md c f g p sz w ht d t stk Hfrm Harg Hcp Hstk Hfp Ht Htag Htagpkt HPAD Hpre.
destruct Hcp as (HMR & HWF & Hbd & Hret & Hsp16 & Hceil & Hsp63 & Hstkw & Htp & Herr & _).
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF in Hpre.
destruct Hpre as (Hw4 & Hh4 & Hdims & Hd8 & Hs4 & Hsz & Hgot & D1 & D2 & D3 & Hc0 & Hp0 & Hp36 & Hc120 & Hd0 & Hdsz & Hrd & Hgbd & Hinit & _).
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.dims_g_rng w ht Hdims) as [Hw21 Hh21]. destruct Hdims as (Hw & Hh & _).
pose proof YM05.alloc_ceiling_val as ACV.
set (E := h_env regs fp_regs (xs5 w ht d sz t)).
assert (Ra : forall i v, nth_error [c; f; g; p] i = Some v -> (i < 8)%nat -> getr regs (Z_to_bv 5 (10 + Z.of_nat i)) = Z_to_bv 64 v) by exact Harg.
assert (B2 : base_val E (Some 2%nat) = spZ regs).
{ cbn [base_val]. unfold E. rewrite h_ew_r by lia. reflexivity. }
assert (B10 : base_val E (Some 10%nat) = c).
{ cbn [base_val]. unfold E. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 10)) with (Z_to_bv 5 (10 + Z.of_nat 0)).
  rewrite (Ra 0%nat c eq_refl ltac:(lia)). rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. }
assert (B13 : base_val E (Some 13%nat) = p).
{ cbn [base_val]. unfold E. rewrite h_ew_r by lia. change (Z_to_bv 5 (Z.of_nat 13)) with (Z_to_bv 5 (10 + Z.of_nat 3)).
  rewrite (Ra 3%nat p eq_refl ltac:(lia)). rewrite Z_to_bv_unsigned. apply bv_wrap_small. unfold bv_modulus; cbn; lia. }
assert (X0 : ew E 200 = Z_to_bv 64 w) by (unfold E; exact (h_ew_x regs fp_regs _ 0)).
assert (X1 : ew E 201 = Z_to_bv 64 ht) by (unfold E; exact (h_ew_x regs fp_regs _ 1)).
assert (X2 : ew E 202 = Z_to_bv 64 d) by (unfold E; exact (h_ew_x regs fp_regs _ 2)).
assert (X3 : ew E 203 = Z_to_bv 64 sz) by (unfold E; exact (h_ew_x regs fp_regs _ 3)).
assert (X4 : ew E 204 = Z_to_bv 64 t) by (unfold E; exact (h_ew_x regs fp_regs _ 4)).
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) in Rsp.
assert (DA : c + 120 <= spZ regs - 176 \/ spZ regs <= c + 112).
{ destruct (Z_le_gt_dec (c + 120) (spZ regs - 176)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec (spZ regs) (c + 112)) as [|G2]; [lia|]. exfalso.
  apply (Hfp (Z.max (c + 112) (spZ regs - 176))); [left; right; left; lia | left; lia]. }
assert (DP : p + 36 <= spZ regs - 176 \/ spZ regs <= p + 24).
{ destruct (Z_le_gt_dec (p + 36) (spZ regs - 176)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec (spZ regs) (p + 24)) as [|G2]; [lia|]. exfalso.
  apply (Hfp (Z.max (p + 24) (spZ regs - 176))); [left; right; right; lia | left; lia]. }
assert (DT : c + 32 <= spZ regs - 176 \/ spZ regs <= c + 28).
{ destruct (Z_le_gt_dec (c + 32) (spZ regs - 176)) as [|G]; [left; lia|]. right.
  destruct (Z_le_gt_dec (spZ regs) (c + 28)) as [|G2]; [lia|]. exfalso.
  apply (Hfp (Z.max (c + 28) (spZ regs - 176))); [right; lia | left; lia]. }
split; [split|].
- unfold st_okF. cbn [ent_inv bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
  rewrite frs_h, ent_regs_h.
  split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfrm|].
  split; [reflexivity|]. split; [apply h_regs_ok|]. split.
  + split; [reflexivity|]. split.
    * constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]].
      -- unfold region_ok. cbn [ent_stack r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B2.
         split; [lia|]. split; [lia|]. split; [intros o Ho; apply Hstkw; lia | constructor].
      -- unfold region_ok. cbn [ent_tag r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B10.
         split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         constructor; [|constructor].
         apply (chunk4_ok E _ c 28 204 t); [exact Ht | exact X4 | exact Htag].
      -- unfold region_ok. cbn [ent_avd r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B10.
         split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         constructor; [|constructor; [|constructor]].
         ++ apply (chunk4_ok E _ c 112 200 w); [lia | exact X0 | exact Hw4].
         ++ apply (chunk4_ok E _ c 116 201 ht); [lia | exact X1 | exact Hh4].
      -- unfold region_ok. cbn [ent_pkt r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B13.
         split; [lia|]. split; [lia|]. split; [intros o Ho; lia|].
         constructor; [|constructor; [|constructor]].
         ++ apply (chunk8_ok E _ p 24 202 d); [lia | exact X2 | exact Hd8].
         ++ apply (chunk4_ok E _ p 32 203 sz); [lia | exact X3 | exact Hs4].
    * cbn [pairwise_disjoint all_disjoint ent_mem]. unfold extent_disjoint.
      cbn [ent_stack ent_tag ent_avd ent_pkt r_base r_lo r_hi]. rewrite B2, B10, B13.
      split; [split; [clear - DT; lia | split; [clear - DA; lia | split; [clear - DP; lia | exact I]]]|].
      split; [split; [left; lia | split; [exact Htagpkt | exact I]]|].
      split; [split; [exact D3 | exact I]|]. split; exact I.
  + split; [|split; exact I]. cbn [atoms_ok ent_facts f_atoms]. unfold afact_ok. rewrite X0, X1, X3, X4.
    rewrite !Z_to_bv_unsigned, !bv_wrap_small by (unfold bv_modulus; cbn; lia). cbn. repeat split; lia.
- split; [constructor|]. split; [constructor|]. split; [constructor|].
  intros i j x y _ Hi. destruct i; discriminate.
- split; [constructor|]. split; constructor.
Qed.

End e.
End NativeWorldImage.
