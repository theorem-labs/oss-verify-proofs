From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
(* SCRATCH, runtime receipt pending; PLAYBOOK rule 9. Entry/leaf classification, log/buffer dispatch and complete decode composition. zero12v_at uses per-call Paux_z; zero12v_decode takes the explicitly open AUX entailment. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase CallSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Spec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvLogEnt.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Log Require Import AvLog.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.ZERO12VCodecFacts OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnWire OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWG OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonV.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.CanonWX OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import GbHarness GbFuzz2 GbFuzz3.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZBr ZEng ZTbl ZImpl1 ZSpec ZSiteTools ZEntry ZEntryLeaves ZRefusal ZEntryContract ZClassify ZTerms ZArithZ ZAux ZGbSite ZGBLocal ZLog.
Import ListNotations. Open Scope Z_scope.
Section defs. Context {fx : FPState}.
Definition gb_shape (L : bx) (stT : sv) : Prop :=
 ss_resv (bss L) = None /\ ss_fregs (bss L) = frs /\
 sr_get (ss_regs (bss L)) 1%bv = SLit GB_RET /\
 sr_get (ss_regs (bss L)) 2%bv = SOff 2 (-176) /\
 sr_get (ss_regs (bss L)) 10%bv = SOff 10 0 /\
 sr_get (ss_regs (bss L)) 11%bv = SOff 11 0 /\
 sr_get (ss_regs (bss L)) 12%bv = SLit 0 /\
 sr_get (ss_regs (bss L)) 8%bv = SOff 10 0 /\
 sr_get (ss_regs (bss L)) 9%bv = SOff 200 0 /\
 sr_get (ss_regs (bss L)) 18%bv = SOff 13 0 /\
 sr_get (ss_regs (bss L)) 19%bv = SOff 12 0 /\
 sr_get (ss_regs (bss L)) 20%bv = SOff 11 0 /\
 sr_get (ss_regs (bss L)) 23%bv = SOff 202 0 /\
 sr_get (ss_regs (bss L)) 24%bv = stT /\
 (forall n, In n [3;4]%nat -> sr_get (ss_regs (bss L)) (Z_to_bv 5 (Z.of_nat n)) = SOff n 0).
Lemma gb_shapes : forall i, (i < 10)%nat -> ss_pc (bss (EL i)) = FF_GET_BUFFER -> gb_shape (EL i) (strideT i).
Proof.
intros i Hi PC. do 10 (destruct i as [|i]; [first [
  unfold gb_shape; vm_compute; repeat split; intros n [<-|[<-|[]]]; reflexivity
 |vm_compute in PC; discriminate]|]). clear - Hi; lia.
Qed.
End defs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Section r. Context {rc : RunCeil}.
Local Notation API := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.ZAllocator.tgt_API native_image_ctx rc) (only parsing).
Local Notation SZ := (@S_zero12v native_image_ctx rc) (only parsing).
Let MR := aa_MR API. Let LAWS := aa_laws API.
Local Notation GBP := (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.FfgbEP.GBpre_jP (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbCsNeg.csn_pre native_image_ctx) av_log_pre OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer.FgbUnrefN.fu_pre_n GB_STK) (only parsing).
Local Notation SG := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Ffgb3.FfgbGenP.S_ff_get_bufferP native_image_ctx rc rowY_z rowC_z GB_STK GBP GBfp_e2 GBX_e GBfail_fuzz3 (@GBok_z native_image_ctx rc)) (only parsing).
Hypothesis GB : s_holds API SG FF_GET_BUFFER.
Theorem zero12v_at : forall s a,
 fc_pre (to_fc API SZ) s a -> Paux_z (hs s) a ->
 SR zsegs (f_entry ENTRY s) (fc_out (to_fc API SZ) s a).
Proof.
intros [fx L A regs mem md] [[[[[[[c f] g] p] sz] w] ht] d] Hpre Haux.
pose proof Hpre as ((Hfrm & Harg & Hcp) & Hfp & HY).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_zero12v] in Hfrm, Harg, Hcp, Hfp, HY.
destruct HY as (H3 & HD & HR & DP).
pose proof (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF3_cpreF _ _ _ _ H3) as Hy.
unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.PreP.cpreF in Hy.
destruct Hy as (Hw4 & Hh4 & Hdims & Hd8 & Hs4 & Hsz & Hgot & D1 & D2 & D3 & Hc0 & Hp0 & Hp36 & Hc120 & Hd0 & Hdsz & Hrd & Hgbd & Hinit & Hlog & _).
destruct (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.OkHelpP.dims_g_rng w ht Hdims) as [Rw Rh].
assert (Hwh : w*ht < 2 ^ 28) by (destruct Hdims as (DD0 & DD1 & DD2); clear - DD0 DD1 DD2; nia).
destruct (entry_from_contract L A regs mem md c f g p sz w ht d Hpre) as (t & Rt & HS0 & SP0).
set (E0 := h_env regs (@fp_regs fx) (xs5 w ht d sz t)) in *.
set (ms0 := @mkst fx regs (Z_to_bv 64 ENTRY) mem (seg_rom zsegs)) in *.
destruct (exploreB_frame zsegs dtbl ZTbl.dtbl_ok_z _ _ _ ent_inv _ E0 ms0 (entE_eq zsegs) HS0 ltac:(vm_compute; reflexivity))
 as (Lf & ms1 & E1 & HL & Hm1 & HS1 & HA1 & _ & _ & _ & Hf1).
assert (EA : forall n, (n<210)%nat -> ew E1 n = ew E0 n) by exact (proj1 HA1).
assert (U200 : u E1 200 = w) by (unfold u; rewrite EA by scalar_lia; unfold E0; rewrite (h_ew_x regs (@fp_regs fx) _ 0); apply U64; clear - Rw; lia).
assert (U201 : u E1 201 = ht) by (unfold u; rewrite EA by scalar_lia; unfold E0; rewrite (h_ew_x regs (@fp_regs fx) _ 1); apply U64; clear - Rh; lia).
assert (U203 : u E1 203 = sz) by (unfold u; rewrite EA by scalar_lia; unfold E0; rewrite (h_ew_x regs (@fp_regs fx) _ 3); apply U64; clear - Hsz; lia).
pose proof HL as HLin. rewrite ent_ten in HL. apply in_map_iff in HL as (i & <- & Hi). apply in_seq in Hi.
change (st_okB zsegs E1 (EL i) ms1) in HS1.
destruct (classify_entry zsegs i E1 ms1 w ht sz ltac:(clear - Hi; lia) HS1 U200 U201 U203 Rw Rh Hwh Hsz)
 as [(PC & HC)|(PC & HC & st & ST & SB & SP & SR & Sprod)].
- destruct (log_shapes (EL i) HLin PC) as [fmt LS].
  destruct (mr_model B MR LAWS _ _ _ _ (proj1 Hcp)) as [Hhalt [Hlazy _]].
  apply (SR_msteps zsegs ms0 ms1 md _ Hhalt Hlazy Hm1).
  exact (log_tail fx L A regs mem md c f g p sz w ht d t E1 ms1 (EL i) fmt Hpre HC LS HS1 HA1 Hf1).
- pose proof (stk_ent (EL i) HLin) as SS.
  destruct (ent_leaf (EL i) regs mem (xs5 w ht d sz t) E1 ms1 SS HS1 HA1 Hf1) as (F1 & Wstk & SAV).
  destruct (gb_shapes i ltac:(clear - Hi; lia) PC) as (RV & FP & RA & RSP & R10 & R11 & R12 & R8 & R9 & R18 & R19 & R20 & R23 & R24 & CS).
  pose proof HS1 as ((HF & _) & _). pose proof HF as (FR & _ & _ & _ & FM & _).
  assert (REG : forall a n, (a<32)%nat -> (n<32)%nat -> sr_get (ss_regs (bss (EL i))) (Z_to_bv 5 (Z.of_nat a)) = SOff n 0 ->
   getr (ms_regs ms1) (Z_to_bv 5 (Z.of_nat a)) = getr regs (Z_to_bv 5 (Z.of_nat n)))
   by (intros a n Ha Hn EQ; exact (leaf_r (EL i) regs _ E1 ms1 a n HS1 HA1 EQ Ha Hn)).
  assert (ATM : forall a k, (a<32)%nat -> (k<10)%nat -> sr_get (ss_regs (bss (EL i))) (Z_to_bv 5 (Z.of_nat a)) = SOff (200+k) 0 ->
   getr (ms_regs ms1) (Z_to_bv 5 (Z.of_nat a)) = xs5 w ht d sz t k)
   by (intros a k Ha Hk EQ; exact (leaf_x (EL i) regs _ E1 ms1 a k HS1 HA1 EQ Ha Hk)).
  unfold bss in RSP, R24.
  assert (SP1 : spZ (ms_regs ms1) = spZ regs-176).
  { unfold spZ. rewrite (st_okF_regs_ok zsegs E1 _ ms1 HF 2%bv), RSP. cbn [sv_denot]. rewrite (EA 2%nat) by scalar_lia.
    unfold E0. rewrite h_ew_r by scalar_lia. replace (Z_to_bv 5 (Z.of_nat 2)) with (2%bv : reg) by (apply bv_eq; reflexivity). fold (spZ regs). apply U64.
    pose proof Hcp as (_ & _ & _ & _ & _ & CC & SP63 & _). pose proof alloc_ceiling_val as AC. clear - CC SP63 AC; change (alloc_ceiling+8800 <= spZ regs) in CC; scalar_lia. }
  assert (S24 : getr (ms_regs ms1) 24%bv = Z_to_bv 64 st).
  { rewrite (st_okF_regs_ok zsegs E1 _ ms1 HF 24%bv), R24, ZBr.zden_ok, ST. reflexivity. }
  assert (FP1 : forall r, reg_get (@fp_regs (fp_of ms1)) r = reg_get (@fp_regs fx) r).
  { intros r. change (@fp_regs (fp_of ms1)) with (ms_fregs ms1). unfold bss in FP.
    rewrite (FR r), FP, frs_get, denot_off0, EA by (pose proof (ridx_lt32 r); clear - H; lia).
    unfold E0. rewrite h_ew_fp by apply ridx_lt32. rewrite ridx_bv. reflexivity. }
  destruct (mr_model B MR LAWS _ _ _ _ (proj1 Hcp)) as [Hhalt [Hlazy _]].
  apply (SR_msteps zsegs ms0 ms1 md _ Hhalt Hlazy Hm1).
  rewrite (st_okF_mkst zsegs E1 _ ms1 HF RV). unfold bss in PC. rewrite PC.
  apply (ZGbSite.gb_site GB ZGBLocal.GB_local fx L A regs mem md c f g p sz w ht d st (fp_of ms1) (ms_regs ms1) (ms_mem ms1)
    Hpre HC (conj SB (conj SP (conj SR Sprod))) Haux).
  + intros x Hx. rewrite <- (Z_to_bv_bv_unsigned 64 x). apply F1; [apply bv_unsigned_in_range|exact Hx].
  + exact Wstk.
  + exact SAV.
  + exact (leaf_l (EL i) E1 ms1 1 GB_RET HS1 RA ltac:(scalar_lia)).
  + exact SP1.
  + intros r [<-|[<-|[]]]; [exact (REG 3%nat 3%nat ltac:(scalar_lia) ltac:(scalar_lia) (CS 3%nat (or_introl eq_refl)))|exact (REG 4%nat 4%nat ltac:(scalar_lia) ltac:(scalar_lia) (CS 4%nat (or_intror (or_introl eq_refl))))].
  + replace (10%bv : reg) with (Z_to_bv 5 (Z.of_nat 10)) by (apply bv_eq; reflexivity). rewrite (REG 10%nat 10%nat ltac:(scalar_lia) ltac:(scalar_lia) R10). exact (Harg 0%nat c eq_refl ltac:(scalar_lia)).
  + replace (11%bv : reg) with (Z_to_bv 5 (Z.of_nat 11)) by (apply bv_eq; reflexivity). rewrite (REG 11%nat 11%nat ltac:(scalar_lia) ltac:(scalar_lia) R11). exact (Harg 1%nat f eq_refl ltac:(scalar_lia)).
  + exact (leaf_l (EL i) E1 ms1 12 0 HS1 R12 ltac:(scalar_lia)).
  + replace (8%bv : reg) with (Z_to_bv 5 (Z.of_nat 8)) by (apply bv_eq; reflexivity). rewrite (REG 8%nat 10%nat ltac:(scalar_lia) ltac:(scalar_lia) R8). exact (Harg 0%nat c eq_refl ltac:(scalar_lia)).
  + exact (ATM 9%nat 0%nat ltac:(scalar_lia) ltac:(scalar_lia) R9).
  + replace (18%bv : reg) with (Z_to_bv 5 (Z.of_nat 18)) by (apply bv_eq; reflexivity). rewrite (REG 18%nat 13%nat ltac:(scalar_lia) ltac:(scalar_lia) R18). exact (Harg 3%nat p eq_refl ltac:(scalar_lia)).
  + replace (19%bv : reg) with (Z_to_bv 5 (Z.of_nat 19)) by (apply bv_eq; reflexivity). rewrite (REG 19%nat 12%nat ltac:(scalar_lia) ltac:(scalar_lia) R19). exact (Harg 2%nat g eq_refl ltac:(scalar_lia)).
  + replace (20%bv : reg) with (Z_to_bv 5 (Z.of_nat 20)) by (apply bv_eq; reflexivity). rewrite (REG 20%nat 11%nat ltac:(scalar_lia) ltac:(scalar_lia) R20). exact (Harg 1%nat f eq_refl ltac:(scalar_lia)).
  + exact (ATM 23%nat 2%nat ltac:(scalar_lia) ltac:(scalar_lia) R23).
  + exact S24.
  + exact FP1.
  + exact FM.
Qed.
Hypothesis AUX_CALLER : @AUX native_image_ctx rc.
Theorem zero12v_holds : s_holds API SZ ENTRY.
Proof.
intros s a HP. apply (zero12v_at s a HP).
pose proof HP as ((_ & _ & HC) & _ & HS).
exact (AUX_CALLER (hs s) a (proj1 HC) HS).
Qed.
Theorem zero12v_decode : s_holds API SZ CA_decode_frame.
Proof. exact zero12v_holds. Qed.
End r.
End NativeWorldImage.
