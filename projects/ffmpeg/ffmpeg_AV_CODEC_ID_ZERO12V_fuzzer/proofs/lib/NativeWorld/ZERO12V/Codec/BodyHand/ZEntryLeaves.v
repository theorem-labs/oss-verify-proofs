(* SCRATCH, runtime receipt pending. Entry leaves: frame, thirteen saves, register projections. *)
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

Section lv. Context {fx : FPState}.
Definition stk_shape (Lf : bx) : Prop :=
  map (fun o => svword_at (ss_mem (bss Lf)) (Some 2%nat) o) [-104; -96; -88; -80; -72; -64; -56; -48; -40; -32; -24; -16; -8] =
    map (fun n => Some (SOff n 0)) [27; 26; 25; 24; 23; 22; 21; 20; 19; 18; 9; 8; 1]%nat /\
  r_base (nth 0 (ss_mem (bss Lf)) ent_stack) = Some 2%nat /\ r_wlo (nth 0 (ss_mem (bss Lf)) ent_stack) = -176 /\
  r_whi (nth 0 (ss_mem (bss Lf)) ent_stack) = 0 /\ (0 < length (ss_mem (bss Lf)))%nat /\
  ss_resv (bss Lf) = None /\ ss_fregs (bss Lf) = frs.
Lemma ent_ten : entLeaves = map (fun i => nth i entLeaves ent_inv) (seq 0 10).
Proof. vm_compute. reflexivity. Qed.
Lemma stk_ent : forall L, In L entLeaves -> stk_shape L.
Proof.
intros L H. rewrite ent_ten in H. apply in_map_iff in H as (i & <- & Hi). apply in_seq in Hi.
destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]; try lia;
 unfold stk_shape; vm_compute; repeat split; lia.
Qed.
End lv.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Lemma ent_leaf {fx : FPState} : forall Lf regs mem xs E1 ms1,
  stk_shape Lf -> st_okB zsegs E1 Lf ms1 -> env_agree 210 (h_env regs fp_regs xs) E1 ->
  frameS (h_env regs fp_regs xs) (skB ent_inv) (xbB ent_inv) mem (ms_mem ms1) ->
  (forall a, 0 <= a < 2 ^ 64 -> ~ (spZ regs - 176 <= a < spZ regs) -> ms_mem ms1 (Z_to_bv 64 a) = mem (Z_to_bv 64 a)) /\
  (forall a, spZ regs - 176 <= a < spZ regs -> writable_at zsegs (ms_mem ms1) a) /\
  (forall j, (j < 13)%nat -> fld8 (ms_mem ms1) (spZ regs - 176 + 72 + 8 * Z.of_nat j) (bv_unsigned (sv13 regs j))).
Proof.
intros Lf regs mem xs E1 ms1 (Hsv & Hb0 & Hl0 & Hh0' & Hlen & _) HS1 HA1 Hf1.
set (sp := spZ regs).
pose proof (bv_unsigned_in_range 64 (getr regs 2)) as Rsp. change (bv_modulus 64) with (2 ^ 64) in Rsp. fold (spZ regs) sp in Rsp.
cbn [map] in Hsv. injection Hsv as V0 V1 V2 V3 V4 V5 V6 V7 V8 V9 V10 V11 V12.
pose proof HS1 as ((HF1 & _) & _).
pose proof HF1 as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
assert (EA : forall n, (n < 210)%nat -> ew E1 n = ew (h_env regs fp_regs xs) n) by exact (proj1 HA1).
assert (Ereg : forall n, (n < 32)%nat -> ew E1 n = getr regs (Z_to_bv 5 (Z.of_nat n))).
{ intros n Hn. rewrite EA by lia. apply h_ew_r. lia. }
assert (B2 : base_val E1 (Some 2%nat) = sp).
{ cbn [base_val]. rewrite (Ereg 2%nat) by lia. replace (Z_to_bv 5 (Z.of_nat 2)) with (2%bv : reg) by (apply bv_eq; reflexivity). reflexivity. }
split; [|split].
- intros a Ha Hn. apply (Hf1 a Ha). split.
  + intros t Ht. cbn in Ht. destruct Ht as [<-|[<-|[<-|[<-|[]]]]]; cbn; [|lia|lia|lia].
    replace (Z_to_bv 5 (Z.of_nat 2)) with (2%bv : reg) by (apply bv_eq; reflexivity).
    unfold sp, spZ in *. lia.
  + intros q [].
- intros a Ha. set (r0 := nth 0 (ss_mem (bss Lf)) ent_stack).
  assert (Hin : In r0 (ss_mem (bss Lf))) by (apply nth_In; exact Hlen).
  destruct (mem_ok_region zsegs E1 (ms_mem ms1) _ r0 HM1 Hin) as (_ & _ & Hwr0 & _).
  fold r0 in Hb0, Hl0, Hh0'. rewrite Hb0, Hl0, Hh0' in Hwr0. rewrite B2 in Hwr0.
  replace a with (sp + (a - sp)) by lia. apply Hwr0. lia.
- intros j Hj. unfold fld8.
  destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]; try lia;
  [ pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-104) (SOff 27 0) HM1 V0) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-96) (SOff 26 0) HM1 V1) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-88) (SOff 25 0) HM1 V2) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-80) (SOff 24 0) HM1 V3) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-72) (SOff 23 0) HM1 V4) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-64) (SOff 22 0) HM1 V5) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-56) (SOff 21 0) HM1 V6) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-48) (SOff 20 0) HM1 V7) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-40) (SOff 19 0) HM1 V8) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-32) (SOff 18 0) HM1 V9) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-24) (SOff 9 0) HM1 V10) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-16) (SOff 8 0) HM1 V11) as W
  | pose proof (svword_at_sound zsegs E1 (ms_mem ms1) _ (Some 2%nat) (-8) (SOff 1 0) HM1 V12) as W ];
  rewrite B2, denot_off0, Ereg in W by lia; cbn [sv13];
  match goal with |- word_mem _ _ ?x _ => match type of W with word_mem _ _ ?y _ => replace x with y by lia end end;
  first [exact W | (replace (Z_to_bv 5 (Z.of_nat _)) with (_ : reg) in W by (apply bv_eq; reflexivity); exact W)].
Qed.

(* a register of an entry leaf that is an entry register / an entry atom *)
Lemma leaf_r {fx : FPState} : forall Lf regs xs E1 ms1 (i n : nat), st_okB zsegs E1 Lf ms1 -> env_agree 210 (h_env regs fp_regs xs) E1 ->
  sr_get (ss_regs (bss Lf)) (Z_to_bv 5 (Z.of_nat i)) = SOff n 0 -> (i < 32)%nat -> (n < 32)%nat ->
  getr (ms_regs ms1) (Z_to_bv 5 (Z.of_nat i)) = getr regs (Z_to_bv 5 (Z.of_nat n)).
Proof.
intros Lf regs xs E1 ms1 i n HS1 HA1 Hv Hi Hn. pose proof HS1 as ((HF1 & _) & _).
pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as RR1.
transitivity (sv_denot E1 (SOff n 0)); [rewrite <- Hv; apply RR1|]. rewrite denot_off0.
rewrite (proj1 HA1) by lia. apply h_ew_r. exact Hn.
Qed.
Lemma leaf_x {fx : FPState} : forall Lf regs xs E1 ms1 (i k : nat), st_okB zsegs E1 Lf ms1 -> env_agree 210 (h_env regs fp_regs xs) E1 ->
  sr_get (ss_regs (bss Lf)) (Z_to_bv 5 (Z.of_nat i)) = SOff (200 + k) 0 -> (i < 32)%nat -> (k < 10)%nat ->
  getr (ms_regs ms1) (Z_to_bv 5 (Z.of_nat i)) = xs k.
Proof.
intros Lf regs xs E1 ms1 i k HS1 HA1 Hv Hi Hk. pose proof HS1 as ((HF1 & _) & _).
pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as RR1.
transitivity (sv_denot E1 (SOff (200 + k) 0)); [rewrite <- Hv; apply RR1|]. rewrite denot_off0.
rewrite (proj1 HA1) by lia. apply h_ew_x.
Qed.
Lemma leaf_l {fx : FPState} : forall Lf E1 ms1 (i : nat) z, st_okB zsegs E1 Lf ms1 ->
  sr_get (ss_regs (bss Lf)) (Z_to_bv 5 (Z.of_nat i)) = SLit z -> (i < 32)%nat ->
  getr (ms_regs ms1) (Z_to_bv 5 (Z.of_nat i)) = Z_to_bv 64 z.
Proof.
intros Lf E1 ms1 i z HS1 Hv Hi. pose proof HS1 as ((HF1 & _) & _).
pose proof (st_okF_regs_ok zsegs E1 _ ms1 HF1) as RR1.
transitivity (sv_denot E1 (SLit z)); [rewrite <- Hv; apply RR1|]. reflexivity.
Qed.
End NativeWorldImage.
