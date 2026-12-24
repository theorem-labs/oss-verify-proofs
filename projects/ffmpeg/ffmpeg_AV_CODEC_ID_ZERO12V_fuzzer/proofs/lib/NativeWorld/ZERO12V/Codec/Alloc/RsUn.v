(* Experiment 16: av_refstruct_unref, non-NULL path, as an FnForm2 contract. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0k.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YO0g YO0q.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require YN0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlProof AlPre AlGlue PostK PmPre PmGlue AlBig4 Mset0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import MRUser FnInv.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Refuse.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallSiteK.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll AvGlueAll AvmzRun AvmzRun2.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import PmBridge AvBridgeAll Avmz AllocFacts.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import AbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK1a YP0m YP0e YP09 YP02 YP0l YP0k YP03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7 StepX EngAmo EngBr EngChunk EngY FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import Gb2Eng.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.GetBuffer Require Import AbSpec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import CallKit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import BaRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import Ba.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import RsRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import Rs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import FrRun UnRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Alloc Require Import FreeChain Fr.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
Import ListNotations.
Open Scope Z_scope.






Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation nat_to_reg := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).

(* ---------- the F-state fragment kit: state edits between engine runs ---------- *)
Section kit.
Lemma okF_fold : forall {fx : FPState} E ss ms (r : reg), bv_eqb r 0 = false -> st_okF src0segs E ss ms -> st_okF src0segs E (fold_r r ss) ms.
Proof.
intros fx E ss ms r Hr (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9). unfold fold_r.
split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|].
split; [|split; [exact H8 | exact H9]].
cbn [ss_regs ss_facts]. intros r'. destruct (decide (r' = r)) as [->|Hne].
- rewrite sr_get_set_same by exact Hr. rewrite (fold_bytes_sound E _ _ H9). exact (H7 r).
- rewrite sr_get_set_other by exact Hne. exact (H7 r').
Qed.
Lemma okF_jl : forall {fx : FPState} E ss ms (w : bv 32) (rs1 : reg) (imm : bv 12) t tgt ra,
  st_okF src0segs E ss ms -> ss_resv ss = None ->
  (forall fx' : FPState, fetch_word src0segs (Z_to_bv 64 (ss_pc ss)) = Some w) -> is_ecall w = false ->
  decode_any w = Some (Jalr 1 rs1 imm, 4%Z) -> sr_get (ss_regs ss) rs1 = SLit t ->
  v_jalr (Z_to_bv 64 t) (bv_signed imm) = Z_to_bv 64 tgt -> v_addi (Z_to_bv 64 (ss_pc ss)) 4 = Z_to_bv 64 ra ->
  exists ms', RiscvSemantics.step src0segs ms = MachineOk ms' /\ st_okF src0segs E (jl ss tgt ra) ms' /\ ms_mem ms' = ms_mem ms.
Proof.
intros fx E ss ms w rs1 imm t tgt ra HS Hrv Hf He Hd Hr Hv Ha.
pose proof (st_okF_mkst src0segs E ss ms HS Hrv) as Hms.
pose proof HS as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
assert (G : getr (ms_regs ms) rs1 = Z_to_bv 64 t) by (rewrite (H7 rs1), Hr; reflexivity).
exists (@mkst (fp_of ms) (regupd (ms_regs ms) 1 (Z_to_bv 64 ra)) (Z_to_bv 64 tgt) (ms_mem ms) (seg_rom src0segs)).
split.
{ rewrite Hms at 1. rewrite (@step_jalr_link (fp_of ms) src0segs (ms_regs ms) _ (ms_mem ms) _ w 1 rs1 imm (Z_to_bv 64 t) (Hf (fp_of ms)) He Hd eq_refl G).
  rewrite Hv, Ha. reflexivity. }
split; [|reflexivity]. unfold jl.
split; [exact H1|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact H5|]. split; [reflexivity|].
split; [exact (regs_ok_set E _ _ 1%bv _ (SLit ra) H7 eq_refl)|]. split; [exact H8 | exact H9].
Qed.
Lemma okF_jp : forall {fx : FPState} E ss ms (w : bv 32) (rs1 : reg) (imm : bv 12) t tgt,
  st_okF src0segs E ss ms -> ss_resv ss = None ->
  (forall fx' : FPState, fetch_word src0segs (Z_to_bv 64 (ss_pc ss)) = Some w) -> is_ecall w = false ->
  decode_any w = Some (Jalr 0 rs1 imm, 4%Z) -> sr_get (ss_regs ss) rs1 = SLit t ->
  v_jalr (Z_to_bv 64 t) (bv_signed imm) = Z_to_bv 64 tgt ->
  exists ms', RiscvSemantics.step src0segs ms = MachineOk ms' /\ st_okF src0segs E (jp ss tgt) ms' /\ ms_mem ms' = ms_mem ms.
Proof.
intros fx E ss ms w rs1 imm t tgt HS Hrv Hf He Hd Hr Hv.
pose proof (st_okF_mkst src0segs E ss ms HS Hrv) as Hms.
pose proof HS as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
assert (G : getr (ms_regs ms) rs1 = Z_to_bv 64 t) by (rewrite (H7 rs1), Hr; reflexivity).
exists (@mkst (fp_of ms) (ms_regs ms) (Z_to_bv 64 tgt) (ms_mem ms) (seg_rom src0segs)).
split.
{ rewrite Hms at 1. rewrite (@step_jalr_x0 (fp_of ms) src0segs (ms_regs ms) _ (ms_mem ms) _ w rs1 imm (Z_to_bv 64 t) (Hf (fp_of ms)) He Hd G).
  rewrite Hv. reflexivity. }
split; [|reflexivity]. unfold jp.
split; [exact H1|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact H5|]. split; [reflexivity|].
split; [exact H7|]. split; [exact H8 | exact H9].
Qed.
End kit.

(* ---------- av_refstruct_unref, non-NULL, refcount 1: from the entry to the tail jump into av_free ---------- *)
Section run. Context {fx : FPState} {rc : RunCeil}.
Variables (regs : bvmap 5 word) (mem : word -> option byte) (md : Model) (f opq : Z).
Let sp := spZ regs.
Let a := bv_unsigned (getr regs 10).
Definition Qru (c : config) : Prop :=
  exists (fx' : FPState) regs' mem', c = mkCfg (@mkst fx' regs' (Z_to_bv 64 AVF) mem' (seg_rom src0segs)) md /\
  frm_zero (@fp_csr fx') /\ (forall r, reg_get (@fp_regs fx') r = reg_get (@fp_regs fx) r) /\
  getr regs' 1 = getr regs 1 /\ getr regs' 2 = getr regs 2 /\ getr regs' 8 = getr regs 8 /\ getr regs' 9 = getr regs 9 /\
  getr regs' 10 = Z_to_bv 64 f /\
  (forall i, In i callee_rest -> getr regs' (nat_to_reg i) = getr regs (nat_to_reg i)) /\
  (forall x : word, ~ (sp - 32 <= bv_unsigned x < sp) -> ~ (a <= bv_unsigned x < a + 8) -> ~ (f <= bv_unsigned x < f + 72) -> mem' x = mem x) /\
  (forall y, sp - 32 <= y < sp -> writable_at src0segs mem' y) /\ (forall y, a <= y < a + 8 -> writable_at src0segs mem' y) /\
  (forall y, f <= y < f + 72 -> writable_at src0segs mem' y) /\
  (forall k, 0 <= k < 8 -> mbyte src0segs mem' (a + k) = Some (Z_to_bv 8 0)).
Theorem ru_SR : frm_zero (@fp_csr fx) -> m_halted md = None -> m_vm_lazy md = [] ->
  sp mod 16 = 0 /\ CEIL_MIN + 8192 <= sp < 2 ^ 63 -> 4096 <= a <= 2 ^ 47 -> 4096 <= f <= 2 ^ 47 -> f mod 16 = 0 -> 0 <= opq < 2 ^ 64 ->
  (forall y, sp - 32 <= y < sp -> writable_at src0segs mem y) -> (forall y, a <= y < a + 8 -> writable_at src0segs mem y) ->
  (forall y, f <= y < f + 72 -> writable_at src0segs mem y) ->
  word_mem src0segs mem a (f + 32) -> word_mem src0segs mem f 1 -> word_mem src0segs mem (f + 8) opq ->
  word_mem src0segs mem (f + 16) DDF -> word_mem src0segs mem (f + 24) AVF -> word_mem src0segs mem (f + 64) 0 ->
  a + 8 <= sp - 32 \/ sp <= a -> f + 72 <= sp - 32 -> a + 8 <= f \/ f + 72 <= a ->
  SR src0segs (mkCfg (@mkst fx regs (Z_to_bv 64 RU_ENTRY) mem (seg_rom src0segs)) md) Qru.
Proof.
intros Hfrm Hh Hl Hsp Ha Hf Hf16 Hopq Wstk Wcell Wblk Cc B0 B8 B16 B24 B64 D1 D2 D3.
set (xs := fun i : nat => match i with O => Z_to_bv 64 f | _ => Z_to_bv 64 opq end).
set (E := h_env regs (@fp_regs fx) xs).
assert (R5 : forall n : nat, (n < 32)%nat -> ew E n = getr regs (Z_to_bv 5 (Z.of_nat n))) by (intros n Hn; exact (h_ew_r regs _ xs n Hn)).
assert (EW2 : bv_unsigned (ew E 2) = sp) by (rewrite (R5 2%nat ltac:(lia)); reflexivity).
assert (EW10 : bv_unsigned (ew E 10) = a) by (rewrite (R5 10%nat ltac:(lia)); reflexivity).
assert (EWf : ew E aFb = Z_to_bv 64 f) by exact (h_ew_x regs _ xs 0).
assert (EWo : ew E aOp = Z_to_bv 64 opq) by exact (h_ew_x regs _ xs 1).
assert (EWfu : bv_unsigned (ew E aFb) = f) by (rewrite EWf; apply U64g; lia).
assert (B2v : base_val E (Some 2%nat) = sp) by exact EW2.
assert (B10v : base_val E (Some 10%nat) = a) by exact EW10.
assert (Bfv : base_val E (Some aFb) = f) by exact EWfu.
assert (HS0 : st_okF src0segs E ru0 (@mkst fx regs (Z_to_bv 64 RU_ENTRY) mem (seg_rom src0segs))).
{ unfold ru0. split; [apply h_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfrm|]. split; [reflexivity|].
  split; [apply h_regs_ok|]. split.
  - cbn [ss_mem]. split; [vm_compute; reflexivity|]. split.
    + constructor; [|constructor; [|constructor; [|constructor]]]; unfold region_ok; cbn [ru_stk ru_cell ru_blk r_base r_lo r_hi r_wlo r_whi r_chunks]; rewrite ?B2v, ?B10v, ?Bfv.
      * split; [lia|]. split; [lia|]. split; [intros o Ho; apply Wstk; lia | constructor].
      * split; [lia|]. split; [lia|]. split; [intros o Ho; apply Wcell; lia|].
        constructor; [|constructor]. apply (chunkv8_ok E _ _ 0 (SOff aFb 32) (f + 32)); [lia | cbn [sv_denot]; rewrite EWfu; reflexivity | rewrite Z.add_0_r; exact Cc].
      * split; [lia|]. split; [lia|]. split; [intros o Ho; apply Wblk; lia|].
        constructor; [|constructor; [|constructor; [|constructor; [|constructor; [|constructor]]]]].
        -- apply (chunkv8_ok E _ _ 0 (SLit 1) 1); [lia | reflexivity | rewrite Z.add_0_r; exact B0].
        -- apply (chunkv8_ok E _ _ 8 (SOff aOp 0) opq); [lia | rewrite denot_off0; exact EWo | exact B8].
        -- apply (chunkv8_ok E _ _ 16 (SLit DDF) DDF); [unfold DDF; lia | reflexivity | exact B16].
        -- apply (chunkv8_ok E _ _ 24 (SLit AVF) AVF); [unfold AVF; lia | reflexivity | exact B24].
        -- apply (chunkv8_ok E _ _ 64 (SLit 0) 0); [lia | reflexivity | exact B64].
    + cbn [pairwise_disjoint all_disjoint]. unfold extent_disjoint. cbn [ru_stk ru_cell ru_blk r_base r_lo r_hi]. rewrite B2v, B10v, Bfv. repeat split; lia.
  - cbn [ss_facts]. split; [| cbn; tauto]. cbn [atoms_ok ruG f_atoms]. unfold afact_ok, spf, pf10. cbn [af_lo af_hi af_al2 fst snd].
    rewrite EW2, EW10, EWfu. change (2 ^ 4) with 16. change (2 ^ 0) with 1. rewrite Z.mod_1_r. repeat split; lia. }
destruct ru_chain_ok as (S1 & P1 & S2 & P2 & V2 & R2 & S3 & P3 & V3 & R3 & S4 & P4 & V4 & R4 & FR & CL & CR & (cs & CM)).
destruct ru_e as (Ec & Er & Ej). destruct ru_v_call as [Vc1 Vc2].
(* run 1, fold *)
destruct (sym_run_toY_sound src0segs src0tbl src0tbl_ok 200 RU_FOLD E ru0 (fst ru_r1) (snd ru_r1) _ HS0 (surjective_pairing _)) as (ms1 & M1 & K1 & _ & F1).
rewrite S1 in K1. pose proof (okF_fold E _ ms1 8%bv eq_refl K1) as K1'. change (fold_r 8 (fst ru_r1)) with ru1 in K1'.
(* run 2, jalr a2 -> decode_data_free *)
destruct (sym_run_toY_sound src0segs src0tbl src0tbl_ok 200 RU_CALL E ru1 (fst ru_r2) (snd ru_r2) _ K1' (surjective_pairing _)) as (ms2 & M2 & K2 & _ & F2).
rewrite S2 in K2.
destruct (okF_jl E (fst ru_r2) ms2 RU_W_CALL 12%bv 0%bv DDF DDF RU_BACK K2 V2 ltac:(intros fx'; rewrite P2; exact fetch_ru_call) Ec ru_d_call R2 Vc1
  ltac:(rewrite P2; exact Vc2)) as (ms2' & St2 & K2' & Me2).
change (jl (fst ru_r2) DDF RU_BACK) with ru2 in K2'.
(* run 3, ret *)
destruct (sym_run_toY_sound src0segs src0tbl src0tbl_ok 200 DDF_RET E ru2 (fst ru_r3) (snd ru_r3) _ K2' (surjective_pairing _)) as (ms3 & M3 & K3 & _ & F3).
rewrite S3 in K3.
destruct (okF_jp E (fst ru_r3) ms3 RU_W_RET 1%bv 0%bv RU_BACK RU_BACK K3 V3 ltac:(intros fx'; rewrite P3; exact fetch_ru_ret) Er ru_d_ret R3 ru_v_ret) as (ms3' & St3 & K3' & Me3).
change (jp (fst ru_r3) RU_BACK) with ru3 in K3'.
(* run 4, jr t1 -> av_free *)
destruct (sym_run_toY_sound src0segs src0tbl src0tbl_ok 200 RU_JR E ru3 (fst ru_r4) (snd ru_r4) _ K3' (surjective_pairing _)) as (ms4 & M4 & K4 & _ & F4).
rewrite S4 in K4.
destruct (okF_jp E (fst ru_r4) ms4 RU_W_JR 6%bv 0%bv AVF AVF K4 V4 ltac:(intros fx'; rewrite P4; exact fetch_ru_jr) Ej ru_d_jr R4 ru_v_jr) as (ms4' & St4 & K4' & Me4).
change (jp (fst ru_r4) AVF) with ru4 in K4'.
eapply SR_msteps; [exact Hh | exact Hl | exact M1|].
eapply SR_msteps; [exact Hh | exact Hl | exact M2|].
eapply SR_step; [exact Hh | exact Hl | exact (proj1 (proj2 (proj2 K2))) | exact St2|].
eapply SR_msteps; [exact Hh | exact Hl | exact M3|].
eapply SR_step; [exact Hh | exact Hl | exact (proj1 (proj2 (proj2 K3))) | exact St3|].
eapply SR_msteps; [exact Hh | exact Hl | exact M4|].
eapply SR_step; [exact Hh | exact Hl | exact (proj1 (proj2 (proj2 K4))) | exact St4|].
apply SR_ret.
pose proof (st_okF_mkst src0segs E ru4 ms4' K4' eq_refl) as Hms. change (ss_pc ru4) with AVF in Hms.
pose proof K4' as (Q1 & _ & _ & _ & Q5 & _ & Q7 & Q8 & _).
assert (SK1 : skeleton (ss_mem ru1) = skeleton (ss_mem ru0)) by (vm_compute; reflexivity).
assert (SK2 : skeleton (ss_mem ru2) = skeleton (ss_mem ru0)) by (vm_compute; reflexivity).
assert (SK3 : skeleton (ss_mem ru3) = skeleton (ss_mem ru0)) by (vm_compute; reflexivity).
assert (WR : forall y, in_wrange E (ss_mem ru0) y -> (sp - 32 <= y < sp) \/ (a <= y < a + 8) \/ (f <= y < f + 72)).
{ intros y (r & Hr & Hy). cbn [ss_mem ru0 In] in Hr.
  destruct Hr as [<- | [<- | [<- | []]]]; cbn [ru_stk ru_cell ru_blk r_base r_wlo r_whi] in Hy; rewrite ?B2v, ?B10v, ?Bfv in Hy; lia. }
assert (FRM : forall x : word, ~ in_wrange E (ss_mem ru0) (bv_unsigned x) -> ms_mem ms4' x = mem x).
{ intros x Hx. rewrite Me4, (F4 x), Me3, (F3 x), Me2, (F2 x); [exact (F1 x Hx) | | |].
  - intros Hw. apply Hx. exact (in_wrange_skeleton E _ _ _ SK1 Hw).
  - intros Hw. apply Hx. exact (in_wrange_skeleton E _ _ _ SK2 Hw).
  - intros Hw. apply Hx. exact (in_wrange_skeleton E _ _ _ SK3 Hw). }
rewrite CM in Q8. destruct Q8 as (_ & Hok & _).
inversion Hok as [|? ? Hr1 Hok2]; subst. inversion Hok2 as [|? ? Hr2 Hok3]; subst. inversion Hok3 as [|? ? Hr3 _]; subst.
destruct Hr1 as (_ & _ & Hw1 & _). destruct Hr2 as (_ & _ & Hw2 & Hc2). destruct Hr3 as (_ & _ & Hw3 & _).
cbn [ru_stk' ru_cell' r_base r_wlo r_whi r_chunks] in Hw1, Hw2, Hc2, Hw3. rewrite B2v in Hw1. rewrite B10v in Hw2, Hc2. rewrite Bfv in Hw3.
assert (RG : forall (r : reg) e, In (r, e) l_ru -> getr (ms_regs ms4') r = sv_denot E e).
{ intros r e Hin. rewrite forallb_forall in CL. pose proof (CL _ Hin) as Qe. cbn [fst snd] in Qe. apply sv_eqb_eq in Qe. rewrite (Q7 r), Qe. reflexivity. }
assert (L5 : forall n : nat, (n < 32)%nat -> forall r : reg, r = Z_to_bv 5 (Z.of_nat n) -> sv_denot E (SOff n 0) = getr regs r)
  by (intros n Hn r ->; rewrite denot_off0; exact (R5 n Hn)).
exists (fp_of ms4'), (ms_regs ms4'), (ms_mem ms4'). split; [f_equal; exact Hms|].
split; [exact Q5|].
split; [intros r; rewrite FR in Q1; exact (eq_trans (Q1 r) (eq_sym (h_fregs_ok regs (@fp_regs fx) xs r)))|].
split; [rewrite (RG 1%bv _ ltac:(cbn; tauto)); apply (L5 1%nat ltac:(lia)); apply bv_eq; reflexivity|].
split; [rewrite (RG 2%bv _ ltac:(cbn; tauto)); apply (L5 2%nat ltac:(lia)); apply bv_eq; reflexivity|].
split; [rewrite (RG 8%bv _ ltac:(cbn; tauto)); apply (L5 8%nat ltac:(lia)); apply bv_eq; reflexivity|].
split; [rewrite (RG 9%bv _ ltac:(cbn; tauto)); apply (L5 9%nat ltac:(lia)); apply bv_eq; reflexivity|].
split; [rewrite (RG 10%bv _ ltac:(cbn; tauto)), denot_off0; exact EWf|].
split.
{ intros i Hi. rewrite forallb_forall in CR. pose proof (CR i Hi) as Qe. apply sv_eqb_eq in Qe. rewrite (Q7 _), Qe.
  apply (L5 i); [unfold callee_rest in Hi; cbn in Hi; lia|]. unfold callee_rest in Hi. cbn [In] in Hi. apply bv_eq.
  repeat (destruct Hi as [<- | Hi]; [reflexivity|]). destruct Hi. }
split.
{ intros x N1 N2 N3. apply FRM. intros Hw. destruct (WR _ Hw) as [W|[W|W]]; tauto. }
split; [intros y Hy; replace y with (sp + (y - sp)) by lia; apply Hw1; lia|].
split; [intros y Hy; replace y with (a + (y - a)) by lia; apply Hw2; lia|].
split; [intros y Hy; replace y with (f + (y - f)) by lia; apply Hw3; lia|].
intros k Hk. rewrite Forall_forall in Hc2.
assert (C : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7) by lia.
destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];
  match goal with |- mbyte _ _ (_ + ?K) = _ =>
    destruct (Hc2 (mkChunk K (CVal 1 (SLit 0))) ltac:(cbn [In]; repeat (first [left; reflexivity | right])) 0 ltac:(cbn; lia)) as (b0 & Hb1 & Hb2) end;
  cbn [c_off c_val cbyte] in Hb1, Hb2; injection Hb1 as <-; rewrite Z.add_0_r in Hb2; exact Hb2.
Qed.
End run.

Section d. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis AFH : s_holds API (@S_free2 native_image_ctx rc) AVF.

Lemma le_byte0 : forall w k, le_byte 0 w k = 0.
Proof. intros w k. unfold le_byte. rewrite Z.mod_0_l by (apply Z.pow_nonzero; lia). rewrite Z.shiftr_0_l. reflexivity. Qed.

(* where the pointer cell may live: the caller's stack (above the ceiling) or a live block *)
Definition cell_in (h : hstate) (a : Z) : Prop :=
  alloc_ceiling <= a \/ exists q k, In (q, k) (user_blocks (h_A h)) /\ ptr_addr (h_L h) q <= a /\ a + 8 <= ptr_addr (h_L h) q + k.

(* av_refstruct_unref(objp) with *objp = f + 32, the RefCount block (p, 72) at f: refcount 1, opaque opq,
   free_cb = decode_data_free, free = av_free, and the object's hwaccel_priv_free (f + 64) NULL.  The block is freed
   and *objp := NULL.  This is the second outcome of the harness rule ZERO12VRules.R_rsu2. *)
Definition S_refstruct_unref1 : scontract (Z * Z * Z * rbound) :=
  SC 8192 (fun x => let '(a, _, _, _) := x in [a]) (fun _ x y => let '(a, _, _, _) := x in a <= y < a + 8)
     (fun h x => let '(a, f, opq, b) := x in
        4096 <= a <= 2 ^ 47 /\ 0 <= opq < 2 ^ 64 /\
        (exists p, In (p, 72) (user_blocks (h_A h)) /\ ptr_addr (h_L h) p = f) /\
        h8 h a (f + 32) /\ h8 h f 1 /\ h8 h (f + 8) opq /\ h8 h (f + 16) DDF /\ h8 h (f + 24) AVF /\ h8 h (f + 64) 0 /\
        (forall k, 0 <= k < 8 -> writable_at zsegs (h_mem h) (a + k)) /\ cell_in h a /\
        (a + 8 <= f \/ f + 72 <= a) /\ res_ok (h_A h) b)
     (fun h x h' r => let '(a, f, opq, b) := x in exists p l1 l2,
        user_blocks (h_A h) = l1 ++ (p, 72) :: l2 /\ user_blocks (h_A h') = l1 ++ l2 /\ ptr_addr (h_L h) p = f /\
        res_ok (h_A h') (rb_free b 72) /\ fstep (h_A h) p 72 (h_A h') /\
        hframe (fun y => (a <= y < a + 8) \/ (f <= y < f + 72)) (fun _ => False) h h' /\
        h8 h' a 0)
     s_noexit.

Theorem av_refstruct_unref1_holds : s_holds API S_refstruct_unref1 RU_ENTRY.
Proof.
intros [fx L A regs mem md] [[[a f] opq] b] ((Hfrm & Harg & Hcp) & Hfp & (Ha & Hopq & (p & Hin & Hpa) & Cc & B0 & B8 & B16 & B24 & B64 & Wc & Hcell & D3 & HR)).
cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk sc_a sc_fp sc_pre S_refstruct_unref1] in *.
unfold h8, fld8 in Cc, B0, B8, B16, B24, B64. cbn [h_mem] in Cc, B0, B8, B16, B24, B64.
unfold cell_in in Hcell. cbn [hs h_L h_A s_L s_A] in Hcell.
assert (H10 : getr regs 10 = Z_to_bv 64 a) by (apply (argn regs _ 0%nat a _ Harg eq_refl ltac:(lia)); apply bv_eq; reflexivity).
pose proof Hcp as (HMR0 & HWF0 & Hbd0 & Hret & Hal & Hceil & Hsp63 & Hstk & Htp & Herr & Hauxv).
destruct (mr_model B MR LAWS _ _ _ _ HMR0) as (Hh & Hlz & Hmat).
pose proof YM05.alloc_ceiling_val as ACV. pose proof (@errno_low native_image_ctx) as EL.
pose proof (mr_blocks_range B MR LAWS L A mem md p 72 HMR0 Hin) as [Rp1 Rp2]. rewrite Hpa in Rp1, Rp2.
pose proof (mr_blocks_aligned B MR LAWS L A mem md p 72 HMR0 Hin) as Hf16. rewrite Hpa in Hf16.
assert (Hini : st_init_done A = true) by exact (init_done_of_block A (p, 72) HWF0 Hin).
assert (Ea : bv_unsigned (getr regs 10) = a) by (rewrite H10; apply U64g; lia).
set (sp := spZ regs) in *.
assert (D1 : a + 8 <= sp - 8192 \/ sp <= a).
{ destruct (Z_le_gt_dec sp a) as [|G]; [right; assumption|]. left.
  destruct (Z_le_gt_dec (a + 8) (sp - 8192)) as [|G2]; [assumption|]. exfalso.
  apply (Hfp (Z.max a (sp - 8192)) ltac:(lia)). left. fold sp. lia. }
assert (Ncell : forall y, a <= y < a + 8 -> ~ owned B L A y).
{ intros y Hy. destruct Hcell as [Hc|(q & k & Hq & Q1 & Q2)]; [apply (high_not_owned API L A mem md y HMR0); lia|].
  destruct (mr_blocks B MR LAWS L A mem md q k (y - ptr_addr L q) HMR0 Hq ltac:(lia)) as (_ & _ & _ & Hno).
  replace (ptr_addr L q + (y - ptr_addr L q)) with y in Hno by lia. exact Hno. }
unfold f_entry, f_at. cbn [s_fx s_regs s_mem s_md].
eapply SR_bind.
{ apply (@ru_SR fx regs mem md f opq Hfrm Hh Hlz).
  - split; [exact Hal | fold sp; lia].
  - rewrite Ea. exact Ha.
  - lia.
  - exact Hf16.
  - exact Hopq.
  - intros y Hy. apply Hstk. fold sp in Hy |- *. lia.
  - rewrite Ea. intros y Hy. replace y with (a + (y - a)) by lia. apply Wc. lia.
  - intros y Hy. rewrite <- Hpa in Hy. replace y with (ptr_addr L p + (y - ptr_addr L p)) by lia.
    exact (user_writable API L A mem md p 72 (y - ptr_addr L p) HMR0 Hin ltac:(lia)).
  - rewrite Ea. exact Cc.
  - exact B0. - exact B8. - exact B16. - exact B24. - exact B64.
  - rewrite Ea. fold sp. lia.
  - fold sp. lia.
  - rewrite Ea. exact D3. }
intros c' (fx' & regs' & mem' & -> & Hfrm' & Hfx' & G1 & G2 & G8 & G9 & G10 & GC & Fm & Wf & Wcl & Wb & Zc).
fold sp in Fm, Wf. rewrite Ea in Fm, Wcl, Zc.
set (W := fun y : Z => (sp - 32 <= y < sp) \/ (a <= y < a + 8) \/ (f <= y < f + 72)).
assert (E01 : forall y, 0 <= y < 2 ^ 64 -> ~ W y -> eqv mem mem' y).
{ intros y Hy Hn. apply eqv_w. unfold W in Hn. apply Fm; rewrite U64g by lia; lia. }
assert (SPE : spZ regs' = sp) by (unfold spZ; rewrite G2; reflexivity).
assert (SCE : forall x, scratch_k B 8192 regs' x <-> scratch_k B 8192 regs x) by (intros x; unfold scratch_k; rewrite SPE; fold sp; tauto).
assert (SCR : forall x, scratch_k B 8192 regs x <-> ((sp - 8192 <= x < sp) \/ (errno_addr B <= x < errno_addr B + 4))) by (intros x; unfold scratch_k; fold sp; tauto).
assert (PR1 : regs_preserved regs regs') by exact (pres_intro regs regs' G2 G8 G9 GC).
assert (NWe : forall x, errno_addr B <= x < errno_addr B + 4 -> ~ W x).
{ intros x Hx [Hw|[Hw|Hw]]; [lia | |].
  - apply (Hfp x Hw). right. exact Hx.
  - rewrite <- Hpa in Hw. exact (errno_blk API AX L A mem md p 72 (x - ptr_addr L p) HMR0 Hin ltac:(lia) ltac:(lia)). }
assert (HMR1 : MR L A mem' md).
{ apply (MR_after API AX L A mem mem' md W HMR0); [intros y; unfold W; lia | | |].
  - intros x Hx. unfold W in Hx. apply Fm; lia.
  - intros y [Hs|[Hs|Hs]]; [apply (high_not_owned API L A mem md y HMR0); lia | exact (Ncell y Hs) |].
    rewrite <- Hpa in Hs. destruct (mr_blocks B MR LAWS L A mem md p 72 (y - ptr_addr L p) HMR0 Hin ltac:(lia)) as (_ & _ & _ & Hno).
    replace (ptr_addr L p + (y - ptr_addr L p)) with y in Hno by lia. exact Hno.
  - intros y [Hs|[Hs|Hs]] _; [apply Wf; exact Hs | apply Wcl; exact Hs | apply Wb; exact Hs]. }
set (s1 := FS fx' L A regs' mem' md).
assert (Hpre1 : fc_pre (to_fc API (@S_free2 native_image_ctx rc)) s1 (f, 72, b)).
{ split; [split; [exact Hfrm' | split]|split]; cbn [s1 s_fx s_L s_A s_regs s_mem s_md hs sc_stk sc_a sc_fp sc_pre S_free2].
  - apply arg1. exact G10.
  - apply (next_pre API ALLOC_STACK L A regs' mem' md HMR1 HWF0 Hbd0 Hini).
    + rewrite G1. exact Hret.
    + rewrite SPE. exact Hal.
    + rewrite SPE. exact Hceil.
    + rewrite SPE. exact Hsp63.
    + intros x Hx. apply SCE in Hx. pose proof (proj1 (SCR x) Hx) as Hx'.
      destruct Hx' as [Hs|Hs].
      * destruct (Z_lt_dec x (sp - 32)) as [Hl|Hg]; [|apply Wf; lia].
        assert (Nw : ~ W x) by (unfold W; intros [Hw|[Hw|Hw]]; [lia | exact (Hfp x Hw (or_introl Hs)) | lia]).
        apply (proj2 (E01 x ltac:(lia) Nw)). apply Hstk. exact Hs.
      * apply (proj2 (E01 x ltac:(lia) (NWe x Hs))). apply Herr. exact Hs.
    + exact (eq_trans (GC 4%nat ltac:(cbn; tauto)) Htp).
  - intros x [].
  - exists p. split; [exact Hin|]. split; [exact Hpa | exact HR]. }
change (mkCfg (@mkst fx' regs' (Z_to_bv 64 AVF) mem' (seg_rom zsegs)) md) with (f_entry AVF s1).
eapply SR_mono; [exact (AFH s1 (f, 72, b) Hpre1)|].
intros c'' (s2 & [(-> & (Hstd & Hscr & (h' & Hoff & Hr))) | (xpc & _ & _ & (h' & _ & Hex))]); [|destruct Hex].
destruct s2 as [fx2 L2 A2 regs2 mem2 md2]. destruct Hstd as ((Hfrm2 & Hfx2) & PRS2 & HMR2).
destruct Hoff as (OL & OA & Omd & Om). subst s1. cbn [s_fx s_L s_A s_regs s_mem s_md hs h_L h_A h_mem h_md sc_stk S_free2] in *.
cbv beta iota delta [sc_ret S_free2] in Hr.
destruct Hr as (p' & l1 & l2 & E1 & E2 & Hpa' & HR' & Hfs & HF).
destruct h' as [hL hA hm hmd]. cbn [h_L h_A h_mem h_md] in *. subst hL hA hmd.
destruct HF as (HWF2 & Hbd2 & Hlay & Hadr & Hvm & Hmem & Hblk). cbn [hs h_L h_A h_mem h_md s_L s_A s_mem s_md] in *.
exists (FS fx2 L2 A2 regs2 mem2 md2). left. split; [unfold f_at; cbn [s_regs]; rewrite G1; reflexivity|].
split; [split; [split; [exact Hfrm2 | intros r; rewrite Hfx2; exact (Hfx' r)] | split; [|exact HMR2]]|].
{ intros k Hk. exact (eq_trans (PRS2 k Hk) (PR1 k Hk)). }
split; [intros x Hx; apply Hscr; apply SCE; exact Hx|].
exists (HS L2 A2 (view 8192 regs mem hm) md2). split.
{ split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros x Hx Hns. cbn [h_mem s_mem s_regs].
  destruct (view_out 8192 regs mem hm x Hx Hns) as [V1 V2]. destruct (Om x Hx ltac:(intros Q; apply Hns; apply SCE; exact Q)) as [O1 O2].
  split; [rewrite V1; exact O1 | tauto]. }
cbn [h_L h_A h_mem h_md sc_ret S_refstruct_unref1].
exists p', l1, l2. split; [exact E1|]. split; [exact E2|]. split; [exact Hpa'|]. split; [exact HR'|]. split; [exact Hfs|].
assert (VW : forall y, 0 <= y < 2 ^ 64 -> ~ scratch_k B 8192 regs y -> eqv hm (view 8192 regs mem hm) y) by (intros y Hy Hn; exact (view_out 8192 regs mem hm y Hy Hn)).
split.
- split; [exact HWF2|]. split; [exact Hbd2|]. split; [exact Hlay|]. split; [exact Hadr|]. split; [exact Hvm|]. split.
  + intros y Hy N1 N2 _ Nfp. assert (Hy0 : 0 <= y < 2 ^ 64) by (destruct Hy as [Hy|Hy]; [lia | pose proof (img_rng y Hy); lia]).
    destruct (scb 8192 regs y) eqn:Hb; [exact (view_in 8192 regs mem hm y Hy0 (proj1 (scb_true _ _ _) Hb))|].
    pose proof (proj1 (scb_false _ _ _) Hb) as Hns.
    assert (Nw : ~ W y) by (unfold W; intros [Hw|Hw]; [apply Hns; left; fold sp; lia | exact (Nfp Hw)]).
    refine (eqv_trans _ _ _ _ (E01 y Hy0 Nw) (eqv_trans _ _ _ _ _ (VW y Hy0 Hns))).
    exact (Hmem y Hy N1 N2 (fun q => q) ltac:(intros Q; apply Nfp; right; exact Q)).
  + intros q k i Hq Hq' Hi Nfp. cbn [hs h_mem h_L h_A s_L s_A s_mem] in *. pose proof (mr_blocks_range B MR LAWS L A mem md q k HMR0 Hq) as [Rq1 Rq2].
    assert (Hy0 : 0 <= ptr_addr L q + i < 2 ^ 64) by lia.
    destruct (scb 8192 regs (ptr_addr L q + i)) eqn:Hb; [exact (proj1 (view_in 8192 regs mem hm _ Hy0 (proj1 (scb_true _ _ _) Hb)))|].
    pose proof (proj1 (scb_false _ _ _) Hb) as Hns.
    assert (Nw : ~ W (ptr_addr L q + i)) by (unfold W; intros [Hw|Hw]; [lia | exact (Nfp Hw)]).
    rewrite (proj1 (VW _ Hy0 Hns)). rewrite (Hblk q k i Hq Hq' Hi ltac:(intros Q; apply Nfp; right; exact Q)).
    exact (proj1 (E01 _ Hy0 Nw)).
- unfold h8, fld8. cbn [hs h_mem h_L h_A s_L s_A s_mem]. intros k Hk. rewrite le_byte0.
  assert (Hk8 : 0 <= Z.of_nat k < 8) by lia.
  assert (Hns : ~ scratch_k B 8192 regs (a + Z.of_nat k)) by (apply Hfp; lia).
  rewrite (proj1 (VW (a + Z.of_nat k) ltac:(lia) Hns)).
  refine (eq_trans _ (Zc (Z.of_nat k) Hk8)).
  assert (Nb : ~ (f <= a + Z.of_nat k < f + 72)) by lia.
  destruct Hcell as [Hc|(q & kq & Hq & Q1 & Q2)].
  + assert (Hc' : alloc_ceiling <= a + Z.of_nat k < 2 ^ 64) by lia.
    exact (proj1 (Hmem (a + Z.of_nat k) (or_introl Hc') (high_not_owned API L A mem' md (a + Z.of_nat k) HMR1 ltac:(lia)) (high_not_owned API L2 A2 mem2 md2 (a + Z.of_nat k) HMR2 ltac:(lia)) (fun q => q) Nb)).
  + assert (Hne : (q, kq) <> (p', 72)).
    { intros Eq. injection Eq as -> ->. rewrite Hpa' in Q1, Q2. lia. }
    assert (Hq' : In (q, kq) (user_blocks A2)).
    { rewrite E2. rewrite E1 in Hq. apply in_app_or in Hq as [Hq|[Hq|Hq]]; [apply in_or_app; left; exact Hq | exfalso; apply Hne; symmetry; exact Hq | apply in_or_app; right; exact Hq]. }
    replace (a + Z.of_nat k) with (ptr_addr L q + (a + Z.of_nat k - ptr_addr L q)) by lia.
    apply (Hblk q kq (a + Z.of_nat k - ptr_addr L q) Hq Hq' ltac:(lia)).
    replace (ptr_addr L q + (a + Z.of_nat k - ptr_addr L q)) with (a + Z.of_nat k) by lia. exact Nb.
Qed.
End d.
End NativeWorldImage.
Print Assumptions av_refstruct_unref1_holds.
