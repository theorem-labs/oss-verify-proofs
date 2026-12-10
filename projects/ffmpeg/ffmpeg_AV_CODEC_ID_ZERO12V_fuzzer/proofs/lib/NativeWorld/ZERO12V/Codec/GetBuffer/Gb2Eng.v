(* Experiment 9: the engine pieces of fuzz_get_buffer2 (0x7fa38) up to the pixel-budget check.
   g_inv   at the entry: registers atoms 0..31, FP atoms 100..131; regions: the 176-byte frame below sp (writable),
           ctx fields (+12 codec_type = 0, +16 codec (atom 200), +24 codec_id (atom 201), +136 pix_fmt = 47),
           codec->capabilities low byte (= 2, DR1), frame->width/height (atoms 202, 203), the globals
           alloc_pixels / max_alloc_pixels (atoms 204, 205; alloc_pixels writable).  Run to the call of
           avcodec_align_dimensions2 (leaf Lal; avcodec_default_get_buffer2 is a stop that is not reached).
   ga_inv  at the return point 0x7fae0: registers atoms 20 + i, the frame at sp' = rA 2 with h' (70), w' (71),
           linesize_align[0..3] = 8 and the eight saved words (61..68), ctx->pix_fmt, the globals (72, 73).
           Run to the call of av_image_fill_linesizes (leaf Lcont) or the ret (leaf Lref: the refusal). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Text.harness Require part01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBFrame EngBase.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Y216 Require Import Y216Impl0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import LibBase.
Import ListNotations.
Open Scope Z_scope.

Definition ftbl := part01.t_fuzz_get_buffer2.
Definition FG_ENTRY : Z := CA_fgb2.
Definition FG_AL_RET : Z := CA_fgb2_p0a8.
Definition FG_RET : Z := CA_fgb2_p234.

Definition gstk : YP09.region := YP09.mkRegion (Some 2%nat) (-176) 0 (-176) 0 [].
Definition gctx : YP09.region := YP09.mkRegion (Some 10%nat) 12 140 12 12
  [mkChunk 12 (CVal 4 (SLit 0)); mkChunk 16 (CVal 8 (SOff 200 0)); mkChunk 24 (CVal 4 (SOff 201 0)); mkChunk 136 (CVal 4 (SLit 47))].
Definition gcod : YP09.region := YP09.mkRegion (Some 200%nat) 24 25 24 24 [mkChunk 24 (CVal 1 (SLit 2))].
Definition gfr : YP09.region := YP09.mkRegion (Some 11%nat) 104 112 104 104
  [mkChunk 104 (CVal 4 (SOff 202 0)); mkChunk 108 (CVal 4 (SOff 203 0))].
Definition gglob : YP09.region := YP09.mkRegion None CA_alloc_pixels CA_av_cpu_count_printed CA_alloc_pixels CA_alloc_pixels
  [mkChunk CA_alloc_pixels (CVal 8 (SOff 204 0)); mkChunk CA_max_alloc_pixels (CVal 8 (SOff 205 0))].
Definition g_facts : facts := mkFacts [(200%nat, mkAF 4096 (2^47) 0); (202%nat, mkAF 1 16384 0); (203%nat, mkAF 1 16384 0)] [] [].
Definition g_inv : bx := BX (SX (mkSST FG_ENTRY h_regs frs [gstk; gctx; gcod; gfr; gglob] None g_facts) (XS [] [])) [] [] [] 210.

Definition ga_regs : list sv := map (fun i => match i with 0 => SLit 0 | _ => SOff (20 + i) 0 end)%nat (seq 0 32).
Definition gstk2 : YP09.region := YP09.mkRegion (Some 22%nat) 8 176 8 112
  ([mkChunk 8 (CVal 4 (SOff 70 0)); mkChunk 12 (CVal 4 (SOff 71 0));
   mkChunk 16 (CVal 4 (SLit 8)); mkChunk 20 (CVal 4 (SLit 8)); mkChunk 24 (CVal 4 (SLit 8)); mkChunk 28 (CVal 4 (SLit 8))] ++
   map (fun j => mkChunk (112 + 8 * Z.of_nat j) (CVal 8 (SOff (61 + j) 0))) (seq 0 8)).
Definition gctx2 : YP09.region := YP09.mkRegion (Some 29%nat) 136 140 136 136 [mkChunk 136 (CVal 4 (SLit 47))].
Definition gglob2 : YP09.region := YP09.mkRegion None CA_alloc_pixels CA_av_cpu_count_printed CA_alloc_pixels CA_max_alloc_pixels
  [mkChunk CA_alloc_pixels (CVal 8 (SOff 72 0)); mkChunk CA_max_alloc_pixels (CVal 8 (SOff 73 0))].
Definition ga_facts : facts :=
  mkFacts [(22%nat, mkAF 4096 (2^63) 0); (29%nat, mkAF 0 (2^64 - 1) 0); (70%nat, mkAF 32 16384 0); (71%nat, mkAF 16 16384 0)] [] [].
Definition ga_inv : bx := BX (SX (mkSST FG_AL_RET ga_regs frs [gstk2; gctx2; gglob2] None ga_facts) (XS [] [])) [] [] [] 200.

Section run. Context {fx : FPState}.
Definition gLeaves (segs : list Segment) : list bx :=
  Eval vm_compute in match exploreB nsegs ftbl 200 [CA_avcodec_align_dimensions2; CA_avcodec_default_get_buffer2] 4 g_inv with Some l => l | None => [] end.
Definition gaLeaves (segs : list Segment) : list bx :=
  Eval vm_compute in match exploreB nsegs ftbl 200 [CA_av_image_fill_linesizes; FG_RET] 4 ga_inv with Some l => l | None => [] end.
End run.
Definition Lal : bx := nth 0 (gLeaves []) g_inv.
Definition Lref : bx := nth 0 (gaLeaves []) ga_inv.
Definition Lcont : bx := nth 1 (gaLeaves []) ga_inv.
Section eqs. Context {fx : FPState}. Variable segs : list Segment.
Lemma gE_eq : exploreB segs ftbl 200 [CA_avcodec_align_dimensions2; CA_avcodec_default_get_buffer2] 4 g_inv = Some [Lal]. Proof. vm_compute. reflexivity. Qed.
Lemma gaE_eq : exploreB segs ftbl 200 [CA_av_image_fill_linesizes; FG_RET] 4 ga_inv = Some [Lref; Lcont]. Proof. vm_compute. reflexivity. Qed.
End eqs.

Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).

Lemma ftbl_def : ftbl = build_table Plain.M.loaded_segments FG_ENTRY 142 TEmpty. Proof. vm_compute. reflexivity. Qed.
Lemma ftbl_in_z : forallb (fun k => match clookup ftbl (FG_ENTRY + 4 * Z.of_nat k), clookup ztbl (FG_ENTRY + 4 * Z.of_nat k) with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) (seq 0 142) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ftbl_ok_z : table_ok zsegs ftbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
pose proof H as H0. rewrite ftbl_def in H0.
destruct (build_table_keys Plain.M.loaded_segments 142 FG_ENTRY TEmpty q w ltac:(unfold FG_ENTRY; lia) H0) as [H1|(k & Hk & ->)].
- unfold clookup in H1. destruct (0 <=? q); [destruct (ckey q); cbn in H1; discriminate | discriminate].
- pose proof ftbl_in_z as C. rewrite forallb_forall in C. specialize (C k (proj2 (in_seq 142 0 k) ltac:(lia))).
  rewrite H in C. destruct (clookup ztbl (FG_ENTRY + 4 * Z.of_nat k)) as [b|]; [|discriminate].
  apply Z.eqb_eq in C. subst. reflexivity.
Qed.
Lemma ret_step_g {fx : FPState} : forall E S ms, st_okF zsegs E S ms -> ss_resv S = None ->
  clookup ftbl (ss_pc S) = Some 0x8067 -> ret_ok (getr (ms_regs ms) 1) ->
  msteps zsegs ms (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs)).
Proof.
intros E S ms HS Hrv Hl Hret.
pose proof (st_okF_mkst zsegs E S ms HS Hrv) as Hms.
assert (Hf : fetch_word zsegs (Z_to_bv 64 (ss_pc S)) = Some (0x00008067%bv : bv 32)).
{ rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply ftbl_ok_z. exact Hl. }
assert (Hst : RiscvSemantics.step zsegs ms = MachineOk (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs))).
{ rewrite Hms at 1. rewrite (@step_jalr_x0 (fp_of ms) zsegs (ms_regs ms) _ (ms_mem ms) (seg_rom zsegs) _ 1%bv 0%bv (getr (ms_regs ms) 1) Hf
    ltac:(reflexivity) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.decode_ret eq_refl).
  change (bv_signed (0%bv : bv 12)) with 0. unfold ret_ok in Hret. rewrite Hret. reflexivity. }
pose proof HS as (_ & _ & Ssv & _).
eapply mst_step; [exact Ssv | exact Hst | apply mst_refl].
Qed.

(* chunks with arbitrary symbolic values, both directions *)
Lemma chunkv4_ok : forall E m base off v z, 0 <= z < 2 ^ 32 -> sv_denot E v = Z_to_bv 64 z -> fld4 m (base + off) z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 4 v)).
Proof.
intros E m base off v z Hz Hv Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte z 4 (Z.to_nat i))). split.
- cbn [cbyte]. rewrite Hv, byte4 by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma chunkv8_ok : forall E m base off v z, 0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z -> fld8 m (base + off) z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 8 v)).
Proof.
intros E m base off v z Hz Hv Hf i Hi. unfold c_len in Hi. cbn [c_val cv_len c_off] in Hi |- *.
exists (Z_to_bv 8 (le_byte z 8 (Z.to_nat i))). split.
- cbn [cbyte]. rewrite Hv. rewrite byte8 by lia. rewrite Z2Nat.id by lia. reflexivity.
- replace (base + off + i) with (base + off + Z.of_nat (Z.to_nat i)) by lia. apply Hf. lia.
Qed.
Lemma chunk_fld4 : forall E m base off v z, 0 <= z < 2 ^ 32 -> sv_denot E v = Z_to_bv 64 z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 4 v)) -> fld4 m (base + off) z.
Proof.
intros E m base off v z Hz Hv Hc k Hk. destruct (Hc (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2).
cbn [c_off c_val cbyte] in Hb1, Hb2. rewrite Hb2. injection Hb1 as <-. rewrite Hv, byte4 by lia. rewrite Nat2Z.id. reflexivity.
Qed.
Lemma chunk_fld8 : forall E m base off v z, 0 <= z < 2 ^ 64 -> sv_denot E v = Z_to_bv 64 z ->
  chunk_ok zsegs E m base (mkChunk off (CVal 8 v)) -> fld8 m (base + off) z.
Proof.
intros E m base off v z Hz Hv Hc k Hk. destruct (Hc (Z.of_nat k) ltac:(cbn; lia)) as (b & Hb1 & Hb2).
cbn [c_off c_val cbyte] in Hb1, Hb2. rewrite Hb2. injection Hb1 as <-. rewrite Hv, byte8 by lia. reflexivity.
Qed.
End NativeWorldImage.
