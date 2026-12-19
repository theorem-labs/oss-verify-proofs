From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.BodyHand Require Import ZScalar.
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


Definition stk176_ro : YP09.region := YP09.mkRegion (Some (rA 2)) 0 176 0 0
  (map (fun j => YP09.mkChunk (72 + 8 * Z.of_nat j) (YP09.CVal 8 (SOff (61+j) 0))) (seq 0 13)).
Section defs. Context {fx : FPState}.
Definition rs_ro : bx := BX (SX (mkSST LOG_RET post_regs frs [stk176_ro] None (mkFacts [] [] [])) (XS [] [])) [] [] [] FL.
Definition rf_ro : bx := BX (SX (mkSST GB_RET post_regs frs [stk176_ro] None
 (mkFacts [] [mkAC BC_LT (SOff (rA 10) 0) (SLit 0)] [])) (XS [] [])) [] [] [] FL.
Definition rs_ro_leaves : list bx := Eval vm_compute in match exploreB [] dtbl 200 [RET_PC] 4 rs_ro with Some ls => ls | None => [] end.
Definition rf_ro_leaves : list bx := Eval vm_compute in match exploreB [] dtbl 200 [RET_PC] 4 rf_ro with Some ls => ls | None => [] end.
Definition Lrs : bx := nth 0 rs_ro_leaves rs_ro.
Definition Lrf : bx := nth 0 rf_ro_leaves rf_ro.
Lemma rs_one : rs_ro_leaves = [Lrs]. Proof. vm_compute. reflexivity. Qed.
Lemma rf_one : rf_ro_leaves = [Lrf]. Proof. vm_compute. reflexivity. Qed.
Lemma epi_Lrs : epi_regs_of (ss_regs (bss Lrs)) = epi_pat13. Proof. vm_compute. reflexivity. Qed.
Lemma epi_Lrf : epi_regs_of (ss_regs (bss Lrf)) = epi_pat13. Proof. vm_compute. reflexivity. Qed.
Lemma rs_ro_eq : forall segs, exploreB segs dtbl 200 [RET_PC] 4 rs_ro = Some rs_ro_leaves. Proof. intro; vm_compute; reflexivity. Qed.
Lemma rf_ro_eq : forall segs, exploreB segs dtbl 200 [RET_PC] 4 rf_ro = Some rf_ro_leaves. Proof. intro; vm_compute; reflexivity. Qed.
End defs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Lemma rs_lift_ro {fx : FPState} : forall regs mem sv (pc : Z) (G : facts),
  frm_zero fp_csr -> 0 <= spZ regs -> spZ regs + 176 <= 2 ^ 64 ->
  (forall j, (j < 13)%nat -> fld8 mem (spZ regs + 72 + 8 * Z.of_nat j) (bv_unsigned (sv j))) ->
  facts_ok (env_rs13 regs fp_regs sv) G ->
  st_okB zsegs (env_rs13 regs fp_regs sv) (BX (SX (mkSST pc post_regs frs [stk176_ro] None G) (XS [] [])) [] [] [] FL)
    (mkst regs (Z_to_bv 64 pc) mem (seg_rom zsegs)).
Proof.
intros regs mem sv pc G Hfrm H0 H48 Hw HG.
set (E := env_rs13 regs fp_regs sv).
assert (B2 : base_val E (Some (rA 2)) = spZ regs) by reflexivity.
split; [split|].
- unfold st_okF. cbn [bss bx_e sx_ss ss_fregs ss_pc ss_resv ss_regs ss_mem ss_facts resv_denot].
  split; [apply rs13_fregs_ok|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfrm|].
  split; [reflexivity|]. split; [apply rs13_regs_ok|]. split; [|exact HG].
  apply mem_ok_one; [reflexivity|]. unfold region_ok. cbn [stk176_ro r_base r_lo r_hi r_wlo r_whi r_chunks]. rewrite B2.
  split; [scalar_lia|]. split; [scalar_lia|]. split; [intros i Hi; cbn in Hi; scalar_lia|].
  apply Forall_forall. intros ch Hin. apply in_map_iff in Hin as (j & <- & Hj). apply in_seq in Hj.
  assert (Ej : ew E (61 + j) = Z_to_bv 64 (bv_unsigned (sv j))).
  { rewrite Z_to_bv_bv_unsigned. unfold E, env_rs13. cbn [ew].
    destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]; try scalar_lia; reflexivity. }
  apply (chunk8_ok E mem (spZ regs) _ _ (bv_unsigned (sv j))); [apply bv_unsigned_in_range | exact Ej |].
  replace (spZ regs + (72 + 8 * Z.of_nat j)) with (spZ regs + 72 + 8 * Z.of_nat j) by scalar_lia.
  apply Hw. scalar_lia.
- split; [constructor|]. split; [constructor|]. split; [constructor|]. intros i j x y _ Hi. destruct i; discriminate.
- split; [constructor|]. split; constructor.
Qed.
End NativeWorldImage.
