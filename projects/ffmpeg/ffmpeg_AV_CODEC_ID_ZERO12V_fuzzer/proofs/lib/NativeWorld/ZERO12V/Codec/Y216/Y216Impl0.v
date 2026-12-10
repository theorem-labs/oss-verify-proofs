(* Experiment 7: infrastructure for decode_frame's contract proof on the run image (zsegs).
   - ntbl_ok_z: the y216 code table is valid for the run segments (its entries are ztbl's);
   - MR_after: the allocator invariant after writes to non-owned memory (FnChl's lemma, ported);
   - ret_step: the final `ret` (FnChl's lemma, with y216's table). *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec FPSteps Hoare SeqExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.images Require Plain.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Text.avcodec Require part01.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02 ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Y216Nest.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Lang Require Import FnLang.
Import ListNotations.
Open Scope Z_scope.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl (only parsing).
Local Notation B := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).

(* ---------- the code table ---------- *)
Lemma build_table_keys : forall segs n pc t q w, 0 <= pc -> clookup (build_table segs pc n t) q = Some w ->
  clookup t q = Some w \/ exists k, (k < n)%nat /\ q = pc + 4 * Z.of_nat k.
Proof.
induction n as [|n IH]; intros pc t q w Hpc H; cbn [build_table] in H; [left; exact H|].
destruct (IH (pc + 4) _ q w ltac:(lia) H) as [H1|(k & Hk & ->)]; [|right; exists (S k); split; [lia | lia]].
destruct (fetch_word segs (Z_to_bv 64 pc)) as [x|]; [|left; exact H1].
unfold clookup in H1 |- *. destruct (0 <=? q) eqn:Hq; [|discriminate]. apply Z.leb_le in Hq.
destruct (Pos.eq_dec (ckey pc) (ckey q)) as [E|E].
- right. exists O. split; [lia|]. apply ckey_inj in E; lia.
- rewrite tget_tset_other in H1 by exact E. left. exact H1.
Qed.
Lemma ntbl_def : ntbl = build_table Plain.M.loaded_segments CA_decode_frame 321 TEmpty.
Proof. vm_compute. reflexivity. Qed.
Lemma ntbl_in_z : forallb (fun k => match clookup ntbl (CA_decode_frame + 4 * Z.of_nat k), clookup ztbl (CA_decode_frame + 4 * Z.of_nat k) with
  | Some a, Some b => Z.eqb a b | None, _ => true | _, _ => false end) (seq 0 321) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ntbl_ok_z : table_ok zsegs ntbl.
Proof.
intros q w H. apply OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok.
pose proof H as H0. rewrite ntbl_def in H0.
destruct (build_table_keys Plain.M.loaded_segments 321 CA_decode_frame TEmpty q w ltac:(lia) H0) as [H1|(k & Hk & ->)].
- unfold clookup in H1. destruct (0 <=? q); [destruct (ckey q); cbn in H1; discriminate | discriminate].
- pose proof ntbl_in_z as C. rewrite forallb_forall in C. specialize (C k (proj2 (in_seq 321 0 k) ltac:(lia))).
  rewrite H in C. destruct (clookup ztbl (CA_decode_frame + 4 * Z.of_nat k)) as [b|]; [|discriminate].
  apply Z.eqb_eq in C. subst. reflexivity.
Qed.

(* ---------- the final ret ---------- *)
Definition is_ret (pc : Z) : bool := match clookup ntbl pc with Some w => w =? 0x8067 | None => false end.
Lemma ret_step {fx : FPState} : forall E S ms, st_okF zsegs E S ms -> ss_resv S = None -> is_ret (ss_pc S) = true ->
  ret_ok (getr (ms_regs ms) 1) ->
  msteps zsegs ms (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs)).
Proof.
intros E S ms HS Hrv Hr Hret.
pose proof (st_okF_mkst zsegs E S ms HS Hrv) as Hms.
unfold is_ret in Hr. destruct (clookup ntbl (ss_pc S)) as [w|] eqn:Hl; [|discriminate]. apply Z.eqb_eq in Hr. subst w.
assert (Hf : fetch_word zsegs (Z_to_bv 64 (ss_pc S)) = Some (0x00008067%bv : bv 32)).
{ rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply ntbl_ok_z. exact Hl. }
assert (Hst : RiscvSemantics.step zsegs ms = MachineOk (@mkst (fp_of ms) (ms_regs ms) (getr (ms_regs ms) 1) (ms_mem ms) (seg_rom zsegs))).
{ rewrite Hms at 1. rewrite (@step_jalr_x0 (fp_of ms) zsegs (ms_regs ms) _ (ms_mem ms) (seg_rom zsegs) _ 1%bv 0%bv (getr (ms_regs ms) 1) Hf
    ltac:(reflexivity) OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.decode_ret eq_refl).
  change (bv_signed (0%bv : bv 12)) with 0. unfold ret_ok in Hret. rewrite Hret. reflexivity. }
pose proof HS as (_ & _ & Ssv & _).
eapply mst_step; [exact Ssv | exact Hst | apply mst_refl].
Qed.

(* ---------- the allocator invariant after writes to non-owned memory ---------- *)
Section c. Context {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Lemma MR_after : forall L A (m m' : word -> option byte) md (W : Z -> Prop),
  MR L A m md -> (forall a, W a \/ ~ W a) ->
  (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) ->
  (forall a, W a -> ~ owned B L A a) ->
  (forall a, W a -> a < alloc_ceiling -> writable_at zsegs m' a) ->
  MR L A m' md.
Proof.
intros L A m m' md W HMR Hdec Hfr Hno Hwr. destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & Hmat).
pose proof YM05.alloc_ceiling_val as ACV.
assert (U : forall a, 0 <= a < 2 ^ 64 -> bv_unsigned (Z_to_bv 64 a) = a) by (intros a Ha; rewrite unsigned_lit, zcanon_small by exact Ha; reflexivity).
eapply (mr_frame B MR LAWS L A m m' md md HMR).
- intros a Ho. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho) as Hlow.
  unfold mbyte. rewrite Hfr; [reflexivity|]. rewrite U by lia. intros Hin. exact (Hno a Hin Ho).
- intros a Ho [b Hb]. pose proof (mr_owned_low B MR LAWS _ _ _ _ a HMR Ho) as Hlow.
  exists b. rewrite Hfr; [exact Hb|]. rewrite U by lia. intros Hin. exact (Hno a Hin Ho).
- intros pb n i Hin Hi. destruct (mr_blocks B MR LAWS L A m md pb n i HMR Hin Hi) as ([b Hb] & Hlo & Hhi & _).
  destruct (Hdec (ptr_addr L pb + i)) as [Hw|Hn].
  + apply (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.writable_off_img_present m'); [lia | | apply Hwr; [exact Hw | lia]].
    intros X. exact (ax_blocks_img AX L A m md pb n i HMR Hin Hi (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0d.in_img1_img _ X)).
  + exists b. rewrite Hfr; [exact Hb|]. rewrite U by lia. exact Hn.
- reflexivity.
- exact Hh.
- exact Hlz.
- exact Hmat.
- reflexivity.
Qed.
End c.
End NativeWorldImage.
