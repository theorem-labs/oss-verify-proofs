From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvmzRun.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlNull.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlProof.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvPreAll.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation Z_to_bv8_mod := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.Z_to_bv8_mod native_image_ctx) (only parsing).
Local Notation denp := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.denp native_image_ctx) (only parsing).
Local Notation regs_ok_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.regs_ok_init native_image_ctx) (only parsing).
Local Notation region_ok_intro7 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.region_ok_intro native_image_ctx) (only parsing).
Local Notation fetch_avzend := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvmzRun.fetch_avzend native_image_ctx) (only parsing).
Local Notation step_avzmset := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvmzRun.step_avzmset native_image_ctx) (only parsing).
Local Notation U_off0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.U_off0 native_image_ctx) (only parsing).
Local Notation bytes_are := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.bytes_are native_image_ctx) (only parsing).
Local Notation chunk_ok_val := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.chunk_ok_val native_image_ctx) (only parsing).
Local Notation ew_EV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.ew_EV native_image_ctx) (only parsing).
Local Notation nat_to_reg_ridx := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nat_to_reg_ridx native_image_ctx) (only parsing).
Local Notation nth_regs_init := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN07.nth_regs_init native_image_ctx) (only parsing).
Local Notation region_ok_intro := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0g.region_ok_intro native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation src0tbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0tbl_ok native_image_ctx) (only parsing).
Local Notation st_ok_mkst := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1d.st_ok_mkst native_image_ctx) (only parsing).
(* av_refstruct_unref(objp), *objp = obj non-NULL, refcount 1, free_cb = decode_data_free, free = av_free
   (0x9c608): the symbolic chain from the entry to the tail jump into av_free, on the F-state engine (EngY: the AMO
   rule for amoadd.d) with one byte-fold (FoldBytes) at the test of the reassembled pointer.  Atoms: 200 = the
   RefCount block f (obj = f + 32), 201 = opaque.  Computation only; soundness and the contract are in Codec/Alloc/RsUn.v. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YP0n YM06 YK0s YM02 YP0m YP0e YP09 YP02 YP0l YP0k YP06 YP03 YO0i YO0f YK1a YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YP04 YP0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN0b YN07 YN0a YN1d YN0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require YO0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import Exp7.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AlDefs AlProof AlNull AlPre PmPre. From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvPreAll.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import AvmzRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import BaRun RsRun FrRun.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX EngAmo EngBr EngChunk EngY FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import FnBaseH.
Open Scope Z_scope.

Definition RU_FOLD : Z := CA_export_av_refstruct_unref_p68. Definition RU_CALL : Z := CA_export_av_refstruct_unref_pb0. Definition RU_BACK : Z := CA_export_av_refstruct_unref_pb4. Definition RU_JR : Z := CA_export_av_refstruct_unref_pcc.
Definition DDF : Z := CA_export_decode_data_free. Definition DDF_RET : Z := CA_export_decode_data_free_p10.
Definition RU_W_CALL : bv 32 := 0x000600e7%bv.   (* jalr a2 *)
Definition RU_W_RET : bv 32 := 0x00008067%bv.    (* ret *)
Definition RU_W_JR : bv 32 := 0x00030067%bv.     (* jr t1 *)
Definition aFb := 200%nat. Definition aOp := 201%nat.
Definition ru_stk : YP09.region := YP09.mkRegion (Some 2%nat) (-32) 0 (-32) 0 [].
Definition ru_cell : YP09.region := YP09.mkRegion (Some 10%nat) 0 8 0 8 [mkChunk 0 (CVal 8 (SOff aFb 32))].
Definition ru_blk : YP09.region := YP09.mkRegion (Some aFb) 0 72 0 72
  [mkChunk 0 (CVal 8 (SLit 1)); mkChunk 8 (CVal 8 (SOff aOp 0)); mkChunk 16 (CVal 8 (SLit DDF)); mkChunk 24 (CVal 8 (SLit AVF)); mkChunk 64 (CVal 8 (SLit 0))].
Definition ruG : facts := mkFacts [spf; pf10; (aFb, mkAF 4096 (2 ^ 47) 4)] [] [].
(* the three state edits between engine runs *)
Definition fold_r (r : reg) (ss : sstate) : sstate :=
  mkSST (ss_pc ss) (sr_set (ss_regs ss) r (fold_bytes (ss_facts ss) (sr_get (ss_regs ss) r))) (ss_fregs ss) (ss_mem ss) (ss_resv ss) (ss_facts ss).
Definition jl (ss : sstate) (tgt ra : Z) : sstate := mkSST tgt (sr_set (ss_regs ss) 1 (SLit ra)) (ss_fregs ss) (ss_mem ss) None (ss_facts ss).
Definition jp (ss : sstate) (tgt : Z) : sstate := mkSST tgt (ss_regs ss) (ss_fregs ss) (ss_mem ss) None (ss_facts ss).
Definition ru0 : sstate := mkSST RU_ENTRY h_regs h_fregs [ru_stk; ru_cell; ru_blk] None ruG.
Definition ru_r1 := sym_run_toY src0segs src0tbl 200 RU_FOLD ru0.
Definition ru1 : sstate := fold_r 8 (fst ru_r1).
Definition ru_r2 := sym_run_toY src0segs src0tbl 200 RU_CALL ru1.
Definition ru2 : sstate := jl (fst ru_r2) DDF RU_BACK.
Definition ru_r3 := sym_run_toY src0segs src0tbl 200 DDF_RET ru2.
Definition ru3 : sstate := jp (fst ru_r3) RU_BACK.
Definition ru_r4 := sym_run_toY src0segs src0tbl 200 RU_JR ru3.
Definition ru4 : sstate := jp (fst ru_r4) AVF.
Definition ru_stk' : YP09.region := YP09.mkRegion (Some 2%nat) (-32) 0 (-32) 0
  [mkChunk (-24) (CVal 8 (SOff 9 0)); mkChunk (-16) (CVal 8 (SOff 8 0)); mkChunk (-8) (CVal 8 (SOff 1 0))].
Definition ru_cell' : YP09.region := YP09.mkRegion (Some 10%nat) 0 8 0 8
  [mkChunk 3 (CVal 1 (SLit 0)); mkChunk 2 (CVal 1 (SLit 0)); mkChunk 1 (CVal 1 (SLit 0)); mkChunk 0 (CVal 1 (SLit 0));
   mkChunk 7 (CVal 1 (SLit 0)); mkChunk 6 (CVal 1 (SLit 0)); mkChunk 5 (CVal 1 (SLit 0)); mkChunk 4 (CVal 1 (SLit 0))].
Definition l_ru : list (reg * sv) := [(1%bv, SOff 1 0); (2%bv, SOff 2 0); (8%bv, SOff 8 0); (9%bv, SOff 9 0); (10%bv, SOff aFb 0)].
Lemma ru_chain_ok :
  snd ru_r1 = RS_running /\ ss_pc (fst ru_r1) = RU_FOLD /\
  snd ru_r2 = RS_running /\ ss_pc (fst ru_r2) = RU_CALL /\ ss_resv (fst ru_r2) = None /\ sr_get (ss_regs (fst ru_r2)) 12 = SLit DDF /\
  snd ru_r3 = RS_running /\ ss_pc (fst ru_r3) = DDF_RET /\ ss_resv (fst ru_r3) = None /\ sr_get (ss_regs (fst ru_r3)) 1 = SLit RU_BACK /\
  snd ru_r4 = RS_running /\ ss_pc (fst ru_r4) = RU_JR /\ ss_resv (fst ru_r4) = None /\ sr_get (ss_regs (fst ru_r4)) 6 = SLit AVF /\
  ss_fregs ru4 = h_fregs /\
  forallb (fun p => sv_eqb (sr_get (ss_regs ru4) (fst p)) (snd p)) l_ru = true /\
  forallb (fun i => sv_eqb (sr_get (ss_regs ru4) (nat_to_reg i)) (SOff i 0)) callee_rest = true /\
  (exists cs, ss_mem ru4 = [ru_stk'; ru_cell'; YP09.mkRegion (Some aFb) 0 72 0 72 cs]).
Proof. vm_compute. repeat (split; [reflexivity|]). eexists. reflexivity. Qed.
Section b. Context {fx : PropExec.FPState}.
Lemma fetch_ru_call : fetch_word src0segs (Z_to_bv 64 RU_CALL) = Some RU_W_CALL.
Proof. unfold RU_W_CALL. rewrite <- (Z_to_bv_bv_unsigned 32 (0x000600e7%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma fetch_ru_ret : fetch_word src0segs (Z_to_bv 64 DDF_RET) = Some RU_W_RET.
Proof. unfold RU_W_RET. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00008067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
Lemma fetch_ru_jr : fetch_word src0segs (Z_to_bv 64 RU_JR) = Some RU_W_JR.
Proof. unfold RU_W_JR. rewrite <- (Z_to_bv_bv_unsigned 32 (0x00030067%bv : bv 32)). apply src0tbl_ok. vm_compute. reflexivity. Qed.
End b.
Lemma ru_d_call : decode_any RU_W_CALL = Some (Jalr 1 12 (0%bv : bv 12), 4%Z). Proof. unfold RU_W_CALL. vm_refl_bv. Qed.
Lemma ru_d_ret : decode_any RU_W_RET = Some (Jalr 0 1 (0%bv : bv 12), 4%Z). Proof. unfold RU_W_RET. vm_refl_bv. Qed.
Lemma ru_d_jr : decode_any RU_W_JR = Some (Jalr 0 6 (0%bv : bv 12), 4%Z). Proof. unfold RU_W_JR. vm_refl_bv. Qed.
Lemma ru_e : is_ecall RU_W_CALL = false /\ is_ecall RU_W_RET = false /\ is_ecall RU_W_JR = false. Proof. vm_compute. repeat split; reflexivity. Qed.
Lemma ru_v_call : v_jalr (Z_to_bv 64 DDF) (bv_signed (0%bv : bv 12)) = Z_to_bv 64 DDF /\ v_addi (Z_to_bv 64 RU_CALL) 4 = Z_to_bv 64 RU_BACK.
Proof. split; apply bv_eq; vm_compute; reflexivity. Qed.
Lemma ru_v_ret : v_jalr (Z_to_bv 64 RU_BACK) (bv_signed (0%bv : bv 12)) = Z_to_bv 64 RU_BACK. Proof. apply bv_eq; vm_compute; reflexivity. Qed.
Lemma ru_v_jr : v_jalr (Z_to_bv 64 AVF) (bv_signed (0%bv : bv 12)) = Z_to_bv 64 AVF. Proof. apply bv_eq; vm_compute; reflexivity. Qed.

End NativeWorldImage.
