From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN34.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation run_stops := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* Untrusted: the certificate generator for ANULL's harness run (it mirrors drive_ok and records the tree), and the
   driver's entry state.  Only drive_ok's verdict on its output is trusted. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YN34.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
Import ListNotations.
Open Scope Z_scope.

(* the entry: XDrv's entry (input region absent, image globals as at the first call), with sp the atom 0 (a frame
   region of 1 MiB below it), tp the literal thread pointer, and the image relayout of drv_relayout *)
Definition HENTRY : Z := AX_LLVMFuzzerTestOneInput.
Definition SP_LO : Z := CEIL_MIN + 2 ^ 21.
Definition d_stack : YP09.region := YP09.mkRegion (Some 0%nat) (-1048576) 0 (-1048576) 0 [].
Definition d_regs0 : list sv :=
  map (fun r => if Nat.eqb r 0 then SLit 0 else if Nat.eqb r 1 then SLit RET_PC else if Nat.eqb r 2 then SOff 0 0
     else if Nat.eqb r 4 then SLit src0_tp else SOff r 0) (seq 0 32).
Definition d_fregs0 : list sv := map (fun r => SOff (100 + r) 0) (seq 0 32).
Definition d_facts0 : facts :=
  mkFacts [(0%nat, mkAF SP_LO (2 ^ 47 - 1) 4); (11%nat, mkAF 0 1024 0); (10%nat, mkAF 65536 (2 ^ 47) 0)] [] [].
Definition d_entry_raw : sstate := mkSST HENTRY d_regs0 d_fregs0 (d_stack :: zimg) None d_facts0.
Definition d_entry : sstate := with_mem d_entry_raw (map snd (drv_relayout B (ss_mem d_entry_raw))).
Definition K0 : nat := 300.

Definition leaf_pc (l : nat) : Z := if Nat.eqb l 0 then RET_PC else STDW_PC.
(* the test's leaf check: the main leaves return 0 to the driver; the error leaves enter __stdio_write *)
Definition test_leaf (l k : nat) (gb : list (nat * Z)) (ss : sstate) : bool :=
  (ss_pc ss =? leaf_pc l) && (if Nat.eqb l 0 then sv_eqb (sr_get (ss_regs ss) 10) (SLit 0) else true).

Inductive gres := GOk (c : cert) | GFail (code : nat) (pc : Z) (ss : sstate) (k : nat) (gb : list (nat * Z)).
Section g. Context {fx : FPState}.
Fixpoint first_leaf (c : cert) : nat :=
  match c with CLeaf l => l | CBranch t _ => first_leaf t | CPm _ s _ => first_leaf s | CFree c | CFreeNull c => first_leaf c end.
Fixpoint gen (fuel : nat) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : gres :=
  let ss := coalesce_ss ss0 in
  match fuel with O => GFail 0 (ss_pc ss) ss k gb | S f =>
  let '(s1, st) := run_stops FUEL STOPS ss in
  if negb (wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss)) then GFail 1 (ss_pc ss) ss k gb else
  if negb (anch_eqb (ss_facts ss) (ss_facts s1)) then GFail 2 (ss_pc s1) s1 k gb else
  match st with
  | RS_stopped (SR_branch bc a b) =>
    match gen f (add_cond s1 (mkAC bc a b)) k gb with
    | GOk t => match gen f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb with GOk e => GOk (CBranch t e) | x => x end
    | x => x
    end
  | RS_running =>
    let pc := ss_pc s1 in
    if pc =? RET_PC then GOk (CLeaf 0) else
    if pc =? STDW_PC then GOk (CLeaf 1) else
    if pc =? PM_ENTRY then
      match pm_hints s1 k with
      | Some pi =>
        if negb (pm_check s1 pi k gb) then GFail 3 pc s1 k gb else
        match gen f (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb) with
        | GOk cs => match gen f (pm_none_state s1 pi k) (k + KSTEP) gb with
                    | GOk cn => GOk (CPm (first_leaf cn) cs cn) | x => x end
        | x => x
        end
      | None => GFail 4 pc s1 k gb
      end
    else if pc =? FREE_PC then
      if fnull_check s1 then match gen f (fnull_state s1) k gb with GOk c => GOk (CFreeNull c) | x => x end else
      match free_hints s1 k with
      | Some fi => if negb (free_check s1 fi k gb) then GFail 5 pc s1 k gb else
        match gen f (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb) with GOk c => GOk (CFree c) | x => x end
      | None => GFail 6 pc s1 k gb
      end
    else GFail 7 pc s1 k gb
  | RS_ecall => GFail 8 (ss_pc s1) s1 k gb
  | RS_stopped _ => GFail 9 (ss_pc s1) s1 k gb
  end
  end.
End g.

End NativeWorldImage.
