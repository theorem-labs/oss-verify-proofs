(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Trevor Hansen, 2026-11: copied from DrvJ2Defs.v (the contributor's ANULL proof, not in this repository) for VNULL's kit, in VNULL's namespace. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CfgDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6SDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation mcP_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.mcP_check native_image_ctx) (only parsing).
Local Notation msV_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_check native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pmV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rnV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints native_image_ctx) (only parsing).
Local Notation scan_preP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPDefs.scan_preP native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).


(* DrvJ2Defs: computation only (soundness in DrvJ2Sound).  driveJ_ok = DrvPDefs.driveP_ok (payload in DrvP form:
   atoms 10 = in, 11 = n, PayloadInv) with the config view of the >1024 entry:
   - every generic segment runs through runJ: a run that stops at a load from atom A_END = 60 (end = in + n) with no
     view in the state inserts the view CfgDefs.rcfg (the payload's last 1024 bytes as the region [-1024, 0) on atom
     60, data stream 1) and runs once more (cfg_ins_okP: no view yet, every region passes block_sep_check against the
     ghost blocks, and the facts carry the condition in + n = end, end_condP); a segment that ends running drops the
     view (CfgDefs.cfg_drop) before the site / leaf / goto / scan dispatch; each run checks anch_eqb, the second its
     wr_checkb;
   - the rest is driveP_ok's (the memcpy source is DrvPDefs.addr_srcP: the payload block when LinFM proves
     in <= src <= in + n).
   The soundness needs, besides InvL, the data streams of the entry env: stream 0 at least 1024 bytes long and stream 1
   its last 1024 bytes (cfg_ed). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YL0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre AlPre PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1 Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLDefs DrvSDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv6Defs Drv6S2 Drv6SDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LinFM LinCov LinExit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require EngY LinStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require DrvCoal.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvWDefs DrvPDefs CfgDefs.
Import ListNotations.
Open Scope Z_scope.

(* ---------- the config view ---------- *)
Definition end_keyP : sv := SAlu ALU_ADD (SOff A_PIN 0) (SOff A_PN 0).
Definition is_end_cond (c : acond) : bool :=
  match ac_c c with BC_EQ => sv_eqb (ac_a c) end_keyP && sv_eqb (ac_b c) (SOff A_END 0) | _ => false end.
Definition cfg_ins_okP (ss : sstate) (gb : list (nat * Z)) : bool :=
  negb (existsb is_end_rg (ss_mem ss)) && block_sep_check B (ss_facts ss) gb (ss_mem ss) &&
  existsb is_end_cond (f_conds (ss_facts ss)).
Definition cfg_ed (d : nat -> list byte) : Prop :=
  1024 <= Z.of_nat (length (d 0%nat)) /\
  forall i, 0 <= i < 1024 -> nth_error (d 1%nat) (Z.to_nat i) = nth_error (d 0%nat) (Z.to_nat (Z.of_nat (length (d 0%nat)) - 1024 + i)).

Section r. Context {fx : FPState}.
Variable runf : nat -> (sstate -> bool) -> sstate -> sstate * run_status.
Definition fin_drop (s : sstate) (st : run_status) : sstate := match st with RS_running => cfg_drop s | _ => s end.
Definition runJ (stop : sstate -> bool) (gs : list (nat * sv)) (ss : sstate) : option (sstate * run_status) :=
  let '(s1, st) := runf FUEL stop ss in
  if anch_eqb (ss_facts ss) (ss_facts s1) then
  match st with
  | RS_stopped (SR_load (Some a) _) =>
    if Nat.eqb a A_END && cfg_ins_okP s1 (gbL (ss_facts s1) gs) then
      let s2 := coalesce_ss (cfg_ins s1) in
      let '(s3, st3) := runf FUEL stop s2 in
      if wr_checkb (ss_facts s2) DKEEP (gbL (ss_facts s2) gs) (ss_mem s2) && anch_eqb (ss_facts s2) (ss_facts s3)
      then Some (fin_drop s3 st3, st3) else None
    else Some (s1, st)
  | _ => Some (fin_drop s1 st, st)
  end else None.
End r.

(* ---------- the driver ---------- *)
Section d. Context {fx : FPState}.
Variable runf : nat -> (sstate -> bool) -> sstate -> sstate * run_status.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Variable thr thrc : Z.
Variable N : Z.
Variable xs : list Z.
Variable d : nat.

Fixpoint driveJ_ok (ts : list targetU) (c : certU) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match c with
| CUJoin J kJ gsJ sub rest =>
  fz_lt (tfzU ts) kJ && driveJ_ok ts rest J kJ gsJ && driveJ_ok (TJU J kJ gsJ :: ts) sub ss0 k gs
| CULoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := runf 1 (fun _ => false) ss in
  Nat.ltb 0 d && meas_bndU (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => driveJ_ok (TLU ss0 k gs m :: ts) body s1 k gs
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
match runJ runf (stopV thr thrc xs ts) gs ss with
| None => false
| Some (s1, st) =>
let gb1 := gbL (ss_facts s1) gs in
wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) &&
forallb (fun p => sv_atoms_lt k (snd p)) gs && Nat.ltb A_PN k &&
match st, c with
| RS_stopped (SR_branch bc a b), CUBranch t f =>
  driveJ_ok ts t (add_cond s1 (mkAC bc a b)) k gs && driveJ_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, CULeaf => leaf_chk k gs s1
| RS_running, CUPm cs =>
  match pmV_hints N s1 k with
  | Some (pi, v, hi) => pm6_check N s1 pi v hi k gb1 &&
    driveJ_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUFree c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb1 && driveJ_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
  | None => false
  end
| RS_running, CUFreeNull c' => fnull_check s1 && driveJ_ok ts c' (fnull_state s1) k gs
| RS_running, CUReallocNull cs =>
  match rnV_hints N s1 k with
  | Some (ri, v, hi) => rn6_check N s1 ri hi k gb1 &&
    driveJ_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUMemset c' =>
  match msV_hints N s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in msV_check s1 gs m k &&
    driveJ_ok ts c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUMemcpy c' =>
  match mcP_hints N s1 gs with
  | Some m => let ci := mc6_ci s1 m in mcP_check s1 gs m k &&
    driveJ_ok ts c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUSplit0 z nz =>
  driveJ_ok ts z (a2_zero s1 BC_EQ) k gs && driveJ_ok ts nz (a2_zero s1 BC_NE) k gs
| RS_running, CUMemcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => memcpy0_check s1 ra k && is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) &&
    regs_atoms_lt k (ss_fregs s1) && driveJ_ok ts c' (mc0_state s1 ra k) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUGoto i s => goto_chkW d ts i s s1 k gs && pl_fixed s
| RS_running, CUScan sc cs =>
  match scan_preP sc s1 k gb1 with
  | Some EX => all2 (fun c' L => let L' := scan_exitP L in
                                 exit_ok s1 L' && driveJ_ok ts c' (exit_stateU L') (Nat.max k (fresh L')) gs) cs EX
  | None => false
  end
| _, _ => false
end
end
end.
End d.

End NativeWorldImage.
