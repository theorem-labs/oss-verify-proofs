From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BigV.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6SDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation mcV_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.mcV_check native_image_ctx) (only parsing).
Local Notation msV_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.msV_check native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pmV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.pmV_hints native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rnV_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.rnV_hints native_image_ctx) (only parsing).
Local Notation scan_preV := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.scan_preV native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* DrvWG: computation only.  DrvVG on DrvWDefs' driver: driveWW_ok (driveW_ok on VNULL's image), the generator genWW
   (gotos renamed onto the state with its regions in the target's order) and the explorer uexpWV.  DrvVG's header:
 DrvVG: computation only.  VLU with DrvVDefs' checks (driveV_ok on VNULL's image: driveWW_ok), the generator
   genWW and the failure explorer uexpWV.  Original VLU header follows.
   VLU: computation only.  VNULL's whole-harness certificate against the unified driver DrvUDefs.driveU_ok.
   - driveWW_ok is driveU_ok copied with one change only: the step runs on VNULL's image (BigV's vsegs / vtbl)
     instead of zsegs / ztbl (17 harness words differ: address immediates; none in the scan 0x7f1ac..0x7f22c, whose
     loop_check_b inside scan_pre stays on ztbl).  In VNULL's own library (zsegs = VNULL's segments) this is
     driveU_ok itself.
   - genUV (untrusted) builds the certificate; uexp re-runs the same node analysis and lists every failing check,
     continuing past a failure where a successor state exists, and past a refused scan with PLIter's scan stub
     (code 121), so failures beyond the first are found too. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1 Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require JoinAU.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvSDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngY LinFM LinCov LinExit LinStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv6Defs Drv6S2 Drv6SDefs BigV.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import VLDefs DrvWDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require VLU.
Import ListNotations.
Open Scope Z_scope.

Notation run_stopsUV := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.run_stopsUV.
Notation utgt_state := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.utgt_state.
Notation utgt_fixed := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.utgt_fixed.
Notation ufind := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.ufind.
Notation inloop := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.inloop.
Notation maybe0 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.maybe0.


Section d. Context {fx : FPState}.
Variable lin : bool.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Variable thr thrc : Z.
Variable N : Z.
Variable xs : list Z.
Variable d : nat.

(* DrvWDefs.driveW_ok, verbatim but for run_stopsUV *)
Fixpoint driveWW_ok (ts : list targetU) (c : certU) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match c with
| CUJoin J kJ gsJ sub rest =>
  fz_lt (tfzU ts) kJ && driveWW_ok ts rest J kJ gsJ && driveWW_ok (TJU J kJ gsJ :: ts) sub ss0 k gs
| CULoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := run_stopsUV lin 1 (fun _ => false) ss in
  Nat.ltb 0 d && meas_bndU (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => driveWW_ok (TLU ss0 k gs m :: ts) body s1 k gs
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsUV lin FUEL (stopV thr thrc xs ts) ss in
let gb1 := gbL (ss_facts s1) gs in
wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
forallb (fun p => sv_atoms_lt k (snd p)) gs &&
match st, c with
| RS_stopped (SR_branch bc a b), CUBranch t f =>
  driveWW_ok ts t (add_cond s1 (mkAC bc a b)) k gs && driveWW_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, CULeaf => leaf_chk k gs s1
| RS_running, CUPm cs =>
  match pmV_hints N s1 k with
  | Some (pi, v, hi) => pm6_check N s1 pi v hi k gb1 &&
    driveWW_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUFree c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb1 && driveWW_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
  | None => false
  end
| RS_running, CUFreeNull c' => fnull_check s1 && driveWW_ok ts c' (fnull_state s1) k gs
| RS_running, CUReallocNull cs =>
  match rnV_hints N s1 k with
  | Some (ri, v, hi) => rn6_check N s1 ri hi k gb1 &&
    driveWW_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUMemset c' =>
  match msV_hints N s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in msV_check s1 gs m k &&
    driveWW_ok ts c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUMemcpy c' =>
  match mcV_hints N s1 gs with
  | Some m => let ci := mc6_ci s1 m in mcV_check s1 gs m k &&
    driveWW_ok ts c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUSplit0 z nz =>
  driveWW_ok ts z (a2_zero s1 BC_EQ) k gs && driveWW_ok ts nz (a2_zero s1 BC_NE) k gs
| RS_running, CUMemcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => memcpy0_check s1 ra k && is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) &&
    regs_atoms_lt k (ss_fregs s1) && driveWW_ok ts c' (mc0_state s1 ra k) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUGoto i s => goto_chkW d ts i s s1 k gs
| RS_running, CUScan sc cs =>
  match scan_preV sc s1 k gb1 with
  | Some EX => all2 (fun c' L => match scan_exit sc s1 L with
                                 | Some L' => exit_ok s1 L' && driveWW_ok ts c' (exit_stateU L') (Nat.max k (fresh L')) gs
                                 | None => false
                                 end) cs EX
  | None => false
  end
| _, _ => false
end
end.

(* ---------- the generator (untrusted) and the explorer of failures ---------- *)
(* the scan spec: VLDefs.mk_scL with a second copy of the data extent ending at ENDL (s9's linear form; reads use it,
   ext_exit uses the original, the first of single-atom shape), and the extra
   invariant facts in <= p and ENDL <= in + 1024 (scan_preV adds the renamed facts that LinFM proves to S0) *)
Definition mk_scV (ss : sstate) (k : nat) : scspec :=
  let sc := mk_scL ss k in let P := sc_inv sc in
  let ENDL := svl (nth 9%nat (ss_regs ss) (SLit 0)) in
  SCS (sc_a sc) (BX (SX (bss P) (ExtMem.XS (xs_rs (bxx P))
                       ((([10%nat], 0), ([sc_np sc], 0)) :: (ENDL, ([10%nat], 1024)) :: xs_le (bxx P))))
                    (map (fun x => XD (xd_lo x) ENDL (xd_d x) (xd_s x)) (bx_d P) ++ bx_d P) (bx_w P) (bx_n P) (bx_fl P))
      (sc_meas sc) (sc_np sc) (sc_depth sc) (sc_fuel sc) (sc_stops sc).
Definition pm_nxV (s1 : sstate) (k : nat) (gs : list (nat * sv)) :=
  match pmV_hints N s1 k with Some (pi, v, hi) => Some (pm_some_state s1 pi k, (k + KSTEP)%nat, ((k + 17)%nat, v) :: gs) | None => None end.
Definition rn_nxV (s1 : sstate) (k : nat) (gs : list (nat * sv)) :=
  match rnV_hints N s1 k with Some (ri, v, hi) => Some (rn_state s1 ri k, (k + KSTEP)%nat, ((k + 4)%nat, v) :: gs) | None => None end.
Definition fr_nxV (s1 : sstate) (k : nat) (gs : list (nat * sv)) :=
  match free_hints s1 k with Some fi => Some (free_state s1 fi k, (k + KSTEP)%nat, drop_gs (fi_kb fi) gs) | None => None end.
Definition ms_nxV (s1 : sstate) (k : nat) (gs : list (nat * sv)) :=
  match msV_hints N s1 gs with Some m => let mi := ms6_mi s1 gs m in
    Some (wpost s1 (m_ra m) k memset_clob (gbL (ss_facts s1) gs) (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi), (k + KSTEP)%nat, gs) | None => None end.
Definition mc_nxV (s1 : sstate) (k : nat) (gs : list (nat * sv)) :=
  match mcV_hints N s1 gs with Some m => let ci := mc6_ci s1 m in
    Some (wpost s1 (c_ra m) k memcpy_clob (gbL (ss_facts s1) gs) (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci), (k + KSTEP)%nat, gs) | None => None end.
(* exploration only: a memcpy whose source is not block-relative, with the source taken as block 10 *)
Definition mc_nxV_src10 (s1 : sstate) (k : nat) (gs : list (nat * sv)) :=
  let s1' := set_reg s1 11%bv (SOff 10 0) in
  match mcV_hints N s1' gs with Some m => let ci := mc6_ci s1' m in
    Some (wpost s1 (c_ra m) k memcpy_clob (gbL (ss_facts s1) gs) (ci_nq ci) (ci_qsz ci) (mc_chunks s1' ci), (k + KSTEP)%nat, gs) | None => None end.
Definition mc0_nxV (s1 : sstate) (k : nat) (gs : list (nat * sv)) :=
  match lit_of (sr_get (ss_regs s1) 1) with Some ra => Some (mc0_state s1 ra k, (k + KSTEP)%nat, gs) | None => None end.

Fixpoint genWW (dp : nat) (ts : list targetU) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : certU :=
match dp with O => CULeaf | S d' =>
  let '(s1, st) := run_stopsUV lin FUEL (stopV thr thrc xs ts) (coalesce_ss ss0) in
  let pc := ss_pc s1 in
  let nxt (r : option (sstate * nat * list (nat * sv))) (mk : certU -> certU) :=
    match r with Some (s2, k2, g2) => mk (genWW d' ts s2 k2 g2) | None => mk CULeaf end in
  match st with
  | RS_stopped (SR_branch bc a b) =>
    let st1 := add_cond s1 (mkAC bc a b) in let st0 := add_cond s1 (mkAC (neg_bc bc) a b) in
    CUBranch (if inloop ts && lin_unsat (ss_facts st1) then CULeaf else genWW d' ts st1 k gs)
             (if inloop ts && lin_unsat (ss_facts st0) then CULeaf else genWW d' ts st0 k gs)
  | RS_running =>
    match ufind pc ts 0 with
    | Some i => match nth_error ts i with
                | Some t => CUGoto i (fst (ren_by_au (utgt_fixed t) (utgt_state t) (reord (utgt_state t) s1)))
                | None => CULeaf end
    | None =>
    if pc =? VL_SCAN then
      let sc := mk_scV s1 k in
      match scan_preV sc s1 k (gbL (ss_facts s1) gs) with
      | Some EX => CUScan sc (map (fun L => match scan_exit sc s1 L with
                                           | Some L' => genWW d' ts (exit_stateU L') (Nat.max k (fresh L')) gs
                                           | None => CULeaf end) EX)
      | None => CUScan sc []
      end
    else if pc =? PM_ENTRY then nxt (pm_nxV s1 k gs) CUPm
    else if pc =? REA_PC then nxt (rn_nxV s1 k gs) CUReallocNull
    else if pc =? FREE_PC then
      if fnull_check s1 then CUFreeNull (genWW d' ts (fnull_state s1) k gs) else nxt (fr_nxV s1 k gs) CUFree
    else if pc =? MEMSET_PC then nxt (ms_nxV s1 k gs) CUMemset
    else if pc =? MEMCPY_PC then
      if maybe0 s1 then CUSplit0 (genWW d' ts (a2_zero s1 BC_EQ) k gs) (genWW d' ts (a2_zero s1 BC_NE) k gs)
      else if is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) then nxt (mc0_nxV s1 k gs) CUMemcpy0
      else nxt (mc_nxV s1 k gs) CUMemcpy
    else CULeaf
    end
  | _ => CULeaf
  end
end.

(* the explorer: the same decisions, each check that driveU_ok makes, failures listed.  Codes:
   1 wr_checkb, 2 anch_eqb, 30 gs size atoms >= k, 4 leaf, 5/6 pm check / hints, 7/8 free, 9 free(NULL),
   10/11 realloc(NULL), 12/13 memset, 14/15 memcpy, 31 memcpy0, 16 goto target, 18 gs <> target's, 17 gs_lt,
   19 covers (ss_covers3L), 20 anch_sub, 21 meas_decL, 22 scan refused (scan_pre), 23 exit_ok, 24 meas_bndU,
   25 fz_lt, 26 loop step, 28 ecall, 29 other stop; 121 = continued with the scan stub, 122 = continued with the
   memcpy source taken as block 10 *)
Fixpoint uexpWV (dp : nat) (ts : list targetU) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : list vf :=
match dp with O => [VF 99%nat (ss_pc ss0) k []] | S d' =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := run_stopsUV lin FUEL (stopV thr thrc xs ts) ss in
  let pc := ss_pc s1 in let gb1 := gbL (ss_facts s1) gs in
  let F (b : bool) (code : nat) (info : list sv) := if b then [] else [VF code pc k info] in
  let go (r : option (sstate * nat * list (nat * sv))) :=
    match r with Some (s2, k2, g2) => uexpWV d' ts s2 k2 g2 | None => [] end in
  F (wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss)) 1%nat [] ++ F (anch_eqb (ss_facts ss) (ss_facts s1)) 2%nat [] ++
  F (forallb (fun p => sv_atoms_lt k (snd p)) gs) 30%nat [] ++
  match st with
  | RS_stopped (SR_branch bc a b) =>
    let st1 := add_cond s1 (mkAC bc a b) in let st0 := add_cond s1 (mkAC (neg_bc bc) a b) in
    (if inloop ts && lin_unsat (ss_facts st1) then [] else uexpWV d' ts st1 k gs) ++
    (if inloop ts && lin_unsat (ss_facts st0) then [] else uexpWV d' ts st0 k gs)
  | RS_running =>
    match ufind pc ts 0 with
    | Some i =>
      match nth_error ts i with
      | Some t =>
        let s := fst (ren_by_au (utgt_fixed t) (utgt_state t) (reord (utgt_state t) s1)) in
        let fz := tfzU (skipn (S i) ts) in
        match t with
        | TJU J kJ gsJ => F (gs_lt kJ gs) 17%nat [] ++ F (gs_eqb gs gsJ) 18%nat [] ++
            F (ss_covers3W (map fst gs ++ gs_offs gs ++ map fst (anchored_atoms (ss_facts J)) ++ fz) s J (reord J s1)) 19%nat [] ++
            F (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub (anchored_atoms (ss_facts J)) (anchored_atoms (ss_facts s1))) 20%nat []
        | TLU P kI gsI m => F (gs_lt kI gs) 17%nat [] ++ F (gs_eqb gs gsI) 18%nat [] ++
            F (ss_covers3W (map fst gs ++ gs_offs gs ++ map fst (anchored_atoms (ss_facts P)) ++ fz) s P (reord P s1)) 19%nat [] ++
            F (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub (anchored_atoms (ss_facts P)) (anchored_atoms (ss_facts s1))) 20%nat [] ++
            F (meas_decD (ss_facts s1) s m d) 21%nat []
        end
      | None => [VF 16%nat pc k []]
      end
    | None =>
    if pc =? VL_SCAN then
      let sc := mk_scV s1 k in
      match scan_preV sc s1 k gb1 with
      | Some EX => concat (map (fun L => match scan_exit sc s1 L with
          | Some L' => F (exit_ok s1 L') 23%nat [] ++ uexpWV d' ts (exit_stateU L') (Nat.max k (fresh L')) gs
          | None => [VF 22%nat pc k []] end) EX)
      | None => VF 22%nat pc k [] :: VF 121%nat pc k [] ::
                uexpWV d' ts (scan_found s1 k) (k + KSTEP)%nat gs ++ uexpWV d' ts (scan_end s1 k) (k + KSTEP)%nat gs
      end
    else if pc =? PM_ENTRY then
      match pmV_hints N s1 k with
      | Some (pi, v, hi) => F (pm6_check N s1 pi v hi k gb1) 5%nat [sr_get (ss_regs s1) 12; SLit hi] ++ go (pm_nxV s1 k gs)
      | None => [VF 6%nat pc k [sr_get (ss_regs s1) 12]]
      end
    else if pc =? REA_PC then
      match rnV_hints N s1 k with
      | Some (ri, v, hi) => F (rn6_check N s1 ri hi k gb1) 10%nat [v; SLit hi] ++ go (rn_nxV s1 k gs)
      | None => [VF 11%nat pc k [sr_get (ss_regs s1) 11]]
      end
    else if pc =? FREE_PC then
      if fnull_check s1 then uexpWV d' ts (fnull_state s1) k gs else
      match free_hints s1 k with
      | Some fi => F (free_check s1 fi k gb1) 7%nat [SOff (fi_kb fi) 0] ++ go (fr_nxV s1 k gs)
      | None => [VF 8%nat pc k [sr_get (ss_regs s1) 10]]
      end
    else if pc =? MEMSET_PC then
      match msV_hints N s1 gs with
      | Some m => F (msV_check s1 gs m k) 12%nat [sr_get (ss_regs s1) 10; sr_get (ss_regs s1) 12] ++ go (ms_nxV s1 k gs)
      | None => [VF 13%nat pc k [sr_get (ss_regs s1) 10; sr_get (ss_regs s1) 12]]
      end
    else if pc =? MEMCPY_PC then
      if maybe0 s1 then uexpWV d' ts (a2_zero s1 BC_EQ) k gs ++ uexpWV d' ts (a2_zero s1 BC_NE) k gs
      else if is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) then
        match lit_of (sr_get (ss_regs s1) 1) with
        | Some ra => F (memcpy0_check s1 ra k && regs_atoms_lt k (ss_fregs s1)) 31%nat [] ++ go (mc0_nxV s1 k gs)
        | None => [VF 31%nat pc k []]
        end
      else
      match mcV_hints N s1 gs with
      | Some m => F (mcV_check s1 gs m k) 14%nat [sr_get (ss_regs s1) 10; sr_get (ss_regs s1) 11; sr_get (ss_regs s1) 12] ++ go (mc_nxV s1 k gs)
      | None => VF 15%nat pc k [sr_get (ss_regs s1) 10; sr_get (ss_regs s1) 11; sr_get (ss_regs s1) 12] ::
                match mc_nxV_src10 s1 k gs with Some _ => VF 122%nat pc k [] :: go (mc_nxV_src10 s1 k gs) | None => [] end
      end
    else F (leaf_chk k gs s1) 4%nat [sr_get (ss_regs s1) 10]
    end
  | RS_ecall => [VF 28%nat pc k [sr_get (ss_regs s1) 17]]
  | RS_stopped _ => [VF 29%nat pc k []]
  end
end.
End d.

End NativeWorldImage.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1 Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require JoinAU.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvSDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngY LinFM LinCov LinExit LinStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv6Defs Drv6S2 Drv6SDefs BigV.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import VLDefs DrvWDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require VLU.
Import ListNotations.
Open Scope Z_scope.
Notation run_stopsUV := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.run_stopsUV.
Notation utgt_state := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.utgt_state.
Notation utgt_fixed := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.utgt_fixed.
Notation ufind := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.ufind.
Notation inloop := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.inloop.
Notation maybe0 := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VLU.maybe0.
