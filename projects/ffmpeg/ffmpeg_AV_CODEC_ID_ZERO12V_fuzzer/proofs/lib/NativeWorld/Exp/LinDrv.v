From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Site.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Sound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvCoal.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinSound.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.RnBig0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation FNULL_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FNULL_ok native_image_ctx) (only parsing).
Local Notation FREE_POST_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPost.FREE_POST_ok native_image_ctx) (only parsing).
Local Notation G10 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY01.G10 native_image_ctx) (only parsing).
Local Notation HA1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1f.HA1 native_image_ctx) (only parsing).
Local Notation HI := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN1u.HI native_image_ctx) (only parsing).
Local Notation HI1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HI1 native_image_ctx) (only parsing).
Local Notation HL := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0l.HL native_image_ctx) (only parsing).
Local Notation HL1 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN0n.HL1 native_image_ctx) (only parsing).
Local Notation HW := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN08.HW native_image_ctx) (only parsing).
Local Notation HW' := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN06.HW' native_image_ctx) (only parsing).
Local Notation Ha0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Ha0 native_image_ctx) (only parsing).
Local Notation Hbs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hbs native_image_ctx) (only parsing).
Local Notation Hin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaW09.Hin native_image_ctx) (only parsing).
Local Notation Hmd := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hmd native_image_ctx) (only parsing).
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
Local Notation Inv2 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Sound.Inv2 native_image_ctx) (only parsing).
Local Notation Inv_add_cond := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_add_cond native_image_ctx) (only parsing).
Local Notation Inv_coalesce := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.Inv_coalesce native_image_ctx) (only parsing).
Local Notation MC_siteA := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.MC_siteA native_image_ctx) (only parsing).
Local Notation MR_RUN_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvMR.MR_RUN_ok native_image_ctx) (only parsing).
Local Notation MS_siteA := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLSite.MS_siteA native_image_ctx) (only parsing).
Local Notation PM_SOME_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvPostS.PM_SOME_ok native_image_ctx) (only parsing).
Local Notation REA_NULL_ok5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Sound.REA_NULL_ok5 native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation free_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.free_hints_spec native_image_ctx) (only parsing).
Local Notation free_site_hw := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (only parsing).
Local Notation mc_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_check native_image_ctx) (only parsing).
Local Notation ms_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_check native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation pm_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.pm_hints_spec native_image_ctx) (only parsing).
Local Notation pm_site04 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.pm_site04 native_image_ctx) (only parsing).
Local Notation rn_check5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.rn_check5 native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation rn_hints_spec := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRSound.rn_hints_spec native_image_ctx) (only parsing).
Local Notation run_stopsP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.run_stopsP native_image_ctx) (only parsing).
Local Notation run_stopsP_sound := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.run_stopsP_sound native_image_ctx) (only parsing).
Local Notation scan_pre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.scan_pre native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Local Notation ztbl_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.ztbl_ok native_image_ctx) (only parsing).
(* LinDrv: drive8_ok = DrvSDefs.drive7_ok, except that at each exit of a summarised scan (C7Scan) the exit state
   keeps the loop's linear facts (xs_le) as ordinary conditions: exit_state L' = push_conds (bss L')
   (xconds (ss_facts (bss L')) (xs_le (bxx L'))) (LinExit).  drive8_sound: DrvSSound.drive7_sound's proof, copied,
   with scan_step8 (scan_step that also keeps the exit's linear facts, from ext_exit_ok) and Inv2 lifted over the
   added conditions (they hold under the exit's env, and only conditions change). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YK15 YM06 YM02 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YO0f YO0x YO0e YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d YO02 YO0n YO0p YI04 FStep YO05 YO03 YO0j YO0m YO0o YO09 YO04.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound DrvPost DrvPostS DrvCoal DrvMR.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2PmSite Drv2Defs Drv2Sound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import ReaSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ReaRes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YN2b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvRDefs DrvRSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset0 Mset1 RnBig0.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import RnBig1.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv5Defs Drv5Lem Drv5Site Drv5Sound DrvLSite.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v YL0c YL0a.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import JoinSound DrvLDefs DrvLSound.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvSDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LinFM LinCov LinExit.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.


Definition exit_state (L' : bx) : sstate := push_conds (bss L') (xconds (ss_facts (bss L')) (xs_le (bxx L'))).

Section d8. Context {fx : FPState}.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Variable thr : Z.
Variable N : Z.
Variable xs : list Z.

Fixpoint drive8_ok (ts : list target) (c : cert7) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
match c with
| C7Join J kJ gbJ sub rest =>
  fz_lt (tfz ts) kJ && drive8_ok ts rest J kJ gbJ && drive8_ok (TJ J kJ gbJ :: ts) sub ss0 k gb
| C7Loop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := run_stopsP 1 (fun _ => false) ss in
  meas_bnd (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => drive8_ok (TL ss0 k gb m :: ts) body s1 k gb
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsP FUEL (stop6 thr xs ts) ss in
wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
match st, c with
| RS_stopped (SR_branch bc a b), C7Branch t f =>
  drive8_ok ts t (add_cond s1 (mkAC bc a b)) k gb && drive8_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb
| RS_running, C7Leaf => leaf_chk k gb s1
| RS_running, C7Pm cs =>
  match pm_hints s1 k with
  | Some pi => pm_check s1 pi k gb && (pi_n pi <=? N) &&
    drive8_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb)
  | None => false
  end
| RS_running, C7Free c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb && drive8_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb)
  | None => false
  end
| RS_running, C7FreeNull c' => fnull_check s1 && drive8_ok ts c' (fnull_state s1) k gb
| RS_running, C7ReallocNull cs =>
  match rn_hints s1 k with
  | Some ri => rn_check5 N s1 ri k gb &&
    drive8_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb)
  | None => false
  end
| RS_running, C7Memset c' =>
  match ms_hints s1 gb with
  | Some mi => ms_check s1 mi k gb &&
    drive8_ok ts c' (wpost s1 (mi_ra mi) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gb
  | None => false
  end
| RS_running, C7Memcpy c' =>
  match mc_hints s1 gb with
  | Some ci => mc_check s1 ci k gb &&
    drive8_ok ts c' (wpost s1 (ci_ra ci) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gb
  | None => false
  end
| RS_running, C7Goto i s => goto_chk ts i s s1 k gb
| RS_running, C7Scan sc cs =>
  match scan_pre sc s1 k gb with
  | Some EX => all2 (fun c' L => match scan_exit sc s1 L with
                                 | Some L' => exit_ok s1 L' && drive8_ok ts c' (exit_state L') (Nat.max k (fresh L')) gb
                                 | None => false
                                 end) cs EX
  | None => false
  end
| _, _ => false
end
end.
End d8.

(* ---------- helpers for the scan case ---------- *)
Lemma all2_In : forall {A B : Type} (f : A -> B -> bool) l1 l2, all2 f l1 l2 = true ->
  forall b, In b l2 -> exists a, In a l1 /\ f a b = true.
Proof.
intros A B f l1. induction l1 as [|a t IH]; intros l2 H b Hb; destruct l2 as [|b' t2]; cbn [all2] in H; try discriminate.
- destruct Hb.
- apply andb_prop in H as [H1 H2]. destruct Hb as [<-|Hb].
  + exists a. split; [left; reflexivity | exact H1].
  + destruct (IH t2 H2 b Hb) as (x & Hx & Hf). exists x. split; [right; exact Hx | exact Hf].
Qed.

Lemma In_list_max : forall x l, In x l -> (x <= list_max l)%nat.
Proof.
intros x l. induction l as [|a t IH]; intros H; [destruct H|]. cbn [list_max fold_right].
destruct H as [<-|H]; [lia|]. specialize (IH H). change (list_max t) with (fold_right Nat.max 0%nat t) in IH. lia.
Qed.

Lemma skel_eqb_eq : forall a b, skel_eqb a b = true -> a = b.
Proof.
intros [[[[b1 l1] h1] w1] x1] [[[[b2 l2] h2] w2] x2] H. unfold skel_eqb in H. repeat rewrite andb_true_iff in H.
destruct H as ((((Hb & Hl) & Hh) & Hw) & Hx). apply Z.eqb_eq in Hl, Hh, Hw, Hx. subst.
destruct b1 as [n|], b2 as [m|]; try discriminate; [apply Nat.eqb_eq in Hb; subst|]; reflexivity.
Qed.
Lemma skl_eqb_eq : forall a b, skl_eqb a b = true -> a = b.
Proof.
induction a as [|x a IH]; intros [|y b] H; cbn [skl_eqb] in H; try discriminate; [reflexivity|].
apply andb_prop in H as [H1 H2]. rewrite (skel_eqb_eq x y H1), (IH b H2). reflexivity.
Qed.

Lemma enter_wr : forall a fl ss S0 E x, ext_enterF a fl ss = Some S0 -> in_wrange E (ss_mem (bss S0)) x ->
  in_wrange E (ss_mem ss) x.
Proof.
intros a fl ss S0 E x H (r & Hr & Hx). unfold ext_enterF, ext_enter in H. cbn [bss bx_e sx_ss] in H.
destruct (pick a (ss_mem ss)) as [[[l1 r0] l2]|] eqn:Hp; [|discriminate].
destruct (in_shape a r0) as [q|]; [|discriminate]. destruct q as [[[lo hi] d] sd]. injection H as <-.
exists r. split; [|exact Hx]. rewrite (pick_spec a _ l1 r0 l2 Hp). cbn [bss bx_e sx_ss set_mem ss_mem] in Hr.
apply in_app_or in Hr. apply in_or_app. destruct Hr as [Hr|Hr]; [left; exact Hr | right; right; exact Hr].
Qed.

Lemma stack_anch_agree {rc : RunCeil} : forall k E E' G, env_agree k E E' ->
  forallb (fun p => Nat.ltb (fst p) k) (anchored_atoms G) = true -> stack_anchored E G -> stack_anchored E' G.
Proof.
intros k E E' G [HA _] Hl H. unfold stack_anchored in *. rewrite Forall_forall in *. rewrite forallb_forall in Hl.
intros p Hp. rewrite (HA (fst p) (proj1 (Nat.ltb_lt _ _) (Hl p Hp))). exact (H p Hp).
Qed.

Lemma HeapInv_agree {rc : RunCeil} : forall k k' E E' L A gb, env_agree k E E' -> HeapInv E L A gb k -> (k <= k')%nat ->
  HeapInv E' L A gb k'.
Proof.
intros k k' E E' L A gb [HA _] HH Hk.
assert (HH' : HeapInv E' L A gb k).
{ apply (HeapInv_fix E E' L A gb k HH). intros n Hn. apply in_map_iff in Hn as ([n' s] & <- & Hin).
  destruct HH as (H1 & _). apply HA. exact (proj1 (H1 n' s Hin)). }
destruct HH' as (H1 & H2 & H3). split; [|split; assumption].
intros a s Hin. destruct (H1 a s Hin) as (Ha & R). split; [lia | exact R].
Qed.

Section m. Context {fx : FPState} {rc : RunCeil}.
Variable API : AllocAPI B.
Let MR := aa_MR API.
Let LAWS := aa_laws API.
Hypothesis AX : AllocExtra B MR.
Hypothesis PMR : forall fx' : FPState, @pm16_realizes fx' rc B MR PM_ENTRY REPL.
Hypothesis TABS : forall L A m md E, MR L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN)).
Hypothesis RN : forall fx' : FPState, @realloc_null_realizes fx' rc B MR.
Variable thr N : Z.
Variable xs : list Z.
Variable Fin : astate -> Prop.
Definition RI8 (j : nat) (A : astate) : Prop :=
forall evs, sizes_leRB N evs -> (nmalR evs <= j)%nat -> side_okRB A evs Fin.
Lemma RI8_mono : forall j j' A, (j' <= j)%nat -> RI8 j A -> RI8 j' A.
Proof. intros j j' A Hle H evs Hs Hn. apply H; [exact Hs | lia]. Qed.

Variable T : TSet.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Hypothesis LEAF8 : forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k -> Fin A ->
  realizes zsegs (mkCfg ms md) T.

(* ---------- the targets' continuations ---------- *)
Definition tcomp8 (t : target) (fz : list nat) (g : nat) (Ef : env) : Prop :=
match t with
| TJ J kJ gbJ => forall E ms md L A, Inv2 API E J ms md L A gbJ kJ -> fagree fz Ef E -> RI8 g A ->
    realizes zsegs (mkCfg ms md) T
| TL P kI gbI m => forall E ms md L A, Inv2 API E P ms md L A gbI kI -> fagree fz Ef E ->
    (rank E m < rank Ef m)%nat -> RI8 g A -> realizes zsegs (mkCfg ms md) T
end.
Fixpoint tsem8 (ts : list target) (gs : list nat) (Ef : env) : Prop :=
match ts, gs with
| [], _ => True
| t :: ts', g :: gs' => tcomp8 t (tfz ts') g Ef /\ tsem8 ts' gs' Ef
| _ :: _, [] => False
end.

Lemma tcomp8_agree : forall t fz g Ef Ef', tcomp8 t fz g Ef -> fagree (tfz1 t ++ fz) Ef Ef' -> tcomp8 t fz g Ef'.
Proof.
intros [J kJ gbJ | P kI gbI m] fz g Ef Ef' H Ha0;
pose proof (fagree_sub _ fz _ _ (fun a Hin => in_or_app _ _ a (or_intror Hin)) Ha0) as Ha; cbn [tcomp8] in *.
- intros E ms md L A HI Hf HR. exact (H E ms md L A HI (fagree_trans fz _ _ _ Ha Hf) HR).
- intros E ms md L A HI Hf Hr HR. apply (H E ms md L A HI (fagree_trans fz _ _ _ Ha Hf)); [|exact HR].
  rewrite <- (rank_fagree _ Ef Ef' m Ha0 (fun a Hin => in_or_app _ _ a (or_introl Hin))). exact Hr.
Qed.
Lemma tsem8_agree : forall ts gs Ef Ef', tsem8 ts gs Ef -> fagree (tfz ts) Ef Ef' -> tsem8 ts gs Ef'.
Proof.
induction ts as [|t ts IH]; intros gs Ef Ef' H Ha; [exact I|]. destruct gs as [|g gs]; [destruct H|].
destruct H as [Ht Hs]. split.
- exact (tcomp8_agree t _ g Ef Ef' Ht Ha).
- apply (IH gs Ef Ef' Hs). apply (fagree_sub _ _ _ _ (fun a Hin => in_or_app _ _ a (or_intror Hin)) Ha).
Qed.
Lemma tsem8_nth : forall i ts gs Ef t, tsem8 ts gs Ef -> nth_error ts i = Some t ->
  tcomp8 t (tfz (skipn (S i) ts)) (nth i gs 0%nat) Ef.
Proof.
induction i as [|i IH]; intros ts gs Ef t H Hn; destruct ts as [|t' ts]; try discriminate;
destruct gs as [|g gs]; try (destruct H; fail).
- injection Hn as ->. exact (proj1 H).
- exact (IH ts gs Ef t (proj2 H) Hn).
Qed.

(* the invariant moves to the target state, and the renaming fixes the frozen atoms *)
Lemma Inv2_goto8 : forall s J L E ms md Ly A gb k fz, goto6_ok s J L gb fz = true -> Inv2 API E L ms md Ly A gb k ->
  Inv2 API (renv E s) J ms md Ly A gb k /\ (forall n, In n fz -> ew (renv E s) n = ew E n).
Proof.
intros s J L E ms md Ly A gb k fz Hg ((HS & HSA & HMR & HW & HB & HH) & Hid).
unfold goto6_ok in Hg. apply andb_prop in Hg as [Hc Ha].
destruct (ss_covers3_sound zsegs _ s J L E ms Hc HS) as (HS' & Hfix & _).
split; [|intros n Hn; apply Hfix; rewrite !in_app_iff; tauto].
split; [| exact Hid]. split; [exact HS'|]. split.
- apply (anch_sub_sound E _ (ss_facts L) _ HSA Ha). intros n Hn. apply Hfix. rewrite !in_app_iff. tauto.
- split; [exact HMR|]. split; [exact HW|]. split; [exact HB|].
  apply (HeapInv_fix E _ Ly A gb k HH). intros n Hn. apply Hfix. rewrite !in_app_iff. tauto.
Qed.

Lemma node_run8 : forall fuel stop E ss ms md L A gb k s1 st,
Inv2 API E ss ms md L A gb k -> wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) = true ->
anch_eqb (ss_facts ss) (ss_facts s1) = true -> run_stopsP fuel stop ss = (s1, st) -> st <> RS_ecall ->
(forall ms1, Inv2 API E s1 ms1 md L A gb k -> realizes zsegs (mkCfg ms1 md) T) -> realizes zsegs (mkCfg ms md) T.
Proof.
intros fuel stop E ss ms md L A gb k s1 st ((HS & HSA & HMR & HW & HB & HH) & Hid) Hwr Han Hrun Hne HK.
destruct (run_stopsP_sound fuel stop E ss s1 st ms HS Hrun) as (ms1 & Hms & HS1 & Hsk & Hfr).
assert (HS1' : st_okF zsegs E s1 ms1) by (destruct st; [exact HS1 | exfalso; apply Hne; reflexivity | exact HS1]).
destruct (mr_model B MR LAWS _ _ _ _ HMR) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms ms1 md T Hh Hlz Hms). apply HK.
split; [| exact Hid]. split; [exact HS1'|]. split; [exact (anch_eqb_sound E _ _ Han HSA)|].
split; [| exact (conj HW (conj HB HH))].
destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG). destruct HS1' as (_ & _ & _ & _ & _ & _ & _ & HM1 & _).
exact (MR_RUN_ok MR LAWS AX E (ss_facts ss) gb k L A (ms_mem ms) (ms_mem ms1) md (ss_mem ss) (ss_mem s1) HH HMR HG HSA Hwr Hfr Hsk HM1).
Qed.

Lemma Inv2_coal8 : forall E ss0 ms md L A gb k, Inv2 API E ss0 ms md L A gb k -> Inv2 API E (coalesce_ss ss0) ms md L A gb k.
Proof.
intros E ss0 ms md L A gb k (HI0 & Hid). split; [| exact Hid].
exact (Inv_coalesce API (fun E m rs H => mem_ok_coalesce zsegs E m rs H) E ss0 ms md L A gb k HI0).
Qed.

(* ---------- the scan as one step ---------- *)
Lemma scan_step8 : forall sc ss k gb EX E ms md Ly A, scan_pre sc ss k gb = Some EX -> Inv2 API E ss ms md Ly A gb k ->
  exists Lx ms' E', In Lx EX /\ msteps zsegs ms ms' /\ env_agree k E E' /\
   (forall L', scan_exit sc ss Lx = Some L' -> exit_ok ss L' = true -> forall k', (k <= k')%nat ->
      Inv2 API E' (exit_state L') ms' md Ly A gb k').
Proof.
intros sc ss k gb EX E ms md Ly A H ((HS & HSA & HMR & HW & HB & HH) & Hid). unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.scan_pre in H.
destruct (ext_enterF (sc_a sc) 0 ss) as [S0|] eqn:He; [|discriminate].
set (P := sc_inv sc) in *. set (np := sc_np sc) in *. set (ps := seq 0 np) in *.
set (RW := mk_ren ps (bss P) (bss S0)) in *.
match type of H with (if ?c then _ else _) = _ => destruct c eqn:Hc; [|discriminate] end.
repeat rewrite andb_true_iff in Hc. destruct Hc as ((((((((Hcov & Hk) & Hnf) & Hat) & Han) & Hwr) & Hsk) & Hxn) & Hbl).
apply Nat.leb_le in Hk, Hnf. apply skl_eqb_eq in Hsk.
assert (Hxs : xs_rs (bxx P) = []) by (unfold xs_nil in Hxn; destruct (xs_rs (bxx P)); [reflexivity | discriminate]).
pose proof (ext_enterF_ok zsegs E ss ms (sc_a sc) 0 S0 HS He) as HB0.
destruct (bcovers_sound zsegs ps RW P S0 E ms Hcov HB0) as (HI & Hp1 & He1).
destruct (loop_sound_bf zsegs ztbl ztbl_ok (sc_ls sc) EX np H eq_refl Hxs Hbl Hnf (renv E RW) ms HI)
  as (Lx & ms' & E' & HL & Hm & HSx & HA & Fr & _).
assert (HA1 : env_agree np E (renv E RW)).
{ split; [|exact He1]. intros n Hn. apply Hp1. unfold ps. apply in_seq. lia. }
pose proof (env_agree_trans _ _ _ _ HA1 HA) as HAE.
assert (HAk : env_agree k E E') by (destruct HAE as [Q1 Q2]; split; [intros n Hn; apply Q1; lia | exact Q2]).
exists Lx, ms', E'. split; [exact HL|]. split; [exact Hm|]. split; [exact HAk|].
intros L' Hex Hok k' Hkk. unfold exit_ok in Hok. apply andb_prop in Hok as [Hanx Hskx]. apply skl_eqb_eq in Hskx.
pose proof (ext_exit_okF zsegs E' Lx ms' _ (sc_a sc) L' HSx Hex) as HSL0.
pose proof (ext_exit_ok zsegs E' Lx ms' _ (sc_a sc) L' HSx Hex) as ((_ & (HF & _)) & _).
pose proof (st_okF_push zsegs E' (bss L') ms' _ HSL0
  (xconds_ok E' _ _ (st_okF_facts zsegs E' _ ms' HSL0) HF)) as HSL.
pose proof (st_okF_agree zsegs np E E' ss ms HS HAE Hat) as HS'.
pose proof (stack_anch_agree np E E' _ HAE Han HSA) as HSA'.
pose proof (HeapInv_agree k k E E' Ly A gb HAk HH (le_n _)) as HH'.
assert (Fr' : frame_of E' (ss_mem ss) (ms_mem ms) (ms_mem ms')).
{ intros x Hx. apply Fr. intros Hw. apply Hx.
  assert (HbS : bases_lt np (ss_mem (bss S0)) = true) by exact (bases_lt_skel np _ _ (eq_sym Hsk) Hbl).
  apply (enter_wr (sc_a sc) 0 ss S0 E' _ He).
  exact (wr_back np E' (renv E RW) (ss_mem (bss S0)) (ss_mem (bss P)) _ HbS (ea_sym _ _ _ HA) Hsk Hw). }
pose proof HS' as (_ & _ & _ & _ & _ & _ & _ & _ & HG').
pose proof HSL as (_ & _ & _ & _ & _ & _ & _ & HM' & _).
split; [|exact Hid]. split; [exact HSL|]. split; [exact (anch_eqb_sound E' _ _ Hanx HSA')|].
split; [exact (MR_RUN_ok MR LAWS AX E' (ss_facts ss) gb k Ly A (ms_mem ms) (ms_mem ms') md (ss_mem ss) (ss_mem (bss L'))
  HH' HMR HG' HSA' Hwr Fr' Hskx HM')|].
split; [exact HW|]. split; [exact HB|]. exact (HeapInv_agree k k' E E' Ly A gb HAk HH Hkk).
Qed.

Theorem drive8_sound : forall c ts gs Ef ss0 k gb E ms md L A j,
drive8_ok leaf_chk thr N xs ts c ss0 k gb = true -> Inv2 API E ss0 ms md L A gb k ->
fagree (tfz ts) Ef E -> fz_lt (tfz ts) k = true ->
(cert7_allocs gs c <= j)%nat -> RI8 j A -> tsem8 ts gs Ef ->
realizes zsegs (mkCfg ms md) T.
Proof.
induction c as [| t f IHt IHf | cs IHs | c' IH | c' IH | cs IHr | c' IHm | c' IHc | J kJ gbJ sub rest IHsub IHrest
  | m mb body IHb | i s | sc cs IHcs] using cert7_ind';
intros ts gs Ef ss0 k gb E ms md L A j Hd HI0 Hfa Hfl Hm HR HT.
(* the join: rest once from J, then sub with J as the innermost target *)
9:{ cbn [drive8_ok cert7_allocs] in Hd, Hm. apply andb_prop in Hd as [Hd Hs]. apply andb_prop in Hd as [Hkj Hr].
  apply (IHsub (TJ J kJ gbJ :: ts) (cert7_allocs gs rest :: gs) Ef ss0 k gb E ms md L A j Hs HI0 Hfa Hfl Hm HR).
  split; [| exact HT]. cbn [tcomp8]. intros E' ms' md' L' A' HI' Hfa' HR'.
  exact (IHrest ts gs Ef J kJ gbJ E' ms' md' L' A' (cert7_allocs gs rest) Hr HI' Hfa' Hkj (le_n _) HR' HT). }
(* the loop: induction on a bound of the head's rank *)
9:{ cbn [drive8_ok cert7_allocs] in Hd, Hm.
  revert Hd. destruct (run_stopsP 1 (fun _ => false) (coalesce_ss ss0)) as [s1 st] eqn:Hrun. intros Hd.
  apply andb_prop in Hd as [Hd Hb]. apply andb_prop in Hd as [Hd Han]. apply andb_prop in Hd as [Hd Hwr].
  apply andb_prop in Hd as [Hmb Hml].
  destruct st as [| |why]; [| discriminate Hb | discriminate Hb].
  set (f := fun x => cert7_allocs (x :: gs) body) in *.
  assert (Hfl' : fz_lt (tfz (TL ss0 k gb m :: ts)) k = true) by exact (fz_lt_app _ _ k Hml Hfl).
  assert (CL : forall r E1 ms1 md1 L1 A1, Inv2 API E1 ss0 ms1 md1 L1 A1 gb k -> fagree (tfz ts) Ef E1 ->
    (rank E1 m <= r)%nat -> RI8 (Nat.iter (S r) f 0%nat) A1 -> realizes zsegs (mkCfg ms1 md1) T).
  { induction r as [|r IHr]; intros E1 ms1 md1 L1 A1 HI1 Hfa1 Hr1 HR1;
    apply (node_run8 1 (fun _ => false) E1 _ ms1 md1 L1 A1 gb k s1 RS_running (Inv2_coal8 E1 ss0 ms1 md1 L1 A1 gb k HI1)
      Hwr Han Hrun ltac:(discriminate));
    intros ms2 HI2.
    - apply (IHb (TL ss0 k gb m :: ts) (0%nat :: gs) E1 s1 k gb E1 ms2 md1 L1 A1 _ Hb HI2 (fagree_refl _ _) Hfl'
        (le_n _) HR1).
      split; [| exact (tsem8_agree ts gs Ef E1 HT Hfa1)].
      cbn [tcomp8]. intros E' ms' md' L' A' _ _ Hrk _. lia.
    - apply (IHb (TL ss0 k gb m :: ts) (Nat.iter (S r) f 0%nat :: gs) E1 s1 k gb E1 ms2 md1 L1 A1 _ Hb HI2
        (fagree_refl _ _) Hfl' (le_n _) HR1).
      split; [| exact (tsem8_agree ts gs Ef E1 HT Hfa1)].
      cbn [tcomp8]. intros E' ms' md' L' A' HI' Hfa' Hrk HR'.
      exact (IHr E' ms' md' L' A' HI' (fagree_trans _ _ E1 _ Hfa1 Hfa') ltac:(lia) HR'). }
  apply (CL mb E ms md L A HI0 Hfa).
  - destruct HI0 as ((HS & _) & _). destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
    exact (meas_bnd_sound E _ m mb HG Hmb).
  - exact (RI8_mono j _ A Hm HR). }
all: cbn [drive8_ok cert7_allocs] in Hd, Hm;
pose proof (Inv2_coal8 E ss0 ms md L A gb k HI0) as HI;
revert Hd; destruct (run_stopsP FUEL (stop6 thr xs ts) (coalesce_ss ss0)) as [s1 st] eqn:Hrun; intros Hd;
apply andb_prop in Hd as [Hd Hc]; apply andb_prop in Hd as [Hwr Han];
(destruct st as [| |why]; [| cbv beta iota in Hc; discriminate Hc | destruct why]); try (cbv beta iota in Hc; discriminate Hc).
- (* leaf *)
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. apply (LEAF8 k gb s1 E ms1 md L A Hc HI1).
exact (HR [] (sizes_leRB_nil N) ltac:(cbn; lia)).
- (* branch *)
apply andb_prop in Hc as [Ht Hf].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & _).
apply (st_okF_branch zsegs E s1 ms1 _ c a b HS1); intros _ HSc.
+ apply (IHt ts gs Ef _ k gb E ms1 md L A j Ht (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
+ apply (IHf ts gs Ef _ k gb E ms1 md L A j Hf (conj (Inv_add_cond API E s1 ms1 md L A gb k _ HI1 HSc) Hid) Hfa Hfl);
    [lia | exact HR | exact HT].
- (* posix_memalign: the block *)
destruct (pm_hints s1 k) as [pi|] eqn:Hpi; [|discriminate Hc].
apply andb_prop in Hc as [Hc Hs]. apply andb_prop in Hc as [Hpc HN]. apply Z.leb_le in HN.
destruct j as [|j]; [lia|].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (pm_hints_spec s1 k pi Hpi) as (H12 & Hst0 & Hst2).
pose proof Hpc as Hpc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check in Hpc'. repeat rewrite andb_true_iff in Hpc'.
destruct Hpc' as (((((((Hck & Hat) & Hn0) & Hn1) & Hz) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1.
assert (HRm : side_okRB A [RMalloc (pi_n pi)] Fin)
  by (apply HR; [apply sizes_leRB_mal; [lia | apply sizes_leRB_nil] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2PmSite.pm_site04 native_image_ctx) (fp_of ms1) rc B MR LAWS AX PM_ENTRY REPL (PMR (fp_of ms1)) E s1 ms1 md L A (pi_n pi) (pi_sp pi)
  (pi_slot pi) DKEEP gb k (pi_l0 pi) (pi_l1 pi) (pi_rs0 pi) (pi_rs2 pi) (pi_ra pi) T HL1 HSA1 Hck Hst0 Hst2 Hat
  HMR1 HW HB).
+ intros Hf. rewrite Hid in Hf. discriminate.
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 12%bv). change (sr_get (ss_regs s1) 12%bv) with (sr_get (ss_regs s1) 12).
  rewrite H12. reflexivity.
+ exact (conj Hn0 Hn1).
+ intros i Hi. destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & HM & _).
  pose proof (zero_check_sound src0segs E (ms_mem ms1) (ss_mem s1) (SLit REPL) 4 HM Hz i ltac:(lia)) as Hb.
  cbn [sv_denot] in Hb. rewrite u64_id in Hb by (unfold REPL; lia). exact Hb.
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit _.
  assert (Hqin : In (q, pi_n pi) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  eapply (IHs ts gs Ef _ _ _ _ ms' md' L' A' j Hs).
  * split; [exact (PM_SOME_ok API AX TABS E s1 ms1 md L A gb k pi q A' L' ms' md' g (proj1 HI1) Hpi Hpc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hnz Hsplit)|].
    exact (init_done_of_block A' _ HW' Hqin).
  * exact (fagree_step _ Ef E _ k Hfa Hfl (pm_env_agree E k _ _ _)).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RMalloc (pi_n pi) :: evs) (sizes_leRB_mal N (pi_n pi) evs ltac:(lia) Hse) ltac:(cbn; lia)) as (_ & _ & _ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
  * exact HT.
- (* free(p) *)
destruct (free_hints s1 k) as [fi|] eqn:Hfi; [|discriminate Hc].
apply andb_prop in Hc as [Hfc Hc].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (free_hints_spec s1 k fi Hfi) as (Hfold & Hst2).
pose proof Hfc as Hfc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check in Hfc'.
apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hfc' _]. apply andb_prop in Hfc' as [Hbs Hck].
destruct (blk_size gb (fi_kb fi)) as [n|] eqn:Hbsz; [|discriminate Hbs].
destruct HH as (HH1 & HND & HDA).
destruct (HH1 (fi_kb fi) n (blk_size_In _ _ _ Hbsz)) as (_ & _ & p & Hp & Hpa).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
apply ((@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.free_site_hw native_image_ctx) (fp_of ms1) rc B API AX E s1 ms1 md L A p n (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi)
  (fi_rs2 fi) (fi_ra fi) T HL1 HSA1 Hck Hst2 HMR1 HW HB Hid Hp).
+ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hfold, denot_off0, Hpa. symmetry. apply lit_of_unsigned.
+ intros kb' sz Hin. unfold drop_gb in Hin. apply filter_In in Hin as [Hin Hne]. cbn [fst] in Hne.
  apply negb_true_iff in Hne. apply Nat.eqb_neq in Hne.
  destruct (HH1 kb' sz Hin) as (_ & _ & q & Hq & Hqa). exists q. split; [exact Hq|]. split; [exact Hqa|].
  intros ->. apply (HDA kb' sz (fi_kb fi) n Hin (blk_size_In _ _ _ Hbsz) Hne). rewrite <- Hqa, <- Hpa. reflexivity.
+ intros A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hsplit Hkeep _ _.
  eapply (IH ts gs Ef _ _ _ _ ms' md' L' A' j Hc).
  * split; [exact (FREE_POST_ok API TABS E s1 ms1 md L A gb k fi p n A' L' ms' md' g (proj1 HI1) Hfi Hfc Hbsz Hp Hpa HS' HSA' HMR' HW' HB' Hsplit Hkeep)|].
    exact (free_keeps_init_done (Some p) A tr tt A' Hid (cpath_yields _ _ _ Hpath)).
  * exact (fagree_step _ Ef E _ k Hfa Hfl (post_env_agree E k _ _)).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (RFree p :: evs) (sizes_leRB_free N p evs Hse) ltac:(cbn; lia) n Hp) as (_ & _ & _ & _ & Hnext).
    exact (Hnext tr tt A' Hpath HW').
  * exact HT.
- (* free(NULL) *)
apply andb_prop in Hc as [Hfn Hc].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid). pose proof HI1 as (HS1 & HSA1 & HMR1 & HW & HB & HH).
pose proof Hfn as Hfn'. unfold fnull_check in Hfn'.
destruct (lit_of (sr_get (ss_regs s1) 1)) as [ra|] eqn:Hra; [|rewrite andb_false_r in Hfn'; discriminate].
assert (Hra' : sr_get (ss_regs s1) 1 = SLit ra) by (destruct (sr_get (ss_regs s1) 1); try discriminate; injection Hra as ->; reflexivity).
apply andb_prop in Hfn' as [Hfn' Hj]. apply andb_prop in Hj as [Hj Hra2]. apply andb_prop in Hj as [Hj Hra1].
apply andb_prop in Hfn' as [Hfn' Hrv]. apply andb_prop in Hfn' as [Hpc Ha0].
apply Z.eqb_eq in Hpc. apply sv_eqb_eq in Ha0.
destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv).
  destruct HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Ha0. reflexivity. }
assert (G1 : getr (ms_regs ms1) 1%bv = Z_to_bv 64 ra).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 1%bv). change (sr_get (ss_regs s1) 1%bv) with (sr_get (ss_regs s1) 1).
  rewrite Hra'. reflexivity. }
assert (Gr : Hoare.ret_ok (Z_to_bv 64 ra)) by (unfold Hoare.ret_ok; apply bv_eqb_eq; exact Hj).
apply (SR_realizes zsegs _ _ _ (@jfree_null (fp_of ms1) B (@aa_free_null _ _ API (fp_of ms1)) E s1 ms1 md (Z_to_bv 64 ra) HL1
  ltac:(rewrite Hpc; reflexivity) ltac:(destruct (ss_resv s1); [discriminate | reflexivity]) Hh Hlz G10 G1 Gr)).
intros cc ->. apply (IH ts gs Ef _ k gb E _ md L A j Hc (conj (FNULL_ok API E s1 ms1 md L A gb k ra HI1 Hfn Hra') Hid)
  Hfa Hfl Hm HR HT).
- (* realloc(NULL, n): the block *)
destruct (rn_hints s1 k) as [ri|] eqn:Hri; [|discriminate Hc].
apply andb_prop in Hc as [Hrc Hs].
destruct j as [|j]; [lia|].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & HSA1 & HMR1 & HW & HB & HH) & Hid).
destruct (rn_hints_spec s1 k ri Hri) as (Hf0 & H11 & Hst2 & _).
pose proof Hrc as Hrc'. unfold OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.rn_check5 in Hrc'. repeat rewrite andb_true_iff in Hrc'.
destruct Hrc' as ((((((Hck & Hn0) & Hn1) & HN) & Hfr) & HK) & Hsep).
apply Z.ltb_lt in Hn0. apply Z.ltb_lt in Hn1. apply Z.leb_le in HN.
assert (HRm : side_okRB A [AReallocNull (ri_n ri)] Fin)
  by (apply HR; [apply sizes_leRB_rnull; [lia | apply sizes_leRB_nil] | cbn; lia]).
destruct HRm as (Hok & _ & _ & _).
pose proof (st_okF_to_legacy zsegs E s1 ms1 HS1) as HL1.
assert (G10 : getr (ms_regs ms1) 10%bv = Z_to_bv 64 0).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 10%bv). pose proof HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
  rewrite <- (fold_bytes_sound E (ss_facts s1) _ HG). change (sr_get (ss_regs s1) 10%bv) with (sr_get (ss_regs s1) 10).
  rewrite Hf0. reflexivity. }
assert (G11 : getr (ms_regs ms1) 11%bv = Z_to_bv 64 (ri_n ri)).
{ rewrite (st_okF_regs_ok zsegs E s1 ms1 HS1 11%bv). change (sr_get (ss_regs s1) 11%bv) with (sr_get (ss_regs s1) 11).
  rewrite H11. reflexivity. }
apply (@realloc_null_site04_big (fp_of ms1) rc B MR LAWS AX REA_PC eq_refl (RN (fp_of ms1)) E s1 ms1 md L A (ri_n ri)
  (ri_sp ri) DKEEP gb k (ri_l1 ri) (ri_rs2 ri) (ri_ra ri) T HL1 HSA1 Hck Hst2 HMR1 HW HB
  ltac:(intros Hf; rewrite Hid in Hf; discriminate) G10 G11 ltac:(lia)).
+ intros kb sz Hin. destruct HH as (HH1 & _). destruct (HH1 kb sz Hin) as (_ & _ & p & Hp & Ha). exists p. auto.
+ exact Hok.
+ intros q A' L' ms' md' g tr HS' HSA' HMR' HW' HB' _ Hpath Hkeep _ _ Ha0 Hnz Hsplit.
  assert (Hqin : In (q, ri_n ri) (user_blocks A'))
    by (destruct Hsplit as (b1 & b2 & Hb1 & _); rewrite Hb1; apply in_or_app; right; left; reflexivity).
  eapply (IHr ts gs Ef _ _ _ _ ms' md' L' A' j Hs).
  * split; [exact (REA_NULL_ok5 API AX TABS N E s1 ms1 md L A gb k ri q A' L' ms' md' g (proj1 HI1) Hri Hrc HS' HSA' HMR' HW' HB' Hkeep Ha0 Hsplit)|].
    exact (init_done_of_block A' _ HW' Hqin).
  * exact (fagree_step _ Ef E _ k Hfa Hfl (post_env_agree E k _ _)).
  * apply (fz_lt_mono _ k _ Hfl). lia.
  * lia.
  * intros evs Hse Hne.
    destruct (HR (AReallocNull (ri_n ri) :: evs) (sizes_leRB_rnull N (ri_n ri) evs ltac:(lia) Hse) ltac:(cbn; lia))
      as (_ & _ & _ & Hnext).
    exact (Hnext tr (Some q) A' (cpath04_cpath _ _ _ Hpath) HW').
  * exact HT.
- (* memset *)
destruct (ms_hints s1 gb) as [mi|] eqn:Hmi; [|discriminate Hc].
apply andb_prop in Hc as [Hmc Hs].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid).
apply (MS_siteA API AX E s1 ms1 md L A gb k mi T HI1 Hmi Hmc).
intros E' ms' HEa HI'. apply (IHm ts gs Ef _ (k + KSTEP)%nat gb E' ms' md L A j Hs (conj HI' Hid)
  (fagree_step _ Ef E E' k Hfa Hfl HEa) (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) Hm HR HT).
- (* memcpy *)
destruct (mc_hints s1 gb) as [ci|] eqn:Hci; [|discriminate Hc].
apply andb_prop in Hc as [Hcc Hs].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 (HI1 & Hid).
apply (MC_siteA API AX E s1 ms1 md L A gb k ci T HI1 Hci Hcc).
intros E' ms' HEa HI'. apply (IHc ts gs Ef _ (k + KSTEP)%nat gb E' ms' md L A j Hs (conj HI' Hid)
  (fagree_step _ Ef E E' k Hfa Hfl HEa) (fz_lt_mono _ k _ Hfl (Nat.le_add_r k KSTEP)) Hm HR HT).
- (* goto: the i-th target covers the state *)
unfold goto_chk in Hc. destruct (nth_error ts i) as [tg|] eqn:Hnth; [|discriminate Hc].
pose proof (tsem8_nth i ts gs Ef tg HT Hnth) as Hcomp.
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1. pose proof HI1 as ((HS1 & _) & _). pose proof HS1 as (_ & _ & _ & _ & _ & _ & _ & _ & HG).
assert (HRg : RI8 (nth i gs 0%nat) A) by exact (RI8_mono j _ A Hm HR).
destruct tg as [J kJ gbJ | P kI gbI mm]; cbn [tcomp8] in Hcomp.
+ apply andb_prop in Hc as [Hc Hg]. apply andb_prop in Hc as [Hk Hgb].
  apply Nat.eqb_eq in Hk. apply nzl_eqb_eq in Hgb. subst kJ gbJ.
  destruct (Inv2_goto8 s J s1 E ms1 md L A gb k _ Hg HI1) as (HI' & Hfix).
  apply (Hcomp _ ms1 md L A HI'); [| exact HRg].
  exact (fagree_ren _ Ef E s (fagree_sub _ _ _ _ (tfz_skipn (S i) ts) Hfa) Hfix).
+ apply andb_prop in Hc as [Hc Hmd]. apply andb_prop in Hc as [Hc Hg]. apply andb_prop in Hc as [Hk Hgb].
  apply Nat.eqb_eq in Hk. apply nzl_eqb_eq in Hgb. subst kI gbI.
  destruct (Inv2_goto8 s P s1 E ms1 md L A gb k _ Hg HI1) as (HI' & Hfix).
  apply (Hcomp _ ms1 md L A HI'); [| | exact HRg].
  * exact (fagree_ren _ Ef E s (fagree_sub _ _ _ _ (tfz_skipn (S i) ts) Hfa) Hfix).
  * pose proof (meas_dec_sound E (ss_facts s1) s mm HG Hmd) as Hlt.
    rewrite (rank_fagree (tfz ts) Ef E mm Hfa) in Hlt; [exact Hlt|].
    intros a Ha. apply (tfz_skipn i ts). exact (tfz_nth i ts (TL P k gb mm) a Hnth Ha).
- (* scan: the node's run stops at the scan head; the loop runs as one step; each exit continues *)
destruct (scan_pre sc s1 k gb) as [EX|] eqn:Hsp; [|discriminate Hc].
apply (node_run8 _ _ E _ ms md L A gb k s1 _ HI Hwr Han Hrun ltac:(discriminate)).
intros ms1 HI1.
destruct (scan_step8 sc s1 k gb EX E ms1 md L A Hsp HI1) as (Lx & ms2 & E2 & HLx & Hm2 & HA2 & Hex).
destruct (all2_In _ _ _ Hc Lx HLx) as (c' & Hc' & Hf). cbv beta in Hf.
destruct (scan_exit sc s1 Lx) as [L'|] eqn:HL'; [|discriminate Hf].
apply andb_prop in Hf as [Hok Hd'].
pose proof (Hex L' eq_refl Hok (Nat.max k (fresh L')) (Nat.le_max_l _ _)) as HI2.
pose proof HI1 as ((_ & _ & HMR1 & _) & _). destruct (mr_model B MR LAWS _ _ _ _ HMR1) as (Hh & Hlz & _).
apply (rz_msteps zsegs ms1 ms2 md T Hh Hlz Hm2).
rewrite Forall_forall in IHcs.
apply (IHcs c' Hc' ts gs Ef (exit_state L') (Nat.max k (fresh L')) gb E2 ms2 md L A j Hd' HI2).
+ exact (fagree_step _ Ef E _ k Hfa Hfl HA2).
+ exact (fz_lt_mono _ k _ Hfl (Nat.le_max_l _ _)).
+ apply (Nat.le_trans _ (list_max (map (cert7_allocs gs) cs))); [|exact Hm].
  apply In_list_max. apply in_map. exact Hc'.
+ exact HR.
+ exact HT.
Qed.
End m.

(* at the entry: no targets *)
Corollary drive8_top {fx : FPState} {rc : RunCeil} : forall (API : AllocAPI B),
AllocExtra B (aa_MR API) -> (forall fx' : FPState, @pm16_realizes fx' rc B (aa_MR API) PM_ENTRY REPL) ->
(forall L A m md E, aa_MR API L A m md -> chunk_ok zsegs E m 0 (mkChunk TDEB (CImg TLEN))) ->
(forall fx' : FPState, @realloc_null_realizes fx' rc B (aa_MR API)) ->
forall thr N xs Fin (T : TSet) leaf_chk,
(forall k gb ss E ms md L A, leaf_chk k gb ss = true -> Inv2 API E ss ms md L A gb k -> Fin A ->
   realizes zsegs (mkCfg ms md) T) ->
forall c ss k gb E ms md L A j,
drive8_ok leaf_chk thr N xs [] c ss k gb = true -> Inv2 API E ss ms md L A gb k ->
(cert7_allocs [] c <= j)%nat -> RI8 N Fin j A ->
realizes zsegs (mkCfg ms md) T.
Proof.
intros API AX PMR TABS RN thr N xs Fin T leaf_chk LEAF c ss k gb E ms md L A j Hd HI Hc HR.
exact (drive8_sound API AX PMR TABS RN thr N xs Fin T leaf_chk LEAF c [] [] E ss k gb E ms md L A j Hd HI
  (fagree_refl _ _) eq_refl Hc HR I).
Qed.

Print Assumptions scan_step8.
Print Assumptions drive8_sound.
Print Assumptions drive8_top.

End NativeWorldImage.
