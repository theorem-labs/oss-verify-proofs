From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Big2Loop.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.WireEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation b_entry := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Big2Loop.b_entry native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation mc_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_check native_image_ctx) (only parsing).
Local Notation ms_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_check native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation rn_check5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.rn_check5 native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* DrvSHead: computation only.  ExtD2a's run (Big2Loop.b_entry, later call, the 1088-byte symbolic payload as ghost
   block (10, SZ)), stopped at the first arrival at the packet-loop head 0x7f19c: the state HL, its k HLk = 1700 and
   its ghost heap HLgb (15 blocks). *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvGen.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngY.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Mset1 Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Big2Loop WireEnt.
Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance PropExec.fx0.
Set Printing Width 250.

Definition SCAN_PC : Z := CA_export_LLVMFuzzerTestOneInput_pc8c.
Definition stopD (ss : sstate) : bool := stop5 64 ss || (ss_pc ss =? SCAN_PC).

Fixpoint runD (fuel : nat) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if stopD ss then (ss, RS_running) else
  match sym_stepY zsegs ztbl ss with
  | SRun ss' => runD f ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.

Record wn := mkW { w_ss : sstate; w_k : nat; w_gb : list (nat * Z) }.
Fixpoint bump_br (l : list (Z * N)) (x : Z) : list (Z * N) * N :=
  match l with
  | [] => ([(x, 1%N)], 1%N)
  | (y, c) :: t => if y =? x then ((y, N.succ c) :: t, N.succ c) else let '(t', c') := bump_br t x in ((y, c) :: t', c')
  end.

Inductive dres := DHead (w : wn) (seg : N) (log : list (Z * bool)) | DFail (pc : Z) (seg : N) (log : list (Z * bool)) | DOut (seg : N).

(* the first state at SCAN_PC; log: (site pc, its check) for every site passed *)
Fixpoint dexp (budget : nat) (work : list wn) (seg : N) (brs : list (Z * N)) (log : list (Z * bool)) : dres :=
match budget with
| O => DOut seg
| S b =>
  match work with
  | [] => DOut seg
  | w :: rest =>
    let k := w_k w in let gb := w_gb w in
    let '(s1, st) := runD 400000 (coalesce_ss (w_ss w)) in
    let seg' := N.succ seg in
    let fail := DFail (ss_pc s1) seg' log in
    match st with
    | RS_running =>
      let pc := ss_pc s1 in
      if pc =? SCAN_PC then DHead (mkW s1 k gb) seg' log
      else if pc =? REA_PC then
        match rn_hints s1 k with
        | Some ri => dexp b (mkW (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb) :: rest) seg' brs
                       ((pc, rn_check5 (2 ^ 30) s1 ri k gb) :: log)
        | None => fail
        end
      else if pc =? MEMSET_PC then
        match ms_hints s1 gb with
        | Some mi => dexp b (mkW (wpost s1 (mi_ra mi) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gb :: rest)
                       seg' brs ((pc, ms_check s1 mi k gb) :: log)
        | None => fail
        end
      else if pc =? MEMCPY_PC then
        match mc_hints s1 gb with
        | Some ci => dexp b (mkW (wpost s1 (ci_ra ci) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gb :: rest)
                       seg' brs ((pc, mc_check s1 ci k gb) :: log)
        | None => fail
        end
      else if pc =? RET_PC then dexp b rest seg' brs log
      else if pc =? PM_ENTRY then
        match pm_hints s1 k with
        | Some pi => dexp b (mkW (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb) :: rest) seg' brs
                       ((pc, pm_check s1 pi k gb) :: log)
        | None => fail
        end
      else if pc =? FREE_PC then
        if fnull_check s1 then dexp b (mkW (fnull_state s1) k gb :: rest) seg' brs log else
        match free_hints s1 k with
        | Some fi => dexp b (mkW (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb) :: rest) seg' brs
                       ((pc, free_check s1 fi k gb) :: log)
        | None => fail
        end
      else dexp b rest seg' brs log
    | RS_stopped (SR_branch c x y) =>
      let pc := ss_pc s1 in
      let '(brs', cp) := bump_br brs pc in
      let w1 := mkW (add_cond s1 (mkAC c x y)) k gb in
      let w0 := mkW (add_cond s1 (mkAC (neg_bc c) x y)) k gb in
      dexp b (if (1 <? cp)%N then w1 :: rest else w1 :: w0 :: rest) seg' brs' log
    | _ => dexp b rest seg' brs log
    end
  end
end.

Time Definition hd : dres := Eval vm_compute in
  dexp 3000 [mkW (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Big2Loop.b_entry blk_fact (SLit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.WireEnt.W_C) (SLit 0)) K0 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Big2Loop.GB0] 0 [] [].
Definition HLw : wn := match hd with DHead w _ _ => w | _ => mkW (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Big2Loop.b_entry blk_fact (SLit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.WireEnt.W_C) (SLit 0)) K0 [] end.
Definition HL : sstate := Eval vm_compute in w_ss HLw.
Definition HLk : nat := Eval vm_compute in w_k HLw.
Definition HLgb : list (nat * Z) := Eval vm_compute in w_gb HLw.

End NativeWorldImage.
