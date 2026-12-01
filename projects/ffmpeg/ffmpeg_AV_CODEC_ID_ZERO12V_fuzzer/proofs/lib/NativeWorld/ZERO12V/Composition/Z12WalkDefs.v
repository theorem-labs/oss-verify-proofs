(* SPDX-License-Identifier: MIT *)
(* Rule 8 lean interface (runs/zero12v-split, B155; SCRATCH world): the definitions ZERO12V's kernel verdict statements use (walk booleans over the rule table DATA, start
   states, class conditions, side conditions).
   Text moved verbatim from ZERO12VOpenCond.v, ZERO12VShortSkel.v, ZERO12VSkel.v, ZERO12VFullSkel.v, which now Require Export this module, so every name is the same constant.
   No proof module, no rule-table soundness, no decode-function proof, no composition in its closure. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP09 YP0l YM05 YK14 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvUDefs DrvWDefs DrvPDefs DrvJ2Defs DrvJ2LDefs DrvJCDefs DrvJCGDefs DrvLRDefs DrvBDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ResB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.OpenCK.CkPosData OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortCheck.
Import ListNotations. Open Scope Z_scope.

Definition z12_N : Z := 2 ^ 28 + 64.
Definition z12_Mg_entry : nat := 30.   (* MG of the entry jobs and of the small-class body walk *)
Definition z12_Mg_held : nat := 45.    (* mg of the held-loop walks (z12_xheld.py, as R210's x1 runs) *)
Definition walk_head := (sstate * nat * list (nat * sv))%type.
Definition tjA (h : walk_head) : targetU := let '(P, k, g) := h in TJU P k g.
Definition z12_grow : list nat := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanonLibU.GROW_CANON OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.p_z12.
(* the resource side condition DrvU.driveUGQ_sound takes beside the walk boolean (CLJR CljrSkelU.sideCG) *)
Definition sideA (Mg : nat) (c : certC) (gs : list (nat * sv)) : Prop :=
  certLRC_ok c = true /\ (certBCG_live z12_grow (length gs) c <= Mg)%nat.
Section Image.
Context `{image : NativeRunImage}.
(* the one walk boolean of every ZERO12V job: the shared driver DrvU.driveU_ok with the config view (runJ), leaf check
   leafJ, thresholds 64 / 128, request bound 2^28 + 64, stop list xs, goto depth 8, call check over RULES_Z12X with
   limit Mg, renamed goto check GhostRen.goto_chkR 8 (entry jobs: DRV; held: z12_xheld.py drvT; small body: A2Tools DRVK) *)
Definition z12_drv {fx : FPState} (xs : list Z) (Mg : nat) (ts : list targetU) (c : certC) (P : sstate) (k : nat)
  (g : list (nat * sv)) : bool :=
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvU.driveU_ok (fx:=fx) (run_stopsU true) (runJ (run_stopsU true)) leafJ 64 128 z12_N xs 8
    (call_chk OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X z12_N Mg) (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.GhostRen.goto_chkR 8) ts c P k g.
Definition z12_walk_on (xs : list Z) (Mg : nat) (ts : list targetU) (c : certC) (P : sstate) (k : nat) (g : list (nat * sv)) : Prop :=
  forall fx : FPState, @z12_drv fx xs Mg ts c P k g = true.
Definition add_condsA (s : sstate) (cs : list acond) : sstate := fold_left add_cond cs s.
Definition first_startA (lo hi : Z) (cs : list acond) : sstate :=
  add_condsA (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent.p_entryJ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.V_RELRO lo hi (SLit 0) (SOff 43 0)) cs.
Definition later_startA (lo hi : Z) (cs : list acond) : sstate :=
  add_condsA (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Ent.p_entryJ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.VnEnt.V_RELRO lo hi (SLit OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.LeafDefs.L_C) (SLit 0)) cs.
(* an entry job's verdict: the certificate c from the start state st reaches the heads HS (as targets) *)
Definition entry_onA (xs : list Z) (HS : list walk_head) (c : certC) (st : sstate) : Prop :=
  z12_walk_on xs z12_Mg_entry (map tjA HS) c st OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 [].
(* every head has a body certificate accepted from it (no outer targets) with its side condition *)
Definition heads_onA (xs : list Z) (Mg : nat) (HS : list walk_head) : Prop :=
  forall i P k g, nth_error HS i = Some (P, k, g) -> (KLR <= k)%nat /\
    exists c, z12_walk_on xs Mg [] c P k g /\ sideA Mg c g.
End Image.
Section Image.
Context `{image : NativeRunImage}.
(* the one walk boolean of the short-runner checks: exactly ZERO12VShortClass.short_walk (the boolean the native job
   runs/zero12v-skel2/certgen/a2/jobs/A2ShortCheck.v evaluated) *)
Definition z12_short_on (xs : list Z) (ts : list targetU) (c : certC) (P : sstate) (k : nat) (g : list (nat * sv)) : Prop :=
  forall fx : FPState, @OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.ZERO12VShortCheck.short_ok image fx true leafJ 64 128 z12_N xs 8
    OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZERO12V.Codec.Rule.Z12Check.RULES_Z12X z12_Mg_entry ts c P k g = true.
(* the W-driver boolean of the empty-payload entries (A2Empty_first / A2Empty_later jobs) *)
Definition z12_empty_on (xs : list Z) (c : certU) (st : sstate) : Prop :=
  forall fx : FPState, @driveW_ok image fx true leafP 64 128 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.ResB.RES_N xs 8 [] c st OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.K0 [] = true.
End Image.
(* the empty entries' side condition (ZERO12VEmptyHarness.zero_side: certLR_ok and live bound 17) *)
Definition z12_zero_side (c : certU) : Prop := certLR_ok c = true /\ (certB_live 0 c <= 17)%nat.
Definition z12_pos_cs : list acond :=
  OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.OpenCK.CkPosData.CF_POSITIVE ++ OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.OpenCK.CkPosData.frame_entry_conds.
Definition z12_small_cs : list acond :=
  [mkAC BC_LTU (OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Canon.DecCanon.dimg_prod (SLit 0) (SLit 0)) (SLit (2 ^ 28))].
Definition z12_dims_cs : list acond := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.CF_OPEN_FAILS.
Definition z12_bpcs_cs : list acond := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.VSkel.WalkData.ZERO12VClassData.CF_BPCS_NEG.
Definition z12_tail_lo : Z := 268435450.
Definition z12_tail_hi : Z := 268435455.
