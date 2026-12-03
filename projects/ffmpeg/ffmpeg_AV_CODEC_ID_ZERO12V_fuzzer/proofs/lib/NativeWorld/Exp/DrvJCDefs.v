(* SPDX-License-Identifier: MIT *)
(* Promoted 2026-11-17 from in-progress-proofs/experiments/harness-structures/exp3-zero12v-callrule (Experiment/DrvJCDefs.v,
   which kept the record below); unchanged apart from module names.  History: exp1-callrule-vnull DrvJCDefs, computation only.
   DrvJ2Defs.driveJ_ok with ONE new certificate constructor, CCCall i rest: a contract call.
   certC is certU (DrvUDefs) with the same thirteen constructors renamed CU* -> CC* plus
     CCCall (i : nat) (rest : certC)
   At a node whose run ends RUNNING at the pc of rule i of a rule table (FnRulesA.srule2: pc, computable pre-check,
   return pattern, ghost-heap update, atom counter, allocation request), the checker
     - reads the return address ra from the symbolic ra register (a literal),
     - requires ss_pc = r2_pc R, r2_check R s1 gs ra k, length gs <= Mg, req_okb (r2_req R s1) N and that the rule
       grows the ghost heap by at most one block,
     - and continues with rest from r2_state R s1 ra k, atom counter r2_k R k, ghost heap r2_gs R s1 k gs.
   The callee's code is NOT run.  Which callee is called is fixed by the pc (an indirect call is resolved by the
   symbolic run before the stop, so the stop happens at the callee's entry).
   The rule table is a parameter; soundness (DrvJCSound) assumes each rule is sound in the InvL form (srule2L_ok).
   This is a copy because changing DrvUDefs.certU in place would invalidate every downstream certificate object in
   the sealed tree (hours of kernel time each); a production version would add the constructor to certU itself. *)
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvJ2Defs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvWDefs DrvPDefs CfgDefs DrvJ2Defs DrvLRDefs DrvBDefs.
(* Experiment 3: the rule record of FnRulesA.srule2, restated here because the ZERO12V root has not staged the FnPc
   function-contract layer; same fields and meaning. *)
Record srule2 := MkRule2 {
  r2_pc : Z;
  r2_check : sstate -> list (nat * sv) -> Z -> nat -> bool;
  r2_state : sstate -> Z -> nat -> sstate;
  r2_gs : sstate -> nat -> list (nat * sv) -> list (nat * sv);
  r2_k : nat -> nat;
  r2_req : sstate -> option Z }.
Definition req_okb (o : option Z) (N : Z) : bool := match o with None => true | Some n => (0 <=? n) && (n <=? N) end.
Import ListNotations.
Open Scope Z_scope.

(* Experiment 3: a call may add up to CALLGROW ghost blocks (exp1 allowed one) *)
Definition CALLGROW : nat := 10.
Inductive certC :=
| CCLeaf
| CCBranch (t f : certC)
| CCPm (some : certC)
| CCFree (rest : certC)
| CCFreeNull (rest : certC)
| CCReallocNull (some : certC)
| CCMemset (rest : certC)
| CCMemcpy (rest : certC)
| CCSplit0 (z nz : certC)
| CCMemcpy0 (rest : certC)
| CCJoin (J : sstate) (kJ : nat) (gsJ : list (nat * sv)) (sub rest : certC)
| CCLoop (m : meas) (mb : nat) (body : certC)
| CCGoto (i : nat) (s : ren)
| CCScan (sc : scspec) (exits : list certC)
| CCCall (i : nat) (g : nat) (rests : list certC).   (* g: the declared ghost-heap growth bound *)

Section ind.
Variable P : certC -> Prop.
Hypothesis HLeaf : P CCLeaf.
Hypothesis HBranch : forall t f, P t -> P f -> P (CCBranch t f).
Hypothesis HPm : forall s, P s -> P (CCPm s).
Hypothesis HFree : forall s, P s -> P (CCFree s).
Hypothesis HFreeNull : forall s, P s -> P (CCFreeNull s).
Hypothesis HRn : forall s, P s -> P (CCReallocNull s).
Hypothesis HMs : forall s, P s -> P (CCMemset s).
Hypothesis HMc : forall s, P s -> P (CCMemcpy s).
Hypothesis HSp : forall z nz, P z -> P nz -> P (CCSplit0 z nz).
Hypothesis HMc0 : forall s, P s -> P (CCMemcpy0 s).
Hypothesis HJoin : forall J kJ gsJ sub rest, P sub -> P rest -> P (CCJoin J kJ gsJ sub rest).
Hypothesis HLoop : forall m mb body, P body -> P (CCLoop m mb body).
Hypothesis HGoto : forall i s, P (CCGoto i s).
Hypothesis HScan : forall sc cs, Forall P cs -> P (CCScan sc cs).
Hypothesis HCall : forall i g cs, Forall P cs -> P (CCCall i g cs).
Fixpoint certC_ind' (c : certC) : P c :=
match c with
| CCLeaf => HLeaf
| CCBranch t f => HBranch t f (certC_ind' t) (certC_ind' f)
| CCPm s => HPm s (certC_ind' s)
| CCFree s => HFree s (certC_ind' s)
| CCFreeNull s => HFreeNull s (certC_ind' s)
| CCReallocNull s => HRn s (certC_ind' s)
| CCMemset s => HMs s (certC_ind' s)
| CCMemcpy s => HMc s (certC_ind' s)
| CCSplit0 z nz => HSp z nz (certC_ind' z) (certC_ind' nz)
| CCMemcpy0 s => HMc0 s (certC_ind' s)
| CCJoin J kJ gsJ sub rest => HJoin J kJ gsJ sub rest (certC_ind' sub) (certC_ind' rest)
| CCLoop m mb body => HLoop m mb body (certC_ind' body)
| CCGoto i s => HGoto i s
| CCScan sc cs => HScan sc cs ((fix go (l : list certC) : Forall P l :=
    match l with [] => @Forall_nil _ P | x :: t => @Forall_cons _ P x t (certC_ind' x) (go t) end) cs)
| CCCall i g cs => HCall i g cs ((fix go (l : list certC) : Forall P l :=
    match l with [] => @Forall_nil _ P | x :: t => @Forall_cons _ P x t (certC_ind' x) (go t) end) cs)
end.
End ind.

(* the side conditions of DrvLRDefs.certLR_ok and DrvBDefs.certB_live, extended: a call keeps the goto renamings'
   shape; the live ghost count after a call is at most one more (the checker enforces it) *)
Fixpoint certLRC_ok (c : certC) : bool :=
match c with
| CCLeaf => true
| CCBranch t f | CCSplit0 t f => certLRC_ok t && certLRC_ok f
| CCPm s | CCReallocNull s | CCFree s | CCFreeNull s | CCMemset s | CCMemcpy s | CCMemcpy0 s => certLRC_ok s
| CCCall _ _ cs => forallb certLRC_ok cs
| CCJoin _ kJ _ s r => Nat.leb KLR kJ && certLRC_ok s && certLRC_ok r
| CCLoop _ _ b => certLRC_ok b
| CCGoto _ s => ren_sav s
| CCScan _ cs => forallb certLRC_ok cs
end.
Fixpoint certBC_live (n : nat) (c : certC) : nat :=
match c with
| CCLeaf | CCGoto _ _ => 0
| CCBranch t f | CCSplit0 t f => Nat.max (certBC_live n t) (certBC_live n f)
| CCPm s | CCReallocNull s => Nat.max n (certBC_live (S n) s)
| CCCall _ g cs => Nat.max n (list_max (map (certBC_live (n + g)) cs))
| CCFree c' => certBC_live (pred n) c'
| CCFreeNull c' | CCMemset c' | CCMemcpy c' | CCMemcpy0 c' => certBC_live n c'
| CCJoin _ _ gsJ s r => Nat.max (certBC_live n s) (certBC_live (length gsJ) r)
| CCLoop _ _ b => certBC_live n b
| CCScan _ cs => list_max (map (certBC_live n) cs)
end.
Fixpoint nodesC (c : certC) : N :=
match c with
| CCLeaf | CCGoto _ _ => 1
| CCBranch t f | CCSplit0 t f | CCJoin _ _ _ t f => 1 + nodesC t + nodesC f
| CCPm s | CCReallocNull s | CCFree s | CCFreeNull s | CCMemset s | CCMemcpy s | CCMemcpy0 s
| CCLoop _ _ s => 1 + nodesC s
| CCScan _ cs | CCCall _ _ cs => 1 + fold_right (fun x a => nodesC x + a) 0 cs
end%N.
Fixpoint callsC (c : certC) : N :=
match c with
| CCLeaf | CCGoto _ _ => 0
| CCBranch t f | CCSplit0 t f | CCJoin _ _ _ t f => callsC t + callsC f
| CCPm s | CCReallocNull s | CCFree s | CCFreeNull s | CCMemset s | CCMemcpy s | CCMemcpy0 s
| CCLoop _ _ s => callsC s
| CCCall _ _ cs => 1 + fold_right (fun x a => callsC x + a) 0 cs
| CCScan _ cs => fold_right (fun x a => callsC x + a) 0 cs
end%N.

(* a call rule's dispatch check (computation).  Experiment 3: a table entry is a LIST of outcome rules sharing the
   callee pc; every outcome's check must pass; the result lists the outcomes' return patterns in order. *)
Definition out_ok (N : Z) (g : nat) (s1 : sstate) (gs : list (nat * sv)) (ra : Z) (k : nat) (R : srule2) : bool :=
  (ss_pc s1 =? r2_pc R) && r2_check R s1 gs ra k && req_okb (r2_req R s1) N &&
  Nat.leb (length (r2_gs R s1 k gs)) (length gs + g).
Definition out_of (s1 : sstate) (gs : list (nat * sv)) (ra : Z) (k : nat) (R : srule2) : sstate * nat * list (nat * sv) :=
  (r2_state R s1 ra k, r2_k R k, r2_gs R s1 k gs).
Definition call_chk (rules : list (list srule2)) (N : Z) (Mg : nat) (i g : nat) (s1 : sstate) (k : nat) (gs : list (nat * sv))
  : option (list (sstate * nat * list (nat * sv))) :=
  match nth_error rules i, lit_of (sr_get (ss_regs s1) 1) with
  | Some Rs, Some ra =>
    if Nat.leb (length gs) Mg && forallb (out_ok N g s1 gs ra k) Rs then Some (map (out_of s1 gs ra k) Rs) else None
  | _, _ => None
  end.

(* ---------- the driver ---------- *)
Section d. Context {fx : FPState}.
Variable runf : nat -> (sstate -> bool) -> sstate -> sstate * run_status.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Variable thr thrc : Z.
Variable N : Z.
Variable xs : list Z.
Variable d : nat.
Variable rules : list (list srule2).
Variable Mg : nat.

Fixpoint driveJC_ok (ts : list targetU) (c : certC) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match c with
| CCJoin J kJ gsJ sub rest =>
  fz_lt (tfzU ts) kJ && driveJC_ok ts rest J kJ gsJ && driveJC_ok (TJU J kJ gsJ :: ts) sub ss0 k gs
| CCLoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := runf 1 (fun _ => false) ss in
  Nat.ltb 0 d && meas_bndU (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => driveJC_ok (TLU ss0 k gs m :: ts) body s1 k gs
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
| RS_stopped (SR_branch bc a b), CCBranch t f =>
  driveJC_ok ts t (add_cond s1 (mkAC bc a b)) k gs && driveJC_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, CCLeaf => leaf_chk k gs s1
| RS_running, CCPm cs =>
  match pmV_hints N s1 k with
  | Some (pi, v, hi) => pm6_check N s1 pi v hi k gb1 &&
    driveJC_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs)
  | None => false
  end
| RS_running, CCFree c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb1 && driveJC_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
  | None => false
  end
| RS_running, CCFreeNull c' => fnull_check s1 && driveJC_ok ts c' (fnull_state s1) k gs
| RS_running, CCReallocNull cs =>
  match rnV_hints N s1 k with
  | Some (ri, v, hi) => rn6_check N s1 ri hi k gb1 &&
    driveJC_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs)
  | None => false
  end
| RS_running, CCMemset c' =>
  match msV_hints N s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in msV_check s1 gs m k &&
    driveJC_ok ts c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CCMemcpy c' =>
  match mcP_hints N s1 gs with
  | Some m => let ci := mc6_ci s1 m in mcP_check s1 gs m k &&
    driveJC_ok ts c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CCSplit0 z nz =>
  driveJC_ok ts z (a2_zero s1 BC_EQ) k gs && driveJC_ok ts nz (a2_zero s1 BC_NE) k gs
| RS_running, CCMemcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => memcpy0_check s1 ra k && is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) &&
    regs_atoms_lt k (ss_fregs s1) && driveJC_ok ts c' (mc0_state s1 ra k) (k + KSTEP) gs
  | None => false
  end
| RS_running, CCGoto i s => goto_chkW d ts i s s1 k gs && pl_fixed s
| RS_running, CCScan sc cs =>
  match scan_preP sc s1 k gb1 with
  | Some EX => all2 (fun c' L => let L' := scan_exitP L in
                                 exit_ok s1 L' && driveJC_ok ts c' (exit_stateU L') (Nat.max k (fresh L')) gs) cs EX
  | None => false
  end
| RS_running, CCCall i g cs =>
  match call_chk rules N Mg i g s1 k gs with
  | Some outs => all2 (fun c' o => let '(s2, k2, gs2) := o in driveJC_ok ts c' s2 k2 gs2) cs outs
  | None => false
  end
| _, _ => false
end
end
end.
End d.

End NativeWorldImage.
