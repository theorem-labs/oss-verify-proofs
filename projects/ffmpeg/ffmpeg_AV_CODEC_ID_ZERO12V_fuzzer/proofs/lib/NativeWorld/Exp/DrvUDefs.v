From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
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
Local Notation mc6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.mc6_check native_image_ctx) (only parsing).
Local Notation ms6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.ms6_check native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pm6_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_hints native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rn6_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_hints native_image_ctx) (only parsing).
Local Notation scan_pre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.scan_pre native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* DrvU: the unified certified driver (certU / driveU_ok).  One driver with every extension built so far:
   - the step: EngY.sym_stepY (AMO, known-bits branch pre-pass, symbolic chunk split/merge over sym_stepX), and, when
     the flag lin is set, LinStep.br_preL before it (sym_stepL: branches decided by the linear facts);
   - symbolic allocation sizes (Drv6S): the ghost heap gs : list (nat * sv), its lower bounds gbL for the checks, its
     exact sizes gbx E gs in the invariant; pm6/rn6 hints, fits, the memset/memcpy sites MS6/MC6, C?Split0, C?Memcpy0;
   - joins, loops and indexed gotos (DrvL): targets carry gs; a goto fixes the ghost heap's address atoms AND the
     atoms of its size terms; the covers check is LinCov.ss_covers3L and the measure check LinCov.meas_decL; a goto
     may arrive with any k (only the block atoms must lie below the target's k), so a loop body may make calls;
   - the scan as one step (DrvS C7Scan), with the exit's linear facts kept as conditions (LinDrv.exit_state);
   - the loop head's rank bound by sv_range (meas_bnd) or by the linear facts (lin_ub / lin_lb).
   The resources stay a parameter (RIU over side_okRB, in DrvUSound); a loop of at most mb+1 bodies is charged
   (mb+1) times its body (DrvL's accounting). *)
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
Import ListNotations.
Open Scope Z_scope.

(* ---------- the step ---------- *)
Section r. Context {fx : FPState}.
Definition stepU (lin : bool) (ss : sstate) : sres :=
if lin then LinStep.sym_stepL zsegs ztbl ss else EngY.sym_stepY zsegs ztbl ss.
Fixpoint run_stopsU (lin : bool) (fuel : nat) (stop : sstate -> bool) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if stop ss then (ss, RS_running) else
  match stepU lin ss with
  | SRun ss' => run_stopsU lin f stop ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
End r.

(* the scan exit with its linear facts kept (LinDrv.exit_state) *)
Definition exit_stateU (L' : bx) : sstate := push_conds (bss L') (xconds (ss_facts (bss L')) (xs_le (bxx L'))).

(* ---------- certificates ---------- *)
Inductive targetU :=
| TJU (J : sstate) (kJ : nat) (gsJ : list (nat * sv))
| TLU (P : sstate) (kI : nat) (gsI : list (nat * sv)) (m : meas).

Inductive certU :=
| CULeaf
| CUBranch (t f : certU)
| CUPm (some : certU)
| CUFree (rest : certU)
| CUFreeNull (rest : certU)
| CUReallocNull (some : certU)
| CUMemset (rest : certU)
| CUMemcpy (rest : certU)
| CUSplit0 (z nz : certU)
| CUMemcpy0 (rest : certU)
| CUJoin (J : sstate) (kJ : nat) (gsJ : list (nat * sv)) (sub rest : certU)
| CULoop (m : meas) (mb : nat) (body : certU)
| CUGoto (i : nat) (s : ren)
| CUScan (sc : scspec) (exits : list certU).

Section ind.
Variable P : certU -> Prop.
Hypothesis HLeaf : P CULeaf.
Hypothesis HBranch : forall t f, P t -> P f -> P (CUBranch t f).
Hypothesis HPm : forall s, P s -> P (CUPm s).
Hypothesis HFree : forall s, P s -> P (CUFree s).
Hypothesis HFreeNull : forall s, P s -> P (CUFreeNull s).
Hypothesis HRn : forall s, P s -> P (CUReallocNull s).
Hypothesis HMs : forall s, P s -> P (CUMemset s).
Hypothesis HMc : forall s, P s -> P (CUMemcpy s).
Hypothesis HSp : forall z nz, P z -> P nz -> P (CUSplit0 z nz).
Hypothesis HMc0 : forall s, P s -> P (CUMemcpy0 s).
Hypothesis HJoin : forall J kJ gsJ sub rest, P sub -> P rest -> P (CUJoin J kJ gsJ sub rest).
Hypothesis HLoop : forall m mb body, P body -> P (CULoop m mb body).
Hypothesis HGoto : forall i s, P (CUGoto i s).
Hypothesis HScan : forall sc cs, Forall P cs -> P (CUScan sc cs).
Fixpoint certU_ind' (c : certU) : P c :=
match c with
| CULeaf => HLeaf
| CUBranch t f => HBranch t f (certU_ind' t) (certU_ind' f)
| CUPm s => HPm s (certU_ind' s)
| CUFree s => HFree s (certU_ind' s)
| CUFreeNull s => HFreeNull s (certU_ind' s)
| CUReallocNull s => HRn s (certU_ind' s)
| CUMemset s => HMs s (certU_ind' s)
| CUMemcpy s => HMc s (certU_ind' s)
| CUSplit0 z nz => HSp z nz (certU_ind' z) (certU_ind' nz)
| CUMemcpy0 s => HMc0 s (certU_ind' s)
| CUJoin J kJ gsJ sub rest => HJoin J kJ gsJ sub rest (certU_ind' sub) (certU_ind' rest)
| CULoop m mb body => HLoop m mb body (certU_ind' body)
| CUGoto i s => HGoto i s
| CUScan sc cs => HScan sc cs ((fix go (l : list certU) : Forall P l :=
    match l with [] => @Forall_nil _ P | x :: t => @Forall_cons _ P x t (certU_ind' x) (go t) end) cs)
end.
End ind.

(* ---------- targets ---------- *)
Definition tpcU (t : targetU) : Z := match t with TJU J _ _ => ss_pc J | TLU P _ _ _ => ss_pc P end.
Definition tfz1U (t : targetU) : list nat := match t with TJU _ _ _ => [] | TLU _ _ _ m => meas_atoms m end.
Definition tfzU (ts : list targetU) : list nat := flat_map tfz1U ts.

Definition gs_eqb (a b : list (nat * sv)) : bool :=
all2 (fun p q => Nat.eqb (fst p) (fst q) && sv_eqb (snd p) (snd q)) a b.
(* the atoms of the ghost heap's size terms *)
Definition gs_offs (gs : list (nat * sv)) : list nat := flat_map (fun p => sv_offs (snd p)) gs.

(* a goto: the target covers the state (with the linear facts), fixing the ghost heap's address and size atoms, the
   target's anchored atoms and the frozen atoms fz *)
Definition gotoU_ok (s : ren) (J L : sstate) (gs : list (nat * sv)) (fz : list nat) : bool :=
ss_covers3L (map fst gs ++ gs_offs gs ++ map fst (anchored_atoms (ss_facts J)) ++ fz) s J L
&& OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub (anchored_atoms (ss_facts J)) (anchored_atoms (ss_facts L)).

(* the head's rank is at most mb: by sv_range, or by the linear facts *)
Definition meas_bndU (G : facts) (m : meas) (mb : nat) : bool :=
meas_bnd G m mb ||
match m with
| MDown v => lin_ub G v (Z.of_nat mb)
| MUp v b => lin_lb G v (b - Z.of_nat mb)
end.

(* a goto need not arrive with the target's k (calls in a loop body raise k): the invariant uses k only to bound the
   ghost heap's block atoms, so the blocks' atoms must lie below the target's k *)
Definition gs_lt (k : nat) (gs : list (nat * sv)) : bool := forallb (fun p => Nat.ltb (fst p) k) gs.

Definition stopU (thr : Z) (xs : list Z) (ts : list targetU) (ss : sstate) : bool :=
stop5 thr ss || existsb (Z.eqb (ss_pc ss)) (xs ++ map tpcU ts).

Section d. Context {fx : FPState}.
Variable lin : bool.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Variable thr : Z.
Variable N : Z.
Variable xs : list Z.

Definition goto_chkU (ts : list targetU) (i : nat) (s : ren) (s1 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match nth_error ts i with
| Some (TJU J kJ gsJ) => gs_lt kJ gs && gs_eqb gs gsJ && gotoU_ok s J s1 gs (tfzU (skipn (S i) ts))
| Some (TLU P kI gsI m) =>
  gs_lt kI gs && gs_eqb gs gsI && gotoU_ok s P s1 gs (tfzU (skipn (S i) ts)) && meas_decL (ss_facts s1) s m
| None => false
end.

Fixpoint driveU_ok (ts : list targetU) (c : certU) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match c with
| CUJoin J kJ gsJ sub rest =>
  fz_lt (tfzU ts) kJ && driveU_ok ts rest J kJ gsJ && driveU_ok (TJU J kJ gsJ :: ts) sub ss0 k gs
| CULoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := run_stopsU lin 1 (fun _ => false) ss in
  meas_bndU (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => driveU_ok (TLU ss0 k gs m :: ts) body s1 k gs
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsU lin FUEL (stopU thr xs ts) ss in
let gb1 := gbL (ss_facts s1) gs in
wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
forallb (fun p => sv_atoms_lt k (snd p)) gs &&
match st, c with
| RS_stopped (SR_branch bc a b), CUBranch t f =>
  driveU_ok ts t (add_cond s1 (mkAC bc a b)) k gs && driveU_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, CULeaf => leaf_chk k gs s1
| RS_running, CUPm cs =>
  match pm6_hints s1 k with
  | Some (pi, v, hi) => pm6_check N s1 pi v hi k gb1 &&
    driveU_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUFree c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb1 && driveU_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
  | None => false
  end
| RS_running, CUFreeNull c' => fnull_check s1 && driveU_ok ts c' (fnull_state s1) k gs
| RS_running, CUReallocNull cs =>
  match rn6_hints s1 k with
  | Some (ri, v, hi) => rn6_check N s1 ri hi k gb1 &&
    driveU_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUMemset c' =>
  match ms6_hints s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in ms6_check s1 gs m k &&
    driveU_ok ts c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUMemcpy c' =>
  match mc6_hints s1 gs with
  | Some m => let ci := mc6_ci s1 m in mc6_check s1 gs m k &&
    driveU_ok ts c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUSplit0 z nz =>
  driveU_ok ts z (a2_zero s1 BC_EQ) k gs && driveU_ok ts nz (a2_zero s1 BC_NE) k gs
| RS_running, CUMemcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => memcpy0_check s1 ra k && is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) &&
    regs_atoms_lt k (ss_fregs s1) && driveU_ok ts c' (mc0_state s1 ra k) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUGoto i s => goto_chkU ts i s s1 k gs
| RS_running, CUScan sc cs =>
  match scan_pre sc s1 k gb1 with
  | Some EX => all2 (fun c' L => match scan_exit sc s1 L with
                                 | Some L' => exit_ok s1 L' && driveU_ok ts c' (exit_stateU L') (Nat.max k (fresh L')) gs
                                 | None => false
                                 end) cs EX
  | None => false
  end
| _, _ => false
end
end.
End d.

(* allocations on the longest path, given the targets' budgets (DrvL's accounting) *)
Fixpoint certU_allocs (bs : list nat) (c : certU) : nat :=
match c with
| CULeaf => 0
| CUBranch t f | CUSplit0 t f => Nat.max (certU_allocs bs t) (certU_allocs bs f)
| CUPm s | CUReallocNull s => S (certU_allocs bs s)
| CUFree c' | CUFreeNull c' | CUMemset c' | CUMemcpy c' | CUMemcpy0 c' => certU_allocs bs c'
| CUJoin _ _ _ s r => certU_allocs (certU_allocs bs r :: bs) s
| CULoop _ mb b => Nat.iter (S mb) (fun x => certU_allocs (x :: bs) b) 0%nat
| CUGoto i _ => nth i bs 0%nat
| CUScan _ cs => list_max (map (certU_allocs bs) cs)
end.

End NativeWorldImage.
