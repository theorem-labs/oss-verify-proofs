From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation mc_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.mc_check native_image_ctx) (only parsing).
Local Notation ms_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.ms_check native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation rn_check5 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.rn_check5 native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation run_stopsP := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.run_stopsP native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* The ok04 driver with joins and loops (cert6 / drive6_ok): Drv5Defs' checker (memset / memcpy / realloc(NULL, n)
   sites) plus
   - C6Join J kJ gbJ sub rest: JoinDefs' join; rest is checked once from J under the enclosing targets, sub from the
     current state with the join target pushed;
   - C6Loop m mb body: the current state is a loop head (invariant); one step is taken, then body is checked with the
     loop target pushed.  The head's facts bound the measure's rank by mb;
   - C6Goto i s: the run stopped at the pc of the i-th enclosing target; the target covers the state under the
     renaming s (JoinCov.ss_covers3), with k and gb the target's; for a loop target the measure falls (LoopX.meas_dec).
   The renaming must fix the ghost-heap atoms, the target's anchored atoms and the frozen atoms of the targets outside
   the i-th: the measure atoms of every loop enclosing it (tfz (skipn (S i) ts)); a back edge renames its own loop's
   measure atoms.  Runs stop at stop5 thr, the extra leaf pcs xs, and every target's pc. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YL0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1 Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require JoinDefs.
Import ListNotations.
Open Scope Z_scope.

Inductive target :=
| TJ (J : sstate) (kJ : nat) (gbJ : list (nat * Z))
| TL (P : sstate) (kI : nat) (gbI : list (nat * Z)) (m : meas).

Inductive cert6 :=
| C6Leaf
| C6Branch (t f : cert6)
| C6Pm (some : cert6)
| C6Free (rest : cert6)
| C6FreeNull (rest : cert6)
| C6ReallocNull (some : cert6)
| C6Memset (rest : cert6)
| C6Memcpy (rest : cert6)
| C6Join (J : sstate) (kJ : nat) (gbJ : list (nat * Z)) (sub rest : cert6)
| C6Loop (m : meas) (mb : nat) (body : cert6)
| C6Goto (i : nat) (s : ren).

(* the atoms of a symbolic value *)
Fixpoint sv_offs (v : sv) : list nat :=
match v with
| SLit _ | SData _ _ _ => []
| SOff n _ => [n]
| SAlu _ a b | SAluw _ a b | SMd _ a b | SMdw _ a b | SF2 _ a b => sv_offs a ++ sv_offs b
| SExt _ _ a | SF1 _ a => sv_offs a
| SF3 _ a b c => sv_offs a ++ sv_offs b ++ sv_offs c
end.
Definition meas_atoms (m : meas) : list nat := match m with MDown v | MUp v _ => sv_offs v end.
Definition tpc (t : target) : Z := match t with TJ J _ _ => ss_pc J | TL P _ _ _ => ss_pc P end.
Definition tfz1 (t : target) : list nat := match t with TJ _ _ _ => [] | TL _ _ _ m => meas_atoms m end.
(* the frozen atoms: the measure atoms of every loop on the stack *)
Definition tfz (ts : list target) : list nat := flat_map tfz1 ts.
Definition fz_lt (fz : list nat) (k : nat) : bool := forallb (fun a => Nat.ltb a k) fz.

(* the rank of the measure at the head is at most mb *)
Definition meas_bnd (G : facts) (m : meas) (mb : nat) : bool :=
match m with
| MDown v => match sv_range G v with Some (_, h) => (0 <=? h) && (h <=? Z.of_nat mb) | None => false end
| MUp v b => match sv_range G v with Some (l, _) => (b - l <=? Z.of_nat mb) | None => false end
end.

Definition goto6_ok (s : ren) (J L : sstate) (gb : list (nat * Z)) (fz : list nat) : bool :=
ss_covers3 (map fst gb ++ map fst (anchored_atoms (ss_facts J)) ++ fz) s J L
&& OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.JoinDefs.anch_sub (anchored_atoms (ss_facts J)) (anchored_atoms (ss_facts L)).

Definition stop6 (thr : Z) (xs : list Z) (ts : list target) (ss : sstate) : bool :=
stop5 thr ss || existsb (Z.eqb (ss_pc ss)) (xs ++ map tpc ts).

Section d. Context {fx : FPState}.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Variable thr : Z.
Variable N : Z.
Variable xs : list Z.

Definition goto_chk (ts : list target) (i : nat) (s : ren) (s1 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
match nth_error ts i with
| Some (TJ J kJ gbJ) => Nat.eqb k kJ && nzl_eqb gb gbJ && goto6_ok s J s1 gb (tfz (skipn (S i) ts))
| Some (TL P kI gbI m) =>
  Nat.eqb k kI && nzl_eqb gb gbI && goto6_ok s P s1 gb (tfz (skipn (S i) ts)) && meas_dec (ss_facts s1) s m
| None => false
end.

Fixpoint drive6_ok (ts : list target) (c : cert6) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
match c with
| C6Join J kJ gbJ sub rest =>
  fz_lt (tfz ts) kJ && drive6_ok ts rest J kJ gbJ && drive6_ok (TJ J kJ gbJ :: ts) sub ss0 k gb
| C6Loop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := run_stopsP 1 (fun _ => false) ss in
  meas_bnd (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => drive6_ok (TL ss0 k gb m :: ts) body s1 k gb
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsP FUEL (stop6 thr xs ts) ss in
wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
match st, c with
| RS_stopped (SR_branch bc a b), C6Branch t f =>
  drive6_ok ts t (add_cond s1 (mkAC bc a b)) k gb && drive6_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb
| RS_running, C6Leaf => leaf_chk k gb s1
| RS_running, C6Pm cs =>
  match pm_hints s1 k with
  | Some pi => pm_check s1 pi k gb && (pi_n pi <=? N) &&
    drive6_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb)
  | None => false
  end
| RS_running, C6Free c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb && drive6_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb)
  | None => false
  end
| RS_running, C6FreeNull c' => fnull_check s1 && drive6_ok ts c' (fnull_state s1) k gb
| RS_running, C6ReallocNull cs =>
  match rn_hints s1 k with
  | Some ri => rn_check5 N s1 ri k gb &&
    drive6_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb)
  | None => false
  end
| RS_running, C6Memset c' =>
  match ms_hints s1 gb with
  | Some mi => ms_check s1 mi k gb &&
    drive6_ok ts c' (wpost s1 (mi_ra mi) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gb
  | None => false
  end
| RS_running, C6Memcpy c' =>
  match mc_hints s1 gb with
  | Some ci => mc_check s1 ci k gb &&
    drive6_ok ts c' (wpost s1 (ci_ra ci) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gb
  | None => false
  end
| RS_running, C6Goto i s => goto_chk ts i s s1 k gb
| _, _ => false
end
end.
End d.

(* allocations on the longest path, given the budgets gs of the targets: a goto i costs the i-th budget; a join's
   target costs its rest; a loop of at most mb + 1 bodies costs f^(mb+1)(0), with f x the body's cost when the way
   back costs x *)
Fixpoint cert6_allocs (gs : list nat) (c : cert6) : nat :=
match c with
| C6Leaf => 0
| C6Branch t f => Nat.max (cert6_allocs gs t) (cert6_allocs gs f)
| C6Pm s | C6ReallocNull s => S (cert6_allocs gs s)
| C6Free c' | C6FreeNull c' | C6Memset c' | C6Memcpy c' => cert6_allocs gs c'
| C6Join _ _ _ s r => cert6_allocs (cert6_allocs gs r :: gs) s
| C6Loop _ mb b => Nat.iter (S mb) (fun x => cert6_allocs (x :: gs) b) 0%nat
| C6Goto i _ => nth i gs 0%nat
end.

Fixpoint cert5_to_6 (c : cert5) : cert6 :=
match c with
| C5Leaf => C6Leaf
| C5Branch t f => C6Branch (cert5_to_6 t) (cert5_to_6 f)
| C5Pm s => C6Pm (cert5_to_6 s)
| C5Free c' => C6Free (cert5_to_6 c')
| C5FreeNull c' => C6FreeNull (cert5_to_6 c')
| C5ReallocNull s => C6ReallocNull (cert5_to_6 s)
| C5Memset c' => C6Memset (cert5_to_6 c')
| C5Memcpy c' => C6Memcpy (cert5_to_6 c')
end.

End NativeWorldImage.
