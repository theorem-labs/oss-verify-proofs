From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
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
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* The ok04 driver with joins, loops and a summarised extent loop (cert7 / drive7_ok): DrvLDefs' drive6_ok plus
   - C7Scan sc exits: the node runs to a stop (an extra leaf pc in xs, the scan head), then
       ext_enterF (sc_a sc) turns the input region into a data extent (S0); bcovers: the loop invariant sc_inv covers S0
       (params seq 0 sc_np); loop_check_b: the loop from the invariant, exits EX; per exit L (in order, one
       sub-certificate each): ext_exit at the input region's old position, exit_ok (anchors and region skeleton as
       at the head), and the exit's certificate from the ordinary exit state with k' = max k (fresh L').
     Side checks at the head: k <= np <= the invariant's floor, the head's atoms and anchored atoms below np,
     wr_checkb at the head, the invariant's region skeleton = S0's, no ExtMem extent regions, region bases below np
     (for the frame: DrvSFr.loop_sound_bf).
   The word / absence facts (XW / XN) the scan produces are dropped at the exit; the exit state keeps the ordinary
   conditions on its registers. *)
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLDefs.
Import ListNotations.
Open Scope Z_scope.


(* the scan: an ExtB loop applied as one step.  sc_a: the ghost block whose (non-writable) region becomes the data
   extent; sc_inv / sc_meas / sc_np (params = seq 0 sc_np) / sc_depth / sc_fuel / sc_stops: the loop spec. *)
Record scspec := SCS { sc_a : nat; sc_inv : bx; sc_meas : bmeas; sc_np : nat; sc_depth : nat; sc_fuel : nat; sc_stops : list Z }.
Definition sc_ls (sc : scspec) : loopspecB :=
  LSB (sc_inv sc) (sc_meas sc) (seq 0 (sc_np sc)) (sc_depth sc) (sc_fuel sc) (sc_stops sc).

Inductive cert7 :=
| C7Leaf
| C7Branch (t f : cert7)
| C7Pm (some : cert7)
| C7Free (rest : cert7)
| C7FreeNull (rest : cert7)
| C7ReallocNull (some : cert7)
| C7Memset (rest : cert7)
| C7Memcpy (rest : cert7)
| C7Join (J : sstate) (kJ : nat) (gbJ : list (nat * Z)) (sub rest : cert7)
| C7Loop (m : meas) (mb : nat) (body : cert7)
| C7Goto (i : nat) (s : ren)
| C7Scan (sc : scspec) (exits : list cert7).

(* nested induction *)
Section ind.
Variable P : cert7 -> Prop.
Hypothesis HLeaf : P C7Leaf.
Hypothesis HBranch : forall t f, P t -> P f -> P (C7Branch t f).
Hypothesis HPm : forall s, P s -> P (C7Pm s).
Hypothesis HFree : forall s, P s -> P (C7Free s).
Hypothesis HFreeNull : forall s, P s -> P (C7FreeNull s).
Hypothesis HRn : forall s, P s -> P (C7ReallocNull s).
Hypothesis HMs : forall s, P s -> P (C7Memset s).
Hypothesis HMc : forall s, P s -> P (C7Memcpy s).
Hypothesis HJoin : forall J kJ gbJ sub rest, P sub -> P rest -> P (C7Join J kJ gbJ sub rest).
Hypothesis HLoop : forall m mb body, P body -> P (C7Loop m mb body).
Hypothesis HGoto : forall i s, P (C7Goto i s).
Hypothesis HScan : forall sc cs, Forall P cs -> P (C7Scan sc cs).
Fixpoint cert7_ind' (c : cert7) : P c :=
match c with
| C7Leaf => HLeaf
| C7Branch t f => HBranch t f (cert7_ind' t) (cert7_ind' f)
| C7Pm s => HPm s (cert7_ind' s)
| C7Free s => HFree s (cert7_ind' s)
| C7FreeNull s => HFreeNull s (cert7_ind' s)
| C7ReallocNull s => HRn s (cert7_ind' s)
| C7Memset s => HMs s (cert7_ind' s)
| C7Memcpy s => HMc s (cert7_ind' s)
| C7Join J kJ gbJ sub rest => HJoin J kJ gbJ sub rest (cert7_ind' sub) (cert7_ind' rest)
| C7Loop m mb body => HLoop m mb body (cert7_ind' body)
| C7Goto i s => HGoto i s
| C7Scan sc cs => HScan sc cs ((fix go (l : list cert7) : Forall P l :=
    match l with [] => @Forall_nil _ P | x :: t => @Forall_cons _ P x t (cert7_ind' x) (go t) end) cs)
end.
End ind.

Fixpoint all2 {A B : Type} (f : A -> B -> bool) (l1 : list A) (l2 : list B) : bool :=
match l1, l2 with
| [], [] => true
| a :: t1, b :: t2 => f a b && all2 f t1 t2
| _, _ => false
end.

Definition skel_eqb (a b : option nat * Z * Z * Z * Z) : bool :=
  let '(b1, l1, h1, w1, x1) := a in let '(b2, l2, h2, w2, x2) := b in
  match b1, b2 with Some n, Some m => Nat.eqb n m | None, None => true | _, _ => false end
  && (l1 =? l2) && (h1 =? h2) && (w1 =? w2) && (x1 =? x2).
Fixpoint skl_eqb (a b : list (option nat * Z * Z * Z * Z)) : bool :=
  match a, b with [], [] => true | x :: a', y :: b' => skel_eqb x y && skl_eqb a' b' | _, _ => false end.
Definition xs_nil (X : xst) : bool := match xs_rs X with [] => true | _ => false end.

(* the checks at the scan head ss (the state after the node's run), and the exits *)
Definition scan_pre {fx : FPState} (sc : scspec) (ss : sstate) (k : nat) (gb : list (nat * Z)) : option (list bx) :=
match ext_enterF (sc_a sc) 0 ss with
| Some S0 =>
  let P := sc_inv sc in let np := sc_np sc in let ps := seq 0 np in
  if bcovers ps (mk_ren ps (bss P) (bss S0)) P S0 && Nat.leb k np && Nat.leb np (bx_fl P)
     && ss_atoms_ltF np ss && forallb (fun p => Nat.ltb (fst p) np) (anchored_atoms (ss_facts ss))
     && wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss)
     && skl_eqb (skeleton (ss_mem (bss P))) (skeleton (ss_mem (bss S0))) && xs_nil (bxx P) && bases_lt np (ss_mem (bss P))
  then loop_check_b zsegs ztbl (sc_ls sc) else None
| None => None
end.
Definition scan_exit (sc : scspec) (ss : sstate) (L : bx) : option bx :=
  ext_exit (ext_pos (sc_a sc) (ss_mem ss)) (sc_a sc) L.
Definition exit_ok (ss : sstate) (L' : bx) : bool :=
  anch_eqb (ss_facts ss) (ss_facts (bss L')) && skl_eqb (skeleton (ss_mem (bss L'))) (skeleton (ss_mem ss)).

Section d. Context {fx : FPState}.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Variable thr : Z.
Variable N : Z.
Variable xs : list Z.

Fixpoint drive7_ok (ts : list target) (c : cert7) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
match c with
| C7Join J kJ gbJ sub rest =>
  fz_lt (tfz ts) kJ && drive7_ok ts rest J kJ gbJ && drive7_ok (TJ J kJ gbJ :: ts) sub ss0 k gb
| C7Loop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := run_stopsP 1 (fun _ => false) ss in
  meas_bnd (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => drive7_ok (TL ss0 k gb m :: ts) body s1 k gb
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsP FUEL (stop6 thr xs ts) ss in
wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
match st, c with
| RS_stopped (SR_branch bc a b), C7Branch t f =>
  drive7_ok ts t (add_cond s1 (mkAC bc a b)) k gb && drive7_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb
| RS_running, C7Leaf => leaf_chk k gb s1
| RS_running, C7Pm cs =>
  match pm_hints s1 k with
  | Some pi => pm_check s1 pi k gb && (pi_n pi <=? N) &&
    drive7_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb)
  | None => false
  end
| RS_running, C7Free c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb && drive7_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb)
  | None => false
  end
| RS_running, C7FreeNull c' => fnull_check s1 && drive7_ok ts c' (fnull_state s1) k gb
| RS_running, C7ReallocNull cs =>
  match rn_hints s1 k with
  | Some ri => rn_check5 N s1 ri k gb &&
    drive7_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb)
  | None => false
  end
| RS_running, C7Memset c' =>
  match ms_hints s1 gb with
  | Some mi => ms_check s1 mi k gb &&
    drive7_ok ts c' (wpost s1 (mi_ra mi) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gb
  | None => false
  end
| RS_running, C7Memcpy c' =>
  match mc_hints s1 gb with
  | Some ci => mc_check s1 ci k gb &&
    drive7_ok ts c' (wpost s1 (ci_ra ci) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gb
  | None => false
  end
| RS_running, C7Goto i s => goto_chk ts i s s1 k gb
| RS_running, C7Scan sc cs =>
  match scan_pre sc s1 k gb with
  | Some EX => all2 (fun c' L => match scan_exit sc s1 L with
                                 | Some L' => exit_ok s1 L' && drive7_ok ts c' (bss L') (Nat.max k (fresh L')) gb
                                 | None => false
                                 end) cs EX
  | None => false
  end
| _, _ => false
end
end.
End d.

Fixpoint cert7_allocs (gs : list nat) (c : cert7) : nat :=
match c with
| C7Leaf => 0
| C7Branch t f => Nat.max (cert7_allocs gs t) (cert7_allocs gs f)
| C7Pm s | C7ReallocNull s => S (cert7_allocs gs s)
| C7Free c' | C7FreeNull c' | C7Memset c' | C7Memcpy c' => cert7_allocs gs c'
| C7Join _ _ _ s r => cert7_allocs (cert7_allocs gs r :: gs) s
| C7Loop _ mb b => Nat.iter (S mb) (fun x => cert7_allocs (x :: gs) b) 0%nat
| C7Goto i _ => nth i gs 0%nat
| C7Scan _ cs => list_max (map (cert7_allocs gs) cs)
end.

Fixpoint cert6_to_7 (c : cert6) : cert7 :=
match c with
| C6Leaf => C7Leaf
| C6Branch t f => C7Branch (cert6_to_7 t) (cert6_to_7 f)
| C6Pm s => C7Pm (cert6_to_7 s)
| C6Free c' => C7Free (cert6_to_7 c')
| C6FreeNull c' => C7FreeNull (cert6_to_7 c')
| C6ReallocNull s => C7ReallocNull (cert6_to_7 s)
| C6Memset c' => C7Memset (cert6_to_7 c')
| C6Memcpy c' => C7Memcpy (cert6_to_7 c')
| C6Join J kJ gbJ s r => C7Join J kJ gbJ (cert6_to_7 s) (cert6_to_7 r)
| C6Loop m mb b => C7Loop m mb (cert6_to_7 b)
| C6Goto i s => C7Goto i s
end.

End NativeWorldImage.
