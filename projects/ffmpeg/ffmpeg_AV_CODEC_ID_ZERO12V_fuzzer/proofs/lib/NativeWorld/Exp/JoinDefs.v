From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation run_stops := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* The ok04 driver with path merging.  Drv2Defs' certificate gets two cases:
   - C3Join J kJ gbJ sub rest: sub is checked from the current state with J as the join target; rest is checked
     once, from J, with atom counter kJ and ghost heap gbJ.
   - C3Goto s: the run has stopped at J's pc (the innermost enclosing join's), and J covers the state under the
     renaming s (JoinCov.ss_covers3).  The renaming must keep the ghost-heap atoms and J's anchored atoms, and J's
     anchors must be implied by the state's; k and gb must be J's.
   Joins nest: the gotos of rest refer to the enclosing join.  The runs of a node also stop at the join target's pc
   and at the extra leaf pcs xs. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmPre DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov JoinCov.
Import ListNotations.
Open Scope Z_scope.

Inductive cert3 :=
| C3Leaf
| C3Branch (t f : cert3)
| C3Pm (some : cert3)
| C3Free (rest : cert3)
| C3FreeNull (rest : cert3)
| C3Join (J : sstate) (kJ : nat) (gbJ : list (nat * Z)) (sub rest : cert3)
| C3Goto (s : ren).

Definition jtarget := (sstate * nat * list (nat * Z))%type.
Definition jstop (jo : option jtarget) : list Z := match jo with Some (J, _, _) => [ss_pc J] | None => [] end.

Definition anch_sub (l l' : list (nat * Z)) : bool :=
forallb (fun a => existsb (fun b => Nat.eqb (fst a) (fst b) && (snd a <=? snd b)) l') l.
Definition goto_ok (s : ren) (J L : sstate) (gb : list (nat * Z)) : bool :=
ss_covers3 (map fst gb ++ map fst (anchored_atoms (ss_facts J))) s J L
&& anch_sub (anchored_atoms (ss_facts J)) (anchored_atoms (ss_facts L)).

Section d. Context {fx : FPState}.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Variable xs : list Z.
Fixpoint drive3_ok (jo : option jtarget) (c : cert3) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
match c with
| C3Join J kJ gbJ sub rest => drive3_ok jo rest J kJ gbJ && drive3_ok (Some (J, kJ, gbJ)) sub ss0 k gb
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stops FUEL (STOPS2 ++ xs ++ jstop jo) ss in
wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
match st, c with
| RS_stopped (SR_branch bc a b), C3Branch t f =>
  drive3_ok jo t (add_cond s1 (mkAC bc a b)) k gb && drive3_ok jo f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb
| RS_running, C3Leaf => leaf_chk k gb s1
| RS_running, C3Pm cs =>
  match pm_hints s1 k with
  | Some pi => pm_check s1 pi k gb && (pi_n pi <=? RES_N) &&
    drive3_ok jo cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb)
  | None => false
  end
| RS_running, C3Free c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb && drive3_ok jo c' (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb)
  | None => false
  end
| RS_running, C3FreeNull c' => fnull_check s1 && drive3_ok jo c' (fnull_state s1) k gb
| RS_running, C3Goto s =>
  match jo with
  | Some (J, kJ, gbJ) => Nat.eqb k kJ && nzl_eqb gb gbJ && goto_ok s J s1 gb
  | None => false
  end
| _, _ => false
end
end.
End d.

(* allocations on the longest path; a goto counts those of the join's rest, g *)
Fixpoint cert3_allocs (g : nat) (c : cert3) : nat :=
match c with
| C3Leaf => 0
| C3Branch t f => Nat.max (cert3_allocs g t) (cert3_allocs g f)
| C3Pm s => S (cert3_allocs g s)
| C3Free c' | C3FreeNull c' => cert3_allocs g c'
| C3Join _ _ _ s r => cert3_allocs (cert3_allocs g r) s
| C3Goto _ => g
end.

End NativeWorldImage.
