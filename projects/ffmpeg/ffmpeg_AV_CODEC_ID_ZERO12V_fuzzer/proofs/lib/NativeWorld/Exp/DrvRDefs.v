From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation run_stops := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.run_stops native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* The ok04 driver with realloc call sites (cert4 / drive4_ok): Drv2Defs' checker plus a realloc(NULL, n) site.
   Which site the harness reaches: av_new_packet -> packet_alloc(&buf, size) with a local buf = NULL ->
   av_buffer_realloc's first branch -> av_realloc(NULL, size) (li a0, 0 at 0x9be2c, jal av_realloc at 0x9be34) ->
   tail call to realloc, so every realloc on the harness path has a0 = NULL and ra = 0x9be38.  The other
   av_buffer_realloc callers on the path (av_packet_ref, src->buf = NULL) also pass a NULL *pbuf, and the live-block
   call (0x9bf00) needs a reallocatable buffer of another size, which ANULL's path (no parser) never builds.  So only
   the null site is added: C4ReallocNull, with ReaSite.realloc_null_site04.
   The successor state: realloc returns its block in a0, which post_state names atom k+4 (post_env_a0); that atom is
   the block's, with blk_fact, a writable region of n bytes and (k+4, n) in the ghost heap.
   The site check is AvSite.site_check_k at REALLOC_STACK (8,256 bytes): its call_pre_check_k asks a writable frame
   region over [sp - 8256, sp) and CEIL_MIN + 8256 <= the stack atom's lower bound + sp. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require ReaDefs.
Import ListNotations.
Open Scope Z_scope.

Definition REA_PC : Z := ReaDefs.src0_A_realloc.   (* 0x1c1264, the 4-byte stub `j __libc_realloc` *)

Inductive cert4 :=
| C4Leaf
| C4Branch (t f : cert4)
| C4Pm (some : cert4)
| C4Free (rest : cert4)
| C4FreeNull (rest : cert4)
| C4ReallocNull (some : cert4).   (* realloc(NULL, n): the block *)

Definition STOPS4 : list Z := [PM_ENTRY; FREE_PC; RET_PC; REA_PC].

(* realloc(NULL, n): the computed hints and the successor state *)
Record rn_info := mkRN { ri_ra : Z; ri_sp : Z; ri_n : Z; ri_l1 : list (nat * YP09.region); ri_rs2 : smem; ri_rt2 : smem }.
Definition rn_hints (ss : sstate) (k : nat) : option rn_info :=
match lit_of (sr_get (ss_regs ss) 1), sp_of (sr_get (ss_regs ss) 2), fold_bytes (ss_facts ss) (sr_get (ss_regs ss) 10),
  lit_of (sr_get (ss_regs ss) 11) with
| Some ra, Some sp, SLit 0, Some n =>
  let l1 := precall DKEEP sp REALLOC_STACK (ss_mem ss) in
  match drv_add_statics B (map snd l1) (k + 16) with
  | Some rs2 => match add_tabs rs2 with Some rt2 => Some (mkRN ra sp n l1 rs2 rt2) | None => None end
  | None => None
  end
| _, _, _, _ => None
end.
Definition rn_pre (ss : sstate) (ri : rn_info) (k : nat) : sstate :=
add_atom (post_stateF ss (ri_ra ri) k (ri_rt2 ri)) (k + 4) blk_fact.
Definition rn_state (ss : sstate) (ri : rn_info) (k : nat) : sstate :=
with_mem (rn_pre ss ri k) (wblock_region (k + 4) (ri_n ri) [] :: ri_rt2 ri).
Definition rn_check (ss : sstate) (ri : rn_info) (k : nat) (gb : list (nat * Z)) : bool :=
site_check_k B REALLOC_STACK ss REA_PC (ri_ra ri) (ri_sp ri) DKEEP gb k (ri_l1 ri) &&
(0 <? ri_n ri) && (ri_n ri <? MMAP_THRESHOLD) && (ri_n ri <=? RES_N) &&
regs_atoms_lt k (ss_fregs ss) && (17 <=? Z.of_nat KSTEP) &&
block_sep_check B (ss_facts (rn_pre ss ri k)) gb (ss_mem (rn_pre ss ri k)).

Section d. Context {fx : FPState}.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Fixpoint drive4_ok (c : cert4) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stops FUEL STOPS4 ss in
wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
match st, c with
| RS_stopped (SR_branch bc a b), C4Branch t f =>
  drive4_ok t (add_cond s1 (mkAC bc a b)) k gb && drive4_ok f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb
| RS_running, C4Leaf => leaf_chk k gb s1
| RS_running, C4Pm cs =>
  match pm_hints s1 k with
  | Some pi => pm_check s1 pi k gb && (pi_n pi <=? RES_N) &&
    drive4_ok cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb)
  | None => false
  end
| RS_running, C4Free c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb && drive4_ok c' (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb)
  | None => false
  end
| RS_running, C4FreeNull c' => fnull_check s1 && drive4_ok c' (fnull_state s1) k gb
| RS_running, C4ReallocNull cs =>
  match rn_hints s1 k with
  | Some ri => rn_check s1 ri k gb &&
    drive4_ok cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb)
  | None => false
  end
| _, _ => false
end.
End d.

(* allocations and reallocations on the longest path *)
Fixpoint cert4_allocs (c : cert4) : nat :=
match c with
| C4Leaf => 0
| C4Branch t f => Nat.max (cert4_allocs t) (cert4_allocs f)
| C4Pm s | C4ReallocNull s => S (cert4_allocs s)
| C4Free c' | C4FreeNull c' => cert4_allocs c'
end.

Fixpoint cert2_to_4 (c : cert2) : cert4 :=
match c with
| C2Leaf => C4Leaf
| C2Branch t f => C4Branch (cert2_to_4 t) (cert2_to_4 f)
| C2Pm s => C4Pm (cert2_to_4 s)
| C2Free c' => C4Free (cert2_to_4 c')
| C2FreeNull c' => C4FreeNull (cert2_to_4 c')
end.

End NativeWorldImage.
