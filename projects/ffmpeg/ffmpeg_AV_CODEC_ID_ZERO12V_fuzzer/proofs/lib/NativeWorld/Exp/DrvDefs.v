From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation source_reserved := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.source_reserved native_image_ctx) (only parsing).
Local Notation src0_msyms := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvDefs.
(* The certified driver for ANULL's harness run: the certificate, the computable checker drive_ok, and the ghost heap
   invariant HeapInv.  A run (sym_stepX) stops at posix_memalign's entry, free's entry, or a leaf pc; the certificate
   says what to do there.  Every site hint (sp offset, relayouts, kept intervals, fresh atoms) is computed by the
   checker from the state, so a certificate is only the shape of the tree. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
Import ListNotations.
Open Scope Z_scope.

Notation B := src0_msyms.

(* the certificate: the shape of the symbolic tree *)
Inductive cert :=
| CLeaf (l : nat)                      (* a leaf; l names its trace set *)
| CBranch (t f : cert)                 (* an undecided branch: the condition, then its negation *)
| CPm (lnull : nat) (some none : cert) (* posix_memalign: a block, then no block (whose leaves are lnull's) *)
| CFree (rest : cert)                  (* free(p), p a block of the ghost heap *)
| CFreeNull (rest : cert).             (* free(NULL) *)

Definition FREE_PC : Z := CA_export_free.
Definition RET_PC : Z := 0x10.
Definition STDW_PC : Z := CA_export___stdio_write.    (* __stdio_write *)
Definition STOPS : list Z := [PM_ENTRY; FREE_PC; RET_PC; STDW_PC].
Definition KSTEP : nat := 40.
Definition FUEL : nat := 300000.
Definition DKEEP : ivl := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvDefs.DKEEP.
Lemma DKEEP_native : DKEEP = drv_keep (B_nohw B).
Proof.
unfold DKEEP, OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvDefs.DKEEP, drv_keep.
cbn [OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.B_nohw
 OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.B_nohw ms_segs].
rewrite (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.source_reserved native_image_ctx).
reflexivity.
Qed.
Definition blk_fact : afact := mkAF 4096 CEIL_MAX 4.
(* musl's tables span [debruijn32, small_cnt_tab end), which the kit counts as allocator-owned, so precall drops their
   image chunk at each call (and with it ANULL's read-only data that lies between them, xdigits among it); the
   allocator's statics_ok gives the chunk back after the call *)
Definition TDEB : Z := AX_debruijn32.
Definition TLEN : Z := LX_tabs.
Definition add_tabs (rs : smem) : option smem :=
match abs_region_index rs TDEB 0 with Some i => add_chunk_at rs i (mkChunk TDEB (CImg TLEN)) | None => None end.

Section r. Context {fx : FPState}.
(* a run to the first pc of a list *)
Fixpoint run_stops (fuel : nat) (stops : list Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if existsb (Z.eqb (ss_pc ss)) stops then (ss, RS_running) else
  match sym_stepX zsegs ztbl ss with
  | SRun ss' => run_stops f stops ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
End r.

(* writes of a run that keep the allocator's state: the kit's wr_region_ok, or a region of a ghost block *)
Definition wr_region_okb (G : facts) (keep : ivl) (gb : list (nat * Z)) (r : YP09.region) : bool :=
wr_region_ok B G keep r ||
match r_base r with
| Some n => match blk_size gb n with Some sz => (0 <=? r_wlo r) && (r_whi r <=? sz) | None => false end
| None => false
end.
Definition wr_checkb (G : facts) (keep : ivl) (gb : list (nat * Z)) (rs : smem) : bool :=
keep_check (B_nohw B) keep && errno_check B && forallb (wr_region_okb G keep gb) rs.

Fixpoint nzl_eqb (l l' : list (nat * Z)) : bool :=
match l, l' with
| [], [] => true
| (a, b) :: t, (a', b') :: t' => Nat.eqb a a' && (b =? b') && nzl_eqb t t'
| _, _ => false
end.
Definition anch_eqb (G G' : facts) : bool := nzl_eqb (anchored_atoms G) (anchored_atoms G').

Definition lit_of (v : sv) : option Z := match v with SLit z => Some z | _ => None end.
Definition sp_of (v : sv) : option Z := match v with SOff 0 o => Some o | _ => None end.
Definition drop_gb (kb : nat) (gb : list (nat * Z)) : list (nat * Z) := List.filter (fun a => negb (Nat.eqb (fst a) kb)) gb.
Definition not_base (kb : nat) (x : nat * YP09.region) : bool := negb (obase_eqb (r_base (snd x)) (Some kb)).

(* the frame region of atom 0 split around the slot [s, s + 8) *)
Definition split_slot (s : Z) (x : nat * YP09.region) : list (nat * YP09.region) :=
let r := snd x in
if obase_eqb (r_base r) (Some 0%nat) && (r_lo r <=? s) && (s + 8 <=? r_hi r) then
  [(fst x, carve r (r_lo r) s (Z.max (r_wlo r) (r_lo r)) (Z.min (r_whi r) s));
   (fst x, carve r (s + 8) (r_hi r) (Z.max (r_wlo r) (s + 8)) (Z.min (r_whi r) (r_hi r)))]
else [x].

Definition with_mem (ss : sstate) (rs : smem) : sstate :=
mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) rs (ss_resv ss) (ss_facts ss).
(* coalescing the frame: the fully writable regions of atom 0, sorted by offset, adjacent ones merged (a call splits
   the frame around posix_memalign's result slot, and the next call needs one region over its scratch area) *)
Definition full0 (r : YP09.region) : bool :=
obase_eqb (r_base r) (Some 0%nat) && (r_wlo r =? r_lo r) && (r_whi r =? r_hi r) && (r_lo r <? r_hi r).
Fixpoint ins_lo (r : YP09.region) (l : smem) : smem :=
match l with [] => [r] | x :: t => if r_lo r <=? r_lo x then r :: x :: t else x :: ins_lo r t end.
Fixpoint sort_lo (l : smem) : smem := match l with [] => [] | x :: t => ins_lo x (sort_lo t) end.
Definition merge2 (r1 r2 : YP09.region) : YP09.region :=
YP09.mkRegion (r_base r1) (r_lo r1) (r_hi r2) (r_lo r1) (r_hi r2) (r_chunks r1 ++ r_chunks r2).
Fixpoint merge_adj (fuel : nat) (l : smem) : smem :=
match fuel with O => l | S f =>
  match l with
  | r1 :: r2 :: t => if r_hi r1 =? r_lo r2 then merge_adj f (merge2 r1 r2 :: t) else r1 :: merge_adj f (r2 :: t)
  | _ => l
  end
end.
Definition nonempty (r : YP09.region) : bool := r_lo r <? r_hi r.
Definition coalesce (rs : smem) : smem :=
if forallb nonempty rs then
  merge_adj (length rs) (sort_lo (List.filter full0 rs)) ++ List.filter (fun r => negb (full0 r)) rs
else rs.
Definition coalesce_ss (ss : sstate) : sstate := with_mem ss (coalesce (ss_mem ss)).

Definition a0_zero (k : nat) : acond := mkAC BC_EQ (SOff (k + 4) 0) (SLit 0).

(* posix_memalign: the computed hints and the two successor states *)
Record pm_info := mkPI { pi_ra : Z; pi_sp : Z; pi_slot : Z; pi_n : Z; pi_l0 : list (nat * YP09.region);
  pi_l1 : list (nat * YP09.region); pi_rs0 : smem; pi_rs2 : smem; pi_rt0 : smem; pi_rt2 : smem }.
Definition pm_hints (ss : sstate) (k : nat) : option pm_info :=
match lit_of (sr_get (ss_regs ss) 1), sp_of (sr_get (ss_regs ss) 2), sp_of (sr_get (ss_regs ss) 10),
  lit_of (sr_get (ss_regs ss) 12) with
| Some ra, Some sp, Some slot, Some n =>
  let l0 := precall DKEEP sp PM_STACK (ss_mem ss) in
  let l1 := flat_map (split_slot slot) l0 in
  match drv_add_statics B (map snd l0) (k + 16), drv_add_statics B (map snd l1) (k + 16) with
  | Some rs0, Some rs2 =>
    match add_tabs rs0, add_tabs rs2 with
    | Some rs0', Some rs2' => Some (mkPI ra sp slot n l0 l1 rs0 rs2 rs0' rs2')
    | _, _ => None
    end
  | _, _ => None
  end
| _, _, _, _ => None
end.
Definition pm_some_mem (pi : pm_info) (k : nat) : smem :=
wblock_region (k + 17) (pi_n pi) [] :: slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi.
Definition pm_some_pre (ss : sstate) (pi : pm_info) (k : nat) : sstate :=
add_atom (add_cond (post_stateF ss (pi_ra pi) k (slot_region (pi_slot pi) (k + 17) :: pi_rt2 pi)) (a0_zero k)) (k + 17) blk_fact.
Definition pm_some_state (ss : sstate) (pi : pm_info) (k : nat) : sstate :=
with_mem (pm_some_pre ss pi k) (pm_some_mem pi k).
Definition pm_none_state (ss : sstate) (pi : pm_info) (k : nat) : sstate := post_stateF ss (pi_ra pi) k (pi_rt0 pi).
Definition pm_check (ss : sstate) (pi : pm_info) (k : nat) (gb : list (nat * Z)) : bool :=
site_check_ks B ss PM_ENTRY (pi_ra pi) (pi_sp pi) (pi_slot pi) DKEEP gb k (pi_l0 pi) (pi_l1 pi) &&
ss_atoms_lt (k + 17) (post_state ss (pi_ra pi) k (pi_rs2 pi)) &&
(0 <? pi_n pi) && (pi_n pi <? MMAP_THRESHOLD) &&
zero_check src0segs (ss_mem ss) (SLit REPL) 4 &&
regs_atoms_lt k (ss_fregs ss) && (17 <=? Z.of_nat KSTEP) &&
block_sep_check B (ss_facts (pm_some_pre ss pi k)) gb (ss_mem (pm_some_pre ss pi k)).

(* free(p), p the block of atom kb *)
Record fr_info := mkFI { fi_ra : Z; fi_sp : Z; fi_kb : nat; fi_l1 : list (nat * YP09.region); fi_rs2 : smem; fi_rt2 : smem }.
Definition free_hints (ss : sstate) (k : nat) : option fr_info :=
match lit_of (sr_get (ss_regs ss) 1), sp_of (sr_get (ss_regs ss) 2), fold_bytes (ss_facts ss) (sr_get (ss_regs ss) 10) with
| Some ra, Some sp, SOff kb 0 =>
  let l1 := List.filter (not_base kb) (precall DKEEP sp ALLOC_STACK (ss_mem ss)) in
  match drv_add_statics B (map snd l1) (k + 16) with
  | Some rs2 => match add_tabs rs2 with Some rt2 => Some (mkFI ra sp kb l1 rs2 rt2) | None => None end
  | None => None
  end
| _, _, _ => None
end.
Definition free_check (ss : sstate) (fi : fr_info) (k : nat) (gb : list (nat * Z)) : bool :=
match blk_size gb (fi_kb fi) with Some _ => true | None => false end &&
site_check_hw B ss FREE_PC (fi_ra fi) (fi_sp fi) DKEEP (drop_gb (fi_kb fi) gb) k (fi_l1 fi) &&
regs_atoms_lt k (ss_fregs ss) && (17 <=? Z.of_nat KSTEP).
Definition free_state (ss : sstate) (fi : fr_info) (k : nat) : sstate := post_stateF ss (fi_ra fi) k (fi_rt2 fi).

(* free(NULL): the call returns to ra with nothing changed *)
Definition fnull_check (ss : sstate) : bool :=
(ss_pc ss =? FREE_PC) && sv_eqb (fold_bytes (ss_facts ss) (sr_get (ss_regs ss) 10)) (SLit 0) &&
match ss_resv ss with None => true | Some _ => false end &&
match lit_of (sr_get (ss_regs ss) 1) with
| Some ra => bv_eqb (v_jalr (Z_to_bv 64 ra) 0) (Z_to_bv 64 ra) && (0 <=? ra) && (ra <? 2 ^ 64)
| None => false end.
Definition fnull_state (ss : sstate) : sstate :=
match lit_of (sr_get (ss_regs ss) 1) with Some ra => setpc ss ra | None => ss end.

Section d. Context {fx : FPState}.
Variable leaf_chk : nat -> nat -> list (nat * Z) -> sstate -> bool.
(* the checker: lbl is the trace set the certificate's leaves must name *)
Fixpoint drive_ok (lbl : nat) (c : cert) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stops FUEL STOPS ss in
wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
match st, c with
| RS_stopped (SR_branch bc a b), CBranch t f =>
  drive_ok lbl t (add_cond s1 (mkAC bc a b)) k gb && drive_ok lbl f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb
| RS_running, CLeaf l => Nat.eqb l lbl && leaf_chk l k gb s1
| RS_running, CPm ln cs cn =>
  match pm_hints s1 k with
  | Some pi => pm_check s1 pi k gb &&
    drive_ok lbl cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb) &&
    drive_ok ln cn (pm_none_state s1 pi k) (k + KSTEP) gb
  | None => false
  end
| RS_running, CFree c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb && drive_ok lbl c' (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb)
  | None => false
  end
| RS_running, CFreeNull c' => fnull_check s1 && drive_ok lbl c' (fnull_state s1) k gb
| _, _ => false
end.
End d.

(* the number of allocations on the longest path *)
Fixpoint cert_allocs (c : cert) : nat :=
match c with
| CLeaf _ => 0
| CBranch t f => Nat.max (cert_allocs t) (cert_allocs f)
| CPm _ s n => S (Nat.max (cert_allocs s) (cert_allocs n))
| CFree c' | CFreeNull c' => cert_allocs c'
end.

(* the ghost heap: each (atom, size) names a live block of that size at the atom's address; atoms are below k,
   distinct, and name distinct addresses *)
Definition HeapInv (E : env) (L : layout) (A : astate) (gb : list (nat * Z)) (k : nat) : Prop :=
(forall a s, In (a, s) gb -> (a < k)%nat /\ 0 < s /\
  exists p, In (p, s) (user_blocks A) /\ ptr_addr L p = bv_unsigned (ew E a)) /\
NoDup (map fst gb) /\
(forall a1 s1 a2 s2, In (a1, s1) gb -> In (a2, s2) gb -> a1 <> a2 -> bv_unsigned (ew E a1) <> bv_unsigned (ew E a2)).

End NativeWorldImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp.DrvDefs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmGlue PmPre AlPre PmSiteA PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
Import ListNotations.
Open Scope Z_scope.
Notation B := OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.src0_msyms.
