From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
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
Local Notation memcpy_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check native_image_ctx) (only parsing).
Local Notation memcpy_check0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check0 native_image_ctx) (only parsing).
Local Notation memset_check0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.memset_check0 native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* The ok04 driver with memset and memcpy call sites (cert5 / drive5_ok): DrvRDefs' checker plus
   - C5Memset: memset(dst, c, n) at 0x1ce358 (Mset1.src0_memset_site);
   - C5Memcpy: memcpy(dst, src, n) at 0x1cddd8, block to block (YL0o.src0_memcpy_site) or from an image address
     to a block (YL0o.src0_memcpy_from_abs);
   - realloc(NULL, n) for any n < 2^62 (RnBig0.realloc_null_site04_big), and every allocation bounded by a parameter
     N in place of RES_N (the resources are RnBig1.side_okRB, charged rb_iterB N).
   Stopping at memset / memcpy is optional per call: the run stops there only when the length register a2 is not a
   literal, or is a literal >= thr (stop5 thr).  With thr = 2^64 only symbolic-length calls stop, and fixed-size ones
   run inline as before.
   At a memset / memcpy stop the written range [dst, dst + n) must lie in one ghost block q (atom nq of gb):
   dst's linear form (YP0e.lin_nf) has the term 1 * nq, the other terms are bounded by their atom facts, and n by
   EngBr.rngY.  The site lemmas want every region of the symbolic memory to be a stack or image region (sep_check), so
   the call is made from wpre (the regions that pass sep_check alone); the successor wpost keeps those regions and
   the regions of the other ghost blocks (whose bytes the call leaves alone), and gives block q one writable region,
   with the chunks of block q's old regions that lie outside the written range, plus a zero chunk when the call is a
   memset of a fixed range with a fill byte of 0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YL0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require YH03.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require EngBr.
Import ListNotations.
Open Scope Z_scope.

Definition MEMSET_PC : Z := YH03.src0_A_memset.   (* 0x1ce358 *)
Definition MEMCPY_PC : Z := YH03.src0_A_memcpy.   (* 0x1cddd8 *)

Inductive cert5 :=
| C5Leaf
| C5Branch (t f : cert5)
| C5Pm (some : cert5)
| C5Free (rest : cert5)
| C5FreeNull (rest : cert5)
| C5ReallocNull (some : cert5)
| C5Memset (rest : cert5)
| C5Memcpy (rest : cert5).

(* where a run stops: drive4's pcs, and memset / memcpy when a2 is not a literal below thr *)
Definition big_len (thr : Z) (v : sv) : bool := match v with SLit z => thr <=? z | _ => true end.
Definition stop5 (thr : Z) (ss : sstate) : bool :=
existsb (Z.eqb (ss_pc ss)) STOPS4 ||
(((ss_pc ss =? MEMSET_PC) || (ss_pc ss =? MEMCPY_PC)) && big_len thr (sr_get (ss_regs ss) 12)).

Section r. Context {fx : FPState}.
Fixpoint run_stopsP (fuel : nat) (stop : sstate -> bool) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if stop ss then (ss, RS_running) else
  match sym_stepX zsegs ztbl ss with
  | SRun ss' => run_stopsP f stop ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
End r.

(* ---------- an address inside a ghost block ---------- *)
(* the first term 1 * n of a linear form with n a ghost block; the rest *)
Fixpoint lin_pick (gb : list (nat * Z)) (l : lin) : option (nat * Z * lin) :=
match l with
| [] => None
| (n, c) :: r =>
  match (c =? 1), blk_size gb n with
  | true, Some sz => Some (n, sz, r)
  | _, _ => match lin_pick gb r with Some (m, sz, r') => Some (m, sz, (n, c) :: r') | None => None end
  end
end.
(* bounds of a linear form from the atom facts *)
Fixpoint lin_itv (G : facts) (l : lin) : option (Z * Z) :=
match l with
| [] => Some (0, 0)
| (n, c) :: r =>
  match fact_of (f_atoms G) n, lin_itv G r with
  | Some f, Some (lo, hi) =>
    if 0 <=? c then Some (c * af_lo f + lo, c * af_hi f + hi) else Some (c * af_hi f + lo, c * af_lo f + hi)
  | _, _ => None
  end
end.
(* v = atom n + o (mod 2^64) with n a ghost block of size sz and lo <= o <= hi *)
Definition addr_blk (G : facts) (gb : list (nat * Z)) (v : sv) : option (nat * Z * Z * Z) :=
match lin_nf v with
| Some (l, c) =>
  match lin_pick gb l with
  | Some (n, sz, r) => match lin_itv G r with Some (lo, hi) => Some (n, sz, lo + c, hi + c) | None => None end
  | None => None
  end
| None => None
end.
Definition len_itv (G : facts) (v : sv) : option (Z * Z) := fst (EngBr.rngY G v).

(* ---------- the states around a call that writes into a ghost block ---------- *)
Definition sep_ok (G : facts) (r : YP09.region) : bool := block_sep_check B G [] [r].
Definition wpre (ss : sstate) : sstate := with_mem ss (List.filter (sep_ok (ss_facts ss)) (ss_mem ss)).
Definition oth_blk (gb : list (nat * Z)) (nq : nat) (r : YP09.region) : bool :=
match r_base r with
| Some kb => negb (Nat.eqb kb nq) &&
  match blk_size gb kb with Some sz => (0 <=? r_lo r) && (r_hi r <=? sz) | None => false end
| None => false
end.
Definition wb_keep (G : facts) (gb : list (nat * Z)) (nq : nat) (r : YP09.region) : bool :=
sep_ok G r || oth_blk gb nq r.
Definition wb_mem (ss : sstate) (gb : list (nat * Z)) (nq : nat) : smem :=
List.filter (wb_keep (ss_facts ss) gb nq) (ss_mem ss).
Definition wpost (ss : sstate) (ra : Z) (k : nat) (clob : list reg) (gb : list (nat * Z)) (nq : nat) (qsz : Z)
  (cs : list chunk) : sstate :=
mkSST ra (sr_sets (ss_regs ss) (junk_upd k clob)) (ss_fregs ss) (wblock_region nq qsz cs :: wb_mem ss gb nq) None
  (ss_facts ss).
(* the chunks of block nq's regions, cut to the parts outside [lo, hi), which a write into [lo, hi) keeps; a chunk
   that a write overlaps keeps its outer parts when it is a zero, image or input-data chunk *)
Definition chunk_out (lo hi : Z) (c : chunk) : bool := (c_off c + c_len c <=? lo) || (hi <=? c_off c).
Definition piece (c : chunk) (d l : Z) : chunk :=
mkChunk (c_off c + d)
  (match c_val c with CZero _ => CZero l | CImg _ => CImg l | CData dd s _ => CData dd (s + d) l | CVal w v => CVal w v end).
Definition trim_chunk (lo hi : Z) (c : chunk) : list chunk :=
if chunk_out lo hi c then [c] else
match c_val c with
| CVal _ _ => []
| _ => (if c_off c <? lo then [piece c 0 (lo - c_off c)] else []) ++
       (if hi <? c_off c + c_len c then [piece c (hi - c_off c) (c_off c + c_len c - hi)] else [])
end.
Definition blk_chunks (ss : sstate) (nq : nat) : list chunk :=
flat_map (fun r => match r_base r with Some n => if Nat.eqb n nq then r_chunks r else [] | None => [] end) (ss_mem ss).
Definition keep_chunks (ss : sstate) (nq : nat) (lo hi : Z) : list chunk :=
List.filter (chunk_out lo hi) (flat_map (trim_chunk lo hi) (blk_chunks ss nq)).
Definition wpost_check (ss : sstate) (k : nat) (gb : list (nat * Z)) (nq : nat) (qsz : Z) (cs : list chunk) : bool :=
ss_atoms_lt k ss && regs_atoms_lt k (ss_fregs ss) &&
block_sep_check B (ss_facts ss) (drop_gb nq gb) (wb_mem ss gb nq) &&
forallb (chunk_inside (wblock_region nq qsz cs)) cs.

(* memset(dst, c, n) *)
Record ms_info := mkMS { mi_ra : Z; mi_nq : nat; mi_qsz : Z; mi_olo : Z; mi_ohi : Z; mi_plo : Z; mi_phi : Z }.
Definition ms_hints (ss : sstate) (gb : list (nat * Z)) : option ms_info :=
match lit_of (sr_get (ss_regs ss) 1), addr_blk (ss_facts ss) gb (sr_get (ss_regs ss) 10),
  len_itv (ss_facts ss) (sr_get (ss_regs ss) 12) with
| Some ra, Some (nq, qsz, olo, ohi), Some (plo, phi) => Some (mkMS ra nq qsz olo ohi plo phi)
| _, _, _ => None
end.
(* a zero fill of a fixed range keeps its bytes as a zero chunk *)
Definition ms_zc (ss : sstate) (mi : ms_info) : list chunk :=
match len_itv (ss_facts ss) (sr_get (ss_regs ss) 11) with
| Some (clo, chi) =>
  if (clo =? chi) && (clo mod 256 =? 0) && (mi_olo mi =? mi_ohi mi) && (mi_plo mi =? mi_phi mi) && (0 <? mi_plo mi)
  then [mkChunk (mi_olo mi) (CZero (mi_plo mi))] else []
| None => []
end.
Definition ms_chunks (ss : sstate) (mi : ms_info) : list chunk :=
ms_zc ss mi ++ keep_chunks ss (mi_nq mi) (mi_olo mi) (mi_ohi mi + mi_phi mi).
Definition ms_check (ss : sstate) (mi : ms_info) (k : nat) (gb : list (nat * Z)) : bool :=
memset_check0 (wpre ss) (mi_ra mi) k && (0 <=? mi_olo mi) && (mi_ohi mi + mi_phi mi <=? mi_qsz mi) &&
wpost_check ss k gb (mi_nq mi) (mi_qsz mi) (ms_chunks ss mi).

(* memcpy(dst, src, n): from another ghost block (dst = the block's base), or from the image *)
Inductive mc_src := MSBlk (ns : nat) (ssz slo shi : Z) | MSAbs (src : Z).
Record mc_info := mkMC { ci_ra : Z; ci_nq : nat; ci_qsz : Z; ci_olo : Z; ci_ohi : Z; ci_plo : Z; ci_phi : Z;
  ci_src : mc_src }.
Definition mc_src_of (G : facts) (gb : list (nat * Z)) (v : sv) : option mc_src :=
match addr_blk G gb v with
| Some (ns, ssz, slo, shi) => Some (MSBlk ns ssz slo shi)
| None => match lin_nf v with Some ([], c) => Some (MSAbs (c mod 2 ^ 64)) | _ => None end
end.
Definition mc_hints (ss : sstate) (gb : list (nat * Z)) : option mc_info :=
match lit_of (sr_get (ss_regs ss) 1), addr_blk (ss_facts ss) gb (sr_get (ss_regs ss) 10),
  len_itv (ss_facts ss) (sr_get (ss_regs ss) 12), mc_src_of (ss_facts ss) gb (sr_get (ss_regs ss) 11) with
| Some ra, Some (nq, qsz, olo, ohi), Some (plo, phi), Some s => Some (mkMC ra nq qsz olo ohi plo phi s)
| _, _, _, _ => None
end.
(* [src, src + ph) lies in one chunk of an image-address region, and in one reserved segment *)
Definition abs_src_ok (rs : smem) (src ph : Z) : bool :=
(0 <=? src) &&
existsb (fun r => match r_base r with
  | None => existsb (fun c => (c_off c <=? src) && (src + ph <=? c_off c + c_len c)) (r_chunks r)
  | Some _ => false end) rs &&
existsb (fun sg => (bv_unsigned (fst sg) <=? src) && (src + ph <=? bv_unsigned (fst sg) + bv_unsigned (snd sg)))
  (segments_reserved (ms_segs B)).
Definition mc_chunks (ss : sstate) (ci : mc_info) : list chunk := keep_chunks ss (ci_nq ci) (ci_olo ci) (ci_ohi ci + ci_phi ci).
Definition mc_check (ss : sstate) (ci : mc_info) (k : nat) (gb : list (nat * Z)) : bool :=
(0 <=? ci_olo ci) && (ci_ohi ci + ci_phi ci <=? ci_qsz ci) && (0 <? ci_plo ci) &&
wpost_check ss k gb (ci_nq ci) (ci_qsz ci) (mc_chunks ss ci) &&
match ci_src ci with
| MSBlk ns ssz slo shi =>
  memcpy_check (wpre ss) (ci_ra ci) (ci_nq ci) k && negb (Nat.eqb ns (ci_nq ci)) && (0 <=? slo) &&
  (shi + ci_phi ci <=? ssz) && (ci_phi ci <=? ci_qsz ci)
| MSAbs src => memcpy_check0 (wpre ss) (ci_ra ci) k && abs_src_ok (ss_mem ss) src (ci_phi ci)
end.

(* realloc(NULL, n) for any n < 2^62, n <= N *)
Definition rn_check5 (N : Z) (ss : sstate) (ri : rn_info) (k : nat) (gb : list (nat * Z)) : bool :=
site_check_k B REALLOC_STACK ss REA_PC (ri_ra ri) (ri_sp ri) DKEEP gb k (ri_l1 ri) &&
(0 <? ri_n ri) && (ri_n ri <? 2 ^ 62) && (ri_n ri <=? N) &&
regs_atoms_lt k (ss_fregs ss) && (17 <=? Z.of_nat KSTEP) &&
block_sep_check B (ss_facts (rn_pre ss ri k)) gb (ss_mem (rn_pre ss ri k)).

Section d. Context {fx : FPState}.
Variable leaf_chk : nat -> list (nat * Z) -> sstate -> bool.
Variable thr : Z.   (* memset / memcpy with a literal length below thr run inline *)
Variable N : Z.     (* the largest allocation *)
Fixpoint drive5_ok (c : cert5) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) : bool :=
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsP FUEL (stop5 thr) ss in
wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
match st, c with
| RS_stopped (SR_branch bc a b), C5Branch t f =>
  drive5_ok t (add_cond s1 (mkAC bc a b)) k gb && drive5_ok f (add_cond s1 (mkAC (neg_bc bc) a b)) k gb
| RS_running, C5Leaf => leaf_chk k gb s1
| RS_running, C5Pm cs =>
  match pm_hints s1 k with
  | Some pi => pm_check s1 pi k gb && (pi_n pi <=? N) &&
    drive5_ok cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb)
  | None => false
  end
| RS_running, C5Free c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb && drive5_ok c' (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb)
  | None => false
  end
| RS_running, C5FreeNull c' => fnull_check s1 && drive5_ok c' (fnull_state s1) k gb
| RS_running, C5ReallocNull cs =>
  match rn_hints s1 k with
  | Some ri => rn_check5 N s1 ri k gb &&
    drive5_ok cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb)
  | None => false
  end
| RS_running, C5Memset c' =>
  match ms_hints s1 gb with
  | Some mi => ms_check s1 mi k gb &&
    drive5_ok c' (wpost s1 (mi_ra mi) k memset_clob gb (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gb
  | None => false
  end
| RS_running, C5Memcpy c' =>
  match mc_hints s1 gb with
  | Some ci => mc_check s1 ci k gb &&
    drive5_ok c' (wpost s1 (ci_ra ci) k memcpy_clob gb (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gb
  | None => false
  end
| _, _ => false
end.
End d.

Fixpoint cert5_allocs (c : cert5) : nat :=
match c with
| C5Leaf => 0
| C5Branch t f => Nat.max (cert5_allocs t) (cert5_allocs f)
| C5Pm s | C5ReallocNull s => S (cert5_allocs s)
| C5Free c' | C5FreeNull c' | C5Memset c' | C5Memcpy c' => cert5_allocs c'
end.

Fixpoint cert4_to_5 (c : cert4) : cert5 :=
match c with
| C4Leaf => C5Leaf
| C4Branch t f => C5Branch (cert4_to_5 t) (cert4_to_5 f)
| C4Pm s => C5Pm (cert4_to_5 s)
| C4Free c' => C5Free (cert4_to_5 c')
| C4FreeNull c' => C5FreeNull (cert4_to_5 c')
| C4ReallocNull s => C5ReallocNull (cert4_to_5 s)
end.

End NativeWorldImage.
