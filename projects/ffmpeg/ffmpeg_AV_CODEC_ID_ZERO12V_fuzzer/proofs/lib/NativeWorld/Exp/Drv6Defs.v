From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation abs_src_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.abs_src_ok native_image_ctx) (only parsing).
Local Notation memcpy_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check native_image_ctx) (only parsing).
Local Notation memcpy_check0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check0 native_image_ctx) (only parsing).
Local Notation memset_check0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.memset_check0 native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wpost_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost_check native_image_ctx) (only parsing).
Local Notation wpre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre native_image_ctx) (only parsing).
(* Drv6: the drive5 site handling with symbolic allocation sizes (computation; no soundness yet).
   - The ghost heap gs : list (nat * sv) records each block's size as a term (an atom or a linear term, bounded by the
     facts).  The checks that take a concrete ghost list (site_check_k / call_frame_check, block_sep_check, wr_checkb,
     free_check) get gbL, each size replaced by its lower bound (len_itv); they only bound regions from above by the
     size, so a lower bound is the sound side.
   - posix_memalign / realloc(NULL, n): n is any term with a range lo..hi, 0 < lo, hi < 2^62, hi <= N (pm_site04_all,
     realloc_null_site04_big hold for every n); the new block's region is [0, lo), the ghost entry (atom, n).
   - memset / memcpy: the write [o, o + pl) of a block of size s is checked relationally, o + pl <= s, on exact linear
     forms (lin_exact: the term's linear form cannot wrap), so pkt->data + size with size + 64 = s is decided. *)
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
Import ListNotations.
Open Scope Z_scope.

Definition gsz (gs : list (nat * sv)) (n : nat) : option sv :=
match find (fun p => Nat.eqb (fst p) n) gs with Some (_, s) => Some s | None => None end.
(* unsigned ranges: the library's (len_itv) met with the branch conditions on the same term (EQ / LTU / GEU against
   a literal), and propagated through ADD / SUB / 32-bit ADD / sign extension when nothing wraps *)
Fixpoint strip0 (v : sv) : sv := match v with SAlu ALU_ADD a (SLit 0) => strip0 a | _ => v end.
Definition imeet6 (a b : option (Z * Z)) : option (Z * Z) :=
match a, b with Some (l1, h1), Some (l2, h2) => Some (Z.max l1 l2, Z.min h1 h2) | None, x => x | x, None => x end.
Definition rng_l (c : branch_cond) (k : Z) : option (Z * Z) :=   (* v c k *)
match c with
| BC_EQ => Some (zcanon k, zcanon k)
| BC_LTU => Some (0, zcanon k - 1)
| BC_GEU => Some (zcanon k, 2 ^ 64 - 1)
| _ => None
end.
Definition rng_r (c : branch_cond) (k : Z) : option (Z * Z) :=   (* k c v *)
match c with
| BC_EQ => Some (zcanon k, zcanon k)
| BC_LTU => Some (zcanon k + 1, 2 ^ 64 - 1)
| BC_GEU => Some (0, zcanon k)
| _ => None
end.
Definition cond_rng (v : sv) (c : acond) : option (Z * Z) :=
let a := strip0 (ac_a c) in let b := strip0 (ac_b c) in
imeet6 (match lit_of b with Some k => if sv_eqb a v then rng_l (ac_c c) k else None | None => None end)
       (match lit_of a with Some k => if sv_eqb b v then rng_r (ac_c c) k else None | None => None end).
Definition conds_rng (G : facts) (v : sv) : option (Z * Z) :=
fold_left (fun acc c => imeet6 acc (cond_rng v c)) (f_conds G) None.
(* a range end equal to a literal the term is known to differ from moves in by one *)
Definition knock1 (v : sv) (acc : option (Z * Z)) (c : acond) : option (Z * Z) :=
match acc with
| Some (l, h) =>
  match ac_c c with
  | BC_NE => match lit_of (strip0 (ac_b c)) with
    | Some k => if sv_eqb (strip0 (ac_a c)) v then Some (if l =? zcanon k then l + 1 else l, if h =? zcanon k then h - 1 else h) else acc
    | None => acc end
  | _ => acc
  end
| None => acc
end.
Definition knock_ne (G : facts) (v : sv) (r : option (Z * Z)) : option (Z * Z) := fold_left (knock1 v) (f_conds G) r.
Fixpoint rng6 (G : facts) (v : sv) : option (Z * Z) :=
let base := imeet6 (len_itv G v) (conds_rng G (strip0 v)) in
let d := match v with
  | SAlu op a b =>
    match op with
    | ALU_ADD => match rng6 G a, rng6 G b with
      | Some (l1, h1), Some (l2, h2) => if h1 + h2 <? 2 ^ 64 then Some (l1 + l2, h1 + h2) else None | _, _ => None end
    | ALU_SUB => match rng6 G a, rng6 G b with
      | Some (l1, h1), Some (l2, h2) => if 0 <=? l1 - h2 then Some (l1 - h2, h1 - l2) else None | _, _ => None end
    | _ => None
    end
  | SAluw op a b =>
    match op with
    | ALU_ADD => match rng6 G a, rng6 G b with
      | Some (l1, h1), Some (l2, h2) =>
        if (0 <=? l1) && (0 <=? l2) && (h1 <? 2 ^ 31) && (h2 <? 2 ^ 31) && (h1 + h2 <? 2 ^ 31) then Some (l1 + l2, h1 + h2) else None
      | _, _ => None end
    | _ => None
    end
  | SExt sg w a =>
    if sg && (w =? 32)%N then match rng6 G a with Some (l, h) => if (0 <=? l) && (h <? 2 ^ 31) then Some (l, h) else None | None => None end
    else None
  | _ => None
  end in
knock_ne G (strip0 v) (imeet6 base d).
Definition lo_of (G : facts) (v : sv) : Z := match rng6 G v with Some (lo, _) => Z.max 0 lo | None => 0 end.
Definition gbL (G : facts) (gs : list (nat * sv)) : list (nat * Z) := map (fun p => (fst p, lo_of G (snd p))) gs.

(* v's value is exactly lin + c (the form's range lies in [0, 2^64)) *)
Definition lin_exact (G : facts) (v : sv) : option (lin * Z) :=
match lin_nf v with
| Some (l, c) => match lin_itv G l with
  | Some (lo, hi) => if (0 <=? lo + c) && (hi + c <? 2 ^ 64) then Some (l, c) else None
  | None => None end
| None => None
end.
Definition lin_sub (a b : lin) : lin := lin_clean (lin_merge a (lin_scale (-1) b)).
(* a + d <= b *)
Definition le_check (G : facts) (a b : lin * Z) (d : Z) : bool :=
match lin_itv G (lin_sub (fst a) (fst b)) with Some (_, hi) => hi + snd a - snd b + d <=? 0 | None => false end.

(* the first term 1 * n with n a ghost block *)
Fixpoint lin_pick6 (gs : list (nat * sv)) (l : lin) : option (nat * sv * lin) :=
match l with
| [] => None
| (n, c) :: r =>
  match (c =? 1), gsz gs n with
  | true, Some s => Some (n, s, r)
  | _, _ => match lin_pick6 gs r with Some (m, s, r') => Some (m, s, (n, c) :: r') | None => None end
  end
end.
(* v = block n + (lin r + c); the offset's range *)
Record blk_addr := mkBA { ba_n : nat; ba_s : sv; ba_r : lin; ba_c : Z; ba_lo : Z; ba_hi : Z; ba_lin : bool }.
Definition addr_lin (G : facts) (gs : list (nat * sv)) (v : sv) : option blk_addr :=
match lin_nf v with
| Some (l, c) => match lin_pick6 gs l with
  | Some (n, s, r) => match lin_itv G r with Some (lo, hi) => Some (mkBA n s r c (lo + c) (hi + c) true) | None => None end
  | None => None end
| None => None
end.
(* otherwise v = a + b with a in a block and b a ranged offset (no linear form) *)
Fixpoint addr_blk6 (G : facts) (gs : list (nat * sv)) (v : sv) : option blk_addr :=
match addr_lin G gs v with
| Some ba => Some ba
| None =>
  match v with
  | SAlu ALU_ADD a b =>
    match addr_blk6 G gs a, rng6 G b with
    | Some ba, Some (l, h) => Some (mkBA (ba_n ba) (ba_s ba) [] 0 (ba_lo ba + l) (ba_hi ba + h) false)
    | _, _ => match addr_blk6 G gs b, rng6 G a with
      | Some ba, Some (l, h) => Some (mkBA (ba_n ba) (ba_s ba) [] 0 (ba_lo ba + l) (ba_hi ba + h) false)
      | _, _ => None end
    end
  | _ => None
  end
end.
(* the write [o, o + pl) fits in its block: 0 <= o and o + pl <= s *)
(* v = base + c with no wrap *)
Fixpoint split_c (v : sv) : sv * Z :=
match v with
| SAlu op a b => match op, b with ALU_ADD, SLit c => let '(b', d) := split_c a in (b', d + c) | _, _ => (v, 0) end
| _ => (v, 0)
end.
Definition same_base (G : facts) (pl s : sv) (off : Z) : bool :=
let '(b1, c1) := split_c pl in let '(b2, c2) := split_c s in
sv_eqb b1 b2 && (off + c1 <=? c2) &&
match rng6 G b1 with Some (l, h) => (0 <=? l + Z.min c1 c2) && (h + Z.max c1 c2 <? 2 ^ 64) | None => false end.
Definition fits (G : facts) (ba : blk_addr) (pl : sv) : bool :=
(0 <=? ba_lo ba) &&
(same_base G pl (ba_s ba) (ba_hi ba) ||
(match rng6 G pl with Some (_, ph) => ba_hi ba + ph <=? lo_of G (ba_s ba) | None => false end) ||
 (ba_lin ba && match lin_exact G pl, lin_exact G (ba_s ba) with
  | Some (lp, cp), Some ls => le_check G (lin_merge (ba_r ba) lp, ba_c ba + cp) ls 0
  | _, _ => false
  end)).

(* memset / memcpy into block ba_n; the post state (Drv5's wpost over gbL) *)
Record ms6 := mkMS6 { m_ra : Z; m_ba : blk_addr; m_plo : Z; m_phi : Z }.
Definition ms6_hints (ss : sstate) (gs : list (nat * sv)) : option ms6 :=
let G := ss_facts ss in
match lit_of (sr_get (ss_regs ss) 1), addr_blk6 G gs (sr_get (ss_regs ss) 10), rng6 G (sr_get (ss_regs ss) 12) with
| Some ra, Some ba, Some (plo, phi) => Some (mkMS6 ra ba plo phi)
| _, _, _ => None
end.
Definition ms6_mi (ss : sstate) (gs : list (nat * sv)) (m : ms6) : ms_info :=
mkMS (m_ra m) (ba_n (m_ba m)) (lo_of (ss_facts ss) (ba_s (m_ba m))) (ba_lo (m_ba m)) (ba_hi (m_ba m)) (m_plo m) (m_phi m).
Definition ms6_check (ss : sstate) (gs : list (nat * sv)) (m : ms6) (k : nat) : bool :=
let mi := ms6_mi ss gs m in
memset_check0 (wpre ss) (m_ra m) k && fits (ss_facts ss) (m_ba m) (sr_get (ss_regs ss) 12) &&
wpost_check ss k (gbL (ss_facts ss) gs) (mi_nq mi) (mi_qsz mi) (ms_chunks ss mi).

Inductive mc6_src := M6Blk (b : blk_addr) | M6Abs (src : Z).
Record mc6 := mkMC6 { c_ra : Z; c_ba : blk_addr; c_plo : Z; c_phi : Z; c_src : mc6_src }.
Definition mc6_hints (ss : sstate) (gs : list (nat * sv)) : option mc6 :=
let G := ss_facts ss in
match lit_of (sr_get (ss_regs ss) 1), addr_blk6 G gs (sr_get (ss_regs ss) 10), rng6 G (sr_get (ss_regs ss) 12),
  (match addr_blk6 G gs (sr_get (ss_regs ss) 11) with
   | Some b => Some (M6Blk b)
   | None => match lin_nf (sr_get (ss_regs ss) 11) with Some ([], c) => Some (M6Abs (c mod 2 ^ 64)) | _ => None end end) with
| Some ra, Some ba, Some (plo, phi), Some s => Some (mkMC6 ra ba plo phi s)
| _, _, _, _ => None
end.
Definition mc6_ci (ss : sstate) (m : mc6) : mc_info :=
mkMC (c_ra m) (ba_n (c_ba m)) (lo_of (ss_facts ss) (ba_s (c_ba m))) (ba_lo (c_ba m)) (ba_hi (c_ba m)) (c_plo m) (c_phi m)
  (MSAbs 0).
Definition mc6_check (ss : sstate) (gs : list (nat * sv)) (m : mc6) (k : nat) : bool :=
let G := ss_facts ss in let ci := mc6_ci ss m in
fits G (c_ba m) (sr_get (ss_regs ss) 12) && (0 <? c_plo m) &&
wpost_check ss k (gbL G gs) (ci_nq ci) (ci_qsz ci) (mc_chunks ss ci) &&
match c_src m with
| M6Blk b => memcpy_check (wpre ss) (c_ra m) (ba_n (c_ba m)) k && negb (Nat.eqb (ba_n b) (ba_n (c_ba m))) &&
  fits G b (sr_get (ss_regs ss) 12)
| M6Abs src => memcpy_check0 (wpre ss) (c_ra m) k && abs_src_ok (ss_mem ss) src (c_phi m)
end.

(* posix_memalign / realloc(NULL, n) with n a term: the hints of drive4 at n's lower bound *)
Definition set_reg (ss : sstate) (r : reg) (v : sv) : sstate :=
mkSST (ss_pc ss) (sr_sets (ss_regs ss) [(r, v)]) (ss_fregs ss) (ss_mem ss) (ss_resv ss) (ss_facts ss).
Definition pm6_hints (ss : sstate) (k : nat) : option (pm_info * sv * Z) :=
let v := sr_get (ss_regs ss) 12 in
match rng6 (ss_facts ss) v with
| Some (lo, hi) => match pm_hints (set_reg ss 12%bv (SLit lo)) k with Some pi => Some (pi, v, hi) | None => None end
| None => None
end.
Definition pm6_check (N : Z) (ss : sstate) (pi : pm_info) (v : sv) (hi : Z) (k : nat) (gb : list (nat * Z)) : bool :=
site_check_ks B ss PM_ENTRY (pi_ra pi) (pi_sp pi) (pi_slot pi) DKEEP gb k (pi_l0 pi) (pi_l1 pi) &&
ss_atoms_lt (k + 17) (post_state ss (pi_ra pi) k (pi_rs2 pi)) &&
(0 <? pi_n pi) && (hi <? 2 ^ 62) && (hi <=? N) &&
zero_check src0segs (ss_mem ss) (SLit REPL) 4 &&
regs_atoms_lt k (ss_fregs ss) && (17 <=? Z.of_nat KSTEP) &&
block_sep_check B (ss_facts (pm_some_pre ss pi k)) gb (ss_mem (pm_some_pre ss pi k)).
Definition rn6_hints (ss : sstate) (k : nat) : option (rn_info * sv * Z) :=
let v := sr_get (ss_regs ss) 11 in
match rng6 (ss_facts ss) v with
| Some (lo, hi) => match rn_hints (set_reg ss 11%bv (SLit lo)) k with Some ri => Some (ri, v, hi) | None => None end
| None => None
end.
Definition rn6_check (N : Z) (ss : sstate) (ri : rn_info) (hi : Z) (k : nat) (gb : list (nat * Z)) : bool :=
site_check_k B REALLOC_STACK ss REA_PC (ri_ra ri) (ri_sp ri) DKEEP gb k (ri_l1 ri) &&
(0 <? ri_n ri) && (hi <? 2 ^ 62) && (hi <=? N) &&
regs_atoms_lt k (ss_fregs ss) && (17 <=? Z.of_nat KSTEP) &&
block_sep_check B (ss_facts (rn_pre ss ri k)) gb (ss_mem (rn_pre ss ri k)).

(* free(p): the block's entry leaves gs *)
Definition drop_gs (kb : nat) (gs : list (nat * sv)) : list (nat * sv) := List.filter (fun a => negb (Nat.eqb (fst a) kb)) gs.

(* a path whose facts give some condition operand an empty range is infeasible *)
Definition empty_rng (G : facts) (v : sv) : bool := match rng6 G v with Some (l, h) => h <? l | None => false end.
Definition infeasible (G : facts) : bool := existsb (fun c => empty_rng G (ac_a c) || empty_rng G (ac_b c)) (f_conds G).
Definition infeasible_last (G : facts) : bool :=
match f_conds G with c :: _ => empty_rng G (ac_a c) || empty_rng G (ac_b c) | [] => false end.

End NativeWorldImage.
