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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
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
Local Notation SX := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaX00.SX native_image_ctx) (only parsing).
Local Notation XS := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaX01.XS native_image_ctx) (only parsing).
Local Notation abs_src_ok := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.abs_src_ok native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation memcpy_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check native_image_ctx) (only parsing).
Local Notation memcpy_check0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.memcpy_check0 native_image_ctx) (only parsing).
Local Notation memset_check0 := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.memset_check0 native_image_ctx) (only parsing).
Local Notation pm6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.pm6_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation rn6_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.rn6_check native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation run_stopsU := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.run_stopsU native_image_ctx) (only parsing).
Local Notation wpost := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost native_image_ctx) (only parsing).
Local Notation wpost_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpost_check native_image_ctx) (only parsing).
Local Notation wpre := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.wpre native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* DrvV: driveU (DrvUDefs) with five checks strengthened by the linear facts (LinFM), and a loop rank that may
   fall by more than one per iteration.  Computation only; soundness in DrvVLin / DrvVSite / DrvVSound.
   1. The scan's head check (scan_preV): the invariant's linear facts, renamed onto S0, that LinFM proves from S0's
      facts are added to S0's extent facts before bcovers (so in <= AD and AD + 9 <= in + size reach ExtLin's
      lin_le, which reads only atom bounds and single linear facts).
   2. rngV: rng6, with the lower end raised to 1 and the upper end cut to N when LinFM proves it (a size with SLTU
      and 32-bit SUB inside); used for posix_memalign / realloc(NULL, n) sizes and memset / memcpy lengths.
   3. fitsV: fits, or LinFM proves  dst + len <= block + size  (with dst's offset range below 2^62).
   4. addr_src: a memcpy source with no block-relative form is block n at offset (src - n) when LinFM proves
      n <= src <= n + size.
   5. LinFM's terms are first normalised by nrm: a + b * (-1) is a - b.
   6. memcpy runs inline below its own literal threshold thrc (stopV).
   7. the loop: a back edge must lower the rank by at least d, or to 0 (meas_decD); a loop of rank bound mb runs
      at most ceil(mb / d) + 1 bodies (certV_allocs). *)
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
Import ListNotations.
Open Scope Z_scope.

(* ---------- LinFM over sums of terms ---------- *)
Definition negof (v : sv) : option sv :=
match v with SMd M_MUL b (SLit z) => if z =? -1 then Some b else None | _ => None end.
Fixpoint nrm (v : sv) : sv :=
match v with
| SAlu ALU_ADD a b =>
  match negof b with
  | Some b' => SAlu ALU_SUB (nrm a) b'
  | None => match negof a with Some a' => SAlu ALU_SUB (nrm b) a' | None => SAlu ALU_ADD (nrm a) (nrm b) end
  end
| SAlu op a b => SAlu op (nrm a) (nrm b)
| _ => v
end.
Fixpoint trs (e : lterm -> bool) (vs : list sv) (l : list sv) : option lterm :=
match l with
| [] => Some (tconst 0)
| x :: t => match tr e vs x, trs e vs t with Some a, Some b => Some (tadd a b) | _, _ => None end
end.
(* LinFM's two passes plus a third: the no-wrap oracle may use pass 2's constraints (so p + 9 is linear when p's
   bound comes only from a pass-2 relation, e.g. p <= end - 9 with end >= 4096 known from pass 1) *)
Definition ent3 (bs : list (Z * Z)) (nv : nat) (b2 : list lterm) (t : lterm) : bool :=
  if ent_box bs t then true else unsat_g nv [tadd t (tconst 1)] b2.
Definition mkctx3 (G : facts) (extra : list sv) : lctx :=
  let vs := mkvs G extra in let bs := map (vb G) vs in let b1 := base1 G vs bs in
  let b2 := base2 G vs bs b1 in let e := ent3 bs (length vs) b2 in
  LC vs e (box_cs bs ++ flat_map (cond_cs e vs) (lconds G)).
(* sum U xs + d <= sum U ys *)
Definition lin_sum_le (G : facts) (xs ys : list sv) (d : Z) : bool :=
let xs' := map nrm xs in let ys' := map nrm ys in
let C := mkctx3 G (xs' ++ ys') in let vs := lc_vs C in
match trs (lc_e C) vs xs', trs (lc_e C) vs ys' with
| Some ta, Some tb =>
  if lc_e C (tadd (tsub tb ta) (tconst (- d))) then true
  else unsat_g (length vs) [tadd (tsub tb ta) (tconst (1 - d))] (lc_B C)
| _, _ => false
end.
Definition atom0 (n : nat) : sv := SOff n 0.
(* an extent linear fact a <= b *)
Definition lf_lin (G : facts) (p : ExtLin.lin * ExtLin.lin) : bool :=
lin_sum_le G (map atom0 (fst (fst p))) (map atom0 (fst (snd p))) (snd (fst p) - snd (snd p)).

(* ---------- ranges ---------- *)
Definition rngV (N : Z) (G : facts) (v : sv) : option (Z * Z) :=
let '(l, h) := match rng6 G v with Some r => r | None => (0, 2 ^ 64 - 1) end in
Some (if l <? 1 then (if lin_sum_le G [] [v] 1 then 1 else l) else l,
      if N <? h then (if lin_sum_le G [v] [] (- N) then N else h) else h).

(* ---------- fits ---------- *)
Definition fitsV (G : facts) (ba : blk_addr) (v pl : sv) : bool :=
if fits G ba pl then true
else if (0 <=? ba_lo ba) && (ba_hi ba <? 2 ^ 62) then lin_sum_le G [v; pl] [atom0 (ba_n ba); ba_s ba] 0
else false.

(* ---------- a memcpy source resolved by the facts ---------- *)
Definition src_blk (G : facts) (v : sv) (n : nat) (s : sv) : option blk_addr :=
match rng6 G s with
| Some (_, h) =>
  if h <? 2 ^ 62 then
    if lin_sum_le G [atom0 n] [v] 0 then
      if lin_sum_le G [v] [atom0 n; s] 0 then Some (mkBA n s [] 0 0 h false) else None
    else None
  else None
| None => None
end.
Fixpoint src_find (G : facts) (gs0 : list (nat * sv)) (v : sv) (l : list (nat * sv)) : option blk_addr :=
match l with
| [] => None
| p :: t =>
  match gsz gs0 (fst p) with
  | Some s => match src_blk G v (fst p) s with Some b => Some b | None => src_find G gs0 v t end
  | None => src_find G gs0 v t
  end
end.
Definition addr_src (G : facts) (gs : list (nat * sv)) (v : sv) : option blk_addr :=
match addr_blk6 G gs v with Some b => Some b | None => src_find G gs v gs end.
Definition src_of (G : facts) (gs : list (nat * sv)) (v : sv) : option mc6_src :=
match lin_nf v with
| Some ([], c) => Some (M6Abs (c mod 2 ^ 64))
| _ => match addr_src G gs v with Some b => Some (M6Blk b) | None => None end
end.

(* ---------- the call sites ---------- *)
Definition pmV_hints (N : Z) (ss : sstate) (k : nat) : option (pm_info * sv * Z) :=
let v := sr_get (ss_regs ss) 12 in
match rngV N (ss_facts ss) v with
| Some (lo, hi) => match pm_hints (set_reg ss 12%bv (SLit lo)) k with Some pi => Some (pi, v, hi) | None => None end
| None => None
end.
Definition rnV_hints (N : Z) (ss : sstate) (k : nat) : option (rn_info * sv * Z) :=
let v := sr_get (ss_regs ss) 11 in
match rngV N (ss_facts ss) v with
| Some (lo, hi) => match rn_hints (set_reg ss 11%bv (SLit lo)) k with Some ri => Some (ri, v, hi) | None => None end
| None => None
end.
Definition msV_hints (N : Z) (ss : sstate) (gs : list (nat * sv)) : option ms6 :=
let G := ss_facts ss in
match lit_of (sr_get (ss_regs ss) 1), addr_blk6 G gs (sr_get (ss_regs ss) 10), rngV N G (sr_get (ss_regs ss) 12) with
| Some ra, Some ba, Some (plo, phi) => Some (mkMS6 ra ba plo phi)
| _, _, _ => None
end.
Definition msV_check (ss : sstate) (gs : list (nat * sv)) (m : ms6) (k : nat) : bool :=
let mi := ms6_mi ss gs m in
memset_check0 (wpre ss) (m_ra m) k && fitsV (ss_facts ss) (m_ba m) (sr_get (ss_regs ss) 10) (sr_get (ss_regs ss) 12) &&
wpost_check ss k (gbL (ss_facts ss) gs) (mi_nq mi) (mi_qsz mi) (ms_chunks ss mi).
Definition mcV_hints (N : Z) (ss : sstate) (gs : list (nat * sv)) : option mc6 :=
let G := ss_facts ss in
match lit_of (sr_get (ss_regs ss) 1), addr_blk6 G gs (sr_get (ss_regs ss) 10), rngV N G (sr_get (ss_regs ss) 12),
  src_of G gs (sr_get (ss_regs ss) 11) with
| Some ra, Some ba, Some (plo, phi), Some s => Some (mkMC6 ra ba plo phi s)
| _, _, _, _ => None
end.
Definition mcV_check (ss : sstate) (gs : list (nat * sv)) (m : mc6) (k : nat) : bool :=
let G := ss_facts ss in let ci := mc6_ci ss m in
fitsV G (c_ba m) (sr_get (ss_regs ss) 10) (sr_get (ss_regs ss) 12) && (0 <? c_plo m) &&
wpost_check ss k (gbL G gs) (ci_nq ci) (ci_qsz ci) (mc_chunks ss ci) &&
match c_src m with
| M6Blk b => memcpy_check (wpre ss) (c_ra m) (ba_n (c_ba m)) k && negb (Nat.eqb (ba_n b) (ba_n (c_ba m))) &&
  fitsV G b (sr_get (ss_regs ss) 11) (sr_get (ss_regs ss) 12)
| M6Abs src => memcpy_check0 (wpre ss) (c_ra m) k && abs_src_ok (ss_mem ss) src (c_phi m)
end.

(* ---------- the scan: S0 with the invariant's linear facts that LinFM proves ---------- *)
Definition add_lf (S : bx) (Fx : list (ExtLin.lin * ExtLin.lin)) : bx :=
BX (SX (bss S) (XS (xs_rs (bxx S)) (xs_le (bxx S) ++ Fx))) (bx_d S) (bx_w S) (bx_n S) (bx_fl S).
Definition lf_sub (G : facts) (F : list (ExtLin.lin * ExtLin.lin)) (s : ren) (p : ExtLin.lin * ExtLin.lin)
  : list (ExtLin.lin * ExtLin.lin) :=
match lsubst G F s (fst p), lsubst G F s (snd p) with Some a, Some b => [(a, b)] | _, _ => [] end.
Definition scan_fx (s : ren) (P S0 : bx) : list (ExtLin.lin * ExtLin.lin) :=
let G := ss_facts (bss S0) in
List.filter (lf_lin G) (flat_map (lf_sub G (lf_all G (xs_le (bxx S0))) s) (xs_le (bxx P))).
Definition scan_preV {fx : FPState} (sc : scspec) (ss : sstate) (k : nat) (gb : list (nat * Z)) : option (list bx) :=
match ext_enterF (sc_a sc) 0 ss with
| Some S0 =>
  let P := sc_inv sc in let np := sc_np sc in let ps := seq 0 np in
  let RW := mk_ren ps (bss P) (bss S0) in
  if bcovers ps RW P (add_lf S0 (scan_fx RW P S0)) && Nat.leb k np && Nat.leb np (bx_fl P)
     && ss_atoms_ltF np ss && forallb (fun p => Nat.ltb (fst p) np) (anchored_atoms (ss_facts ss))
     && wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss)
     && skl_eqb (skeleton (ss_mem (bss P))) (skeleton (ss_mem (bss S0))) && xs_nil (bxx P) && bases_lt np (ss_mem (bss P))
  then loop_check_b zsegs ztbl (sc_ls sc) else None
| None => None
end.

(* ---------- the measure falls by at least d, or to 0 ---------- *)
Definition meas_decD (G : facts) (s : ren) (m : meas) (d : nat) : bool :=
if Nat.eqb d 1 && meas_decL G s m then true else
match m with
| MDown v => if lin_sum_le G [subst s v] [v] (Z.of_nat d) then true
             else lin_sum_le G [subst s v] [] 0 && meas_decL G s m
| MUp v b => lin_sum_le G [v] [subst s v] (Z.of_nat d) && lin_ub G (subst s v) b
end.

(* ---------- the driver ---------- *)
(* the run stops: drive5's, with memcpy's literal-length threshold thrc apart from memset's thr (a memcpy below thrc
   runs inline, so the bytes it copies stay in the state) *)
Definition stopV (thr thrc : Z) (xs : list Z) (ts : list targetU) (ss : sstate) : bool :=
existsb (Z.eqb (ss_pc ss)) STOPS4 ||
((ss_pc ss =? MEMSET_PC) && big_len thr (sr_get (ss_regs ss) 12)) ||
((ss_pc ss =? MEMCPY_PC) && big_len thrc (sr_get (ss_regs ss) 12)) ||
existsb (Z.eqb (ss_pc ss)) (xs ++ map tpcU ts).

Section d. Context {fx : FPState}.
Variable lin : bool.
Variable leaf_chk : nat -> list (nat * sv) -> sstate -> bool.
Variable thr thrc : Z.
Variable N : Z.
Variable xs : list Z.
Variable d : nat.

Definition goto_chkV (ts : list targetU) (i : nat) (s : ren) (s1 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match nth_error ts i with
| Some (TJU J kJ gsJ) => gs_lt kJ gs && gs_eqb gs gsJ && gotoU_ok s J s1 gs (tfzU (skipn (S i) ts))
| Some (TLU P kI gsI m) =>
  gs_lt kI gs && gs_eqb gs gsI && gotoU_ok s P s1 gs (tfzU (skipn (S i) ts)) && meas_decD (ss_facts s1) s m d
| None => false
end.

Fixpoint driveV_ok (ts : list targetU) (c : certU) (ss0 : sstate) (k : nat) (gs : list (nat * sv)) : bool :=
match c with
| CUJoin J kJ gsJ sub rest =>
  fz_lt (tfzU ts) kJ && driveV_ok ts rest J kJ gsJ && driveV_ok (TJU J kJ gsJ :: ts) sub ss0 k gs
| CULoop m mb body =>
  let ss := coalesce_ss ss0 in
  let '(s1, st) := run_stopsU lin 1 (fun _ => false) ss in
  Nat.ltb 0 d && meas_bndU (ss_facts ss0) m mb && fz_lt (meas_atoms m) k &&
  wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
  match st with
  | RS_running => driveV_ok (TLU ss0 k gs m :: ts) body s1 k gs
  | _ => false
  end
| _ =>
let ss := coalesce_ss ss0 in
let '(s1, st) := run_stopsU lin FUEL (stopV thr thrc xs ts) ss in
let gb1 := gbL (ss_facts s1) gs in
wr_checkb (ss_facts ss) DKEEP (gbL (ss_facts ss) gs) (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) &&
forallb (fun p => sv_atoms_lt k (snd p)) gs &&
match st, c with
| RS_stopped (SR_branch bc a b), CUBranch t f =>
  driveV_ok ts t (add_cond s1 (mkAC bc a b)) k gs && driveV_ok ts f (add_cond s1 (mkAC (neg_bc bc) a b)) k gs
| RS_running, CULeaf => leaf_chk k gs s1
| RS_running, CUPm cs =>
  match pmV_hints N s1 k with
  | Some (pi, v, hi) => pm6_check N s1 pi v hi k gb1 &&
    driveV_ok ts cs (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUFree c' =>
  match free_hints s1 k with
  | Some fi => free_check s1 fi k gb1 && driveV_ok ts c' (free_state s1 fi k) (k + KSTEP) (drop_gs (fi_kb fi) gs)
  | None => false
  end
| RS_running, CUFreeNull c' => fnull_check s1 && driveV_ok ts c' (fnull_state s1) k gs
| RS_running, CUReallocNull cs =>
  match rnV_hints N s1 k with
  | Some (ri, v, hi) => rn6_check N s1 ri hi k gb1 &&
    driveV_ok ts cs (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, v) :: gs)
  | None => false
  end
| RS_running, CUMemset c' =>
  match msV_hints N s1 gs with
  | Some m => let mi := ms6_mi s1 gs m in msV_check s1 gs m k &&
    driveV_ok ts c' (wpost s1 (m_ra m) k memset_clob gb1 (mi_nq mi) (mi_qsz mi) (ms_chunks s1 mi)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUMemcpy c' =>
  match mcV_hints N s1 gs with
  | Some m => let ci := mc6_ci s1 m in mcV_check s1 gs m k &&
    driveV_ok ts c' (wpost s1 (c_ra m) k memcpy_clob gb1 (ci_nq ci) (ci_qsz ci) (mc_chunks s1 ci)) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUSplit0 z nz =>
  driveV_ok ts z (a2_zero s1 BC_EQ) k gs && driveV_ok ts nz (a2_zero s1 BC_NE) k gs
| RS_running, CUMemcpy0 c' =>
  match lit_of (sr_get (ss_regs s1) 1) with
  | Some ra => memcpy0_check s1 ra k && is_zero_rng (rng6 (ss_facts s1) (sr_get (ss_regs s1) 12)) &&
    regs_atoms_lt k (ss_fregs s1) && driveV_ok ts c' (mc0_state s1 ra k) (k + KSTEP) gs
  | None => false
  end
| RS_running, CUGoto i s => goto_chkV ts i s s1 k gs
| RS_running, CUScan sc cs =>
  match scan_preV sc s1 k gb1 with
  | Some EX => all2 (fun c' L => match scan_exit sc s1 L with
                                 | Some L' => exit_ok s1 L' && driveV_ok ts c' (exit_stateU L') (Nat.max k (fresh L')) gs
                                 | None => false
                                 end) cs EX
  | None => false
  end
| _, _ => false
end
end.
End d.

(* allocations on the longest path: a loop of rank bound mb runs at most ceil(mb / d) + 1 bodies *)
Fixpoint certV_allocs (d : nat) (bs : list nat) (c : certU) : nat :=
match c with
| CULeaf => 0
| CUBranch t f | CUSplit0 t f => Nat.max (certV_allocs d bs t) (certV_allocs d bs f)
| CUPm s | CUReallocNull s => S (certV_allocs d bs s)
| CUFree c' | CUFreeNull c' | CUMemset c' | CUMemcpy c' | CUMemcpy0 c' => certV_allocs d bs c'
| CUJoin _ _ _ s r => certV_allocs d (certV_allocs d bs r :: bs) s
| CULoop _ mb b => Nat.iter (S ((mb + d - 1) / d)) (fun x => certV_allocs d (x :: bs) b) 0%nat
| CUGoto i _ => nth i bs 0%nat
| CUScan _ cs => list_max (map (certV_allocs d bs) cs)
end.

End NativeWorldImage.
