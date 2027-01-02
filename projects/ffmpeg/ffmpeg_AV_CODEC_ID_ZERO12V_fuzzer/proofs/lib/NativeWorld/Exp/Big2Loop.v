From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvGen.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmGlue.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteA.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.WireEnt.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1a.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL1b.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation fin := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YN3b.fin native_image_ctx) (only parsing).
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation rn_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_check native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation src0segs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.src0segs native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
Local Notation zsegs := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.zsegs native_image_ctx) (only parsing).
(* Computation only.  The large-input entry in WireEnt's style (16 KiB frame below the stack atom 0, cpu-flag globals
   atoms 40/41, c / av_log_level per the harness-state invariant), with the payload (1024 + 64 symbolic bytes) the
   driver's heap copy: region base 10, atom 10 with blk_fact (mr_blocks_aligned), a1 = SZ, and (10, SZ) in the entry
   ghost heap gb.  Run with sym_stepY under drive4's site handling, through the first packet-loop iteration
   (realloc, posix_memalign, frees) up to the second realloc. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL1a YL1b.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre PmGlue PmSiteA PmSiteB AlPre.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvGen.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import EngY.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import WireEnt.
Import ListNotations.
Open Scope Z_scope.
#[local] Existing Instance PropExec.fx0.
Set Printing Width 100000.

Definition SZ : Z := 1024 + 64.
Definition b_in : YP09.region := YP09.mkRegion (Some 10%nat) 0 SZ 0 0 [mkChunk 0 (CData 0 0 SZ)].
Definition b_regs : list sv := firstn 11 d_regs0 ++ SLit SZ :: skipn 12 d_regs0.
Definition b_facts0 (fin : afact) : facts :=
  mkFacts [(0%nat, mkAF (CEIL_MIN + LIB_STACK) (2 ^ 47 - 1) 4); (10%nat, fin)] [] [].
Definition b_raw (fin : afact) (c lvl : sv) : sstate :=
  mkSST HENTRY b_regs d_fregs0 (w_stack :: b_in :: firstn 3 zimg ++ [w_data c lvl]) None (b_facts0 fin).
Definition b_entry fin c lvl : sstate := with_mem (b_raw fin c lvl) (map snd (drv_relayout B (ss_mem (b_raw fin c lvl)))).
Definition GB0 : list (nat * Z) := [(10%nat, SZ)].

Fixpoint runY (fuel : nat) (ss : sstate) (n : N) : sstate * run_status * N :=
match fuel with
| O => (ss, RS_running, n)
| S f => if existsb (Z.eqb (ss_pc ss)) STOPS4 then (ss, RS_running, n) else
  match sym_stepY zsegs ztbl ss with
  | SRun ss' => runY f ss' (N.succ n)
  | SEcall ss' => (ss', RS_ecall, n)
  | SStop why => (ss, RS_stopped why, n)
  end
end.

Definition sck_parts (stk : Z) (ss : sstate) (pc ra sp_off : Z) (blks : list (nat * Z)) (k : nat) (l1 : list (nat * YP09.region)) : list bool :=
  [ss_pc ss =? pc; sv_eqb (sr_get (ss_regs ss) 1) (SLit ra);
   match ss_resv ss with None => true | Some _ => false end;
   call_pre_check_k B stk ss sp_off; keep_check (B_nohw B) DKEEP; errno_addr B + 4 <=? CEIL_MIN;
   relayout_ok zsegs (ss_mem ss) l1; ss_atoms_lt k ss; mem_atoms_lt k (map snd l1);
   ss_atoms_lt (k + 16) (mkSS ra (sr_sets (ss_regs ss) (junk_upd k caller_saved)) (map snd l1) None (ss_facts ss));
   call_frame_check (ss_facts ss) sp_off stk DKEEP [(errno_addr B, errno_addr B + 4)] blks (map snd l1)].
Definition pm_parts (ss : sstate) (pi : pm_info) (k : nat) (gb : list (nat * Z)) : list bool :=
  sck_parts PM_STACK ss PM_ENTRY (pi_ra pi) (pi_sp pi) gb k (pi_l0 pi) ++
  [relayout_ok zsegs (ss_mem ss) (pi_l1 pi); mem_atoms_lt k (map snd (pi_l1 pi));
   call_frame_check (ss_facts ss) (pi_sp pi) PM_STACK DKEEP [(errno_addr B, errno_addr B + 4)] gb (map snd (pi_l1 pi));
   slot_avoid_check (ss_facts ss) gb (pi_slot pi) (map snd (pi_l1 pi));
   sv_eqb (sr_get (ss_regs ss) 10) (SOff 0 (pi_slot pi)); sv_eqb (sr_get (ss_regs ss) 11) (SLit 16);
   pi_sp pi <=? pi_slot pi;
   match fact_of (f_atoms (ss_facts ss)) 0 with Some f => af_hi f + pi_slot pi + 8 <=? 2 ^ 64 | None => false end;
   existsb (fun r => obase_eqb (r_base r) (Some 0%nat) && (r_wlo r <=? pi_slot pi) && (pi_slot pi + 8 <=? r_whi r)) (ss_mem ss);
   (* pm_check's own *)
   ss_atoms_lt (k + 17) (post_state ss (pi_ra pi) k (pi_rs2 pi));
   (0 <? pi_n pi) && (pi_n pi <? MMAP_THRESHOLD); zero_check src0segs (ss_mem ss) (SLit REPL) 4;
   regs_atoms_lt k (ss_fregs ss);
   block_sep_check B (ss_facts (pm_some_pre ss pi k)) gb (ss_mem (pm_some_pre ss pi k));
   pm_check ss pi k gb; pi_n pi <=? RES_N].
Definition rn_parts (ss : sstate) (ri : rn_info) (k : nat) (gb : list (nat * Z)) : list bool :=
  sck_parts REALLOC_STACK ss REA_PC (ri_ra ri) (ri_sp ri) gb k (ri_l1 ri) ++
  [(0 <? ri_n ri) && (ri_n ri <? MMAP_THRESHOLD); ri_n ri <=? RES_N; regs_atoms_lt k (ss_fregs ss);
   block_sep_check B (ss_facts (rn_pre ss ri k)) gb (ss_mem (rn_pre ss ri k)); rn_check ss ri k gb].

Inductive ev := EPm (pc ra n : Z) (ok : bool) | EPmBad (pc : Z) | EFree (ra : Z) (ok : bool) | EFreeBad (ra : Z) | EFNull
| ERet (ok : bool) | ERea (ra n : Z) (ok : bool) | EReaBad | ELoop2 | EEcall (pc : Z) | EStop (pc : Z) | EFuel (pc : Z)
| EWr (pc : Z).
Definition tag (e : ev) : Z :=
  match e with EPm _ _ _ true => 1 | EPm _ _ _ false => 2 | EPmBad _ => 3 | EFree _ true => 4 | EFree _ false => 5 | EFreeBad _ => 6
  | EFNull => 7 | ERet true => 8 | ERet false => 18 | ERea _ _ true => 13 | ERea _ _ false => 14 | EReaBad => 15 | ELoop2 => 16
  | EEcall _ => 9 | EStop _ => 10 | EFuel _ => 11 | EWr _ => 17 end.
Fixpoint bump_br (l : list (Z * N)) (x : Z) : list (Z * N) * N :=
  match l with
  | [] => ([(x, 1%N)], 1%N)
  | (y, c) :: t => if y =? x then ((y, N.succ c) :: t, N.succ c) else let '(t', c') := bump_br t x in ((y, c) :: t', c')
  end.
Fixpoint cnt (l : list (Z * N)) (x : Z) : list (Z * N) :=
  match l with [] => [(x, 1%N)] | (y, c) :: t => if y =? x then (y, N.succ c) :: t else (y, c) :: cnt t x end.

Record wn := mkW { w_ss : sstate; w_k : nat; w_gb : list (nat * Z); w_nr : nat }.
Inductive detail := DPm (pc ra : Z) (k : nat) (gb : list (nat * Z)) (parts : list bool) | DRea (ra : Z) (k : nat) (gb : list (nat * Z)) (parts : list bool).

(* segments, steps, event counts, odd events (in order), first failing-site details, all realloc details, work left *)
Fixpoint lexp (budget : nat) (work : list wn) (seg steps : N) (brs : list (Z * N)) (cs : list (Z * N)) (odd : list ev)
  (fails : list detail) (reas : list detail) : N * N * list (Z * N) * list ev * list detail * list detail * nat :=
match budget with
| O => (seg, steps, cs, odd, fails, reas, length work)
| S b =>
  match work with
  | [] => (seg, steps, cs, odd, fails, reas, 0%nat)
  | w :: rest =>
    let k := w_k w in let gb := w_gb w in let ss := coalesce_ss (w_ss w) in
    let '(s1, st, n) := runY 400000 ss 0 in
    let seg' := N.succ seg in let steps' := (steps + n)%N in
    let wok := wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss) && anch_eqb (ss_facts ss) (ss_facts s1) in
    let odd0 := if wok then odd else EWr (ss_pc ss) :: odd in
    let go work' e := lexp b work' seg' steps' brs (cnt cs (tag e)) odd0 fails reas in
    let bad e := lexp b rest seg' steps' brs (cnt cs (tag e)) (e :: odd0) fails reas in
    let addf d := match fails with [] => [d] | _ => fails end in
    match st with
    | RS_running =>
      let pc := ss_pc s1 in
      if pc =? REA_PC then
        if (1 <=? w_nr w)%nat then lexp b rest seg' steps' brs (cnt cs (tag ELoop2)) odd0 fails reas else
        match rn_hints s1 k with
        | Some ri =>
          let ok := rn_check s1 ri k gb in
          let d := DRea (ri_ra ri) k gb (rn_parts s1 ri k gb) in
          lexp b (mkW (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb) (S (w_nr w)) :: rest) seg' steps' brs
            (cnt cs (tag (ERea (ri_ra ri) (ri_n ri) ok))) odd0 (if ok then fails else addf d) (d :: reas)
        | None => bad EReaBad
        end
      else if pc =? RET_PC then go rest (ERet (wire_leaf k gb s1))
      else if pc =? PM_ENTRY then
        match pm_hints s1 k with
        | Some pi =>
          let ok := pm_check s1 pi k gb && (pi_n pi <=? RES_N) in
          lexp b (mkW (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb) (w_nr w) :: rest) seg' steps' brs
            (cnt cs (tag (EPm pc (pi_ra pi) (pi_n pi) ok))) odd0
            (if ok then fails else addf (DPm pc (pi_ra pi) k gb (pm_parts s1 pi k gb))) reas
        | None => bad (EPmBad pc)
        end
      else if pc =? FREE_PC then
        if fnull_check s1 then go (mkW (fnull_state s1) k gb (w_nr w) :: rest) EFNull else
        match free_hints s1 k with
        | Some fi => let ok := free_check s1 fi k gb in
          lexp b (mkW (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb) (w_nr w) :: rest) seg' steps' brs
            (cnt cs (tag (EFree (fi_ra fi) ok))) (if ok then odd0 else EFree (fi_ra fi) false :: odd0) fails reas
        | None => bad (EFreeBad (match sr_get (ss_regs s1) 1 with SLit z => z | _ => 0 end))
        end
      else bad (EFuel pc)
    | RS_ecall => bad (EEcall (ss_pc s1))
    | RS_stopped (SR_branch c x y) =>
      let pc := ss_pc s1 in
      let '(brs', cp) := bump_br brs pc in
      let w1 := mkW (add_cond s1 (mkAC c x y)) k gb (w_nr w) in
      let w0 := mkW (add_cond s1 (mkAC (neg_bc c) x y)) k gb (w_nr w) in
      lexp b (if (1 <? cp)%N then w1 :: rest else w1 :: w0 :: rest) seg' steps' brs' (cnt cs 12) odd0 fails reas
    | RS_stopped _ => bad (EStop (ss_pc s1))
    end
  end
end.

End NativeWorldImage.
