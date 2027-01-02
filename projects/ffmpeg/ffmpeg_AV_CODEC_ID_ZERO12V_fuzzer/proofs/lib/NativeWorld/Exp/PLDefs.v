From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib Require Import CodecSites.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YAddr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Sites Require Import Zero12vHarness.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.BigV.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0g.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation free_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_check native_image_ctx) (only parsing).
Local Notation free_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.free_hints native_image_ctx) (only parsing).
Local Notation pm_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_check native_image_ctx) (only parsing).
Local Notation pm_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.pm_hints native_image_ctx) (only parsing).
Local Notation rn_check := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_check native_image_ctx) (only parsing).
Local Notation rn_hints := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.rn_hints native_image_ctx) (only parsing).
Local Notation wr_checkb := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.wr_checkb native_image_ctx) (only parsing).
(* PLDefs: definitions for the packet-loop invariant of VNULL's harness, made in the contributor's ANULL proof (where the engine rules
   EngY, the loop rules and the extent work live), on VNULL's code (BigV's vsegs/vtbl).  Computation only.
   - vn_first: VnPreDefs.vn_first (VNULL's entry), stated over ANULL's library (same addresses, same zimg).
   - run_v: DrvDefs.run_stops with EngY's proved step sym_stepY over VNULL's segments.
   - genV: VnPreGen.gen over run_v, extended with computation-only stubs (without a soundness proof, see below) for
       realloc(NULL, n) with n symbolic: a block of 64 bytes (av_new_packet's size n + 64 >= 64), no chunks;
       memcpy with a symbolic length into a block: the block's chunks are dropped, a0 = dst;
       memset at an address that is not atom + constant (the padding at pkt->data + size): its base block's chunks
         are dropped (memsets at constant addresses run inline).
     Each stub records an event, so the report lists every place where a stub stands for a site lemma. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YK14 YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YO0i YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YH03 YL07 YL01 YL0d YL08.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0g.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import PmPre DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes EngY.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import BigV.
Import ListNotations.
Open Scope Z_scope.

Definition HENTRY : Z := AX_LLVMFuzzerTestOneInput.
Definition LOOP_PC : Z := CA_export_LLVMFuzzerTestOneInput_pc8c.   (* the packet loop's head *)
Definition SKIP_PC : Z := CA_export_LLVMFuzzerTestOneInput_p10c8.   (* after the loop *)
Definition BACK_PC : Z := (AX_LLVMFuzzerTestOneInput + 0x1088).   (* the back edge  bltu a0, a1, 0x7f19c *)
Definition MEMCPY_PC : Z := src0_A_memcpy.
Definition MEMSET_PC : Z := CA_memset.
Definition VSTOPS : list Z := STOPS2 ++ [LOOP_PC; SKIP_PC].

Definition d_regs0 : list sv :=
  map (fun r => if Nat.eqb r 0 then SLit 0 else if Nat.eqb r 1 then SLit RET_PC else if Nat.eqb r 2 then SOff 0 0
     else if Nat.eqb r 4 then SLit src0_tp else SOff r 0) (seq 0 32).
Definition d_fregs0 : list sv := map (fun r => SOff (100 + r) 0) (seq 0 32).
Definition K0 : nat := 300.
Definition W_PD : Z := AX_page_data.
Definition W_PE : Z := AX_page_end.
Definition w_img (lo hi : Z) : chunk := mkChunk lo (CImg (hi - lo)).
Definition w_data (c lvl : sv) : YP09.region :=
  YP09.mkRegion None W_PD W_PE W_PD W_PE
    [w_img W_PD AX_reset_cpu_flags_default_cpu_flags; mkChunk AX_reset_cpu_flags_default_cpu_flags (CVal 4 (SOff 40 0)); mkChunk AX_cpu_flags (CVal 4 (SOff 41 0));
     w_img (AX_cpu_flags + 4) AX_av_log_level; mkChunk AX_av_log_level (CVal 4 lvl); w_img AX_av_log_level_end AX_c;
     mkChunk AX_c (CVal 8 c); w_img AX_av_cpu_count_printed AX_codec_list; w_img AX_codec_list_8 W_PE].
Definition w_stack : YP09.region := YP09.mkRegion (Some 0%nat) (-LIB_STACK) 0 (-LIB_STACK) 0 [].
Definition w_facts0 : facts :=
  mkFacts [(0%nat, mkAF (CEIL_MIN + LIB_STACK) (2 ^ 47 - 1) 4); (11%nat, mkAF 0 1024 0); (10%nat, mkAF 65536 (2 ^ 47) 0)] [] [].
Definition w_entry_raw (c lvl : sv) : sstate :=
  mkSST HENTRY d_regs0 d_fregs0 (w_stack :: firstn 3 zimg ++ [w_data c lvl]) None w_facts0.
Definition w_entry (c lvl : sv) : sstate := with_mem (w_entry_raw c lvl) (map snd (drv_relayout B (ss_mem (w_entry_raw c lvl)))).
Definition vn_first : sstate := w_entry (SLit 0) (SOff 43 0).

Section r. Context {fx : FPState}.
Fixpoint run_v (fuel : nat) (stops : list Z) (ss : sstate) : sstate * run_status :=
match fuel with
| O => (ss, RS_running)
| S f => if existsb (Z.eqb (ss_pc ss)) stops then (ss, RS_running) else
  match sym_stepY vsegs vtbl ss with
  | SRun ss' => run_v f stops ss'
  | SEcall ss' => (ss', RS_ecall)
  | SStop why => (ss, RS_stopped why)
  end
end.
End r.

(* stub helpers (computation only) *)
Definition base_of (v : sv) : option nat :=
  match v with
  | SOff kb _ => Some kb
  | SAlu ALU_ADD (SOff kb _) _ => Some kb
  | SAlu ALU_ADD _ (SOff kb _) => Some kb
  | _ => None
  end.
Definition clear_block (kb : nat) (m : smem) : smem :=
  map (fun r => if obase_eqb (r_base r) (Some kb) then YP09.mkRegion (r_base r) (r_lo r) (r_hi r) (r_wlo r) (r_whi r) [] else r) m.
Definition has_block (kb : nat) (m : smem) : bool := existsb (fun r => obase_eqb (r_base r) (Some kb)) m.
Definition is_soff (v : sv) : bool := match v with SOff _ _ => true | _ => false end.
Definition with_regs_a0 (ss : sstate) (v : sv) : sstate :=
  mkSST (ss_pc ss) (sr_set (ss_regs ss) 10 v) (ss_fregs ss) (ss_mem ss) (ss_resv ss) (ss_facts ss).

Inductive ev :=
| EPm (n : Z) | EFree (kb : nat) | EFreeNull | ERnLit (n : Z) | ERnSym (n : sv) (kb : nat)
| ECpy (dst : sv) (n : sv) | ESet (dst : sv) (n : sv) | EBr (pc : Z) (c : acond).
Inductive gres := GOk (leaves : list (nat * list (nat * Z) * list ev * sstate)) | GFail (code : nat) (pc : Z) (evs : list ev) (ss : sstate).

Section g. Context {fx : FPState}.
Definition step1 (ss : sstate) : option sstate := match sym_stepY vsegs vtbl ss with SRun s' => Some s' | _ => None end.
Variable stops : list Z.
Variable leaf_t : sstate -> bool.
Definition gstops : list Z := stops ++ [REA_PC; MEMCPY_PC; MEMSET_PC].
Fixpoint genV (fuel : nat) (ss0 : sstate) (k : nat) (gb : list (nat * Z)) (evs : list ev) : gres :=
  let ss := coalesce_ss ss0 in
  match fuel with O => GFail 0 (ss_pc ss) evs ss | S f =>
  let '(s1, st) := run_v FUEL gstops ss in
  if negb (wr_checkb (ss_facts ss) DKEEP gb (ss_mem ss)) then GFail 1 (ss_pc ss) evs ss else
  match st with
  | RS_stopped (SR_branch bc a b) =>
    let c1 := mkAC bc a b in let c0 := mkAC (neg_bc bc) a b in
    match genV f (add_cond s1 c1) k gb (EBr (ss_pc s1) c1 :: evs) with
    | GOk l1 => match genV f (add_cond s1 c0) k gb (EBr (ss_pc s1) c0 :: evs) with GOk l2 => GOk (l1 ++ l2) | x => x end
    | x => x end
  | RS_running =>
    let pc := ss_pc s1 in
    if pc =? PM_ENTRY then
      match pm_hints s1 k with
      | Some pi => if negb (pm_check s1 pi k gb && (pi_n pi <=? RES_N)) then GFail 3 pc evs s1 else
        genV f (pm_some_state s1 pi k) (k + KSTEP) (((k + 17)%nat, pi_n pi) :: gb) (EPm (pi_n pi) :: evs)
      | None => GFail 4 pc evs s1 end
    else if pc =? FREE_PC then
      if fnull_check s1 then genV f (fnull_state s1) k gb (EFreeNull :: evs) else
      match free_hints s1 k with
      | Some fi => if negb (free_check s1 fi k gb) then GFail 5 pc evs s1 else
        genV f (free_state s1 fi k) (k + KSTEP) (drop_gb (fi_kb fi) gb) (EFree (fi_kb fi) :: evs)
      | None => GFail 6 pc evs s1 end
    else if pc =? REA_PC then
      match rn_hints s1 k with
      | Some ri => if negb (rn_check s1 ri k gb) then GFail 10 pc evs s1 else
        genV f (rn_state s1 ri k) (k + KSTEP) (((k + 4)%nat, ri_n ri) :: gb) (ERnLit (ri_n ri) :: evs)
      | None =>
        (* stub: realloc(NULL, n), n symbolic: a 64-byte block with no chunks *)
        match lit_of (sr_get (ss_regs s1) 1), fold_bytes (ss_facts s1) (sr_get (ss_regs s1) 10) with
        | Some ra, SLit 0 =>
          let kb := (k + 4)%nat in
          let s2 := add_atom (post_stateF s1 ra k (wblock_region kb 64 [] :: ss_mem s1)) kb blk_fact in
          genV f (with_regs_a0 s2 (SOff kb 0)) (k + KSTEP) ((kb, 64) :: gb) (ERnSym (sr_get (ss_regs s1) 11) kb :: evs)
        | _, _ => GFail 11 pc evs s1
        end
      end
    else if pc =? MEMCPY_PC then
      let a0 := sr_get (ss_regs s1) 10 in let a2 := sr_get (ss_regs s1) 12 in
      match lit_of a2 with
      | Some _ => match step1 s1 with Some s2 => genV f s2 k gb evs | None => GFail 16 pc evs s1 end   (* inline *)
      | None =>
        match lit_of (sr_get (ss_regs s1) 1), a0 with
        | Some ra, SOff kb 0 =>
          if has_block kb (ss_mem s1) then
            genV f (with_regs_a0 (post_stateF s1 ra k (clear_block kb (ss_mem s1))) a0) (k + KSTEP) gb (ECpy a0 a2 :: evs)
          else GFail 12 pc evs s1
        | _, _ => GFail 13 pc evs s1
        end
      end
    else if pc =? MEMSET_PC then
      let a0 := sr_get (ss_regs s1) 10 in let a2 := sr_get (ss_regs s1) 12 in
      if is_soff a0 then match step1 s1 with Some s2 => genV f s2 k gb evs | None => GFail 17 pc evs s1 end else
      match lit_of (sr_get (ss_regs s1) 1), base_of a0 with
      | Some ra, Some kb =>
        if has_block kb (ss_mem s1) then
          genV f (with_regs_a0 (post_stateF s1 ra k (clear_block kb (ss_mem s1))) a0) (k + KSTEP) gb (ESet a0 a2 :: evs)
        else GFail 14 pc evs s1
      | _, _ => GFail 15 pc evs s1
      end
    else if leaf_t s1 then GOk [(k, gb, rev evs, s1)] else GFail 7 pc evs s1
  | RS_ecall => GFail 8 (ss_pc s1) evs s1
  | RS_stopped _ => GFail 9 (ss_pc s1) evs s1
  end end.
End g.

End NativeWorldImage.
