(** * MgH.MgDrvTarget — minigzip's adapter target_run (       , 2026-11-03): the twin of GzD/DrvTargetGz
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    (              , 2026-10-20; moved to minigzip's image from k1r by        's           ), against
                's MgP/MgProg model ([run_mg] = [target_run_mg] over [mg_fuzz_one]) and MgFuzzOk's harness contract.

    [rtarget_run_mg_proof : ... -> rtarget_run_mg_stmt (gr_opsMg vsnprintf) gfuel gm_strerrorW MG_STACK], with
    [fuzz_one_mg_ok] for the harness call.  What differs from gzio's proof:
    - the call is [fuzz_one_mg_stmt]: [genvW] (genv at [gclean], plus the locale cell), the stack room [top_room],
      [ofl_cells m 0], [stderr_wfileE], [tid_cell], [top_data] and [gclientW] for the payload;
    - its return is [top_post]: [gframeW] with the client footprint [FC_X0] (stderr's FILE, the open-file list
      head, errno), any owned list [O'] after (its blocks join the leak list, as P/Drv_target's scripted loop did),
      the list empty again and stderr as [stderr_wfileE];
    - [mg_fuzz_one] returns 0 on every path ([rets_mg_fuzz_one]).
    The text below, from here to the end of this comment, is DrvTargetGz's:
    - the prologue, the atexit registration and the payload copy's branch are P/Drv_target's [tr_pre] /
      [tr_mid], used as they are; the malloc / free of the copy are the kit's contracts, lifted
      ([GzSt.implM_lift_keep]), the copy's address answering [g_malloc]'s pick ([implM_pick_z]);
    - each call of [LLVMFuzzerTestOneInput] is the harness's contract [fuzz_one_gz_stmt]: the driver's resources
      are [genv] at the caller [mkGCl (blocks) B], and the bytes [gframe] keeps are the driver's statics, its
      frame and its blocks; RELRO is untouched on both sides ([relro_clean]);
    - fuzz_one's result is 0 or -1 ([rets_fuzz_one]), so the line is "0\n" or "-1\n" (P/F_vfprintf_stdout's
      [emit_printf_proof], GzD/EmitM1) and the bad-return flag stays clear. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge SysStep ITree Nodes Decode Arr FP MonadX.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocTree.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim STree Malloc Monad Stdio ZApi ZHarness ZInst ZTarget ZApiL ZHarnessL ZApiC ZHarnessC ZInstC ZTargetC Target Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Z_drep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Printf_stdio_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Driver_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Drv_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Exit_cb.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Zc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_memcpy.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Drv_facts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Drv_target.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzD Require Import EmitM1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fdopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fwrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fclose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fread.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Ferror.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Fopen.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Perror.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgS Require Import Unlink.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_snprintf_sn.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgCallees2.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzc.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgGzu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgTop.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgFuzzOk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require Import MgDrvDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgUPrem.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Notation wz := MallocRep.wz.
Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Ltac hba :=
  lazymatch goal with
  | |- rw_cells _ _ ?A _ => match goal with H : rw_cells _ _ A _ |- _ => exact H end
  | |- stk _ _ _ _ => match goal with H : stk _ _ _ _ |- _ => exact H end
  | |- mem_inv _ _ => match goal with H : mem_inv _ _ |- _ => exact H end
  end.

Ltac errlit H TP := rewrite TP in H; cbv delta [MallocRep.wz] in H; rewrite (unsigned_lit MgU.MallocP.RMallocRep.RATP) in H by (unfold MgU.MallocP.RMallocRep.RATP; lia); unfold MgU.MallocP.RMallocRep.RATP in H; cbn [Z.add] in H.
Ltac errgoal TP := rewrite TP; cbv delta [MallocRep.wz]; rewrite (unsigned_lit MgU.MallocP.RMallocRep.RATP) by (unfold MgU.MallocP.RMallocRep.RATP; lia); unfold MgU.MallocP.RMallocRep.RATP; cbn [Z.add].

Ltac fix_sb :=
  try (lazymatch goal with
       | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) =>
           change (le1 (Z_to_bv 64 z)) with [Z_to_bv 8 z]; mem_after_store
       end).

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzZrdU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require GzStackTableMU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac std_lia__ := lia.
Local Ltac lia := first [std_lia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_lia__].
Local Ltac std_nia__ := nia.
Local Ltac nia := first [std_nia__ | try (pose proof alloc_ceiling_range as CEIL_RANGE__); std_nia__].

(* ------------------------------------------------------------------------- *)
(* A model's results                                                         *)
(* ------------------------------------------------------------------------- *)

(** Every result [c] can give satisfies [P]. *)
Definition rets {St A} (P : A -> Prop) (c : @M St A) : Prop := forall s, tall (fun p => P (fst p)) (c s).

Lemma tall_true : forall {R} (t : itree node (exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH|k IH]; cbn; auto. Qed.

Lemma rets_bind : forall {St A B} (P : B -> Prop) (m : @M St A) (k : A -> @M St B),
  (forall a, rets P (k a)) -> rets P (mbind m k).
Proof.
  intros St A B P m k H s. unfold mbind. eapply tall_ebind; [apply tall_true|]. intros [a s'] _. apply H.
Qed.

Lemma rets_ret : forall {St A} (P : A -> Prop) (a : A), P a -> rets (St := St) P (mret a).
Proof. intros St A P a H s. exact H. Qed.

Lemma implM_rets : forall {St A} (c : @M St A) s (P : A -> Prop) Q ms,
  implM usegs c s Q ms -> rets P c -> implM usegs c s (fun r s' ms' => Q r s' ms' /\ P r) ms.
Proof.
  intros St A c s P Q ms H R. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact H| apply R]|]. cbn. intros [a s'] ms' [HQ HP]. split; assumption.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** The harness's stack budget below target_run's frame: MgFuzzOk's call needs 16464 (LLVMFuzzerTestOneInput's
    frame) + 59824 ([top_room]'s deepest callee: 1072 + 49216 + 9536, gzread's 1.4 budget at MU's table; 1.3.1:
    59776, ZzStk 19:1xZ); 128 KiB covers it and the
    scripted driver's [RTARGET_RUN_STACK]. *)
Definition MG_STACK : Z := 131072.

Section Mg.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
(** U6: the group (B) callee contracts at MU (MgU/MgH/MgUPrem), for MgFuzzOk's harness call. *)
Variable UP : MgU.MgH.MgUPrem.u6_prem CE__ RN__.

Local Notation gops := (gr_opsMg vsnprintf).

Lemma rets_munr : forall {St A} (P : A -> Prop), rets (St := St) P munr.
Proof. intros St A P s. unfold munr. cbn. trivial. Qed.

(** mg_fuzz_one's result: 0 on every path. *)
Lemma rets_mg_fuzz_one : forall d, rets (fun r => r = 0 \/ r = -1) (mg_fuzz_one gops gfuel gm_strerrorW d).
Proof.
  intros d. unfold mg_fuzz_one.
  repeat first
    [ apply rets_ret; left; reflexivity
    | apply rets_munr
    | lazymatch goal with |- rets _ (let _ := _ in _) => cbv zeta end
    | apply rets_bind; intros ?
    | lazymatch goal with |- rets _ (if ?b then _ else _) => destruct b end
    | lazymatch goal with |- rets _ (match ?x with _ => _ end) => destruct x end ].
Qed.

(* ------------------------------------------------------------------------- *)
(* What the harness's frame keeps of the driver                              *)
(* ------------------------------------------------------------------------- *)

(** The driver's bytes a harness call keeps: its frame and above, its blocks, its statics (the writable window
    but mallocng's and libc's cells, of which RELRO is untouched on both sides), outside the client footprint. *)
Definition hkept (LBc : list block) (spz a : Z) : Prop :=
  spz <= a \/ in_block LBc a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ ralloc_static a).

Lemma harness_agreeW : forall c s s' m m' sp O tp lo O' tp' lo',
  gframeW c s s' m m' sp FC_X0 -> genvW c s m O sp tp lo -> genvW c s' m' O' sp tp' lo' ->
  agree_on (fun a => hkept (cl_LB c) (bv_unsigned sp) a /\ outside FC_X0 a) m m'.
Proof.
  intros c s s' m m' sp O tp lo O' tp' lo' [(F & _) _] [(_ & RC & _) _] [(_ & RC' & _) _] a Ha [Hk Ho].
  destruct (Z_lt_le_dec a RELRO_LO) as [L1|L1]; [| destruct (Z_lt_le_dec a RELRO_HI) as [L2|L2]].
  1, 3: apply F; [exact Ha| | exact Ho];
        destruct Hk as [Hk|[Hk|[Hw Hr]]]; [left; exact Hk| right; left; exact Hk| right; right];
        unfold gstatic, ralloc_static in *; unfold RELRO_LO, RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX,
          MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in *; lia.
  assert (E1 : m (wa a) = None) by (apply RC; rewrite wa_unsigned by lia; lia).
  assert (E2 : m' (wa a) = None) by (apply RC'; rewrite wa_unsigned by lia; lia).
  split; [congruence|]. unfold wview. rewrite E1, E2. exact (fun H => H).
Qed.

(** RELRO is [zl_statics]' first two ranges. *)
Lemma relro_of_zl : forall m, zl_statics m -> relro_clean m.
Proof.
  intros m (N1 & N2 & _) a Ha. unfold RELRO_LO, RELRO_HI in Ha.
  destruct (Z_lt_le_dec (bv_unsigned a) ZL_GOT_LO) as [L|L];
    [apply N1; unfold ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO in *; lia| apply N2; unfold ZL_GOT_LO, ZL_GOT_HI in *; lia].
Qed.

(** The adapter's two lines. *)
Lemma emit_model_0 : emit_model_mg (dec_line 0) = stdout_vprintf ps_so set_so_ps pieces_emit_0.
Proof.
  unfold emit_model_mg. replace (dec_line 0) with [48; 10] by (vm_compute; reflexivity).
  destruct (list_eq_dec Z.eq_dec [48; 10] [48; 10]) as [_|H]; [reflexivity| exfalso; apply H; reflexivity].
Qed.

Lemma emit_model_m1 : emit_model_mg (dec_line (-1)) = stdout_vprintf ps_so set_so_ps pieces_emit_m1.
Proof.
  unfold emit_model_mg. replace (dec_line (-1)) with [45; 49; 10] by (vm_compute; reflexivity).
  destruct (list_eq_dec Z.eq_dec [45; 49; 10] [48; 10]) as [H|_]; [discriminate H|].
  destruct (list_eq_dec Z.eq_dec [45; 49; 10] [45; 49; 10]) as [_|H]; [reflexivity| exfalso; apply H; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* What minigzip's harness needs beyond gzio's                               *)
(* ------------------------------------------------------------------------- *)

(** stderr as perror needs it, the open-file list empty, the main thread's tid cell, the locale pointer. *)
Definition extras (m : mem) : Prop := stderr_wfileE m /\ ofl_cells m 0 /\ tid_cell m /\ loc_cell m.

Definition extra_addr (a : Z) : Prop :=
  stderr_addr a \/ (OFL_LOCK <= a < OFL_LOCK + 4) \/ (OFL_HEAD <= a < OFL_HEAD + 8)
  \/ (RATP - 168 <= a < RATP - 164) \/ (LOCALE_CELL <= a < LOCALE_CELL + 8).

Lemma extra_addr_range : forall a, extra_addr a ->
  (symaddr Symbols.Ubsan.s___stderr_FILE) <= a < (symaddr Symbols.Ubsan.s___stderr_used) \/ (symaddr Symbols.Ubsan.s_ofl_lock) <= a < (symaddr (Symbols.Ubsan.Sec.s_bss + 0x30818)%Z) \/ (symaddr (Symbols.Ubsan.s_builtin_tls + 0x20)%Z) <= a < (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) \/ (symaddr (Symbols.Ubsan.s_builtin_tls + 0x98)%Z) <= a < (symaddr (Symbols.Ubsan.s_builtin_tls + 0xa0)%Z).
Proof.
  intros a H. unfold extra_addr, stderr_addr, OFL_LOCK, OFL_HEAD, LOCALE_CELL, RATP in H.
  unfold MgU.MallocP.RMallocRep.RATP in H. lia.
Qed.

Lemma extras_agree : forall P m m', agree_on P m m' -> (forall a, extra_addr a -> P a) -> extras m -> extras m'.
Proof.
  intros P m m' AG HP (SE & (OL & OH) & (tid & TC & TR) & LC).
  split; [| split; [split| split]].
  - destruct SE as (flags & mode & W & tail & F1 & F2 & F3). exists flags, mode, W, tail.
    split; [| split; [exact F2| exact F3]].
    eapply rw_cells_agree; [exact AG| exact F1|]. intros a Ha. apply HP. left. unfold stderr_addr.
    unfold file_cells in Ha. cbn in Ha. lia.
  - eapply rw_cells_agree; [exact AG| exact OL|]. intros a Ha. apply HP. right; left. cbn in Ha. lia.
  - eapply rw_cells_agree; [exact AG| exact OH|]. intros a Ha. apply HP. right; right; left. cbn in Ha. lia.
  - exists tid. split; [| exact TR]. eapply rw_cells_agree; [exact AG| exact TC|]. intros a Ha. apply HP.
    right; right; right; left. cbn in Ha. lia.
  - unfold loc_cell in *. eapply rw_cells_agree; [exact AG| exact LC|]. intros a Ha. apply HP.
    right; right; right; right. cbn in Ha. lia.
Qed.

(** The extras' bytes are statics: in the writable window, apart from mallocng's and libc's cells. *)
Lemma extra_static : forall a, extra_addr a -> (symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ ralloc_static a.
Proof.
  intros a H. apply extra_addr_range in H. split; [lia|].
  unfold ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD,
    MgU.MallocP.RMallocRep.RGOT_SSP. lia.
Qed.

(** The harness call's stack room, at its stacks. *)
Lemma top_room_mg : forall lo sp2, lo <= sp2 - 59824 ->
  top_room FPRINTF_DEPTH FREAD_STACK FERROR_STACK FCLOSE_STACK SNP_DEPTH 0 FOPEN_STACK PERROR_DEPTH UNLINK_STACK 0
    lo sp2.
Proof.
  intros lo sp2 H.
  (* zlib 1.4 (      , 2026-11-12; MU:       ): the gz budgets are read off MU's stack table by computation (1.3.1
     named them: gzopen 8256, gz_write 8672, gzclose 8640; 1.4's frames differ), and the deepest callee is gzread's
     9536 under gz_uncompress (59824 for 59776) *)
  assert (C : FPRINTF_DEPTH = 5632 /\ FREAD_STACK = 160 /\ FERROR_STACK = 32 /\ FCLOSE_STACK = 8240
              /\ SNP_DEPTH = 5936 /\ FOPEN_STACK = 8288 /\ PERROR_DEPTH = 304 /\ UNLINK_STACK = 80
              /\ FWRITE_STACK = 176) by (vm_compute; repeat split; reflexivity).
  unfold top_room, fc_room, fu_room, gzc_room, gzu_room.
  remember (gr_csMg CStrlen) as v1 eqn:E1. vm_compute in E1.
  remember (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzopen) as v2 eqn:E2. vm_compute in E2.
  remember (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGz_write) as v3 eqn:E3. vm_compute in E3.
  remember (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzerror) as v4 eqn:E4. vm_compute in E4.
  remember (MgU.GzH.GzStackTableMU.gzio_stack_of_mu FGzclose) as v5 eqn:E5. vm_compute in E5.
  subst v1 v2 v3 v4 v5.
  destruct C as (-> & -> & -> & -> & -> & -> & -> & -> & ->).
  repeat split; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* target_run                                                                *)
(* ------------------------------------------------------------------------- *)

Section TR.
  Variables (ra sp gp tp : word) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word).
  Variables (st0 : GSt) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (B lo : Z).
  Notation usp := (bv_unsigned sp).
  Hypothesis INB : In (p, A, cap) LB.
  Hypothesis CR : Forall (fun c => 0 <= c < 256) content.
  Hypothesis LEN1 : zlength content <= cap.
  Hypothesis CAP : cap <= 2^26.
  Hypothesis L0 : 0 <= L.
  Hypothesis L6 : 6 + L <= zlength content.
  Hypothesis SPB : usp <= B.
  Hypothesis B62 : B < 2^62.
  Hypothesis LOC : alloc_ceiling <= lo.
  Hypothesis LOG : GLOBALS_TOP <= lo.
  Hypothesis LOSPG : lo <= usp - RTARGET_RUN_STACK_MG MG_STACK.
  Hypothesis TP : tp = wz RATP.
  Hypothesis SP16 : usp mod 16 = 0.
  Hypothesis SP47 : usp <= 2 ^ 47.

  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis FREE0 : rfree_null_stmt.
  Hypothesis FUZZ : fuzz_one_mg_stmt vsnprintf gfuel.
  Hypothesis EMIT : @emit_printf_stmt PState ps_so set_so_ps.
  Hypothesis EMIT_M1 : @emit_printf_m1_stmt PState ps_so set_so_ps.
  Hypothesis FWXO : fwritex_stdout_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.

  Variable m0 : mem.

  Lemma LOSP : lo <= usp - RTARGET_RUN_STACK.
  Proof. unfold RTARGET_RUN_STACK_MG, MG_STACK in LOSPG. unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK. lia. Qed.

  Local Notation plen := (MgU.P.Drv_target.plen L content).
  Local Notation PAY := (MgU.P.Drv_target.PAY A L).
  Local Notation payload := (MgU.P.Drv_target.payload L content).
  Local Notation cfg := (MgU.P.Drv_target.cfg L content).
  Local Notation calls := (MgU.P.Drv_target.calls L content).
  Local Notation FRAME := (MgU.P.Drv_target.FRAME ra sp S0 S1 S2 S3 S4 S5 S6 S7).
  Local Notation POST := (rtarget_run_mg_post ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 st0 LB B lo m0).

  Lemma facts : 0 <= plen /\ plen + 6 <= 2^26 /\ zlength payload = plen /\ 0 <= cfg < 256 /\ 1 <= calls <= 4.
  Proof. exact (MgU.P.Drv_target.facts sp cap L content CR LEN1 CAP L0 L6). Qed.

  (** The driver's preserved bytes: P/Driver_iface's [DRVW] window and the open-file list head left out. *)
  Definition PRESM (m : mem) : Prop := lx_pres LB usp (DRVW ++ OFL_IV) m0 m.

  (** P/Drv_target's [TENV] with [PRESM] for [rdrv_pres], [stderr_wfileE] for [stderr_wfile0], and the extras. *)
  Definition TENVM (LK X : list block) (D : Z) (st : PState) (m : mem) : Prop :=
    RHEAP st (X ++ LK ++ LB) m /\ lx_statics m /\ zl_statics m /\ extras m
    /\ rauxv_ok m B /\ stk usegs m lo (usp + -80) /\ (exists errv : word, rw_cells usegs m (errno_addr tp) [C4 errv])
    /\ mem_inv usegs m /\ stdout_file m (ps_so st) /\ adp_cells ATX1 m
    /\ (exists j0, FRAME m j0) /\ PRESM m /\ payload_ok m (X ++ LK ++ LB) D payload.

  (** A byte the driver keeps is outside the client footprint unless it is the list head. *)
  Lemma kept_outside : forall (st : PState) (LBx : list block) (m : mem) a, RHEAP st (LBx ++ LB) m ->
    lx_client LB usp (DRVW ++ OFL_IV) a -> outside FC_X0 a.
  Proof.
    intros st LBx m a HP [HX Hc]. unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV. cbn [app outside fst snd].
    unfold DRVW, OFL_IV, LXW_ZH, LXW_STDERR, ZH_STATICS, LX_STDERR_FILE, RINIT_FLAG, RATX_FIN in HX.
    cbn [app rin_ivs fst snd] in HX.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof LOSP as LOSP'. unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP', LOG.
    destruct Hc as [Hc|[(b & Hb & Hr)|[Hw Hs]]].
    - unfold OFL_HEAD, MgU.MallocP.RMallocRep.RERRNO. lia.
    - assert (Hb' : In b (LBx ++ LB)) by (apply in_or_app; right; exact Hb).
      pose proof (HBR _ _ _ _ HP Hb') as (R1 & R2 & R3 & R4 & R5). unfold OFL_HEAD, MgU.MallocP.RMallocRep.RERRNO.
      unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__).
      lia.
    - unfold ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD,
        MgU.MallocP.RMallocRep.RGOT_SSP in Hs.
      unfold OFL_HEAD, MgU.MallocP.RMallocRep.RERRNO in *. lia.
  Qed.

  (** The payload copy, as the model holds it: none for an empty payload, else the block at [D]. *)
  Definition OWNEDG (X : list block) (D owned : Z) (o : option gptr) : Prop :=
    match o with
    | None => X = [] /\ owned = 0 /\ D = REMPTY
    | Some (pb, a) => X = [(pb, D, plen)] /\ owned = D /\ a = D
    end.

  Lemma tr_tail_mg : forall LK X D owned o (st : GSt) (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s3v s5v s7v : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    TENVM LK X D (gs_p st) m -> OWNEDG X D owned o -> frm0 fc ->
    implM usegs (mbind (g_free o) (fun _ => mret (if false then 78 else 0))) st POST
      (MS (mkR x1 (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz D) a0 a1 a2 a3 a4 a5 a6 a7
               (wz owned) s3v (wz RINIT_FLAG) s5v (wz 0) s7v S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s_target_run + 0xf0)%Z)) fc None m (seg_rom usegs)).
  Proof.
    intros until m. intros TE OW FRM. pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof facts as (F1 & F2 & F3 & F4 & F5). pose proof LOSP as LOSP'.
    destruct TE as (HP & LXS & ZLS & EX & AUX & ST & [errv ERR] & MI & SOF & ADP & [j0 FR] & PRES & POK).
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in *.
    unfold MgU.P.Drv_target.FRAME, RINIT_FLAG in *. cbv beta delta [MallocRep.wz] in *.
    destruct o as [[pb a]|]; cbn [OWNEDG] in OW; [destruct OW as (-> & -> & ->)| destruct OW as (-> & -> & _)]; cbn [g_free].
    -
      unfold implM. iprefix. do 2 zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm st POST msx) end.
      eapply implM_bind.
      { apply implM_lift_keep. unfold RFREE_SYM in FREE.
        eapply (FREE _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m (gs_p st) ([(pb, D, plen)] ++ LK ++ LB) pb D plen lo B errv);
          [exact HP| left; reflexivity| exact AUX| rewrite unsigned_lit by lia; lia
          | rewrite unsigned_lit by lia; exact ST| exact LOC| rewrite unsigned_lit by lia; unfold RFREE_STACK; lia
          | exact ERR| exact MI| exact TP| reflexivity]. }
      cbv beta. intros [] st' ms' [PO _].
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & EFA & ESO & HP2).
      rewrite !unsigned_lit in ST2 by lia. rewrite !unsigned_lit in HPR by lia.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z)) by (symmetry; rpc).
      rewrite (lb_remove_head pb D plen (LK ++ LB) (HND _ _ _ HP)) in HPR, HP2.
      pose proof (agree_of_heap_pres _ _ _ _ HPR) as AG.
      assert (FR2 : rw_cells usegs m2 (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]).
      { eapply rw_cells_agree; [exact AG| exact FR| intros x Hx; left; cbn in Hx; lia]. }
      assert (EX2 : extras m2) by (eapply extras_agree; [exact AG| | exact EX]; intros x Hx; right; left; exact (extra_static x Hx)).
      apply implM_ret. zstep. zstep. zstep. do 9 zstep. zstep. zstep.
      release_frame FR2 ST2 (bv_unsigned sp).
      apply evt_done. unfold rtarget_run_mg_post, RINIT_FLAG. cbn [Z.eqb Z.ltb Z.b2z].
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m2, errv.
      split; [reflexivity|]. split; [lia|]. split; [exact MI2|]. split; [exact FRM|]. split; [exact ST2|].
      split; [exact ERR2|]. split; [exact AUX2|]. split; [exists LK; exact HP2|].
      split; [eapply lx_statics_agree; [exact AG| | exact LXS]; intros x Hx; right; left; unfold lxs_addr, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP, LX_GOT_STDERR, LX_STDERR_PTR in *; lia|].
      split; [eapply zl_statics_agree; [exact AG| | exact ZLS]; intros x Hx; right; left; unfold zls_addr, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *; lia|].
      split; [exact (stderr_wfileE_wfile _ (proj1 EX2))|].
      split; [exact (RHEAP_ssp _ _ _ HP2)|].
      split; [rewrite ESO; eapply stdout_file_agree; [exact AG| | exact SOF]; intros x Hx; right; left; unfold stdout_addr, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in *; lia|].
      split; [eapply adp_cells_agree; [exact AG| | exact ADP]; intros x Hx; right; left; unfold drv_addr, RINIT_FLAG, RATX_FIN, ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP in *; lia|].
      split; [| exact (proj1 (proj2 EX2))].
      eapply lx_pres_trans; [exact PRES|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR| lia| intros bk Hbk; apply in_or_app; right; exact Hbk].
    -
      apply implM_retb. apply implM_ret. do 2 zstep.
      eapply evt_cut; [apply FREE0; reflexivity|]. cbv beta. intros ms1 ->.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xf8)%Z)) by (symmetry; rpc).
      zstep. zstep. zstep. do 9 zstep. zstep. zstep.
      release_frame FR ST (bv_unsigned sp).
      apply evt_done. unfold rtarget_run_mg_post, RINIT_FLAG. cbn [Z.eqb Z.ltb Z.b2z app] in HP |- *.
      exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m, errv.
      split; [reflexivity|]. split; [lia|]. split; [exact MI|]. split; [exact FRM|]. split; [exact ST|].
      split; [exact ERR|]. split; [exact AUX|]. split; [exists LK; exact HP|].
      split; [exact LXS|]. split; [exact ZLS|]. split; [exact (stderr_wfileE_wfile _ (proj1 EX))|]. split; [exact (RHEAP_ssp _ _ _ HP)|].
      split; [exact SOF|]. split; [exact ADP|]. split; [exact PRES| exact (proj1 (proj2 EX))].
  Qed.

  (** The harness call's payload: the driver's own memory, below [lo], away from the locale cell and the client
    footprint ([gclientW], [top_data]). *)
  Lemma payload_callW : forall LK X D owned o (st : GSt) m spw,
    OWNEDG X D owned o -> payload_ok m (X ++ LK ++ LB) D payload ->
    genvW (mkGCl (X ++ LK ++ LB) B) st m [] spw tp lo -> bv_unsigned spw <= usp ->
    gclientW (mkGCl (X ++ LK ++ LB) B) st spw D (zlen payload) /\ D + zlen payload <= lo
    /\ top_data (mkGCl (X ++ LK ++ LB) B) (bv_unsigned spw) lo D payload.
  Proof.
    intros LK X D owned o st m spw OW (PB & PF & PD & PD2 & PD3 & PIN) [E _] SPW.
    pose proof facts as (_ & _ & F3 & _).
    change (zlen payload) with (zlength payload).
    assert (BLK : forall b, In b (X ++ LK ++ LB) -> blk_addr b <= D -> D + zlength payload <= blk_addr b + blk_size b ->
              gclientW (mkGCl (X ++ LK ++ LB) B) st spw D (zlength payload) /\ D + zlength payload <= lo
              /\ top_data (mkGCl (X ++ LK ++ LB) B) (bv_unsigned spw) lo D payload).
    { intros b Hb Hr1 Hr2.
      pose proof (genv_block _ _ _ _ _ _ _ b E ltac:(cbn [oblocks map app cl_LB]; exact Hb)) as (K0 & K1 & K & K4).
      unfold top_data. change (zlen payload) with (zlength payload).
      split; [split; [right; left; exists b; split; [exact Hb| lia]| unfold loc_away, LOCALE_CELL, RATP, MgU.MallocP.RMallocRep.RATP; lia]|].
      split; [lia|].
      split; [lia|]. split; [lia|]. intros a Ha.
      split; [right; left; exists b; split; [exact Hb| lia]|].
      split; [unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV, OFL_HEAD, MgU.MallocP.RMallocRep.RERRNO; cbn [app outside fst snd]; lia| lia]. }
    destruct o as [[pb a]|]; cbn [OWNEDG] in OW.
    - destruct OW as (-> & -> & ->). apply (BLK (pb, D, plen)); [left; reflexivity| cbn; lia| cbn; lia].
    - destruct OW as (-> & -> & ->). cbn [app] in *.
      destruct PIN as [EP | (b & Hb & Hr1 & Hr2)].
      + rewrite EP. unfold top_data. change (zlength (@nil Z)) with 0. change (zlen (@nil Z)) with 0. unfold REMPTY, LX_EMPTY.
        split; [split; [right; right; unfold gstatic; unfold RELRO_LO, RELRO_HI, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX,
                MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP; lia| unfold loc_away, LOCALE_CELL, RATP, MgU.MallocP.RMallocRep.RATP; lia]|].
        split; [unfold GLOBALS_TOP in LOG; lia|].
        split; [lia|]. split; [lia|]. intros a Ha. cbn in Ha. lia.
      + exact (BLK b Hb Hr1 Hr2).
  Qed.

  (** A kept byte of the driver's: its frame and above, its blocks, its statics; outside the client footprint. *)
  Ltac hk := first [ left; lia
                   | right; left; eexists; split; [apply in_or_app; right; apply in_or_app; right; eassumption| lia]
                   | right; right; unfold ralloc_static; unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO,
                       MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP; lia ].
  Ltac hko := split; [hk| unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV, OFL_HEAD, MgU.MallocP.RMallocRep.RERRNO;
                          cbn [app outside fst snd]; lia].

  Lemma lx_pres_refl : forall LBx SP X m, lx_pres LBx SP X m m.
  Proof. intros LBx SP X m a _ _. split; [reflexivity| exact (fun H => H)]. Qed.

  Lemma tr_loop_mg : forall (k : nat) LK X D owned o (st : GSt)
      (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 s3v : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    (1 <= k)%nat -> Z.of_nat k <= 4 ->
    TENVM LK X D (gs_p st) m -> OWNEDG X D owned o -> frm0 fc -> xcb_cells m ->
    implM usegs (mbind (run_calls_mg gops gfuel gm_strerrorW emit_out_mg payload k false)
                       (fun bad => mbind (g_free o) (fun _ => mret (if bad then 78 else 0)))) st POST
      (MS (mkR x1 (wz (usp + -80)) gp tp t0 t1 t2 (wz plen) (wz D) a0 a1 a2 a3 a4 a5 a6 a7
               (wz owned) s3v (wz RINIT_FLAG) (wz (Z.of_nat k)) (wz 0) (wz (-2)) S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s_target_run + 0xb8)%Z)) fc None m (seg_rom usegs)).
  Proof.
    induction k as [|k IH]; intros until m; intros K1 K4 TE OW FRM XC; [lia|].
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof facts as (F1 & F2 & F3 & F4 & F5). pose proof LOSP as LOSP'.
    pose proof TE as TE0. destruct TE as (HP & LXS & ZLS & EX & AUX & ST & [errv ERR] & MI & SOF & ADP & [j0 FR] & PRES & POK).
    destruct ADP as (AL & ACB & AFIN & ALCK & AHD & AA0). cbn [atx_n atx_head atx_f0 atx_a0] in AL, ALCK, AHD, AA0.
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP', LOG.
    unfold RTARGET_RUN_STACK_MG, MG_STACK in LOSPG.
    unfold MgU.P.Drv_target.FRAME, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RATX_BUILTIN, R_CALL, R_AEF_GUARD in FR, AL, ACB, AFIN, ALCK, AHD, AA0 |- *.
    cbv beta delta [MallocRep.wz] in TP |- *.
    cbn [run_calls_mg].
    apply implM_bind_assoc.

    errlit ERR TP.
    unfold implM. iprefix.
    pose proof (munch_refl [((symaddr Symbols.Ubsan.s_oft_in_callback), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10055)%Z))] m) as MUa. pose proof (wmono_refl usegs m) as WMa.
    zstep. zstep; fix_sb.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?ma _) =>
      lazymatch goal with MIa : mem_inv _ ma |- _ =>
        destruct (MgU.P.Drv_target.tenv_incb sp LB L content B lo SPB LOG LOSP HFRAME HBR m LK X D (gs_p st) m ma (Z_to_bv 8 1)
                    MUa WMa MIa HP LXS ZLS (stderr_wfileE_wfile0 _ (proj1 EX)) AUX SOF (lx_pres_refl LB usp DRVW m) POK)
          as (HPa & LXSa & ZLSa & _ & AUXa & SOFa & _ & POKa);
        assert (EXa : extras ma) by (eapply extras_agree; [exact (agree_on_of_munch _ _ _ MUa WMa)| | exact EX];
                                      intros a Ha; apply extra_addr_range in Ha; cbn [outside fst snd]; lia);
        assert (PRESa : PRESM ma) by (eapply lx_pres_trans; [exact PRES|]; eapply MgU.P.Drv_target.lx_pres_of_munch; [exact MUa| exact WMa|];
                                       intros a [HX _]; unfold DRVW, OFL_IV, LXW_ZH, LXW_STDERR, ZH_STATICS, LX_STDERR_FILE, RINIT_FLAG, RATX_FIN, OFL_HEAD in HX;
                                       cbn [app rin_ivs fst snd] in HX; cbn [outside fst snd]; lia)
      end end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?ma _) =>
      assert (XCa : xcb_cells ma) by (eapply xcb_cells_agree; [exact (agree_on_of_munch _ _ _ MUa WMa)| intros a Ha; cbn [outside]; unfold xcb_addr, REXIT_LOCK in Ha; lia| exact XC]) end.
    clear MUa WMa HP LXS ZLS AUX SOF PRES POK EX.
    do 3 zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm st POST msx) end.
    lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?ma _) =>
      assert (ENV0 : genvW (mkGCl (X ++ LK ++ LB) B) st ma [] (wz (usp + -80)) tp lo);
      [ split; [| exact (proj2 (proj2 (proj2 EXa)))];
        unfold genv; cbn [oblocks map app cl_LB cl_B]; change (gs_p (gclean st)) with (gs_p st);
        split; [exact HPa|]; split; [exact (relro_of_zl _ ZLSa)|]; split; [exact AUXa|];
        split; [rewrite unsigned_lit by lia; lia|]; split; [exact B62|];
        split; [rewrite unsigned_lit by lia; hba|]; split; [rewrite unsigned_lit by lia; lia|];
        split; [exact LOC|]; split; [unfold GLOBALS_TOP; lia|];
        split; [exists errv; errgoal TP; hba|]; split; [exact TP| split; [hba| split; [exact (gfd_ok_gclean st)|]]];
        rewrite unsigned_lit by lia; lia
      | pose proof (payload_callW LK X D owned o st ma (wz (usp + -80)) OW POKa ENV0 ltac:(rewrite unsigned_lit by lia; lia))
          as (DCL & DLO & DTD) ]
    end.
    eapply implM_bind.
    { eapply implM_rets; [| apply rets_mg_fuzz_one].
      lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?ma _) =>
      eapply (FUZZ payload D (mkGCl (X ++ LK ++ LB) B) st ma lo);
        [ exact ENV0
        | apply top_room_mg; rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit by lia; replace (usp + -80) with (usp - 80) by lia; rewrite Zminus_mod, SP16; reflexivity
        | exact FRM
        | exact (proj1 (proj2 EXa))
        | exact (proj1 EXa)
        | exact (proj1 (proj2 (proj2 EXa)))
        | exact (proj1 (proj2 POKa))
        | exact DTD
        | exact (proj1 POKa)
        | exact DCL
        | reflexivity
        | change (zlen payload) with (zlength payload); rewrite F3; reflexivity ]
      end. }
    cbv beta. intros rc st1 ms1 [PO RC].
    try match goal with mq : mem |- _ => lazymatch goal with _ : RHEAP (gs_p st) _ mq |- _ => rename mq into ma end end.
    destruct PO as (O' & PO).
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1' & fc1 & m1 & -> & FRM1 & ENV1 & FRAME1 & _ & A0 & OFL1 & SEWE1).
    rewrite unsigned_lit in ENV1, FRAME1 by lia.
    pose proof (harness_agreeW _ _ _ _ _ _ _ _ _ _ _ _ FRAME1 ENV0 ENV1) as AG1.
    rewrite unsigned_lit in AG1 by lia. cbn [cl_LB] in AG1.
    destruct FRAME1 as [(_ & ESO1 & _ & _) _]. change (gs_p (gclean st1)) with (gs_p st1) in ESO1. change (gs_p (gclean st)) with (gs_p st) in ESO1.
    destruct ENV1 as [(HP1 & RC1 & AUX1 & _ & _ & ST1 & _ & _ & _ & (errv1 & ERR1) & _ & MI1 & _ & _) LOC1].
    change (gs_p (gclean st1)) with (gs_p st1) in HP1. rewrite !unsigned_lit in ST1 by lia.
    cbn [oblocks map app cl_LB cl_B] in HP1, AUX1.
    apply (fun H => RHEAP_perm _ _ _ _ H (MgU.P.Drv_target.leak_perm LB (oblocks O') LK X)) in HP1.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xcc)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xcc)%Z)) by (symmetry; rpc).

    assert (FR1 : rw_cells usegs m1 (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]).
    { eapply rw_cells_agree; [exact AG1| hba|]. intros a Ha. cbn in Ha. hko. }
    assert (LXS1 : lx_statics m1).
    { eapply lx_statics_agree; [exact AG1| | exact LXSa]. intros a Ha. unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in Ha. hko. }
    assert (ZLS1 : zl_statics m1).
    { eapply zl_statics_agree; [exact AG1| | exact ZLSa]. intros a Ha.
      unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in Ha. hko. }
    assert (SOF1 : stdout_file m1 (ps_so (gs_p st1))).
    { rewrite ESO1. eapply stdout_file_agree; [exact AG1| | exact SOFa]. intros a Ha. unfold stdout_addr in Ha. hko. }
    Ltac tr_adp AG1 H := eapply rw_cells_agree; [exact AG1| exact H|]; intros a Ha; cbn in Ha; hko.
    assert (AL1 : rw_cells usegs m1 (symaddr Symbols.Ubsan.s_target_run_initialized) [C1 (Z_to_bv 8 1)]) by tr_adp AG1 AL.
    assert (ACB1 : rw_cells usegs m1 (symaddr Symbols.Ubsan.s_oft_in_callback) [C1 (Z_to_bv 8 1)]) by tr_adp AG1 ACB.
    assert (AFIN1 : rw_cells usegs m1 (symaddr Symbols.Ubsan.s_finished_atexit) [C1 (Z_to_bv 8 0)]) by tr_adp AG1 AFIN.
    assert (ALCK1 : rw_cells usegs m1 (symaddr Symbols.Ubsan.s_lock) [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1)]) by tr_adp AG1 ALCK.
    assert (AHD1 : rw_cells usegs m1 (symaddr Symbols.Ubsan.s_head) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_builtin)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_call))]) by tr_adp AG1 AHD.
    assert (AA01 : rw_cells usegs m1 (symaddr (Symbols.Ubsan.s_builtin + 0x108)%Z) [C8 (Z_to_bv 64 (symaddr Symbols.Ubsan.s_oft_exit_guard))]) by tr_adp AG1 AA0.
    assert (XC1 : xcb_cells m1).
    { eapply xcb_cells_agree; [exact AG1| | exact XCa]. intros a Ha. unfold xcb_addr, REXIT_LOCK in Ha. hko. }
    assert (EX1 : extras m1).
    { split; [exact SEWE1|]. split; [exact OFL1|]. split; [| exact LOC1].
      destruct EXa as (_ & _ & (tid & TC & TR) & _). exists tid. split; [| exact TR].
      eapply rw_cells_agree; [exact AG1| exact TC|]. intros a Ha. cbn in Ha. unfold RATP, MgU.MallocP.RMallocRep.RATP in Ha. hko. }
    assert (PRES1 : PRESM m1).
    { eapply lx_pres_trans; [exact PRESa|]. intros a Ha HC.
      apply AG1; [exact Ha|]. split; [| exact (kept_outside (gs_p st) (X ++ LK) ma a ltac:(rewrite <- app_assoc; exact HPa) HC)].
      destruct HC as [_ Hc]. destruct Hc as [Hc|[(b & Hb & Hr)|Hc]].
      - left. lia.
      - right; left. exists b. split; [apply in_or_app; right; apply in_or_app; right; exact Hb| exact Hr].
      - right; right. exact Hc. }
    assert (POK1 : payload_ok m1 (X ++ (oblocks O' ++ LK) ++ LB) D payload).
    { destruct POKa as (PB & PF & PD & PD2 & PD3 & PIN). split; [| split; [exact PF| split; [exact PD| split; [exact PD2| split; [exact PD3|]]]]].
      - eapply bytes_at_agree; [exact AG1| exact PB|]. intros a Ha. rewrite to_bytes_length in Ha.
        destruct PIN as [EP|(b & Hb & Hr1 & Hr2)]; [rewrite EP in Ha; cbn in Ha; lia|].
        pose proof (genv_block _ _ _ _ _ _ _ b (proj1 ENV0) ltac:(cbn [oblocks map app cl_LB]; exact Hb)) as (GB0 & GB1 & GB & GB4).
        split; [right; left; exists b; split; [exact Hb| unfold zlength in *; lia]|].
        unfold FC_X0, MG_STDERR_IV, OFL_IV, ERRNO_IV, OFL_HEAD, MgU.MallocP.RMallocRep.RERRNO; cbn [app outside fst snd]. unfold zlength in *. lia.
      - destruct PIN as [EP|(b & Hb & Hr)]; [left; exact EP| right; exists b; split; [apply MgU.P.Drv_target.in_leak_mono; exact Hb| exact Hr]]. }
    clear AG1 FR AL ACB AFIN ALCK AHD AA0 HPa LXSa ZLSa AUXa SOFa PRESa POKa ERR XCa EXa.
    errlit ERR1 TP.

    apply implM_bind_assoc.
    unfold implM. iprefix.
    pose proof (munch_refl [((symaddr Symbols.Ubsan.s_oft_in_callback), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10055)%Z))] m1) as MUb. pose proof (wmono_refl usegs m1) as WMb.
    zstep. zstep; fix_sb.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      lazymatch goal with MIb : mem_inv _ mb |- _ =>
        destruct (MgU.P.Drv_target.tenv_incb sp LB L content B lo SPB LOG LOSP HFRAME HBR m1 (oblocks O' ++ LK) X D (gs_p st1) m1 mb (Z_to_bv 8 0)
                    MUb WMb MIb HP1 LXS1 ZLS1 (stderr_wfileE_wfile0 _ (proj1 EX1)) AUX1 SOF1 (lx_pres_refl LB usp DRVW m1) POK1)
          as (HPb & LXSb & ZLSb & _ & AUXb & SOFb & _ & POKb);
        assert (EXb : extras mb) by (eapply extras_agree; [exact (agree_on_of_munch _ _ _ MUb WMb)| | exact EX1];
                                      intros a Ha; apply extra_addr_range in Ha; cbn [outside fst snd]; lia);
        assert (PRESb : PRESM mb) by (eapply lx_pres_trans; [exact PRES1|]; eapply MgU.P.Drv_target.lx_pres_of_munch; [exact MUb| exact WMb|];
                                       intros a [HX _]; unfold DRVW, OFL_IV, LXW_ZH, LXW_STDERR, ZH_STATICS, LX_STDERR_FILE, RINIT_FLAG, RATX_FIN, OFL_HEAD in HX;
                                       cbn [app rin_ivs fst snd] in HX; cbn [outside fst snd]; lia)
      end end.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mb _) =>
      assert (XCb : xcb_cells mb) by (eapply xcb_cells_agree; [exact (agree_on_of_munch _ _ _ MUb WMb)| intros a Ha; cbn [outside]; unfold xcb_addr, REXIT_LOCK in Ha; lia| exact XC1]) end.
    clear MUb WMb HP1 LXS1 ZLS1 AUX1 SOF1 PRES1 POK1 EX1.
    zstep. zstep. apply evt_done.
    lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm st1 POST msx) end.
    (* the line: "0\n" or "-1\n" *)
    assert (EMITA : forall (rc' : Z) (bb : word) (Fx : bvmap 5 word) (fcx : bv 32) (mx : mem) (stx : GSt)
                           (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 : word),
               rc' = 0 \/ rc' = -1 -> bb = Z_to_bv 64 rc' ->
               stdout_file mx (ps_so (gs_p stx)) -> stk usegs mx lo (bv_unsigned (wz (usp + -80))) ->
               ssp_cells mx rr_guard -> mem_inv usegs mx -> frm0 fcx ->
               implM usegs (emit_model_mg (dec_line rc')) (gs_p stx)
                 (fun r s' ms' => emit_printf_post ps_so (wz (symaddr (Symbols.Ubsan.s_target_run + 0xdc)%Z)) (wz (usp + -80)) gp tp
                                    (wz plen) (wz D) (wz owned) bb (wz RINIT_FLAG) (wz (Z.of_nat (S k))) (wz 0) (wz (-2))
                                    S8 S9 S10 S11 Fx lo rr_guard mx r s' ms' /\ but_so s' = but_so (gs_p stx))
                 (MS (mkR (wz (symaddr (Symbols.Ubsan.s_target_run + 0xdc)%Z)) (wz (usp + -80)) gp tp y0 y1 y2 (wz plen) (wz D) y3 bb y4 y5 y6 y7 y8 y9
                          (wz owned) bb (wz RINIT_FLAG) (wz (Z.of_nat (S k))) (wz 0) (wz (-2)) S8 S9 S10 S11 y10 y11 y12 y13)
                     Fx (wz (symaddr Symbols.Ubsan.s_emit_printf)) fcx None mx (seg_rom usegs))).
    { intros rc' bb Fx fcx mx stx y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 HR -> SOFx STx SSPx MIx FRMx.
      destruct HR as [-> | ->].
      - rewrite emit_model_0.
        eapply implM_keepsf; [| apply stdout_vprintf_keeps].
        eapply (EMIT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx fcx mx (gs_p stx) lo rr_guard);
          [apply MgU.P.Drv_target.ps_get_set| apply MgU.P.Drv_target.ps_set_set| exact FWXO| exact SOFx| vm_compute; reflexivity
          | exact STx| rewrite unsigned_lit by lia; unfold EMIT_DEPTH; lia| unfold GLOBALS_TOP; lia
          | rewrite unsigned_lit by lia; lia| exact SSPx| exact MIx| exact FRMx].
      - rewrite emit_model_m1.
        eapply implM_keepsf; [| apply stdout_vprintf_keeps].
        eapply (EMIT_M1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx fcx mx (gs_p stx) lo rr_guard);
          [apply MgU.P.Drv_target.ps_get_set| apply MgU.P.Drv_target.ps_set_set| exact FWXO| exact SOFx| vm_compute; reflexivity
          | exact STx| rewrite unsigned_lit by lia; unfold EMIT_DEPTH; lia| unfold GLOBALS_TOP; lia
          | rewrite unsigned_lit by lia; lia| exact SSPx| exact MIx| exact FRMx]. }
    eapply implM_bind.
    { unfold emit_out_mg. apply implM_lift_keep.
      lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mb _) =>
        eapply (EMITA rc b0 F1' fc1 mb st1); [exact RC| exact A0| exact SOFb| rewrite unsigned_lit by lia; hba
                                              | exact (RHEAP_ssp _ _ _ HPb)| hba| exact FRM1] end. }
    cbv beta. intros [] st2 ms2 [[PO EBS] _].
    try match goal with mq : mem |- _ => lazymatch goal with _ : RHEAP (gs_p st1) _ mq |- _ => rename mq into mb end end.
    destruct PO as (v0 & v1 & v2 & c0 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & F2' & fc2 & m2 & -> & MU2 & WM2 & MI2 & FRM2 & HF2 & ST2 & SOF2 & SSP2).
    rewrite !unsigned_lit in MU2 by lia. rewrite !unsigned_lit in ST2 by lia.
    replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xdc)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0xdc)%Z)) by (symmetry; rpc).
    destruct (but_so_eq _ _ EBS) as (EM2 & EBRK2 & EFA2).
    pose proof (agree_on_of_munch _ _ _ MU2 WM2) as AG2.
    assert (OUT2 : forall a, (usp + -80 <= a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ stdout_addr a) \/ (a < lo /\ (a < 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= a))) ->
                             outside [(lo, usp + -80); (RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)] a).
    { intros a Ha. unfold stdout_addr in Ha. cbn. unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in LOC; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
    assert (XC2 : xcb_cells m2) by (eapply xcb_cells_agree; [exact AG2| intros a Ha; apply OUT2; right; left; unfold xcb_addr, REXIT_LOCK, stdout_addr in *; lia| exact XCb]).
    assert (TE2 : TENVM (oblocks O' ++ LK) X D (gs_p st2) m2).
    { unfold TENVM, MgU.P.Drv_target.FRAME, adp_cells, RINIT_FLAG, RIN_CB, RATX_FIN, RATX_LOCK, RATX_HEAD, RATX_A0, RATX_BUILTIN, R_CALL, R_AEF_GUARD. cbn [atx_n atx_head atx_f0 atx_a0].
      split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]]]]]]].
      - eapply RHEAP_ext; [| exact EM2| exact EBRK2].
        eapply HFRAME; [exact HPb| exact MU2| exact WM2|].
        constructor; [left; cbn [fst]; exact LOC|]. constructor; [| constructor; [| constructor]];
          right; left; cbn [fst snd]; unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP; lia.
      - eapply lx_statics_agree; [exact AG2| | exact LXSb]. intros a Ha. apply OUT2. right; left.
        unfold lxs_addr, stdout_addr, LX_GOT_STDERR, LX_STDERR_PTR in *. lia.
      - eapply zl_statics_agree; [exact AG2| | exact ZLSb]. intros a Ha. apply OUT2. right; left. unfold zls_addr, stdout_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia.
      - eapply extras_agree; [exact AG2| | exact EXb]. intros a Ha. apply OUT2. right; left. apply extra_addr_range in Ha. unfold stdout_addr. lia.
      - eapply rauxv_ok_agree; [exact AG2| | | exact AUXb]; intros a Ha; apply OUT2; [left; lia| right; left]. unfold RAUXV_CELL, stdout_addr in *. lia.
      - exact ST2.
      - exists errv1. errgoal TP. eapply rw_cells_agree; [exact AG2| hba|]. intros a Ha. apply OUT2. right; left. cbn in Ha. unfold stdout_addr. lia.
      - exact MI2.
      - exact SOF2.
      - repeat split; (eapply rw_cells_agree; [exact AG2| hba|]; intros a Ha; apply OUT2; right; left; cbn in Ha; unfold stdout_addr; lia).
      - exists j0. eapply rw_cells_agree; [exact AG2| hba|]. intros a Ha. apply OUT2. left. cbn in Ha. lia.
      - eapply lx_pres_trans; [exact PRESb|]. eapply MgU.P.Drv_target.lx_pres_of_munch; [exact MU2| exact WM2|].
        intros a [HX [Ha|[(b & Hb & Hr)|[Ha Hs]]]]; apply OUT2.
        + left. lia.
        + right; right. pose proof (HBR _ _ _ _ HPb (MgU.P.Drv_target.in_leak_tail LB _ _ _ Hb)) as (R1 & R2 & R3 & R4 & R5). unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia.
        + right; left. split; [exact Ha|]. intros Hso. apply HX. unfold stdout_addr in Hso. unfold DRVW, OFL_IV. cbn. lia.
      - destruct POKb as (PB & PF & PD & PD2 & PD3 & PIN). split; [| split; [exact PF| split; [exact PD| split; [exact PD2| split; [exact PD3| exact PIN]]]]].
        eapply bytes_at_agree; [exact AG2| exact PB|]. intros a Ha. rewrite to_bytes_length in Ha.
        destruct PIN as [EP|(b & Hb & Hr1 & Hr2)]; [rewrite EP in Ha; cbn in Ha; lia|].
        apply OUT2. right; right. pose proof (HBR _ _ _ _ HPb Hb) as (R1 & R2 & R3 & R4 & R5). unfold zlength, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }

    (* the result is 0 or -1: no bad-return flag *)
    destruct RC as [-> | ->]; cbn [orb negb Z.eqb]; subst b0.
    all: unfold implM; iprefix.
    all: zstep; zstep; if_cases HB; [| exfalso; revert HB; vm_compute; congruence].
    all: zstep; rewrite (MallocRep.wz_unsigned (Z.of_nat (S k))) by lia;
         rewrite (MgU.P.Drv_target.swrap32_id (Z.of_nat (S k) + -1)) by lia; replace (Z.of_nat (S k) + -1) with (Z.of_nat k) by lia.
    all: zstep; if_cases HK; zify_cond HK.
    all: try (apply evt_done; apply (IH (oblocks O' ++ LK) X D owned o st2); [lia| lia| exact TE2| exact OW| exact FRM2| exact XC2]).
    all: apply evt_done; cbn [run_calls_mg]; apply implM_retb;
         replace k with 0%nat by lia; cbn [Z.of_nat];
         apply (tr_tail_mg (oblocks O' ++ LK) X D owned o st2); [exact TE2| exact OW| exact FRM2].
  Qed.

  (** Reduce the model term only (beta / iota / zeta), never the machine state. *)
  Ltac mred := lazymatch goal with |- implM ?sg ?t ?s0 ?Q ?msx => let t' := eval cbv beta iota zeta in t in change (implM sg t' s0 Q msx) end.
  Ltac cli_gz := right; left; unfold ralloc_static, MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RERRNO, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP.
  Ltac cl3_gz OUT3 := apply OUT3; left.

  Theorem tr_main_mg : forall (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (errv : word),
    RHEAP (gs_p st0) LB m0 -> bytes_at usegs m0 A (to_bytes content) ->
    lx_statics m0 -> zl_statics m0 -> extras m0 -> stdout_file m0 (ps_so (gs_p st0)) -> xcb_cells m0 ->
    rdrv_statics m0 -> rw_cells usegs m0 RGOT_LLVMINIT [C8 (wz 0)] ->
    rauxv_ok m0 B -> stk usegs m0 lo usp -> rw_cells usegs m0 (errno_addr tp) [C4 errv] -> mem_inv usegs m0 -> frm0 fc ->
    implM usegs (mg_run gops gfuel gm_strerrorW cfg payload)
      st0 POST
      (MS (mkR ra sp gp tp t0 t1 t2 S0 S1 (wz (A + 2)) (wz L) (wz PAY) (wz plen) a4 a5 a6 a7 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 t3 t4 t5 t6)
          F (wz RTARGET_RUN) fc None m0 (seg_rom usegs)).
  Proof using All.
    intros until errv. intros HP0 CT0 LXS0 LXF0 EX0 SOF0 XC0 [k ADP0] GOT0 AUX0 ST0 ERR0 MI0 FRM.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    pose proof LOC as LOC'. unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in LOC'; try (pose proof alloc_ceiling_range as CEIL_RANGE__).
    pose proof facts as (F1 & F2 & F3 & F4 & F5). pose proof LOSP as LOSP'.
    destruct (MgU.P.Drv_facts.RHEAP_libc_head _ _ _ HP0) as (cdt & thr & sec & tm1 & LIBC0).
    unfold mg_run, run_mg, target_run_mg. cbn [gmalloc gfree gr_opsMg gzopsMg].
    mred.
    change (zlen payload) with (zlength payload). rewrite F3.
    change (Z.to_nat (Z.land cfg 3 + 1)) with (Z.to_nat calls).
    unfold RTARGET_RUN. unfold implM. iprefix.
    eapply (MgU.P.Drv_target.tr_pre ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 A L content lo LOG LOSP');
      [exact ST0| exact MI0| exact ADP0| exact GOT0| unfold RLIBC_HEAD; exact LIBC0|].
    intros m1 j0 x1' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR1 ST1 MU1 WM1 MI1 ADP1 GOT1 LIBC1.
    unfold RTARGET_RUN_STACK, LX_FUZZ_STACK, ZH_TEST_STACK, LX_PRINTF_STACK, GLOBALS_TOP in LOSP', LOG.
    unfold MgU.P.Drv_target.PRE_W in MU1. cbv beta delta [MallocRep.wz] in TP |- *.
    pose proof (agree_on_of_munch _ _ _ MU1 WM1) as AG1.
    assert (OUT1 : forall a, (usp <= a \/ ((symaddr (Symbols.Ubsan.Sec.s_init_array / 4096 * 4096)%Z) <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) /\ ~ drv_addr a) \/ (a < lo /\ (a < 0x10000 \/ (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= a))) ->
                             outside [(usp - 128, usp); ((symaddr Symbols.Ubsan.s_target_run_initialized), (symaddr (Symbols.Ubsan.Sec.s_bss + 0x10051)%Z)); ((symaddr Symbols.Ubsan.s_slot), (symaddr (Symbols.Ubsan.s_builtin + 0x10)%Z)); ((symaddr (Symbols.Ubsan.s_builtin + 0x108)%Z), (symaddr (Symbols.Ubsan.s_builtin + 0x110)%Z))] a).
    { intros a Ha. unfold drv_addr, RINIT_FLAG, RATX_FIN in Ha. cbn. unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in LOC; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
    assert (HP1 : RHEAP (gs_p st0) LB m1).
    { eapply HFRAME; [exact HP0| exact MU1| exact WM1|]. constructor; [left; cbn [fst]; unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__); lia|].
      constructor; [| constructor; [| constructor; [| constructor]]]; right; left; cbn [fst snd]; unfold MgU.MallocP.RMallocRep.RLIBC, MgU.MallocP.RMallocRep.RCTX, MgU.MallocP.RMallocRep.RSSP_GUARD, MgU.MallocP.RMallocRep.RGOT_SSP; lia. }
    pose proof (HBR _ _ _ _ HP0 INB) as BRA. cbn [blk_addr blk_size fst snd] in BRA. unfold rblock_range, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in BRA; try (pose proof alloc_ceiling_range as CEIL_RANGE__). destruct BRA as (BRA1 & BRA2 & BRA3 & BRA4 & BRA5).
    assert (CT1 : bytes_at usegs m1 A (to_bytes content)).
    { eapply bytes_at_agree; [exact AG1| exact CT0|]. intros a Ha. rewrite to_bytes_length in Ha. apply OUT1. right; right.
      pose proof (HBR _ _ _ _ HP0 INB) as (R1 & R2 & R3 & R4 & R5). cbn [blk_addr blk_size fst snd] in R4, R5. unfold zlength, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
    assert (LXS1 : lx_statics m1).
    { eapply lx_statics_agree; [exact AG1| | exact LXS0]. intros a Ha. apply OUT1. right; left.
      unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (LXF1 : zl_statics m1).
    { eapply zl_statics_agree; [exact AG1| | exact LXF0]. intros a Ha. apply OUT1. right; left. unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (EX1 : extras m1).
    { eapply extras_agree; [exact AG1| | exact EX0]. intros a Ha. apply OUT1. right; left. apply extra_addr_range in Ha. unfold drv_addr, RINIT_FLAG, RATX_FIN. lia. }
    assert (SOF1 : stdout_file m1 (ps_so (gs_p st0))).
    { eapply stdout_file_agree; [exact AG1| | exact SOF0]. intros a Ha. apply OUT1. right; left. unfold stdout_addr, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (XC1 : xcb_cells m1) by (eapply xcb_cells_agree; [exact AG1| intros a Ha; apply OUT1; right; left; unfold xcb_addr, REXIT_LOCK, drv_addr, RINIT_FLAG, RATX_FIN in *; lia| exact XC0]).
    assert (AUX1 : rauxv_ok m1 B).
    { eapply rauxv_ok_agree; [exact AG1| | | exact AUX0]; intros a Ha; apply OUT1; [left; lia| right; left]. unfold RAUXV_CELL, drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
    assert (ERR1 : rw_cells usegs m1 (errno_addr tp) [C4 errv]).
    { eapply rw_cells_agree; [exact AG1| exact ERR0|]. intros a Ha. apply OUT1. right; left. rewrite TP in Ha. unfold MgU.MallocP.RMallocRep.RATP in Ha. rewrite unsigned_lit in Ha by lia. cbn in Ha. unfold drv_addr, RINIT_FLAG, RATX_FIN. lia. }
    assert (PRES1 : PRESM m1).
    { eapply MgU.P.Drv_target.lx_pres_of_munch; [exact MU1| exact WM1|]. intros a [HX [Ha|[(b & Hb & Hr)|[Ha Hs]]]]; apply OUT1.
      - left. lia.
      - right; right. pose proof (HBR _ _ _ _ HP0 Hb) as (R1 & R2 & R3 & R4 & R5). unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia.
      - right; left. split; [exact Ha|]. intros Hi. apply HX. unfold DRVW, OFL_IV, OFL_HEAD, drv_addr, LXW_ZH, LXW_STDERR, RINIT_FLAG, RATX_FIN in *. cbn. lia. }
    clear AG1 OUT1 MU1 WM1 CT0 LXS0 LXF0 SOF0 XC0 AUX0 ERR0 ADP0 GOT0 LIBC0 ST0 MI0 EX0.
    unfold RINIT_FLAG in *.
    eapply (MgU.P.Drv_target.tr_mid ra sp gp tp S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 A cap L content CR LEN1 CAP L0 L6);
      [exact FR1| exact MI1| exact CT1| |].
    -
      intros a0'' a1'' NZ. replace (plen =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
      cbv beta delta [MallocRep.wz]. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm st0 POST msx) end.
      mred. cbn [g_malloc]. apply implM_bind_assoc. apply implM_bind_assoc. eapply implM_bind.
      { apply implM_lift_keep. unfold RMALLOC_SYM in MALLOC.
        eapply (MALLOC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 (gs_p st0) LB plen lo B errv);
          [exact HP1| exact AUX1| rewrite unsigned_lit by lia; lia| rewrite unsigned_lit by lia; exact ST1| exact LOC
          | rewrite unsigned_lit by lia; unfold RMALLOC_STACK; lia| exact ERR1| exact MI1| exact TP| reflexivity| lia]. }
      cbv beta. intros r st1 ms1 [PO [EFD1 EFS1]].
      destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m2 & errv2 & -> & MI2 & ST2 & ERR2 & AUX2 & HPR & EFA & ESO & RES).
      rewrite !unsigned_lit in ST2 by lia. rewrite !unsigned_lit in HPR by lia.
      replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0x64)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0x64)%Z)) by (symmetry; rpc).
      pose proof (agree_of_heap_pres _ _ _ _ HPR) as AG2.
      assert (FR2 : rw_cells usegs m2 (usp + -80) [CB 8 j0; C8 S7; C8 S6; C8 S5; C8 S4; C8 S3; C8 S2; C8 S1; C8 S0; C8 ra]).
      { eapply rw_cells_agree; [exact AG2| exact FR1| intros a Ha; left; cbn in Ha; lia]. }
      assert (LXS2 : lx_statics m2).
      { eapply lx_statics_agree; [exact AG2| | exact LXS1]. intros a Ha. cli_gz. unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in *. lia. }
      assert (LXF2 : zl_statics m2).
      { eapply zl_statics_agree; [exact AG2| | exact LXF1]. intros a Ha. cli_gz. unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia. }
      assert (EX2 : extras m2) by (eapply extras_agree; [exact AG2| | exact EX1]; intros a Ha; right; left; exact (extra_static a Ha)).
      assert (SOF2 : stdout_file m2 (ps_so (gs_p st1))).
      { rewrite ESO. eapply stdout_file_agree; [exact AG2| | exact SOF1]. intros a Ha. cli_gz. unfold stdout_addr in *. lia. }
      assert (XC2 : xcb_cells m2) by (eapply xcb_cells_agree; [exact AG2| intros a Ha; cli_gz; unfold xcb_addr, REXIT_LOCK in *; lia| exact XC1]).
      assert (ADP2 : adp_cells ATX1 m2).
      { eapply adp_cells_agree; [exact AG2| | exact ADP1]. intros a Ha. cli_gz. unfold drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
      assert (CT2 : bytes_at usegs m2 A (to_bytes content)).
      { eapply bytes_at_agree; [exact AG2| exact CT1|]. intros a Ha. rewrite to_bytes_length in Ha. right; right. exists (p, A, cap). split; [exact INB|]. cbn [blk_addr blk_size fst snd]. unfold zlength in *. lia. }
      assert (PRES2 : PRESM m2).
      { eapply lx_pres_trans; [exact PRES1|]. apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR| lia| auto]. }
      destruct r as [pb|].
      +
        destruct RES as (A' & junk & -> & BR & HP2 & BLK & _).
        mred. apply implM_bind_assoc. apply (implM_pick_z usegs _ _ _ _ A'). mred. apply implM_retb. mred. apply implM_retb. mred.
        pose proof BR as BR0. unfold rblock_range, OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in BR0; try (pose proof alloc_ceiling_range as CEIL_RANGE__). destruct BR0 as (BQ1 & BQ2 & BQ3 & BQ4 & BQ5).
        unfold implM. iprefix. zstep. if_cases HA; [apply MgU.P.Drv_target.wz_eqb0 in HA; lia|].
        do 3 zstep. zstep.
        pose proof (MgU.P.Drv_target.payload_bytes sp A L content L0 L6 _ CT2) as PB2.
        assert (SEP : PAY + plen <= A' \/ A' + plen <= PAY).
        { pose proof (HBD _ _ _ _ _ HP2 (or_intror _ INB) (or_introl eq_refl)) as D. cbn [blk_id blk_addr blk_size fst snd] in D.
          pose proof (HND _ _ _ HP2) as ND. cbn [map blk_id fst] in ND. inversion ND as [|x l NI ND']; subst.
          assert (NE : p <> pb) by (intros E; apply NI; rewrite <- E; apply in_map_iff; exists (p, A, cap); split; [reflexivity| exact INB]).
          specialize (D NE). unfold MgU.P.Drv_target.PAY, MgU.P.Drv_target.plen in *. unfold zlength in *. lia. }
        eapply evt_cut.
        { eapply (MgU.P.F_memcpy.memcpy_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (to_bytes payload) junk);
            rewrite ?unsigned_lit by (unfold MgU.P.Drv_target.PAY, zlength in *; lia);
            [exact PB2| rewrite to_bytes_length; unfold zlength in F3; lia| exact BLK| exact SEP| exact MI2]. }
        cbv beta. intros ms3 PO.
        destruct PO as (v0 & v1 & v2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & v3 & v4 & v5 & v6 & m3 & -> & MU3 & WM3 & MI3 & BLK3 & PB3).
        rewrite !unsigned_lit in MU3 by (unfold MgU.P.Drv_target.PAY, zlength in *; lia). rewrite !unsigned_lit in BLK3 by lia. rewrite !unsigned_lit in PB3 by (unfold MgU.P.Drv_target.PAY, zlength in *; lia).
        replace (ret_pc (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0x78)%Z))) with (Z_to_bv 64 (symaddr (Symbols.Ubsan.s_target_run + 0x78)%Z)) by (symmetry; rpc).
        pose proof (agree_on_of_munch _ _ _ MU3 WM3) as AG3.
        assert (OUT3 : forall a, (0x10000 <= a < (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) \/ lo <= a \/ in_block LB a) -> outside [(A', A' + plen)] a).
        { intros a Ha. cbn. destruct Ha as [Ha|[Ha|(b & Hb & Hr)]]; [lia| lia|].
          pose proof (HBD _ _ _ _ _ HP2 (or_intror _ Hb) (or_introl eq_refl)) as D. cbn [blk_id blk_addr blk_size fst snd] in D.
          pose proof (HND _ _ _ HP2) as ND. cbn [map blk_id fst] in ND. inversion ND as [|x l NI ND']; subst.
          assert (NE : blk_id b <> pb) by (intros E; apply NI; rewrite <- E; apply in_map; exact Hb).
          specialize (D NE). lia. }
        assert (XC3 : xcb_cells m3) by (eapply xcb_cells_agree; [exact AG3| intros a Ha; cl3_gz OUT3; unfold xcb_addr, REXIT_LOCK in *; lia| exact XC2]).
        assert (TE3 : TENVM [] [(pb, A', plen)] A' (gs_p st1) m3).
        { unfold TENVM, MgU.P.Drv_target.FRAME. cbn [app].
          split. { eapply HFRAME; [exact HP2| exact MU3| exact WM3|]. constructor; [| constructor]. right; right. exists (pb, A', plen). split; [left; reflexivity| cbn [blk_addr blk_size fst snd]; lia]. }
          split. { eapply lx_statics_agree; [exact AG3| | exact LXS2]. intros a Ha. cl3_gz OUT3. unfold lxs_addr, LX_GOT_STDERR, LX_STDERR_PTR in *. lia. }
          split. { eapply zl_statics_agree; [exact AG3| | exact LXF2]. intros a Ha. cl3_gz OUT3. unfold zls_addr, ZL_RELRO_LO, ZL_RELRO_HI, ZL_GOT_LO, ZL_GOT_HI, ZH_STATICS, ZL_MREPL in *. lia. }
          split. { eapply extras_agree; [exact AG3| | exact EX2]. intros a Ha. cl3_gz OUT3. apply extra_addr_range in Ha. lia. }
          split. { eapply rauxv_ok_agree; [exact AG3| | | exact AUX2]; intros a Ha; apply OUT3; [right; left; unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__); lia| left]. unfold RAUXV_CELL in *. lia. }
          split. { eapply stk_agree; [exact AG3| exact ST2| intros a Ha; apply OUT3; right; left; lia]. }
          split. { exists errv2. eapply rw_cells_agree; [exact AG3| exact ERR2|]. intros a Ha. cl3_gz OUT3. rewrite TP in Ha. unfold MgU.MallocP.RMallocRep.RATP in Ha. rewrite unsigned_lit in Ha by lia. cbn in Ha. lia. }
          split; [exact MI3|].
          split. { eapply stdout_file_agree; [exact AG3| | exact SOF2]. intros a Ha. cl3_gz OUT3. unfold stdout_addr in *. lia. }
          split. { eapply adp_cells_agree; [exact AG3| | exact ADP2]. intros a Ha. cl3_gz OUT3. unfold drv_addr, RINIT_FLAG, RATX_FIN in *. lia. }
          split. { exists j0. eapply rw_cells_agree; [exact AG3| exact FR2|]. intros a Ha. apply OUT3. right; left. cbn in Ha. unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__). lia. }
          split. { eapply lx_pres_trans; [exact PRES2|]. eapply MgU.P.Drv_target.lx_pres_of_munch; [exact MU3| exact WM3|].
                   intros a [HX [Ha|[Hb|[Ha Hs]]]]; apply OUT3; [right; left; unfold OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.Malloc.MCEIL in *; try (pose proof alloc_ceiling_range as CEIL_RANGE__); lia| right; right; exact Hb| left; lia]. }
          unfold payload_ok. destruct BLK3 as [[_ PBD] _]. cbn [cells_bytes cbytes] in PBD. rewrite app_nil_r in PBD.
          split; [exact PBD|]. split; [unfold MgU.P.Drv_target.payload; apply MgU.P.Drv_target.Forall_skipn; exact CR|]. split; [lia|]. split; [lia|]. split; [lia|].
          right. exists (pb, A', plen). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia. }

        zstep. zstep. zstep. zstep. apply evt_done.
        lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm st1 POST msx) end.
        replace (Z_to_bv 64 calls) with (Z_to_bv 64 (Z.of_nat (Z.to_nat calls))) by (f_equal; lia).
        apply (tr_loop_mg (Z.to_nat calls) [] [(pb, A', plen)] A' A' (Some (pb, A')) st1);
          [lia| lia| exact TE3| split; [reflexivity| split; reflexivity]| exact FRM| exact XC3].
      +
        destruct RES as [-> HP2].
        mred. apply implM_retb. mred. apply implM_retb. mred. apply implM_ret.
        zstep. if_true. zstep. zstep. do 9 zstep. zstep. zstep.
        release_frame FR2 ST2 (bv_unsigned sp).
        apply evt_done. unfold rtarget_run_mg_post. cbn [Z.eqb Z.ltb Z.b2z].
        exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m2, errv2.
        split; [reflexivity|]. split; [lia|]. split; [exact MI2|]. split; [exact FRM|]. split; [exact ST2|].
        split; [exact ERR2|]. split; [exact AUX2|]. split; [exists []; exact HP2|].
        split; [exact LXS2|]. split; [exact LXF2|]. split; [exact (stderr_wfileE_wfile _ (proj1 EX2))|]. split; [exact (RHEAP_ssp _ _ _ HP2)|].
        split; [exact SOF2|]. split; [exact ADP2|]. split; [exact PRES2| exact (proj1 (proj2 EX2))].
    -
      intros a0'' a1'' EZ. rewrite (proj2 (Z.eqb_eq _ _) EZ).
      cbv beta delta [MallocRep.wz].
      zstep. zstep. apply evt_done.
      lazymatch goal with |- impl _ _ (?tm _) _ ?msx => change (implM usegs tm st0 POST msx) end.
      mred. apply implM_retb. mred.
      assert (EP : payload = []) by (destruct payload; [reflexivity| unfold zlength in F3; cbn in F3; lia]).
      replace (Z_to_bv 64 calls) with (Z_to_bv 64 (Z.of_nat (Z.to_nat calls))) by (f_equal; lia).
      apply (tr_loop_mg (Z.to_nat calls) [] [] REMPTY 0 None st0); [lia| lia| | split; [reflexivity| split; reflexivity]| exact FRM| exact XC1].
      unfold TENVM, MgU.P.Drv_target.FRAME. cbn [app].
      split; [exact HP1|]. split; [exact LXS1|]. split; [exact LXF1|]. split; [exact EX1|]. split; [exact AUX1|].
      split; [exact ST1|]. split; [exists errv; exact ERR1|]. split; [exact MI1|]. split; [exact SOF1|]. split; [exact ADP1|].
      split; [exists j0; exact FR1|]. split; [exact PRES1|].
      rewrite EP. unfold payload_ok, REMPTY, LX_EMPTY, zlength. cbn [to_bytes map length Z.of_nat].
      split; [apply bytes_at_nil; lia|]. split; [constructor|]. split; [lia|]. split; [lia|]. split; [lia|]. left; reflexivity.
  Qed.

End TR.

(** minigzip's adapter [target_run] at its image, over port-small's [GSt]: the kit's malloc / free / printf
    contracts, the harness's [fuzz_one_mg_stmt] (MgFuzzOk's [fuzz_one_mg_ok]), and the "-1\n" line's printf. *)
Theorem rtarget_run_mg_proof :
  rmalloc_stmt -> rfree_stmt -> rfree_null_stmt -> fuzz_one_mg_stmt vsnprintf gfuel ->
  @emit_printf_stmt PState ps_so set_so_ps -> @emit_printf_m1_stmt PState ps_so set_so_ps -> fwritex_stdout_stmt ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  rtarget_run_mg_stmt gops gfuel gm_strerrorW MG_STACK.
Proof.
  intros MALLOC FREE FREE0 FUZZ EMIT EMIT_M1 FWXO HFRAME HBR HND HBD.
  unfold rtarget_run_mg_stmt. intros until errv.
  intros HP INB CT CR LEN1 CAP L0 L6 LXS LXF SEWE SSP OFL TIDC LOCC SOF XC ADP GOT AUX SPB B62 ST LOC LOG LOSP ERR TP MI
    FRM SP16 -> -> -> -> GFD SP47.
  eapply (tr_main_mg ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB p A cap L content B lo
            INB CR LEN1 CAP L0 L6 SPB B62 LOC LOG LOSP TP SP16 SP47 MALLOC FREE FREE0 FUZZ EMIT EMIT_M1 FWXO HFRAME HBR HND
            HBD m);
    try eassumption.
  split; [exact SEWE| split; [exact OFL| split; [exact TIDC| exact LOCC]]].
Qed.

(** With the harness call discharged by MgFuzzOk's [fuzz_one_mg_ok]. *)
Theorem rtarget_run_mg_ok :
  rmalloc_stmt -> rfree_stmt -> rfree_null_stmt ->
  @emit_printf_stmt PState ps_so set_so_ps -> @emit_printf_m1_stmt PState ps_so set_so_ps -> fwritex_stdout_stmt ->
  RHEAP_frame_stmt -> RHEAP_block_range_stmt -> RHEAP_blocks_nodup_stmt -> RHEAP_blocks_disjoint_stmt ->
  rtarget_run_mg_stmt gops gfuel gm_strerrorW MG_STACK.
Proof.
  intros MALLOC FREE FREE0 EMIT EMIT_M1 FWXO HFRAME HBR HND HBD.
  exact (rtarget_run_mg_proof MALLOC FREE FREE0 (fuzz_one_mg_ok vsnprintf gfuel UP) EMIT EMIT_M1 FWXO HFRAME HBR HND
           HBD).
Qed.
End Mg.
End WithCeiling0.
