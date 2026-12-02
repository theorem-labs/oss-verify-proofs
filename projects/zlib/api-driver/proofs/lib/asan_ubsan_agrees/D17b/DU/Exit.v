(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]























 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes ITree Nodes Decode SysStep RegsEquiv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun STRW_tac Startup_kit Amo_tac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_syscalls Startup_A StdioFiles.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.

Notation rsegs := DUImg.psegs.

(* ================================================================= *)
(** ** _Exit (       ) on its own: the [NExit code] node, no return *)
(* ================================================================= *)
(*                                                                                                      *)
(* unused in this slice, removed at assembly: p_Exit_spec *)

(** the same in program-monad form: [msys (NExit code) dec_exit] from any model state *)
(* unused in this slice, removed at assembly: p_Exit_specM *)

(* ================================================================= *)
(** ** exit (       ) *)
(* ================================================================= *)

(** The silent prefix of [exit]: up to [__stdio_exit]'s entry        
    (frame of 16 at sp-16 kept open: [CB 8; saved ra]; s0 = code). *)
Definition pexit_prefix_post (sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo code t : Z) (td0 td1 td2 td3 ra : word) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_exit + 0x6c))) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 RTP) t0 t1 t2 (Z_to_bv 64 code) s1
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrU.f___stdio_exit_needed) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (AddrU.d_exit__exit_lock, AddrU.d___stack_chk_guard); (AddrU.d___do_fini____finalized, (addr! (AddrU.d___do_fini____finalized + AddrU.dz___do_fini____finalized)))]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp + -16)
    /\ rw_cells rsegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ rw_cells rsegs m' RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)]
    /\ rw_cells rsegs m' AddrU.d_exit__exit_lock [C4 (Z_to_bv 64 t)]
    /\ rw_cells rsegs m' AddrU.d___do_fini____finalized [C1 (Z_to_bv 8 1)].

Lemma pexit_prefix_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (td0 td1 td2 td3 : word),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] ->      (* .. td->tid *)
  rw_cells rsegs m AddrU.d_exit__exit_lock [C4 z64] ->                                              (* exit_lock *)
  rw_cells rsegs m AddrU.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrU.d_configuration_table); C8 (Z_to_bv 64 AddrU.d___fini)] ->    (* GOT: __fini_array_end/start *)
  rw_cells rsegs m AddrU.d___fini [C8 (Z_to_bv 64 AddrU.f___do_fini)] ->                            (* .fini_array = { __do_fini } *)
  rw_cells rsegs m AddrU.d___do_fini____finalized [C1 (Z_to_bv 8 0)] ->                                    (* __finalized *)
  rw_cells rsegs m AddrU.a___do_fini_1 [C8 z64; C8 z64] ->                                      (* GOT: __cxa_finalize (undefined weak = 0 on the DSL link), __deregister_frame_info = 0 *)
  mem_inv rsegs m ->
  tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
  (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 64)%Z -> (AddrU.img_hi <= lo)%Z ->
  evt rsegs (pexit_prefix_post sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo code t td0 td1 td2 td3 ra m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrU.f_exit) fc None m (seg_rom rsegs)).
Proof.
  intros until td3. intros ST TDa EXL GF FA FIN GCX MI -> -> Ht LO LOLO.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (AddrU.d_exit__exit_lock, AddrU.d___stack_chk_guard); (AddrU.d___do_fini____finalized, (addr! (AddrU.d___do_fini____finalized + AddrU.dz___do_fini____finalized)))]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  carve_frame 16%nat ST.
  do 6 lstep.
  replace (sx32 (Z_to_bv 64 t)) with (Z_to_bv 64 t)
    by (unfold sx32; f_equal; rewrite unsigned_lit by lia; symmetry; apply swrap32_small; lia).
  lstep. lstep.
  (* a_cas(&exit_lock, 0, tid) *)
  amo_step. replace (sx32 z64) with z64 by (vm_compute; reflexivity).
  lstep. if_false. amo_step. lstep. if_false.
  lstep. change (bv_swrap 32 (0 + 0)) with 0%Z.
  lstep. if_cases K; zify_cond K; [exfalso; lia|]. clear K. lstep. if_true.
  (* [DSL = i22 shape] mv s0,a0; jal __funcs_on_exit = the weak dummy `ret`; back; jal __libc_exit_fini *)
  steps_to AddrU.f_libc_exit_fini%Z.
  (* __libc_exit_fini: .fini_array = { __do_fini } *)
  carve_frame 32%nat ST. steps_to AddrU.f___do_fini%Z.
  (* __do_fini: __finalized := 1; GOT[__cxa_finalize] = 0 -> skip; GOT[__deregister_frame_info] = 0 -> skip; epilogue *)
  carve_frame 16%nat ST. steps_to (addr! (AddrU.f___do_fini + 0x8c))%Z. release_frame FR1 ST (bv_unsigned sp + -48)%Z. astep.
  steps_to (addr! (AddrU.f_libc_exit_fini + 0x48))%Z. release_frame FR0 ST (bv_unsigned sp + -16)%Z. astep. astep.
  astep.
  unfold pexit_prefix_post. sys_finish.
Qed.

Section ExitProof.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  (* OPEN (stdio plumbing, not this task): the machine-level proof of __stdio_exit *)
  Hypothesis stdio_exit_spec : stdio_exit_spec_stmt get_so set_so.

  Lemma exit_spec : forall (s : St) (Q : Empty_set -> St -> machine_state -> Prop)
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (td0 td1 td2 td3 guard : word)
      (cdt thr sec : byte) (tm1 : word),
    stk rsegs m lo (bv_unsigned sp) ->
    rw_cells rsegs m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] ->      (* .. td->tid *)
    rw_cells rsegs m AddrU.d_exit__exit_lock [C4 z64] ->                                              (* exit_lock *)
    rw_cells rsegs m AddrU.a___libc_exit_fini_1 [C8 (Z_to_bv 64 AddrU.d_configuration_table); C8 (Z_to_bv 64 AddrU.d___fini)] ->    (* GOT: __fini_array_end/start *)
    rw_cells rsegs m AddrU.d___fini [C8 (Z_to_bv 64 AddrU.f___do_fini)] ->                            (* .fini_array = { __do_fini } *)
    rw_cells rsegs m AddrU.d___do_fini____finalized [C1 (Z_to_bv 8 0)] ->                                    (* __finalized *)
    rw_cells rsegs m AddrU.a___do_fini_1 [C8 z64; C8 z64] ->                                      (* GOT: __cxa_finalize (undefined weak = 0 on the DSL link), __deregister_frame_info = 0 *)
      rw_cells rsegs m AddrU.d___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    rw_cells rsegs m AddrU.d_ofl_head [C8 z64] -> rw_cells rsegs m AddrU.d_dummy_file [C8 z64] ->
    rw_cells rsegs m AddrU.d___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] -> rw_cells rsegs m AddrU.d___stderr_used [C8 (Z_to_bv 64 RSTDERR)] ->
    stdout_file m (get_so s) -> stderr_file m ->
    rw_cells rsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells rsegs m ssp_guard [C8 guard] ->
    mem_inv rsegs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 176)%Z -> (AddrU.img_hi <= lo)%Z ->
    (bv_unsigned sp < 2^47)%Z ->                      (* spec 2026-09: __stdio_exit's writev (access_ok) *)
    implM rsegs (Driver.exit_model (io_S get_so set_so) code) s Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AddrU.f_exit) fc None m (seg_rom rsegs)).
  Proof.
    intros until tm1. intros ST TDa EXL GF FA FIN GCX LCH OFL SIN SOU SEU SOF SEF GG GU MI -> -> Ht LO LOLO SP47.
    unfold got_ssp, ssp_guard in GG, GU.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    (* open the FILE predicates so that their chunks travel *)
    destruct SOF as (flg & mode & tail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
    destruct SEF as (flg' & mode' & ee & wend' & tail' & SEF1).
    unfold file_cells in SOF1, SEF1.
    unfold Driver.exit_model.
    eapply (implM_bind rsegs _ _ s
              (fun _ _ ms' => exists sp' gp' tp' x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
                 ms' = MS (mkR (Z_to_bv 64 (addr! (AddrU.f_exit + 0x6c))) sp' gp' tp' x5 x6 x7 (Z_to_bv 64 code) x9 x10 x11 x12 x13 x14 x15 x16 x17
                               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (Z_to_bv 64 (addr! (AddrU.f_exit + 0x6c))) fc None m' (seg_rom rsegs))).
    - (* exit up to __stdio_exit, then the assumed __stdio_exit spec *)
      change (io_exit (io_S get_so set_so)) with (stdout_exit_flush get_so set_so).
      unfold implM. iprefix.
      call pexit_prefix_spec; [exact ST | exact TDa | exact EXL | exact GF | exact FA | exact FIN | exact GCX | exact MI
                              | reflexivity | reflexivity | lia | lia | lia | ].
      name_sp sp (-16)%Z.
      pose proof stdio_exit_spec as SE. unfold stdio_exit_spec_stmt, implM, got_ssp, ssp_guard, GLOBALS_TOP in SE.
      apply evt_done. eapply impl_epost_mono; [eapply SE|].
      all: lazymatch goal with
           | |- forall _, _ =>
               intros [[] s'] ms' PO; cbn [fst snd] in PO; unfold stdio_exit_post in PO;
               destruct_exs PO; destruct PO as (E & PO); subst ms'; cbn [fst snd];
               replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_exit + 0x6c)))) with (Z_to_bv 64 (addr! (AddrU.f_exit + 0x6c))) by (symmetry; apply ret_pc_even; [lia|reflexivity]);
               repeat eexists; cbv delta [mkR]; reflexivity
           | |- stdout_file _ _ => exists flg, mode, tail, bufb; exact (conj SOF1 (conj SOF2 (conj SOF3 (conj SOF4 (conj SOF5 SOF6)))))
           | |- stderr_file _ => exists flg', mode', ee, wend', tail'; exact SEF1
           | |- _ => unname_sp; first [ hyp_by_addr | reflexivity | lia ]
           end.
    - (* back in exit: _Exit(code) *)
      clear SOF1 SOF2 SOF3 SOF4 SOF5 SOF6 SEF1.
      intros [] s' ms' PO. destruct_exs PO. subst ms'.
      apply implM_sys. do 4 lstep. step_ecall.
      split; [ at_node_red; split; [right; reflexivity | reflexivity] | intros rsp a H; cbn in H; discriminate H].
  Qed.
End ExitProof.
