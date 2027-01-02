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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import StrFun STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg F_memset F_memcpy.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.
(* build-time tuning (perf10, asboot10): cheaper store / call bookkeeping (Lib/StoreFast), local to this file *)
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Notation rsegs := DUImg.psegs.

(** Addresses (plain binary); Notations so that footprints stay literal. *)
Notation RLIBC := AddrU.d___libc%Z (only parsing).      (* struct __libc libc (104 bytes) *)
Notation RTLL := AddrU.d___thread_list_lock%Z (only parsing).       (* __thread_list_lock; main_tls = RTLL+8 .. RTLL+56 *)
Notation RTD := AddrU.d_builtin_tls%Z (only parsing).        (* builtin_tls = main thread's struct pthread *)
Notation RTP := (addr! (AddrU.d_builtin_tls + 0xc8))%Z (only parsing).        (* thread pointer = RTD + 200 *)
Notation RSYSINFO := AddrU.d___sysinfo%Z (only parsing).
Notation RDEFSTACK := AddrU.d___default_stacksize%Z (only parsing).
Notation RGOT_DYNAMIC := AddrU.a___init_tls_1%Z (only parsing).

(* ================================================================= *)
(** ** __init_tls (= static_init_tls), returns at static_init_tls + 0x2ac (r2) *)
(* ================================================================= *)

Definition rinit_tls_post (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (sysinfo auxvp page_size : word) (m : word -> option byte) (t : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp (Z_to_bv 64 RTP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (RTD, (addr! (AddrU.d_builtin_tls + 0xe0))); (AddrU.d_main_tls, AddrU.d_exit__exit_lock); (RLIBC, AddrU.d___hwcap)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' RTD (td_cells (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) sysinfo (Z_to_bv 64 t) z64 (Z_to_bv 64 2)
                                (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0x78))) (*RTD+120*) (Z_to_bv 64 (addr! (AddrU.d___libc + 0x38))) (*RLIBC+56*) (Z_to_bv 64 (addr! (AddrU.d_builtin_tls + 0xd8))) (*RTD+216*) z64)
    /\ rw_cells rsegs m' RLIBC (libc_cells (Z_to_bv 8 1) auxvp (Z_to_bv 64 224) (Z_to_bv 64 8) page_size)
    (* __thread_list_lock; main_tls = {next,image,len,size = 0; align = 8; offset = 0} *)
    /\ rw_cells rsegs m' RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]
    /\ rw_cells rsegs m' RSYSINFO [C8 sysinfo]
    /\ rw_cells rsegs m' RDEFSTACK [C4 (Z_to_bv 64 0x20000)]
    /\ rw_cells rsegs m' RGOT_DYNAMIC [C8 z64]
    /\ (0 < t < 4194304)%Z.

Lemma rinit_tls_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (sysinfo page_size auxvp : word),
  stk rsegs m lo (bv_unsigned sp) ->
  (* aux[AT_PHDR], aux[AT_PHENT], aux[AT_PHNUM] *)
  rw_cells rsegs m (bv_unsigned a0 + 24) [C8 (Z_to_bv 64 (addr! (AddrU.img_lo + 0x40))); C8 (Z_to_bv 64 56); C8 (Z_to_bv 64 10)] ->
  rw_cells rsegs m RTD (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) ->
  rw_cells rsegs m RLIBC (libc_cells (Z_to_bv 8 0) auxvp z64 z64 page_size) ->
  rw_cells rsegs m RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64] ->
  rw_cells rsegs m RSYSINFO [C8 sysinfo] ->
  rw_cells rsegs m RDEFSTACK [C4 (Z_to_bv 64 0x20000)] ->
  rw_cells rsegs m RGOT_DYNAMIC [C8 z64] ->
  mem_inv rsegs m ->
  (lo <= bv_unsigned sp - 64)%Z -> (AddrU.img_hi <= lo)%Z ->
  (bv_unsigned sp <= bv_unsigned a0)%Z -> (bv_unsigned a0 + 48 <= 2^64)%Z ->
  impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid)
       (epost (rinit_tls_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo sysinfo auxvp page_size m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrU.f_static_init_tls) fc None m (seg_rom rsegs)).
Proof.
  intros until auxvp. intros ST AUX TDC LC MT SI DS GD MI LO LOLO A0LO A0HI.
  unfold td_cells, libc_cells in *.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (RTD, (addr! (AddrU.d_builtin_tls + 0xe0))); (AddrU.d_main_tls, AddrU.d_exit__exit_lock); (RLIBC, AddrU.d___hwcap)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  apply impl_enode.
  carve_frame 64%nat ST.
  (* prologue, constants, then the phdr walk (10 headers, all decisions on image literals) *)
  (*     (             ,            ): the walk in pieces (one steps_to was 3.6 s u): the prologue to the loop head
     + 0x88, three headers per sentence (AT_PHNUM = 10), then the 10th header and the loop's exit *)
  steps_to (addr! (AddrU.f_static_init_tls + 0x20))%Z.   (* the frame's seven saves *)
  steps_to (addr! (AddrU.f_static_init_tls + 0x88))%Z.
  do 3 (astep; steps_to (addr! (AddrU.f_static_init_tls + 0x88))%Z).
  do 3 (astep; steps_to (addr! (AddrU.f_static_init_tls + 0x88))%Z).
  do 3 (astep; steps_to (addr! (AddrU.f_static_init_tls + 0x88))%Z).
  steps_to (addr! (AddrU.f_static_init_tls + 0xd8))%Z.
  (* no PT_TLS: main_tls sizes, libc.tls_size/align, builtin_tls, dtv, td->self, __set_thread_area *)
  steps_to (addr! (AddrU.f_static_init_tls + 0x1a0))%Z.   (*      split at the tls-size check's target *)
  steps_to (addr! (AddrU.f_static_init_tls + 0x25c))%Z.
  (* set_tid_address *)
  step_ecall.
  split. { at_node_solve. }
  intros rsp t Hdec. apply dec_set_tid_Some in Hdec. destruct Hdec as [ci [-> Ht]].
  sys_nret.
  steps_to (addr! (AddrU.f_static_init_tls + 0x2ac))%Z.
  release_frame FR ST (bv_unsigned sp). astep.
  unfold rinit_tls_post, td_cells, libc_cells. cbv delta [Fork.PID_MAX_ENVELOPE] in Ht. sys_finish; lia.
Qed.
