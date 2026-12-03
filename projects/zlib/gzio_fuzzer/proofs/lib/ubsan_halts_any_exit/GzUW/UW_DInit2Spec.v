(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zlib_iface Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzUW Require Import UW_DInit2 UW_DInstance UW_DEndBr UW_DInit2Call.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.GzU Require UGzInit.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section DInit2Spec.
Context {St ptr IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr (dstate ptr) IS.
Variable cpc_of : gz_callee -> Z.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable dinv : deflate_state -> Prop.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.

Hypothesis MALLOC : malloc_spec usegs gops cpc_of cstack_of addr env frame.
Hypothesis L_align : law_owned_align addr env.
(** [UW_DInit2Call.dinit2_call]'s hypotheses: malloc's and free's pcs, free and fresh, the env laws, and
    ' invariant of the fresh state *)
Hypothesis CPC_MALLOC : cpc_of CMalloc = 0x27ff8.
Hypothesis CPC_FREE : cpc_of CFree = 0x27eb8.
Hypothesis FREE : free_spec usegs gops cpc_of cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec usegs gops addr.
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_loc : law_frame_local usegs env frame.
Hypothesis L_refl : law_frame_refl frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x63000.
Hypothesis L_loimg : law_lo_img env 0x63000.
(** owned blocks are not at address 0 (GzEnv.g_owned_pos) *)
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis DINV_INIT : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  0 <= lv <= 9 -> 0 <= strategy <= 4 -> dinv (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
(** the instance: deflateInit2_'s pc and stack budget (its 64- and 96-byte frames before malloc and free, 192
    bytes for deflateReset), gd_init2 as [UW_DInstance.gd_init2_of] with the gz layer's malloc / free / fresh *)
Hypothesis CPC_INIT2 : cpc_of CDeflateInit2_ = Z_DINIT2U.
Hypothesis STK_INIT2M : 80 + cstack_of CMalloc <= cstack_of CDeflateInit2_.  (* 1.4: frame 80 *)
Hypothesis STK_INIT2F : 112 + cstack_of CFree <= cstack_of CDeflateInit2_.  (* 1.4 *)
Hypothesis STK_INIT2R : 192 <= cstack_of CDeflateInit2_.
Hypothesis STK_MALLOC : 0 <= cstack_of CMalloc.
Hypothesis STK_FREE : 0 <= cstack_of CFree.
Hypothesis GINIT2 : forall level strategy,
  gd_init2 gops level strategy = gd_init2_of (gmalloc gops) (gfree gops) (gfresh gops) level strategy.

(** malloc's block is owned after the call, so it is 16-aligned. *)
Lemma malloc16_of : malloc16_spec gops cpc_of cstack_of addr env frame.
Proof using L_align MALLOC.
  intros O n Hn. unfold call_contract. intros until lo. intros ENV PRE LO SP16 FRM.
  eapply implM_mono; [exact (MALLOC O n Hn ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                               s10 s11 t3 t4 t5 t6 F fc m c s lo ENV PRE LO SP16 FRM)|].
  intros r s' ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' &
                   E & FC & ENV' & FR & KP & R).
  exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m'.
  split; [exact E|]. split; [exact FC|]. split; [exact ENV'|]. split; [exact FR|]. split; [exact KP|].
  destruct r as [p|]; [| exact R].
  destruct R as (EA & P0 & P63 & WR & BY & PFR).
  change (env c s' m' ((p, n) :: O) sp tp lo) in ENV'.
  pose proof (L_align _ _ _ _ _ _ _ ENV') as AL. unfold fp_of in AL. cbn [map fst snd] in AL.
  apply Forall_cons_iff in AL. destruct AL as [AL _]. cbn [fst] in AL.
  split; [exact EA|]. split; [exact P0|]. split; [exact P63|]. split; [exact AL|]. split; [exact WR|].
  split; [exact BY| exact PFR].
Qed.

Theorem dinit2_spec_ok :
  dinit2_spec usegs gops cpc_of cstack_of addr (zrdf addr dinv) d_tin d_tout dblocks env frame.
Proof using GINIT2 STK_FREE STK_MALLOC STK_INIT2R STK_INIT2F STK_INIT2M CPC_INIT2 DINV_INIT L_relro L_sp L_pos L_loimg L_img L_heap L_above L_mono L_trans L_refl L_loc L_pop L_push L_own L_perm L_sep L_stk L_mi FRESH FREE CPC_FREE CPC_MALLOC L_align MALLOC.
  unfold dinit2_spec, call_contract.
  intros O S ni ai ti no ao to level strategy p1 p2 jmsg jstate jrest Kx RL RS S0 S16 DJ OW.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZP & -> & -> & -> & -> & -> & -> & -> & -> & KO) LOSP SP16 FRM.
  rewrite GINIT2, CPC_INIT2. unfold GZD_ZVERSION, ZSTREAM_SIZE in *.
  pose proof malloc16_of as M16. pose proof (UGzInit.version_bytes m (L_mi _ _ _ _ _ _ _ ENV)) as VER.
  eapply implM_mono.
  { eapply dinit2_call with (O := O) (S := S) (ni := ni) (ai := ai) (ti := ti) (no := no) (ao := ao) (to := to)
      (level := level) (strategy := strategy) (V := 0x10427) (p1 := p1) (p2 := p2) (jmsg := jmsg) (jstate := jstate)
      (jrest := jrest) (Kx := Kx); try eassumption; lia. }
  intros r s' ms' P. eapply gz_post_monoK; [| | exact P]; [intros m' KP; exact KP|].
  intros [d|rc] s'' m' a0' _ H; unfold dinit2_R in H; cbv beta iota in H |- *; [| exact H].
  destruct H as (A & B & C & E & G & L & I & J & K).
  exact (conj A (conj B (conj C (conj E (conj (conj G (fun _ => L)) (conj I (conj J K))))))).
Qed.

End DInit2Spec.
