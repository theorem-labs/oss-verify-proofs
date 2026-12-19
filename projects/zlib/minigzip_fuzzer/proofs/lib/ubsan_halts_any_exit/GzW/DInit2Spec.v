(** * GzW.DInit2Spec — pc-deflate's [GzDeflCalls.dinit2_spec] from [DInit2Call.dinit2_call]
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    - [malloc16_of]: [DInit2Call]'s malloc16_spec (malloc's contract with a 16-aligned block) from
      [GzCallees.malloc_spec] and batch C's law_owned_align (every owned block 16-aligned).
    - [dinit2_spec_ok]: dinit2_spec at the instance's zrd / dblocks / d_tin / d_tout: [dinit2_call] at the version
      string [GZD_ZVERSION] (in the image's rodata, [GzP.GzInit.version_bytes]), the stream 16-aligned. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image Cells Step Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate RefDeflateInitLib RefDeflSafeI5b.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInit2 DInitKit DInstance DEndBr DInit2Call.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzInit.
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

Hypothesis MALLOC : malloc_spec psegs gops cpc_of cstack_of addr env frame.
Hypothesis L_align : law_owned_align addr env.
(** [DInit2Call.dinit2_call]'s hypotheses: malloc's and free's pcs, free and fresh, the env laws, and
    gz-deflate-arms' invariant of the fresh state *)
Hypothesis CPC_MALLOC : cpc_of CMalloc = (symaddr Symbols.Plain.s_default_malloc).
Hypothesis CPC_FREE : cpc_of CFree = (symaddr Symbols.Plain.s_free).
Hypothesis FREE : free_spec psegs gops cpc_of cstack_of addr env frame.
Hypothesis FRESH : gfresh_spec psegs gops addr.
Hypothesis L_mi : law_mem_inv psegs env.
Hypothesis L_stk : law_stk psegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_perm : law_perm env.
Hypothesis L_own : law_own_write psegs addr env frame.
Hypothesis L_push : law_push psegs addr env.
Hypothesis L_pop : law_pop psegs env.
Hypothesis L_loc : law_frame_local psegs env frame.
Hypothesis L_refl : law_frame_refl frame.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_loimg : law_lo_img env (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
(** owned blocks are not at address 0 (port-small's GzEnv.g_owned_pos) *)
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).
Hypothesis L_sp : law_sp_bound env.
Hypothesis L_relro : law_relro env RELRO_LO RELRO_HI.
Hypothesis DINV_INIT : forall b0 bw bp bh bb g0 gw gp gh gb cs lv strategy,
  0 <= lv <= 9 -> 0 <= strategy <= 4 -> dinv (dFg b0 bw bp bh bb g0 gw gp gh gb cs 2 15 8 lv strategy 8).
(** the instance: deflateInit2_'s pc and stack budget (its 80- and 112-byte frames before malloc and free),
    gd_init2 as [DInstance.gd_init2_of] with the gz layer's malloc / free / fresh *)
Hypothesis CPC_INIT2 : cpc_of CDeflateInit2_ = Z_DINIT2.
Hypothesis STK_INIT2M : 80 + cstack_of CMalloc <= cstack_of CDeflateInit2_.
Hypothesis STK_INIT2F : 112 + cstack_of CFree <= cstack_of CDeflateInit2_.
Hypothesis STK_MALLOC : 0 <= cstack_of CMalloc.
Hypothesis STK_FREE : 0 <= cstack_of CFree.
Hypothesis GINIT2 : forall level strategy,
  gd_init2 gops level strategy = gd_init2_of (gmalloc gops) (gfree gops) (gfresh gops) level strategy.

(** malloc's block is owned after the call, so it is 16-aligned. *)
Lemma malloc16_of : malloc16_spec gops cpc_of cstack_of addr env frame.
Proof.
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
  dinit2_spec psegs gops cpc_of cstack_of addr (zrdf addr dinv) d_tin d_tout dblocks env frame.
Proof.
  unfold dinit2_spec, call_contract.
  intros O S ni ai ti no ao to level strategy p1 p2 jmsg jstate jrest Kx RL RS S0 S16 DJ OW.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZP & -> & -> & -> & -> & -> & -> & -> & -> & KO) LOSP SP16 FRM.
  rewrite GINIT2, CPC_INIT2. unfold GZD_ZVERSION, ZSTREAM_SIZE in *.
  pose proof malloc16_of as M16. pose proof (GzInit.version_bytes m (L_mi _ _ _ _ _ _ _ ENV)) as VER.
  eapply implM_mono.
  { eapply dinit2_call with (O := O) (S := S) (ni := ni) (ai := ai) (ti := ti) (no := no) (ao := ao) (to := to)
      (level := level) (strategy := strategy) (V := (symaddr (Symbols.Plain.Sec.s_rodata + 0x260)%Z)) (p1 := p1) (p2 := p2) (jmsg := jmsg) (jstate := jstate)
      (jrest := jrest) (Kx := Kx); try eassumption; lia. }
  intros r s' ms' P. eapply gz_post_monoK; [| | exact P]; [intros m' KP; exact KP|].
  intros [d|rc] s'' m' a0' _ H; unfold dinit2_R in H; cbv beta iota in H |- *; [| exact H].
  destruct H as (A & B & C & E & G & L & I & J & K).
  exact (conj A (conj B (conj C (conj E (conj (conj G (fun _ => L)) (conj I (conj J K))))))).
Qed.

End DInit2Spec.
