(** * W5D.MallocCoreJ — the core-to-wrapper bridge for the HTOP slots MALLJ / FREEJ (      ,           ;
      g-residue        s2, booked to              ).  NEW.
    The RTB lift owners (              malloc;               free) may state their J contracts at the CORE model
    acts (ZL2/RtMSpecA's a_malloc_k / a_free_k), as [malloc_coreJ] / [free_coreJ] below.  Each is W5D/DrvContractsJ's
    malloc_implJ / free_implJ word for word, with the core's own result (an address) in place of the wrapper's
    pointer.  Then:
    - [malloc_implJ_of_core]: any wrapper `p <- core n ;; ret (Some (wrap p))` with `paddr (wrap p) = p` meets
      malloc_implJ.  raw_mallocA is the case wrap := bA, paddr := snd (fst _); g_malloc_sA is wrap := (bA p, p);
    - [free_implJ_of_core]: any wrapper `fun q => core (paddr q)` meets free_implJ.  raw_freeA is
      paddr := snd (fst _); g_free_sA is paddr := gaddr.
    So the HTOP slots at raw_mallocA / raw_freeA follow from the core contracts, and g-residue's init / end twins at
    g_malloc_sA / g_free_sA follow from the same ones.  The HTOP slots do not move. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ITree Nodes RzCPS NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvContractsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.DrvContractsJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
Local Notation asegs := RtImageA.rta_psegs.
Import ListNotations.
Open Scope Z_scope.

Section MCore.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type} (get_so : St -> stdout_st).

Local Notation JMs := (JM step nexit silent MR RT (St := St)).

(** MALLOC at the core: malloc_implJ with the result an address *)
Definition malloc_coreJ (core : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St Z) : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (n lo : Z),
  1 <= n <= 2 ^ 30 -> a0 = Z_to_bv 64 n -> tp = Z_to_bv 64 TP_A ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  JMs (core n) st
    (fun p st' Σ' ms' => exists (m' : mem),
       ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms'
       /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
       /\ wr_at asegs m' p n /\ acc asegs m' p n
       /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n
       /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
       /\ get_so st' = get_so st)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_malloc m).

(** FREE at the core: free_implJ with the argument an address *)
Definition free_coreJ (core : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St unit) : Prop :=
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St) (a n lo : Z),
  In (a, n) (rt_live RT Σ) -> a0 = Z_to_bv 64 a -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  JMs (core a) st
    (fun _ st' Σ' ms' => exists (v : word) (m' : mem),
       ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ') (rt_frames RT Σ) (bv_unsigned sp) m m'
       /\ rt_live RT Σ' = live_remove a (rt_live RT Σ) /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ
       /\ get_so st' = get_so st)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc e_free m).

(** the malloc wrappers: bind the core, return the wrapped pointer *)
Lemma malloc_implJ_of_core : forall (core : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St Z) {ptrD : Type} (wrap : Z -> ptrD) (paddr : ptrD -> Z),
  (forall p, paddr (wrap p) = p) -> malloc_coreJ core ->
  malloc_implJ step nexit silent MR RT get_so (fun n => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mbind (core n) (fun p => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.mret (Some (wrap p)))) paddr.
Proof.
  intros core ptrD wrap paddr HW HC. unfold malloc_implJ. intros.
  (* lo appears in the core's post only, which meets JM_bind's open Q1, so eassumption fixes it from call_ok *)
  eapply (JM_bind step nexit silent MR RT); [eapply HC; eassumption|].
  intros p st' Σ' ms' (m' & HP). apply JM_ret. exists (wrap p), m'. rewrite !HW. split; [reflexivity| exact HP].
Qed.

(** the free wrappers: the core at the pointer's address *)
Lemma free_implJ_of_core : forall (core : Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St unit) {ptrD : Type} (paddr : ptrD -> Z),
  free_coreJ core -> free_implJ step nexit silent MR RT get_so (fun q => core (paddr q)) paddr.
Proof.
  intros core ptrD paddr HC. unfold free_implJ. intros. eapply HC; eassumption.
Qed.
End MCore.

(** ** The four instances: the HTOP slots' raw forms and g-residue's g_ forms, at ZL2/RtMSpecA's acts.
    (fun q => snd (fst q)) is AsmTopRtJ.paddrA; snd is RtMSpec.gaddr, both by conversion. *)
Section Inst.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.

Lemma mallj_raw_of_core : malloc_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k ->
  malloc_implJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.raw_mallocA (fun q : bptr => snd (fst q)).
Proof.
  intros HC.
  exact (malloc_implJ_of_core step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA (fun q : bptr => snd (fst q))
           (fun p => eq_refl) HC).
Qed.

Lemma freej_raw_of_core : free_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k ->
  free_implJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.raw_freeA (fun q : bptr => snd (fst q)).
Proof. intros HC. exact (free_implJ_of_core step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k (fun q : bptr => snd (fst q)) HC). Qed.

Lemma mallj_g_of_core : malloc_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k ->
  malloc_implJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_malloc_sA (fun q : gptr => snd q).
Proof.
  intros HC.
  exact (malloc_implJ_of_core step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k (fun p => (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p)) (fun q : gptr => snd q)
           (fun p => eq_refl) HC).
Qed.

Lemma freej_g_of_core : free_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k ->
  free_implJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_free_sA (fun q : gptr => snd q).
Proof. intros HC. exact (free_implJ_of_core step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k (fun q : gptr => snd q) HC). Qed.
End Inst.
