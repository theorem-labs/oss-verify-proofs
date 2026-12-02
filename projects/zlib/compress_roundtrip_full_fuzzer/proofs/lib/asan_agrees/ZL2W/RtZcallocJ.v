(** * ZL2W.RtZcallocJ — zlib DEFAULT allocator at J (              ,           ;                  (i): the
      default-allocator J twins for FUZZJ (B)).  NEW.
    zcalloc (W5A/A/Z_dimgA ZA_ZCALLOC        ): mul a0, a2, a1; slli / srli 32 (the uInt product); j malloc.
    zcfree (ZA_ZCFREE        ): mv a0, a1; j free.  Both are frameless TAIL calls, so malloc / free return straight to
    zlib caller: [zcallocJ] / [zcfreeJ] are the evt stretch by JM_evt, then the malloc / free core by JM_bind (the
    harness twin is                         , over rt_zalloc own 16-byte frame).  The model acts are RtMSpecA
    zcalloc_sA (g_malloc_sA: a_malloc_k, then Some (bA p, p)) and a_free_k.  The trace ASan collects is the caller
    return address alone ([unwind_ok ra s0 sp], a premise: ALLOC_RAS holds deflateInit2_ five zalloc sites). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA ITree Nodes RzCPS Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import Prelim Canon Stdio Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJAProofs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.MallocCoreJ.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA.
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)

(** ** 1. The two stretches *)
Lemma zcalloc_w : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (x y : Z),
  a1 = wz x -> a2 = wz y -> 0 <= x -> 0 <= y -> x < 2 ^ 32 -> y < 2 ^ 32 -> x * y < 2 ^ 32 ->
  evt asegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (x * y)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3 t4 t5 t6) F (wz e_malloc) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ZCALLOC) fc None m (seg_rom asegs)).
Proof.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m x y -> -> X0 Y0 XL YL XY.
  unfold ZA_ZCALLOC, e_malloc.
  zstep. zstep. zstep. zstep.
  assert (E : ((y mod 18446744073709551616 * (x mod 18446744073709551616)) mod 18446744073709551616) mod 4294967296 = x * y).
  { assert (Hx : x < 4294967296) by (clear - X0 Y0 XY XL; lia). assert (Hy : y < 4294967296) by (clear - X0 Y0 XY YL; lia).
    rewrite (Z.mod_small x) by lia. rewrite (Z.mod_small y) by lia.
    rewrite (Z.mod_small (y * x)) by nia. rewrite (Z.mod_small (y * x)) by nia. apply Z.mul_comm. }
  lazymatch goal with |- context [Z_to_bv 64 (?t mod 4294967296)] =>
    assert (E2 : t mod 4294967296 = x * y) by (rewrite Z.mod_small by nia; apply Z.mul_comm);
    rewrite E2 end.
  apply evt_done. reflexivity.
Qed.

Lemma zcfree_w : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  evt asegs (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                     s10 s11 t3 t4 t5 t6) F (wz e_free) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz ZA_ZCFREE) fc None m (seg_rom asegs)).
Proof.
  intros. unfold ZA_ZCFREE, e_free.
  zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** ** 2. At J *)
Section ZCJ.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis MALLC : malloc_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_malloc_k.
Hypothesis FREEC : free_coreJ step nexit silent MR RT ps_so OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k.

Local Notation JMs := (JM step nexit silent MR RT (St := PState)).

(** the post: malloc's, at zcalloc_sA's result Some (bA p, p) *)
Definition zcallocJ_post (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc : bv 32)
    (n lo : Z) (m : mem) (st : PState) : option gptr -> PState -> rts RT -> machine_state -> Prop :=
  fun q st' Σ' ms' => exists (p : Z) (m' : mem),
    q = Some (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.bA p, p)
    /\ ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 p) fc m' ms'
    /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
    /\ wr_at asegs m' p n /\ acc asegs m' p n
    /\ rt_live RT Σ' = (p, n) :: rt_live RT Σ /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
    /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ - mcost n
    /\ 0 < p /\ p mod 16 = 0 /\ p + n < USTACK_TOP
    /\ ps_so st' = ps_so st.

Theorem zcallocJ :
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (x y n lo : Z),
  a1 = wz x -> a2 = wz y -> 0 <= x -> 0 <= y -> x < 2 ^ 32 -> y < 2 ^ 32 -> x * y = n -> 1 <= n <= 2 ^ 30 -> tp = Z_to_bv 64 TP_A ->
  Z.of_nat (length (rt_live RT Σ)) < LIVE_MAX -> mcost n <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA n) st (zcallocJ_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc n lo m st) Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              ZA_ZCALLOC m).
Proof.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st x y n lo.
  intros EA1 EA2 X0 Y0 XL YL XYN HN HTP LIVB CRED ART0 MI0 COK UWO.
  pose proof (zcalloc_w ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m x y
                EA1 EA2 X0 Y0 XL YL ltac:(lia)) as W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [unfold entry_st; exact W|]. clear W.
  intros ms1 ->. rewrite XYN.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.zcalloc_sA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.g_malloc_sA.
  eapply (JM_bind step nexit silent MR RT).
  { apply (MALLC Σ ra sp gp tp t0 t1 t2 s0 s1 (wz n) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st n lo
             HN eq_refl HTP LIVB CRED ART0 MI0 COK UWO). }
  intros p st2 Σ1 ms2 (m2 & RS2 & AFT2 & PRES2 & WR2 & ACC2 & LV1 & FRS1 & SP1 & VSH1 & CR1 & P0 & P16 & PT & SO2).
  apply JM_ret. unfold zcallocJ_post.
  exists p, m2. split; [reflexivity|]. split; [exact RS2|]. split; [exact AFT2|]. split; [exact PRES2|].
  split; [exact WR2|]. split; [exact ACC2|]. split; [exact LV1|]. split; [exact FRS1|]. split; [exact SP1|].
  split; [exact VSH1|]. split; [exact CR1|]. split; [exact P0|]. split; [exact P16|]. split; [exact PT| exact SO2].
Qed.

(** zcfree(opaque, p): free's post at a_free_k *)
Theorem zcfreeJ :
  forall (Σ : rts RT) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (a n lo : Z),
  In (a, n) (rt_live RT Σ) -> a1 = Z_to_bv 64 a -> tp = Z_to_bv 64 TP_A ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo -> unwind_ok ra s0 sp ->
  JMs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.a_free_k a) st
    (fun _ st' Σ' ms' => exists (v : word) (m' : mem),
       ret_st ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v fc m' ms'
       /\ rt_after_f RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ') (rt_frames RT Σ) (bv_unsigned sp) m m'
       /\ rt_live RT Σ' = live_remove a (rt_live RT Σ) /\ rt_frames RT Σ' = rt_frames RT Σ
       /\ rt_sp0 RT Σ' = rt_sp0 RT Σ /\ rt_vsh RT Σ' = rt_vsh RT Σ /\ rt_credit RT Σ' = rt_credit RT Σ
       /\ ps_so st' = ps_so st)
    Σ (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
              ZA_ZCFREE m).
Proof.
  intros Σ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st a n lo.
  intros INa EA1 HTP ART0 MI0 COK UWO.
  pose proof (zcfree_w ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m) as W.
  eapply (JM_evt step nexit silent MR RT (af_mat_stable RT AF) MR_mat); [unfold entry_st; exact W|]. clear W.
  intros ms1 ->.
  exact (FREEC Σ ra sp gp tp t0 t1 t2 s0 s1 a1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st a n lo
           INa EA1 HTP ART0 MI0 COK UWO).
Qed.
End ZCJ.
