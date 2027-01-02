(** * MgS.Unlink —         (minigzip S2, 2026-11-03):    's __wrap_unlink (0x25180) on the 0003 candidate, against
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-ubsan) *)
(* reloc_lits: moved to the unpatched link (0004-ubsan) *)
    [GzStW.g_unlinkatW spath 0].

    The wrapper seals the path ([MgU.GzH.MuslSealMg.seal_spec]: "     <name>" is <name>) and tail-calls musl's unlink
    (0x2e52c): unlinkat(AT_FDCWD, path, 0) (a7 = 35, [Lib.Nodes] NUnlinkat), __syscall_ret, sext.w.  0, or -1 with
    errno set.  The model's path is the sealed one: [bytes_of spath = seal pb]. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Bytes ITree Nodes Decode SysStep MonadX Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import F_stdio_write.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzH Require Import MuslSys.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgS Require Import MKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Notation usegs := ImageU.usegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation b8 := (Z_to_bv 8).

Definition UNLINK_STACK : Z := 80.

Section WithCeiling.
Context {CE__ : Ceiling}.

Definition unlink_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) (st : GSt) : Z -> GSt -> machine_state -> Prop :=
  fun r st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (ev : word),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ a0 = wz (if r =? 0 then 0 else -1)
    /\ munch [(bv_unsigned sp - UNLINK_STACK, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)] m m'
    /\ wmono usegs m m' /\ mem_inv usegs m' /\ stk usegs m' lo (bv_unsigned sp)
    /\ rw_cells usegs m' (errno_addr tp) [C4 ev] /\ gs_p st' = gs_p st.

Section UnlinkProof.
  Variables (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
            (m0 : mem) (st : GSt) (lo : Z) (errv : word) (P : Z) (pb slack : list byte) (spath : list Z).
  Notation usp := (bv_unsigned sp).
  Notation POST := (unlink_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m0 st).

  Hypothesis ST0 : stk usegs m0 lo usp.
  Hypothesis GLO : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
  Hypothesis LO : lo <= usp - UNLINK_STACK.
  Hypothesis ERR : rw_cells usegs m0 (errno_addr tp) [C4 errv].
  Hypothesis TP : tp = wz MgU.MallocP.RMallocRep.RATP.
  Hypothesis MI0 : mem_inv usegs m0.
  Hypothesis SPHI : usp < 2 ^ 64.
  Hypothesis PATH : bytes_at usegs m0 P (pb ++ b8 0 :: slack).
  Hypothesis PNUL : ~ In (b8 0) pb.
  Hypothesis PPAD : (- (P + Z.of_nat (length pb) + 1)) mod 8 <= Z.of_nat (length slack).
  Hypothesis P1 : 1 <= P.
  Hypothesis PSEP : P + Z.of_nat (length pb) + 1 + Z.of_nat (length slack) <= lo \/ usp <= P.
  Hypothesis SPATH : bytes_of spath = pb.

  Lemma unlink_main : forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
    implM usegs (g_unlinkatW spath 0) st POST
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz P) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_unlink)) fc None m0 (seg_rom usegs)).
  Proof.
    intros until t6.
    pose proof (bytes_at_bound _ _ _ _ PATH) as PB. rewrite length_app in PB. cbn [length] in PB.
    assert (TPv : bv_unsigned tp = (symaddr (Symbols.Ubsan.s_builtin_tls + 0x24)%Z) + 164) by (rewrite TP; unfold MgU.MallocP.RMallocRep.RATP; apply unsigned_lit; lia).
    pose proof (munch_refl [(usp - 80, usp); (errno_addr tp, errno_addr tp + 4)] m0) as MU.
    pose proof (wmono_refl usegs m0) as WM.
    pose proof LO as LO'; unfold UNLINK_STACK in LO'.
    pose proof ST0 as ST; pose proof MI0 as MI; pose proof ERR as ERRs; pose proof PATH as PATHc.
    apply implM_steps.
    (* release build (mgz-w r6): no __wrap_unlink; the caller enters musl unlink *)
    (* unlink: unlinkat(AT_FDCWD, path, 0) *)
    carve_frame 16%nat ST.
    lazymatch goal with H : rw_cells _ _ (usp + -16) _ |- _ => rename H into FRU end.
    do 6 zstep.
    apply evt_done; cbv beta.
    unfold g_unlinkatW; apply implM_get_cps.
    lazymatch goal with |- implM _ ?c _ _ _ => let c' := eval cbv beta zeta iota in c in change c with c' end.
    rewrite SPATH.
    lazymatch goal with |- context [0 =? ?x] => replace (0 =? x) with false by (vm_compute; reflexivity) end.
    lazymatch goal with |- implM _ (if ?g then _ else _) _ _ _ => destruct g eqn:G; [apply implM_unr|] end.
    apply implM_sysk.
    step_ecall; split.
    { at_node_red; split_spine;
        first [ reflexivity
              | exact PNUL
              | rewrite unsigned_lit by lia; eassumption
              | rewrite unsigned_lit by lia; apply (bytes_at_prefix_mg _ _ _ slack); rewrite <- app_assoc; eassumption
              | rewrite unsigned_lit by lia;
                pose proof (bytes_at_below _ _ _ _ MI PATH
                  ltac:(intro HnilP; apply (f_equal (@length _)) in HnilP; rewrite length_app in HnilP;
                        cbn [length] in HnilP; lia)) as HupP;
                rewrite length_app in HupP; cbn [length] in HupP; unfold UTOP in HupP; lia ]. }
    intros rsp v Hd. apply dec_rz_Some in Hd as [(e & -> & -> & He) | (-> & Hok & Hvr)];
      [ replace (- e =? 0) with false by (symmetry; apply Z.eqb_neq; lia); apply implM_ret;
        unfold efferr, eff0; sys_nret
      | (* #2049 (       m10): [zero_ok v] is [v =? 0] (GzH/GzioNodes) *)
        unfold zero_ok in Hok; apply Z.eqb_eq in Hok;
        subst v; cbv beta iota; replace (0 =? 0) with true by reflexivity;
        apply implM_bind_cps; apply implM_upd; unfold eff0; sys_nret ].
    (* both: __syscall_ret, sext.w, return *)
    all: zstep.
    all: call_sp sysret_spec; [ exact ST | eassumption | assumption | lia | left; lia | lia | ].
    all: try clear ST; rename PC into ST; rename POST into ERR2.
    all: unfold sysret_val, sysret_errno in *.
    all: lazymatch goal with
         | He : 1 <= ?e <= 4095 |- _ => rewrite (errno_of_errno_ret e) in * by lia
         | |- _ => rewrite (errno_of_lit 0) in * by lia
         end.
    all: do 4 zstep.
    all: release_frame FRU ST (bv_unsigned sp).
    all: try (apply evt_done; cbv beta; apply implM_ret).
    all: unfold unlink_post; sys_finish.
    all: try exact ERR2.
    all: try reflexivity.
    all: lazymatch goal with He : 1 <= ?e <= 4095 |- _ => replace (- e =? 0) with false by (symmetry; apply Z.eqb_neq; lia) end; reflexivity.
  Qed.

End UnlinkProof.

(** __wrap_unlink(path) on a NUL-terminated path whose sealed form is [spath]. *)
Definition unlink_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : GSt) (lo : Z) (errv : word)
         (P : Z) (pb slack : list byte) (spath : list Z),
    stk usegs m lo (bv_unsigned sp) -> (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo -> lo <= bv_unsigned sp - UNLINK_STACK ->
    rw_cells usegs m (errno_addr tp) [C4 errv] -> tp = wz MgU.MallocP.RMallocRep.RATP -> mem_inv usegs m ->
    bytes_at usegs m P (pb ++ b8 0 :: slack) -> ~ In (b8 0) pb ->
    (- (P + Z.of_nat (length pb) + 1)) mod 8 <= Z.of_nat (length slack) -> 1 <= P ->
    (P + Z.of_nat (length pb) + 1 + Z.of_nat (length slack) <= lo \/ bv_unsigned sp <= P) ->
    bytes_of spath = pb ->
    a0 = wz P ->
    implM usegs (g_unlinkatW spath 0) st
      (unlink_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m st)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr Symbols.Ubsan.s_unlink)) fc None m (seg_rom usegs)).

Theorem unlink_proof : unlink_stmt.
Proof.
  unfold unlink_stmt. intros until spath.
  intros ST GLO LO ERR TP MI PATH PNUL PPAD P1 PSEP SPATH ->.
  pose proof (bv_unsigned_in_range 64 sp) as SPHI. unfold bv_modulus in SPHI. cbn in SPHI.
  eapply unlink_main; try eassumption; lia.
Qed.

End WithCeiling.
