(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase11 — the switch's case 11, gzprintf, on gzio_fuzzer's PATCHED ASan harness

    [case11A : case_stmtA 11]: the selector byte mod 5 picks 11/0 "%d", 11/1 "%f", 11/2 "%c" (GzAH/HarnessCase11S),
    11/3 "%s" of a cell (GzAH/HarnessCase113) or 11/4, the cell as the format (GzAH/HarnessCase114); with no byte left,
    11/1's default (gzprintf(file, "%f", 1.0)).  Each call is the refund-form [gzprintf_stmtAr]: its charge within the handle's potential and the table's entry ([CR_PRINTF_A]), its refund the potential of
    the handle it returns ([HPOT_BACK]); the five texts exist and are at most 80 bytes ([PFS_A], plain HarnessCase11's
    [pf_some]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit
  ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA I_alloca GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzSzA GzWriteContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA HarnessWalkS
  HarnessCase11W HarnessCase11S HarnessCase113 HarnessCase114.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Case11.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable cl_push : Cl -> Z * nat -> Cl.
Variable wr_ok : St -> Z -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
(** The write side's credit terms (GzAW/GzCreditA). *)
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
Hypothesis STKV : forall fn, stack_of fn + 0x10200 <= FUZZ_STACK_GZ.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law asegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law asegs addr zri iblocks.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Hypothesis APOIS : alloca_poison_contract RT.
Hypothesis AUNPOIS : allocas_unpoison_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
Hypothesis VLA_OPEN_Z : forall B (v : vla) (k : list Z -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA asegs node nstep obsF (k (vla_bytes v [])) s Q cf ->
  implMA asegs node nstep obsF (gbind gops (h_vla_open hops (VZero v)) k) s Q cf.
Hypothesis VLA_CLOSE_A : forall B (k : unit -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA asegs node nstep obsF (k tt) s Q cf -> implMA asegs node nstep obsF (gbind gops (h_vla_close hops) k) s Q cf.
Hypothesis PC_PRINTF : pc_of FGzprintf = HW_GZPRINTF.
Hypothesis GZPRINTF : gzprintf_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C K phi PHI0.
Hypothesis CR_PRINTF_A : forall (f : option G) (n : Z), 0 <= n <= GzPrintf.SN_TEXT_MAX ->
  gz_room f GzPrintf.SN_TEXT_MAX -> mode_ok f -> api_ok f ->
  cr_flusho C K phi PHI0 (cr_of FGz_init) f + (C + K) * n + 1 + 2 * cr_of FGz_error <= hpot f + cr_of FGzprintf.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo C K phi f.
Hypothesis PFS_A : pf_someA gops.

Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

(** Case 11, gzprintf: the selector byte mod 5 picks "%d", "%f", "%c", "%s" or the input as the format. *)
Lemma case11A : case_stmtA 11.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 11)) with (wz 0x866cc) in HA.
  cbn [calls_of].
  destruct d' as [|e d1].
  - (* no selector byte: "%f" of 1.0 *)
    cbn [dec_op_body byte_map fst snd run_op_p run_op].
    replace (4 <=? zlen (@nil Z)) with false by reflexivity.
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    eapply c11_noneA; eassumption.
  - pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & DRNG & _).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (DP2 : dp + zlen (b :: e :: d1) - zlen d1 = dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    assert (Hm : e mod 5 = 0 \/ e mod 5 = 1 \/ e mod 5 = 2 \/ e mod 5 = 3 \/ e mod 5 = 4)
      by (pose proof (Z.mod_pos_bound e 5 ltac:(lia)); lia).
    cbn [dec_op_body byte_map fst snd].
    destruct Hm as [Hm|[Hm|[Hm|[Hm|Hm]]]]; rewrite Hm; cbn [fst snd run_op_p run_op].
    + (* 11/0, "%d" *)
      rewrite DP2. eapply c11_0A; eassumption.
    + (* 11/1, "%f" *)
      rewrite DP2. eapply c11_1A; eassumption.
    + (* 11/2, "%c" *)
      rewrite DP2. eapply c11_2A; eassumption.
    + (* 11/3, "%s" of a cell *)
      destruct d1 as [|e2 d2].
      * cbn [size16_or8 fst snd]. rewrite DP2.
        eapply c11_3A_0; eassumption.
      * cbn [size16_or8 fst snd].
        replace (dp + zlen (b :: e :: e2 :: d2) - zlen d2) with (dp + zlen [b; e; e2])
          by (unfold zlen; cbn [length]; lia).
        eapply c11_3A_e; eassumption.
    + (* 11/4, the input as the format *)
      destruct d1 as [|e2 d2].
      * cbn [size16_or8 fst snd]. rewrite DP2.
        eapply c11_4A_0; eassumption.
      * cbn [size16_or8 fst snd].
        replace (dp + zlen (b :: e :: e2 :: d2) - zlen d2) with (dp + zlen [b; e; e2])
          by (unfold zlen; cbn [length]; lia).
        eapply c11_4A_e; eassumption.
Qed.

End Case11.
