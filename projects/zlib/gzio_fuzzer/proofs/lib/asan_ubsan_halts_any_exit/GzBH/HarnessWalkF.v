(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require R_unwind_chain.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzClose GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB I_alloca.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBS Require Import GzCloseContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessPreP HarnessLoopP HarnessAfterP HarnessEpiP HarnessPreF HarnessModeB HarnessWalkW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section WalkF.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable hops : h_ops (@M St).
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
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
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
(** The open handle's potential (HarnessDefsP's [hpot]): none before gzopen. *)
Variable hpot : option G -> Z.
Hypothesis HPOTN : hpot None = 0.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.

(** The laws of the instance's relations. *)
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis CLSP : law_client_sp client.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis LFD : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis LAWC : law_A_client addr env client cl_live cl_frames RT.
Hypothesis L_ssp : forall c s sp, client c s sp D_iface.SSP_GUARD 8.
Hypothesis LAWCL : law_A_cl env cl_live.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Variables (wr_ok rd_eof : St -> Z -> Prop).
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

(** The runtime's calls and facts. *)
Hypothesis SM2 : stack_malloc_contract RT 2.
Hypothesis MCP : memcpy_icontract RT e_asan_memcpy.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis APOIS : alloca_poison_contract RT.
Hypothesis AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at bsegs m f (fs_size k - 8) /\ wr_at bsegs m (shad f) (fs_size k / 8).
Hypothesis ACCT : forall (Σ : rts RT) (m : mem), ART RT Σ m -> acc bsegs m HW_TPL 12.

(** The prologue's calls (gA_mkstemp_stmtA, gA_close_stmtA at the forced instance). *)
Variable mk_stk : Z.
Hypothesis MKSTK : 0 <= mk_stk <= 0x3f0dc.
Hypothesis MKSTEMP : mkstemp_stmtA gops addr env frame client cl_live cl_frames RT nstep mk_stk.
Hypothesis CLOSE : close_stmtA gops addr env frame cl_live cl_frames RT nstep.

(** The mode cell: the model's zero-initialized cell, a pure return. *)
Hypothesis VLA_Z : forall v, h_vla_open hops (VZero v) = gret gops (vla_bytes v []).

(** The loop's operations. *)
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot cs.

(** The epilogue's calls (HarnessEpiP's hypotheses; gA_remove_stmtA at the forced instance). *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Hypothesis GZCLOSE : gzclose_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame cl_live cl_frames rd_eof wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis PC_CLOSE : pc_of FGzclose = HW_GZCLOSE.
Hypothesis CR_CLOSE_A : forall f : option G, gz_room f 0 -> mode_ok f -> api_ok f ->
  cr_close cr_of crC crK crphi crPHI0 f <= hpot f + cr_of FGzclose.
Hypothesis REMOVE : forall (O : list (ptr * Z)) (P : Z),
  call_contract_A addr env frame cl_live cl_frames RT nstep HW_REMOVE 32 0 0 0 O (remove_path gops hops GZIO_NAME)
    ERRNO_IV [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at bsegs m P (gz_bytes (GZIO_NAME ++ [0]))
                                     /\ exists v, rw_cells bsegs m D_defs.ERRNO_A [C4 v])
    (fun _ _ _ _ => [])
    (fun _ _ m' _ => exists v, rw_cells bsegs m' D_defs.ERRNO_A [C4 v]).
Hypothesis TAIL : epi_tailA gops hops addr env frame cl_live cl_frames RT nstep cl_push.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
(** gzclose's live chunks and what a handle owns fit the harness's live room together (HarnessEpiP's). *)
Hypothesis LV_CLOSE : (lv_of FGzclose <= 24)%nat.
Hypothesis OWN26 : forall f : option G, (length (owned dblocks iblocks f) <= 26)%nat.

Local Notation hgoA :=
  (hgoA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation goretA :=
  (goretA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).

Hypothesis GO_STEPF : forall (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (rsav : list word) (sp1 f Data : Z) (d mc : list Z) (s : St) (cf : config),
  nth 12 rsav (wz 0) = wz harness_ret_A -> R_unwind_chain.fp_stop usp (bv_unsigned (nth 11 rsav (wz 0))) ->
  hgoA c s0st m00 Σ0 lo usp gp tp rsav sp1 f Data d mc s cf ->
  implMA bsegs node nstep obsF (gzopen gops GZIO_NAME (upto_nul mc)) s
    (goretA c s0st m00 Σ0 lo usp gp tp rsav sp1 f Data d) cf.

(** gzio's harness contract, forced. *)
Theorem fuzz_gzF_proof : fuzz_gz gops hops gfuel addr env frame client cl_live cl_frames RT nstep.
Proof.
  unfold fuzz_gz.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         Σ PMc cf d Data ENV LOU A16 FRM Era FPS Ea0 Ea1 DATA DRNG CLI DPOS DLO DLEN _ INC ENO SSP FDO MST ART0 COK
         CEIL0 BFK BCR BLV HA.
  assert (Esp : wz (bv_unsigned sp) = sp) by apply wa_unsigned_id.
  apply (implMA_mono bsegs node nstep obsF _ s
           (hpostA addr env frame cl_live cl_frames RT ra (wz (bv_unsigned sp)) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
              s11 c s m lo Σ)).
  2: { intros r0 s0' c0' H. unfold hpostA in H. rewrite Esp in H. exact H. }
  unfold fuzz_one_p. cbv zeta.
  (* mkstemp and close, to close's return *)
  eapply (pro_headF gops addr env frame client cl_live cl_frames cl_push RT AF nstep Hnobs GBIND mk_stk SM2 MCP AFW
            ACCT Hlaws LAWK Hpush MKSTEMP CLOSE MKSTK LFD CLAWS L_csub CLSP LAWC L_ssp
            ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
            Σ PMc cf d Data); try eassumption.
  2: { (* a refused mkstemp: the early return (HarnessEpiP's [epi_earlyA]); the cell at sp1 + 48 is junk there *)
       intros sp1 f j48 s1' m1 Σ1 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 fc1 cf1 HW1 _ FRM1 HA1.
       eapply epi_earlyA; eassumption. }
  intros sp1 f s1' m1 Σ1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F1 fc1 cf1 HW1 SSP1 FRM1 HA1.
  unfold fuzz_rest_p. cbv zeta.
  (* the mode cell, to gzopen's entry *)
  apply (igbA gops nstep Hnobs GBIND _ _ (h_vla_open hops (VZero (p_mode (dec_plan d)))) _ s1'
           (hgoA c s m Σ lo (bv_unsigned sp) gp tp (rsav_ofP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp1 f Data d)).
  { exact (mode_go gops hops addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
             cl_push RT AF nstep Hnobs cr_of hpot HPOTN GRET Hlaws Hpush LAWK CLSP L_csub APOIS MSET MCP VLA_Z
             c s m Σ lo (bv_unsigned sp) tp (rsav_ofP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp1 f s1' m1 Σ1 Data d
             gp t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' (wz (f + 32)) (wz (-8)) s9 s10 s11 t3' t4' t5' t6' F1 fc1 cf1
             HW1 SSP1 FRM1 HA1). }
  intros mc s2' cf2 HG. cbv beta.
  (* gzopen, to its return *)
  apply (igbA gops nstep Hnobs GBIND _ _ (gzopen gops GZIO_NAME (upto_nul mc)) _ s2'
           (goretA c s m Σ lo (bv_unsigned sp) gp tp (rsav_ofP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp1 f Data d)).
  { exact (GO_STEPF c s m Σ lo (bv_unsigned sp) gp tp (rsav_ofP ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) sp1 f Data
             d mc s2' cf2 Era FPS HG). }
  intros r s3' cf3 (vsh & m3 & Σ3 & j8 & j72 & file & ra3 & t03 & t13 & t23 & a13 & a23 & a33 & a43 & a53 & a63 & a73
                    & s33 & s43 & s63 & s73 & s83 & s103 & s113 & t33 & t43 & t53 & t63 & F3 & fc3 & HW3 & FRM3 & OPEN3
                    & HA3).
  cbv beta.
  (* gzopen's return, the loop and the epilogue (HarnessEpiP's [epi_proof] is HarnessDefsP's [epi_stmtA] itself) *)
  rewrite p_ops_dec_plan.
  exact (afterA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
           cl_push RT AF nstep Hnobs cr_of hpot GBIND GRET Hlaws Hzrd Hzri Hpush CASES
           (epi_proof gops hops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
              client cl_live cl_frames RT AF nstep Hnobs fk_of cr_of lv_of hpot GBIND Hlaws wr_ok rd_eof L_rd_env
              L_wr_env cl_push Hpush CLAWS crC crK crphi crPHI0 GZCLOSE PC_CLOSE CR_CLOSE_A REMOVE CRED STKB LV_CLOSE
              OWN26 LAWCL TAIL)
           [FGzopen] c s m Σ lo (bv_unsigned sp) gp tp ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 sp1 f vsh s3' m3 Σ3 r
           file (dp_of Data d) (rest_of d) j8 j72 ra3 t03 t13 t23 a13 a23 a33 a43 a53 a63 a73 s33 s43 s63 s73 s83 s103
           s113 t33 t43 t53 t63 F3 fc3 (fun _ => True) cf3 HW3 FRM3 OPEN3 fdfs_only_true mat_stable_true HA3).
Qed.

End WalkF.
