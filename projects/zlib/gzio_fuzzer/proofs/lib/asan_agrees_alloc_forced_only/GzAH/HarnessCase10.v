(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzWriteContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA HarnessKitEA HarnessCase16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzflush's entry and the return address of the harness's call. *)
Definition ZA_GZFLUSH_P : Z := 0x8af14.
Definition C10_RA : Z := 0x86c3c.

Lemma c10_walk_0 : forall (sp1 usp f dp k file : Z) (b : Z) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2) -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt asegs
    (eq (MS (mkR (wz C10_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz 0) a2 a3 a4 a5 a6 a7
                 (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P) (wz (dp + 1)) (wz dp)
                 s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz ZA_GZFLUSH_P) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P) (wz (dp + 1)) (wz dp)
             s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x869c4) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR MI S0 SH. unfold c16_frame in FR. unfold ZA_GZFLUSH_P, C10_RA.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  change (zlen (@nil Z)) with 0. change (zlen [b]) with 1.
  zstep. if_true. zstep. zstep. zstep. apply evt_done. reflexivity.
Qed.

Lemma c10_walk_e : forall (sp1 usp f dp k file b e : Z) (d2 : list Z) (bsh : byte) (j0 j1 j2 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) F fc (m : mem),
  rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2) -> mem_inv asegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= 2 ^ 47 -> zlen (b :: e :: d2) < 2 ^ 31 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt asegs
    (eq (MS (mkR (wz C10_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz e) a2 a3 a4
                 a5 a6 a7 (wz (zlen d2)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e :: d2))) (wz JT_P)
                 (wz (dp + zlen [b; e])) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
            F (wz ZA_GZFLUSH_P) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (e :: d2))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e :: d2))) (wz JT_P)
             (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x869c4) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros FR MI S0 SH RE DP DLO DLEN BY SHB0 SHOK. unfold c16_frame in FR. unfold ZA_GZFLUSH_P, C10_RA.
  assert (EU : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; lia).
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (DPB : dp + 2 <= 2 ^ 47) by lia.
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells asegs m ((dp + 1) / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (DR : ro_cells asegs m (dp + 1) [C1 (Z_to_bv 8 e)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  clear SHB0 BY.
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; zstep; zstep; rewrite ?EB.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia; change (zlen [b; e]) with 2.
  all: apply evt_done; reflexivity.
Qed.

(** gzflush's return: on to the join. *)
Lemma c10_walk_ret : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  evt asegs
    (eq (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz loopP_join) fc None m (seg_rom asegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz C10_RA) fc None m (seg_rom asegs)).
Proof. intros. unfold C10_RA, loopP_join. zstep. apply evt_done. reflexivity. Qed.

Section Case10.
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
(** Every env lets its writes through (the instance's [gA_wr_env]; plain HarnessCase's [L_wr_env]). *)
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
(** gzflush's entry at the instance's table, and its A contract. *)
Hypothesis PC10 : pc_of FGzflush = ZA_GZFLUSH_P.
(** The write side's credit terms (GzAW.GzCreditA), which gzflush's charge and refund read. *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Hypothesis GZFL : gzflush_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis CR_FLUSH_A : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) f + cr_of FGz_error <= hpot f + cr_of FGzflush.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo crC crK crphi f.

Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

Lemma case10A : case_stmtA 10.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 10)) with (wz 0x869c4) in HA.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (b :: d') FGzflush ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & _ & _ & _ & _ & _ & MI & STK & _).
  destruct HC as ((j0 & j1 & j2 & FR1) & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERRC0).
  change (rw_cells asegs m sp1 (c16_frame sp1 f j0 j1 j2)) in FR1.
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (ROOM0 : gz_room r 0).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
  assert (WRF : wr_okf wr_ok s r) by (intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN))).
  assert (MAIN : forall (pre rest : list Z) (fl : Z),
    b :: d' = pre ++ rest -> in_int fl ->
    evt asegs (fun ms => exists a2' a3' a4' a5' a6' a7' t0' t1' t2' t3' t4' t5' t6' : word,
       ms = MS (mkR (wz C10_RA) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz file) (wz fl) a2' a3' a4'
                    a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d')))
                    (wz JT_P) (wz (dp + zlen pre)) (wz dp) s9v (wz file) (wz 2147450880) t3' t4' t5' t6')
                F (wz ZA_GZFLUSH_P) fc None m (seg_rom asegs))
      (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
               (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) (wz JT_P)
               (wz (dp + 1)) (wz dp) s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
          F (wz 0x869c4) fc None m (seg_rom asegs)) ->
    implMA asegs node nstep obsF
      (gbind gops (gzflush gops gfuel r fl) (fun x => let (f0, _) := x in gret gops (f0, false))) s
      (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
         cr_of hpot k (fs ++ [FGzflush]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf).
  { intros pre rest fl EPR HFL WALK.
    rewrite GBIND. rewrite EPR in HW.
    eapply (call_branchEAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
              cl_push RT AF nstep Hnobs fk_of cr_of lv_of hpot pc_of stack_of LAWS CLAWS PUSH L_csub CRED LV24 STKB
              HPOT0 FGzflush (cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) r + cr_of FGz_error)
              (fun x => cr_backo crC crK crphi (fst x))
              (gzflush gops gfuel r fl) _ fst (fun _ => false) _ _ _ 0 k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp
              pre rest C10_RA (wz (zlen (b :: d'))) (wz dp) s9v F fc PMc _ cf HK HW FRM ROOM FDO MST HA
              (GZFL r file fl HFL ROOM0 API) (CR_FLUSH_A r ROOM0 API)).
    - exact (fun GZ _ x s' m' a0' H =>
               res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZ
                 (proj1 H)). - exact (fun x s' m' a0' H => proj2 (proj2 H)).
    - intros x s' m' a0' (H & _).
      destruct (res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZF H)
        as (GZ' & _ & API').
      exact (HPOT_BACK s' m' file (fst x) GZ' API').
    - intros x s' m' a0' (_ & SK & _) SZ. exact (SK SZ).
    - lia.
    - intros [f0 r0]. apply GRET.
    - rewrite PC10. eapply evt_mono; [exact WALK |].
      intros ms (a2' & a3' & a4' & a5' & a6' & a7' & t0' & t1' & t2' & t3' & t4' & t5' & t6' & ->).
      exists t0', t1', t2', (wz fl), a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
      split; [reflexivity |]. split; [| constructor].
      split; [split; [exact GZF | reflexivity] |]. split; [rewrite gzw_wz; reflexivity | split; [exact WRF | exact ERRC0]].
    - apply bv_eq; vm_compute; reflexivity.
    - intros; cbv beta iota; apply c10_walk_ret. }
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    apply (MAIN [b] [] 0); [reflexivity | unfold in_int; lia |].
    eapply evt_mono; [apply (c10_walk_0 sp1 usp f dp (Z.of_nat k) file b j0 j1 j2); try assumption; lia |].
    intros ms' <-. do 13 eexists. reflexivity.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen (b :: e :: d2) - zlen d2) with (dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen (b :: e :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 asegs m dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    apply (MAIN [b; e] d2 e); [reflexivity | unfold in_int; lia |].
    eapply evt_mono; [apply (c10_walk_e sp1 usp f dp (Z.of_nat k) file b e d2 bsh j0 j1 j2); try assumption;
                      unfold zlen in *; cbn [length] in *; lia |].
    intros ms' <-. do 13 eexists. reflexivity.
Qed.

End Case10.
