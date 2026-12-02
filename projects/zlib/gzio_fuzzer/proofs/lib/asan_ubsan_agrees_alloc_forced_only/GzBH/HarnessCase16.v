(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)
(** * GzBH.HarnessCase16 — the switch's case 16, gzbuffer(file, size), on gzio_fuzzer's PATCHED ASan+UBSan harness
    (the both image; the B twin of GzAH/HarnessCase16, re-walked against the both
    listing 0x86908.., 0x86d40..0x86d50, 0x874e8..)

    The operation is GzioHarness's [GBuffer sz] with [sz] the input's next byte or 1, or 128 with none left; its
    model calls gzbuffer and ends the call on a negative result.
    - [c16_walk_0] / [c16_walk_e]: from the case's target (0x86908) to gzbuffer's entry (0x883f8): with no byte left
      [a1 = 128]; with one, the UBSan pointer check on its address (`li a0,-1; beq s8,a0` to the trap at 0x877b8:
      walked, not taken), its inline shadow check (shadow 0, or a partial count above the byte's offset, which the
      slow path at 0x874e8 accepts), then [a1 = byte | 1]; the handle is read from the frame's cell at sp1 + 72
      (`ld a0,72(s1)`: the both image keeps no handle in a register).
    - [c16_walk_ret]: from gzbuffer's return (0x86d4c), [bltz a0]: the exit with -1 in s10 (0x8763c, then
      0x87640), or the join. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessWalkS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzbuffer's entry and the return address of the harness's call. *)
Definition ZA_GZBUFFER_P : Z := 0x883b8.
Definition C16_RA : Z := 0x86d4c.

(** No byte left: `beqz s3` to `li a1,128`, the handle from the frame's cell at sp1 + 72, the call.  The states are
    HarnessWalkS's [byte_case_st] (case_stmtA's registers at the case's target) and [byte_call_st] (the callee's
    entry); the frame is its [hframe] (hcellsP's first run). *)
Lemma c16_walk_0 : forall (sp1 usp f dp k b : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs
    (eq (byte_call_st C16_RA ZA_GZBUFFER_P sp1 usp f dp k 1 b [] [] hd (wz 128) gp tp t0 t1 t2 a2 a4 a5 a6 a7 s6v
           s10v s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86908 sp1 usp f dp k b [] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SH. unfold hframe in HF.
  unfold byte_case_st, byte_call_st, case_st, entry_st, ZA_GZBUFFER_P, C16_RA.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. lstep. zstep. apply evt_done. reflexivity.
Qed.

(** A byte [e] at [dp + 1]: the UBSan pointer-overflow check on [dp + 1] (walked, not taken: dp + 1 is not
    2^64 - 1), its inline shadow check, the byte, `or a1,a0,1`, then the handle from the frame and the call. *)
Lemma c16_walk_e : forall (sp1 usp f dp k b e : Z) (d2 : list Z) (bsh : byte) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= 2 ^ 47 -> zlen (b :: e :: d2) < 2 ^ 31 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt bsegs
    (eq (byte_call_st C16_RA ZA_GZBUFFER_P sp1 usp f dp k 2 b (e :: d2) d2 hd (wz (Z.lor e 1)) gp tp t0 t1 t2 a2 a4
           a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86908 sp1 usp f dp k b (e :: d2) ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6
       F fc m).
Proof.
  intros until m. intros HF MI S0 SH RE DP DLO DLEN BY SHB0 SHOK. unfold hframe in HF.
  unfold byte_case_st, byte_call_st, case_st, entry_st, ZA_GZBUFFER_P, C16_RA.
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (DPB : dp + 2 <= 2 ^ 47) by lia.
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m ((dp + 1) / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (DR : ro_cells bsegs m (dp + 1) [C1 (Z_to_bv 8 e)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  clear SHB0 BY.
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; zstep; lstep; zstep; rewrite ?EB.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
  all: apply evt_done; reflexivity.
Qed.

(** gzbuffer's return: a negative result goes to the exit with -1 in s10 (the both image's result register), any
    other to the join. *)
Lemma c16_walk_ret : forall (rr : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt bsegs
    (eq (if rr <? 0
         then MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (-1)) s11
                      t3 t4 t5 t6) F (wz loopP_exit) fc None m (seg_rom bsegs)
         else MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz C16_RA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros RR. unfold C16_RA, loopP_exit, loopP_join.
  zstep.
  destruct (Z.ltb_spec0 rr 0) as [N|N].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [clear K | exfalso; lia].
    zstep. apply evt_done. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [exfalso; lia | clear K].
    zstep. apply evt_done. reflexivity.
Qed.

Lemma lor1_small : forall e, 0 <= e < 256 -> 0 <= Z.lor e 1 <= 32256.
Proof.
  intros e He.
  assert (Hall : forallb (fun x => (0 <=? Z.lor x 1) && (Z.lor x 1 <=? 32256)) (map Z.of_nat (seq 0 256)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In e (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat e). split; [lia|]. apply in_seq. lia. }
  specialize (Hall e Hk). apply andb_prop in Hall. destruct Hall as [H1 H2]. apply Z.leb_le in H1, H2. lia.
Qed.

Section Case16.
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
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** A call whose post keeps the handle's potential fields ([GzAW/GzPotA.pot_keep]) leaves no more potential (the
    instance: [GzPotA.pot_keep_le]). *)
Hypothesis HPOT_KEEP : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> hpot f1 <= hpot f0.
(** gzbuffer's entry at the instance's table, and its B contract. *)
Hypothesis PC16 : pc_of FGzbuffer = ZA_GZBUFFER_P.
Hypothesis GZB : gzbuffer_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
  cl_live cl_frames RT nstep fk_of cr_of lv_of.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

Lemma case16A : case_stmtA 16.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 16)) with (wz 0x86908) in HA.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (b :: d') FGzbuffer ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & _ & _ & _ & _ & _ & MI & STK & _).
  destruct HC as ((j0 & j16 & j1 & w8 & FR1 & _) & _).
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in FR1.
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  (* the kit's premise, from the case's own operation byte *)
  assert (ZPOS : 0 < zlen (b :: d')) by (unfold zlen; cbn [length]; lia).
  (* the model's operation and the walk to gzbuffer's entry, for each input shape *)
  assert (MAIN : forall (pre rest : list Z) (size : Z),
    b :: d' = pre ++ rest -> 0 <= size <= 32256 ->
    evt bsegs
      (eq (MS (mkR (wz C16_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz size) a2
                   (wz 2147450880) a4 a5 a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                   (wz (zlen (b :: d'))) s6v (wz JT_P) (wz (dp + zlen pre)) (wz dp) s10v s11v t3 t4 t5 t6)
              F (wz ZA_GZBUFFER_P) fc None m (seg_rom bsegs)))
      (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 (wz 2147450880) a4 a5 a6 a7
               (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) s6v (wz JT_P)
               (wz (dp + 1)) (wz dp) s10v s11v t3 t4 t5 t6)
          F (wz 0x86908) fc None m (seg_rom bsegs)) ->
    implMA bsegs node nstep obsF
      (gbind gops (gzbuffer gops r size) (fun x => let (f0, r0) := x in gret gops (f0, r0 <? 0))) s
      (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
         cr_of hpot k (fs ++ [FGzbuffer]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf).
  { intros pre rest size EPR HSZ WALK.
    assert (ZPR : 0 < zlen (pre ++ rest)) by (rewrite <- EPR; exact ZPOS).
    rewrite GBIND. rewrite EPR in HW.
    eapply (call_branchA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
              cl_push RT AF nstep Hnobs fk_of cr_of lv_of hpot pc_of stack_of LAWS CLAWS PUSH L_csub CRED LV24 STKB
              HPOT0 FGzbuffer
              (gzbuffer gops r size) _ fst (fun x => snd x <? 0) _ _ _ 0 k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f
              vsh s m Σ r file dp pre rest C16_RA (wz (zlen (b :: d'))) s6v (wz dp) s10v s11v F fc PMc _ cf HK ZPR HW
              FRM ROOM FDO MST HA (GZB r file size HSZ API)).
    - exact (fun GZ _ x s' m' a0' H =>
               res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZ
                 (proj1 H)).
    - intros x s' m' a0' (RA & PK).
      exact (res_api_potA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks hpot s m s' m' file r 0 x a0'
               HPOT_KEEP GZF RA PK).
    - intros x s' m' a0' (RA & PK) SZ.
      exact (res_api_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZF RA PK SZ).
    - lia.
    - intros [f0 r0]. apply GRET.
    - rewrite PC16. eapply evt_mono; [exact WALK |].
      intros ms <-.
      exists t0, t1, t2, (wz size), a2, (wz 2147450880), a4, a5, a6, a7, t3, t4, t5, t6.
      split; [reflexivity |]. split; [| constructor].
      split; [split; [exact GZF | reflexivity] | reflexivity].
    - apply bv_eq; vm_compute; reflexivity.
    - intros [r' rr] s' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m'
        (((A0E & _) & RNG & _) & _).
      cbn [fst snd] in A0E, RNG |- *. subst a0'. rewrite gzw_wz.
      apply (c16_walk_ret rr). exact RNG. }
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    apply (MAIN [b] [] 128); [reflexivity | lia |].
    exact (c16_walk_0 sp1 usp f dp (Z.of_nat k) b (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v
             s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia)).
  - cbn [dec_op_body byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen (b :: e :: d2) - zlen d2) with (dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen (b :: e :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    apply (MAIN [b; e] d2 (Z.lor e 1)); [reflexivity | exact (lor1_small e ER) |].
    exact (c16_walk_e sp1 usp f dp (Z.of_nat k) b e d2 bsh (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1 a2 a4 a5
             a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia) ER DPOS
             ltac:(unfold zlen in *; cbn [length] in *; lia) DLEN BY SHB0 SHOK).
Qed.

End Case16.
