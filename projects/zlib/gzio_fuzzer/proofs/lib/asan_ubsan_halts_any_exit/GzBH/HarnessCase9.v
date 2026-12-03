(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessCase9 — the switch's case 9, gzsetparams(file, level, strategy), on gzio_fuzzer's PATCHED
    ASan+UBSan harness (the both image; the B twin of GzAH/HarnessCase9, re-walked
    against the both listing 0x86af4..0x86b24, 0x86d7c.., 0x86ff0..0x87020, 0x87518.., 0x875ac..)

    The operation is GzioHarness's [GSetparams l s]: [l] the input's next byte or 1, [s] the one after it or 2; its
    model calls gzsetparams and ends the call on a negative result.
    - [c9_walk_0] (no byte left: 0x86d7c, a2 = 2, a1 = 1), [c9_walk_1] (one byte, the last: a2 = 2, s3 = 0) and
      [c9_walk_2] (two bytes or more: the second byte's check at 0x86ff0, its slow path at 0x875ac clobbering a3):
      from the case's target (0x86af4) to gzsetparams' entry (0x9b1e0), each byte with the UBSan pointer check on its
      address (`li aX,-1; beq s8,aX` to the trap at 0x877b8: walked, not taken) and its inline shadow check (shadow
      0, or a partial count above the byte's offset); the handle is read from the frame's cell at sp1 + 72.
    - [c9_walk_ret]: from gzsetparams' return (0x8701c), [bltz a0]: the exit with -1 in s10, or the join.
    - The statement [gzsetparams_stmtAr] is in GzBW/GzWriteContractsB. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessKitEB HarnessWalkS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzsetparams' entry and the return address of the harness's call. *)
Definition ZA_GZSETPARAMS_P : Z := 0x9b1a0.
Definition C9_RA : Z := 0x8701c.

(** One input byte's inline check and load facts, at [a] (its byte [e], its shadow byte [bsh]). *)
Ltac c9_byte_facts a e bsh BY SHB0 SR DR EB BB :=
  unfold shad, SHB in SHB0;
  assert (SR : ro_cells bsegs _ (a / 8 + 2147450880) [C1 bsh])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact SHB0]);
  assert (DR : ro_cells bsegs _ a [C1 (Z_to_bv 8 e)])
    by (unfold ro_cells, cells_at; cbn [cells_wf cell_wf cells_bytes cbytes app]; split; [repeat split| exact BY]);
  clear SHB0 BY;
  assert (EB : bv_unsigned (Z_to_bv 8 e) = e) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia);
  assert (BB : bv_unsigned bsh < 8) by (lazymatch goal with SHOK : sh_ok bsh _ |- _ => destruct SHOK as [?H|?H]; lia end).

(** No byte left: `beqz s3` to `li a2,2; li a1,1`, the handle from the frame's cell at sp1 + 72, the call (the
    states and the frame are HarnessWalkS's [byte_case_st], [byte_call_st] and [hframe]). *)
Lemma c9_walk_0 : forall (sp1 usp f dp k b : Z) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  evt bsegs
    (eq (byte_call_st C9_RA ZA_GZSETPARAMS_P sp1 usp f dp k 1 b [] [] hd (wz 1) gp tp t0 t1 t2 (wz 2) a4 a5 a6 a7 s6v
           s10v s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86af4 sp1 usp f dp k b [] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SH. unfold hframe in HF.
  unfold byte_case_st, byte_call_st, case_st, entry_st, ZA_GZSETPARAMS_P, C9_RA.
  change (zlen (@nil Z)) with 0.
  zstep. if_true. zstep. zstep. zstep. lstep. zstep. apply evt_done. reflexivity.
Qed.

(** One byte [e], the last: its UBSan pointer check (walked, not taken) and inline shadow check, the byte into a1,
    `li a2,2`, then `bne s5,a2` not taken (the input left with the operation byte is 2), `li s3,0`, the call. *)
Lemma c9_walk_1 : forall (sp1 usp f dp k b e : Z) (bsh : byte) (hd w8 : word) (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e < 256 -> 0 < dp -> dp + 2 <= 2 ^ 47 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at bsegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  evt bsegs
    (eq (byte_call_st C9_RA ZA_GZSETPARAMS_P sp1 usp f dp k 2 b [e] [] hd (wz e) gp tp t0 t1 t2 (wz 2) a4 a5 a6 a7 s6v
           s10v s11v t3 t4 t5 t6 F fc m))
    (byte_case_st 0x86af4 sp1 usp f dp k b [e] ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc
       m).
Proof.
  intros until m. intros HF MI S0 SH RE DP DLO BY SHB0 SHOK. unfold hframe in HF.
  unfold byte_case_st, byte_call_st, case_st, entry_st, ZA_GZSETPARAMS_P, C9_RA.
  assert (E3 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  c9_byte_facts (dp + 1) e bsh BY SHB0 SR DR EB BB.
  assert (EL : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB8.
  change (zlen [e]) with 1. change (zlen [b; e]) with 2. change (zlen (@nil Z)) with 0.
  zstep. if_false.
  (* `li a0,-1; beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; if_false; zstep; zstep; lstep; zstep; rewrite ?EB.
  all: apply evt_done; reflexivity.
Qed.

(** Two bytes [e1], [e2] or more: each byte's UBSan pointer check (walked, not taken) and inline shadow check;
    the second byte's slow path clobbers a3 (the shadow base's register), so a3 is any word at the call. *)
Lemma c9_walk_2 : forall (sp1 usp f dp k b e1 e2 : Z) (d2 : list Z) (bsh1 bsh2 : byte) (hd w8 : word)
    (j0 j16 j1 : list byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 : word) F fc (m : mem),
  hframe m sp1 f hd w8 j0 j16 j1 -> mem_inv bsegs m -> 0 <= sp1 -> sp1 + 136 <= 2 ^ 47 ->
  0 <= e1 < 256 -> 0 <= e2 < 256 -> 0 < dp -> dp + zlen (b :: e1 :: e2 :: d2) <= 2 ^ 47 ->
  zlen (b :: e1 :: e2 :: d2) < 2 ^ 31 ->
  bytes_at bsegs m (dp + 1) [Z_to_bv 8 e1] -> bytes_at bsegs m (shad (dp + 1)) [bsh1] -> sh_ok bsh1 (dp + 1) ->
  bytes_at bsegs m (dp + 2) [Z_to_bv 8 e2] -> bytes_at bsegs m (shad (dp + 2)) [bsh2] -> sh_ok bsh2 (dp + 2) ->
  evt bsegs
    (fun ms => exists a3' : word,
       ms = entry_st (wz C9_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) hd (wz e1) (wz e2) a3' a4 a5 a6 a7
              (wz (zlen d2)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e1 :: e2 :: d2))) s6v (wz JT_P)
              (wz (dp + 3)) (wz dp) s10v s11v t3 t4 t5 t6 F fc ZA_GZSETPARAMS_P m)
    (byte_case_st 0x86af4 sp1 usp f dp k b (e1 :: e2 :: d2) ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v t3 t4
       t5 t6 F fc m).
Proof.
  intros until m. intros HF MI S0 SH RE1 RE2 DP DLO DLEN BY1 SHB1 SHOK1 BY2 SHB2 SHOK2. unfold hframe in HF.
  unfold byte_case_st, case_st, entry_st, ZA_GZSETPARAMS_P, C9_RA.
  assert (ZL : zlen (b :: e1 :: e2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e1 :: e2 :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  assert (E31 : (dp + 1) ≫ 3 = (dp + 1) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (E32 : (dp + 2) ≫ 3 = (dp + 2) / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  c9_byte_facts (dp + 1) e1 bsh1 BY1 SHB1 SR1 DR1 EB1 BB1.
  c9_byte_facts (dp + 2) e2 bsh2 BY2 SHB2 SR2 DR2 EB2 BB2.
  assert (EL1 : Z.land (dp + 1) 7 = (dp + 1) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  assert (EL2 : Z.land (dp + 2) 7 = (dp + 2) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound (dp + 1) 8 ltac:(lia)) as RB81.
  pose proof (Z.mod_pos_bound (dp + 2) 8 ltac:(lia)) as RB82.
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  (* `li a0,-1; beq s8,a0,877f8`: dp + 1 is not 2^64 - 1 *)
  zstep. zstep.
  let K2 := fresh "K" in if_cases K2; [exfalso; zify_cond K2; rewrite ?unsigned_lit in K2 by lia; lia | clear K2].
  zstep. rewrite E31. zstep. zstep. rewrite (sxb_small bsh1) by lia. zstep.
  destruct SHOK1 as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL1; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep.
  all: let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [clear K | exfalso; lia].
  (* `li a2,-1; beq s8,a2,877f8`: dp + 2 is not 2^64 - 1 *)
  all: zstep; zstep.
  all: let K3 := fresh "K" in if_cases K3; [exfalso; zify_cond K3; rewrite ?unsigned_lit in K3 by lia; lia | clear K3].
  all: zstep; rewrite ?E32; zstep; zstep; rewrite (sxb_small bsh2) by lia; zstep.
  all: destruct SHOK2 as [H3 | (H4 & H5)];
    [rewrite H3; if_false | ifT; zstep; rewrite EL2; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; lstep; zstep; rewrite ?EB1, ?EB2.
  all: replace (zlen (b :: e1 :: e2 :: d2) + -3) with (zlen d2) by lia.
  all: apply evt_done; eexists; reflexivity.
Qed.

(** gzsetparams' return: a negative result goes to the exit with -1 in s10 (the both image's result register),
    any other to the join. *)
Lemma c9_walk_ret : forall (rr : Z) (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    t3 t4 t5 t6 : word) F fc (m : mem),
  - 2 ^ 63 <= rr < 2 ^ 63 ->
  evt bsegs
    (eq (if rr <? 0
         then MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (-1)) s11
                      t3 t4 t5 t6) F (wz loopP_exit) fc None m (seg_rom bsegs)
         else MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                      t3 t4 t5 t6) F (wz loopP_join) fc None m (seg_rom bsegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rr) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz C9_RA) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros RR. unfold C9_RA, loopP_exit, loopP_join.
  zstep.
  destruct (Z.ltb_spec0 rr 0) as [N|N].
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [clear K | exfalso; lia].
    zstep. apply evt_done. reflexivity.
  - let K := fresh "K" in if_cases K; zify_cond K; rewrite ?signed_wz in K by lia; [exfalso; lia | clear K].
    zstep. apply evt_done. reflexivity.
Qed.

Section Case9.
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
(** Every env lets its writes through (the instance's [gA_wr_env]; plain [L_wr_env] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzH/HarnessCase.v). *)
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
(** gzsetparams' entry at the instance's table, and its B contract in the refund form. *)
Hypothesis PC9 : pc_of FGzsetparams = ZA_GZSETPARAMS_P.
(** The write side's credit terms (GzAW.GzCreditA) and deflateParams' constant, which gzsetparams' charge and
    refund read. *)
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 crKP : Z).
Hypothesis GZSP : gzsetparams_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks
  iblocks env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0 crKP.
(** CR_SETP_A: gzsetparams' charge within the handle's potential, which the amortized
    tally carries, and the table's entry; and its refund covers the potential of the handle it returns. *)
Hypothesis CR_SETP_A : forall f : option G, gz_room f 0 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) f + crKP + cr_of FGz_error <= hpot f + cr_of FGzsetparams.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo crC crK crphi f.

Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).

Lemma case9A : case_stmtA 9.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 9)) with (wz 0x86af4) in HA.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (b :: d') FGzsetparams ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & _ & _ & _ & _ & _ & MI & STK & _).
  destruct HC as ((j0 & j16 & j1 & w8 & FR1 & _) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERRC0).
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in FR1.
  pose proof STK as (LO0 & _ & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  assert (ROOM0 : gz_room r 0).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
  assert (WRF : wr_okf wr_ok s r) by (intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN))).
  (* the kit's premise, from the case's own operation byte *)
  assert (ZPOS : 0 < zlen (b :: d')) by (unfold zlen; cbn [length]; lia).
  assert (MAIN : forall (pre rest : list Z) (lv st : Z),
    b :: d' = pre ++ rest -> in_int lv -> in_int st ->
    evt bsegs (fun ms => exists a3' : word,
       ms = MS (mkR (wz C9_RA) (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) (wz lv) (wz st) a3' a4 a5
                    a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) s6v
                    (wz JT_P) (wz (dp + zlen pre)) (wz dp) s10v s11v t3 t4 t5 t6)
                F (wz ZA_GZSETPARAMS_P) fc None m (seg_rom bsegs))
      (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 (wz 2147450880) a4 a5 a6 a7
               (wz (zlen d')) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz (zlen (b :: d'))) s6v (wz JT_P)
               (wz (dp + 1)) (wz dp) s10v s11v t3 t4 t5 t6)
          F (wz 0x86af4) fc None m (seg_rom bsegs)) ->
    implMA bsegs node nstep obsF
      (gbind gops (gzsetparams gops gfuel r lv st) (fun x => let (f0, r0) := x in gret gops (f0, r0 <? 0))) s
      (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
         cr_of hpot k (fs ++ [FGzsetparams]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf).
  { intros pre rest lv st EPR HLV HST WALK.
    assert (ZPR : 0 < zlen (pre ++ rest)) by (rewrite <- EPR; exact ZPOS).
    rewrite GBIND. rewrite EPR in HW.
    eapply (call_branchEAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
              cl_push RT AF nstep Hnobs fk_of cr_of lv_of hpot pc_of stack_of LAWS CLAWS PUSH L_csub CRED LV24 STKB
              HPOT0 FGzsetparams (cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) r + crKP + cr_of FGz_error)
              (fun x => cr_backo crC crK crphi (fst x))
              (gzsetparams gops gfuel r lv st) _ fst (fun x => snd x <? 0) _ _ _ 0 k fs c s0st m00 Σ0 lo
              usp gp tp rsav sp1 f vsh s m Σ r file dp pre rest C9_RA (wz (zlen (b :: d'))) s6v (wz dp) s10v s11v F fc
              PMc _ cf HK ZPR HW FRM ROOM FDO MST HA (GZSP r file lv st HLV HST ROOM0 API) (CR_SETP_A r ROOM0 API)).
    - exact (fun GZ _ x s' m' a0' H =>
               res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZ (proj1 H)).
    - exact (fun x s' m' a0' H => proj2 (proj2 H)).
    - intros x s' m' a0' (H & _).
      destruct (res_api_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r 0 x a0' GZF H)
        as (GZ' & _ & API').
      exact (HPOT_BACK s' m' file (fst x) GZ' API').
    - intros x s' m' a0' (_ & SK & _) SZ. exact (SK SZ).
    - lia.
    - intros [f0 r0]. apply GRET.
    - rewrite PC9. eapply evt_mono; [exact WALK |].
      intros ms (a3' & ->).
      exists t0, t1, t2, (wz lv), (wz st), a3', a4, a5, a6, a7, t3, t4, t5, t6.
      split; [reflexivity |]. split; [| constructor].
      split; [split; [exact GZF | reflexivity] |]. split; [rewrite gzw_wz; reflexivity |].
      split; [rewrite gzw_wz; reflexivity | split; [exact WRF | exact ERRC0]].
    - apply bv_eq; vm_compute; reflexivity.
    - intros [r' rr] s' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' (((A0E & _) & RNG & _) & _).
      cbn [fst snd] in A0E, RNG |- *. subst a0'. rewrite gzw_wz.
      apply (c9_walk_ret rr). exact RNG. }
  destruct d' as [|e1 [|e2 d2]].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    apply (MAIN [b] [] 1 2); [reflexivity | unfold in_int; lia | unfold in_int; lia |].
    eapply evt_mono;
      [exact (c9_walk_0 sp1 usp f dp (Z.of_nat k) b (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v
                s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia)) |].
    intros ms' <-. exists (wz 2147450880). reflexivity.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen [b; e1] - zlen (@nil Z)) with (dp + zlen [b; e1]) by (change (zlen (@nil Z)) with 0; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen [b; e1]) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes [b; e1]) 1 (Z_to_bv 8 e1) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    apply (MAIN [b; e1] [] e1 2); [reflexivity | unfold in_int; lia | unfold in_int; lia |].
    eapply evt_mono;
      [exact (c9_walk_1 sp1 usp f dp (Z.of_nat k) b e1 bsh (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6
                a7 s6v s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia) ER DPOS
                ltac:(unfold zlen in *; cbn [length] in *; lia) BY SHB0 SHOK) |].
    intros ms' <-. exists (wz 2147450880). reflexivity.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of].
    replace (dp + zlen (b :: e1 :: e2 :: d2) - zlen d2) with (dp + zlen [b; e1; e2]) by (unfold zlen; cbn [length]; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER1. cbv beta in ER1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as ER2. cbv beta in ER2.
    assert (Z1 : 0 < zlen (b :: e1 :: e2 :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh1 & SHB1 & SHOK1).
    destruct (ACC Z1 2 ltac:(unfold zlen; cbn [length]; lia)) as (bsh2 & SHB2 & SHOK2).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e1 :: e2 :: d2)) 1 (Z_to_bv 8 e1) DATA eq_refl) as BY1.
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e1 :: e2 :: d2)) 2 (Z_to_bv 8 e2) DATA eq_refl) as BY2.
    change (Z.of_nat 1) with 1 in BY1. change (Z.of_nat 2) with 2 in BY2.
    apply (MAIN [b; e1; e2] d2 e1 e2); [reflexivity | unfold in_int; lia | unfold in_int; lia |].
    eapply evt_mono;
      [exact (c9_walk_2 sp1 usp f dp (Z.of_nat k) b e1 e2 d2 bsh1 bsh2 (wz file) w8 j0 j16 j1 ra gp tp t0 t1 t2 a0 a1
                a2 a4 a5 a6 a7 s6v s10v s11v t3 t4 t5 t6 F fc m FR1 MI ltac:(lia) ltac:(lia) ER1 ER2 DPOS
                ltac:(unfold zlen in *; cbn [length] in *; lia) DLEN BY1 SHB1 SHOK1 BY2 SHB2 SHOK2) |].
    intros ms' (a3' & ->). exists a3'. reflexivity.
Qed.

End Case9.
