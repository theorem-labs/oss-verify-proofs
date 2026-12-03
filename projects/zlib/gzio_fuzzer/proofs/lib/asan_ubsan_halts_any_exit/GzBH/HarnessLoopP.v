(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessLoopP — LLVMFuzzerTestOneInput's operation loop on gzio_fuzzer's PATCHED ASan+UBSan build (the
    both image; the plain harness loop's walks on the patched harness)

    [hwp_disp]: the loop head's dispatch, from 0x86884 to the switch's target [jtP (b mod 26)]: the next byte's
    address in s8 with its UBSan pointer-overflow check (`li a0,2; bgeu s8,a0`, else the trap at 0x877b8: WALKED,
    the branch is taken since dp is positive and below 2^47), the shadow base reloaded into a3 from the frame's cell
    at sp1 + 80, the operation byte's inline shadow check (its granule's shadow byte is 0, or a partial count above
    the byte's offset, which the slow path at 0x874c4 accepts), the byte, [b mod 26] by multiply and shift, the
    table's word at [JT_P + 4 * cs] plus the table's address, with s3 the input left without the byte. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** The switch's index: [op % 26] by multiply and shift, for every byte ([disp_mod] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzH/HarnessLoop.v). *)

(** The same, in the form the ASan stepper leaves it before the zext.b (unsigned_lit already applied). *)
Lemma disp_modP1 : forall b, 0 <= b < 256 ->
  bv_swrap 32 (b - (Z.shiftr (b * 79) 11 * 26) mod 18446744073709551616) = b mod 26.
Proof.
  intros b Hb.
  assert (Hall : forallb (fun k => bv_swrap 32 (k - (Z.shiftr (k * 79) 11 * 26) mod 18446744073709551616) =? k mod 26)
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In b (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia. }
  apply Z.eqb_eq. exact (Hall b Hk).
Qed.

Lemma cases26P : forall cs, 0 <= cs < 26 ->
  cs = 0 \/ cs = 1 \/ cs = 2 \/ cs = 3 \/ cs = 4 \/ cs = 5 \/ cs = 6 \/ cs = 7 \/ cs = 8 \/ cs = 9 \/ cs = 10 \/
  cs = 11 \/ cs = 12 \/ cs = 13 \/ cs = 14 \/ cs = 15 \/ cs = 16 \/ cs = 17 \/ cs = 18 \/ cs = 19 \/ cs = 20 \/
  cs = 21 \/ cs = 22 \/ cs = 23 \/ cs = 24 \/ cs = 25.
Proof. intros cs H. lia. Qed.

Lemma zlen_consP : forall {A} (x : A) l, zlen (x :: l) = zlen l + 1.
Proof. intros. unfold zlen. cbn [length]. lia. Qed.

(** A case of the dispatch, [cs] concrete: the table's load, the target, s3, the jump. *)
Ltac dispP_case :=
  do 6 zstep; apply evt_done; do 3 eexists;
  lazymatch goal with
  | |- context [zlen (?b :: ?d) + -1] => replace (zlen (b :: d) + -1) with (zlen d) by (rewrite zlen_consP; lia)
  end;
  reflexivity.

(** The loop head's dispatch.  [HF] is the frame's first run (hcellsP's): the shadow base is read from its cell at
    sp1 + 80. *)
Lemma hwp_disp : forall (usp sp1 f dp b k : Z) (d' : list Z) (bsh : byte) (j0 j16 j1 : list byte) (w8 hd : word)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s6v s8v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  0 <= b < 256 -> 0 < dp -> dp + zlen (b :: d') <= 2 ^ 47 -> 0 <= k < 2 ->
  bytes_at bsegs m dp [Z_to_bv 8 b] -> bytes_at bsegs m (shad dp) [bsh] -> sh_ok bsh dp -> mem_inv bsegs m ->
  rw_cells bsegs m sp1
    [CB 8 j0; C8 w8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f); C8 (wz (f + 64));
     C8 (wz (f + 32)); C8 hd; C8 (wz 2147450880); CB 32 j1; C8 (wz f)] ->
  evt bsegs
    (fun ms => exists a0' a1' a2' : word,
       ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1' a2' (wz 2147450880) a4 a5 a6 a7
                    (wz (zlen d')) s2v (wz k) (wz (zlen (b :: d'))) s6v (wz JT_P) (wz (dp + 1))
                    (wz dp) s10v s11v t3 t4 t5 t6)
               F (wz (jtP (b mod 26))) fc None m (seg_rom bsegs))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             s3v s2v (wz k) (wz (zlen (b :: d'))) s6v (wz JT_P) s8v (wz dp) s10v s11v t3 t4 t5 t6)
        F (wz loopP_head) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hb HD0 HDL Hk BY SHB0 SHOK MI HF.
  unfold loopP_head, JT_P.
  assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
  assert (E3 : dp ≫ 3 = dp / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  unfold shad, SHB in SHB0.
  assert (SR : ro_cells bsegs m (dp / 8 + 2147450880) [C1 bsh]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact SHB0]. }
  assert (DR : ro_cells bsegs m dp [C1 (Z_to_bv 8 b)]).
  { unfold ro_cells, cells_at. cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [repeat split| exact BY]. }
  clear SHB0 BY.
  assert (EB : bv_unsigned (Z_to_bv 8 b) = b) by (apply Z_to_bv_small; unfold bv_modulus; cbn; lia).
  assert (BB : bv_unsigned bsh < 8) by (destruct SHOK as [H|H]; lia).
  assert (EL : Z.land dp 7 = dp mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (Z.mod_pos_bound dp 8 ltac:(lia)) as RB8.
  (* `add s8,s9,1; ld a3,80(s1); li a0,2; bltu s8,a0,877b8` (the trap: not taken) *)
  zstep. lstep. zstep. zstep. ifF_s.
  zstep. rewrite E3.
  zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  assert (EL26 : Z.land (b mod 26) 255 = b mod 26).
  { change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small.
    pose proof (Z.mod_pos_bound b 26 ltac:(lia)). lia. }
  assert (Hc := cases26P (b mod 26) ltac:(apply Z.mod_pos_bound; lia)).
  (* both shadow arms reach 0x868a4 (the byte's load); the dispatch is the same from there (`li a1,79` first) *)
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep];
    (zstep; rewrite ?EB; do 6 zstep; rewrite ?EB; rewrite (disp_modP1 b) by lia; zstep; rewrite EL26;
     repeat (destruct Hc as [Hc|Hc]; [rewrite Hc; unfold jtP; cbn [nth Z.to_nat Pos.to_nat]; dispP_case|]);
     rewrite Hc; unfold jtP; cbn [nth Z.to_nat Pos.to_nat]; dispP_case).
Qed.

(** The join (0x874a8) of the last iteration (s4 = 0): the result 0 in s10 (the both image's result register), then
    the exit. *)
Lemma hwp_join0 : forall (usp sp1 n dp : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  evt bsegs
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz n) s2v (wz 0) s5v s6v (wz JT_P) (wz dp) s9v (wz 0) s11v t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom bsegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz n) s2v (wz 0) s5v s6v (wz JT_P) (wz dp) s9v s10v s11v t3 t4 t5 t6)
        F (wz loopP_join) fc None m (seg_rom bsegs)).
Proof.
  intros. unfold loopP_join, loopP_exit, JT_P.
  zstep. zstep. if_true. apply evt_done. reflexivity.
Qed.

(** The join of the first iteration (s4 = 1) with input left: the result 0 in s10, the counter 0, the input moved
    to s9 / s5, then the second loop head. *)
Lemma hwp_join1 : forall (usp sp1 n dp : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  1 <= n < 2 ^ 31 -> 0 < dp < 2 ^ 47 ->
  evt bsegs
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz n) s2v (wz 0) (wz n) s6v (wz JT_P) (wz dp) (wz dp) (wz 0) s11v t3 t4 t5 t6)
            F (wz loopP_head) fc None m (seg_rom bsegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz n) s2v (wz 1) s5v s6v (wz JT_P) (wz dp) s9v s10v s11v t3 t4 t5 t6)
        F (wz loopP_join) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hn Hd. unfold loopP_join, loopP_head, JT_P.
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. ifT_s. apply evt_done. reflexivity.
Qed.

(** The join of the first iteration with no input left: the result 0 in s10, then the exit. *)
Lemma hwp_join1e : forall (usp sp1 dp : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  0 < dp < 2 ^ 47 ->
  evt bsegs
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 (wz 0) s2v (wz 0) (wz 0) s6v (wz JT_P) (wz dp) (wz dp) (wz 0) s11v t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom bsegs)))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz 0) s2v (wz 1) s5v s6v (wz JT_P) (wz dp) s9v s10v s11v t3 t4 t5 t6)
        F (wz loopP_join) fc None m (seg_rom bsegs)).
Proof.
  intros until m. intros Hd. unfold loopP_join, loopP_exit, JT_P.
  zstep. zstep. if_false. zstep. zstep. zstep. zstep. if_false. zstep. apply evt_done. reflexivity.
Qed.

(** The decoded operations, one at a time (the plain harness's [ops_of_cons] / [ops_k0_cons] at [ops_kP]). *)
Lemma ops_kP0_cons : forall b d', ops_kP 0 (b :: d') = [fst (dec_op_body (b mod 26) d')].
Proof. intros b d'. unfold ops_kP. cbn [dec_op]. destruct (dec_op_body (b mod 26) d'). reflexivity. Qed.

Lemma ops_kP1_cons : forall b d', ops_kP 1 (b :: d') =
  fst (dec_op_body (b mod 26) d') :: ops_kP 0 (snd (dec_op_body (b mod 26) d')).
Proof.
  intros b d'. unfold ops_kP. cbn [dec_op]. destruct (dec_op_body (b mod 26) d') as [o d2]. cbn [fst snd].
  destruct (dec_op d2) as [[o2 ?]|]; reflexivity.
Qed.

(** The first input byte and its shadow byte, from the input's bytes and addressability. *)
Lemma first_byte : forall (m : mem) dp b d', bytes_at bsegs m dp (gz_bytes (b :: d')) ->
  (0 < zlen (b :: d') -> acc bsegs m dp (zlen (b :: d'))) ->
  bytes_at bsegs m dp [Z_to_bv 8 b] /\ exists bsh, bytes_at bsegs m (shad dp) [bsh] /\ sh_ok bsh dp.
Proof.
  intros m dp b d' D A. split.
  - pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: d')) 0 (Z_to_bv 8 b) D eq_refl) as X.
    rewrite Z.add_0_r in X. exact X.
  - assert (Z1 : 0 < zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
    destruct (A Z1 0 ltac:(lia)) as (bsh & B & OK). rewrite Z.add_0_r in B, OK. exists bsh. split; assumption.
Qed.

Section LoopA.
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
Variable cr_of : gz_fn -> Z.
(** The open handle's potential (HarnessDefsP's [hpot]). *)
Variable hpot : option G -> Z.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation hpostA := (hpostA addr env frame cl_live cl_frames RT).
Local Notation epikP := (epikP gops hops gfuel).

Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot cs.
Hypothesis EPI :
  epi_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot.

Lemma croomP_of_hroomP : forall (k : nat) (f : option G), hroomP (S k) f -> (k <= 1)%nat -> croomP k f.
Proof.
  intros k f [U L] Hk.
  assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. assert (E32 : 2 ^ 32 = 4294967296) by reflexivity.
  split; [| split; [| exact Hk]]; intros g Hg; [specialize (U g Hg) | specialize (L g Hg)]; rewrite ?E61, ?E32 in *;
    lia.
Qed.

Lemma hroomP0_room : forall (f : option G), hroomP 0 f -> gz_room f 0.
Proof. intros f [U _]. exact U. Qed.

(** The model's bind under implMA, through the instance's [gbind] ([igb] of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzH/HarnessLoop.v). *)
Lemma igbA : forall A B (x : @M St A) (f : A -> @M St B) s (Q1 : A -> St -> config -> Prop) Q c,
  implMA bsegs node nstep obsF x s Q1 c ->
  (forall a s' c', Q1 a s' c' -> implMA bsegs node nstep obsF (f a) s' Q c') ->
  implMA bsegs node nstep obsF (gbind gops x f) s Q c.
Proof.
  intros A B x f s Q1 Q c Hx Hf. rewrite GBIND. eapply implMA_bind.
  all: first [ exact obsF_sym' | exact obsF_trans' | exact Hnobs | exact Hx | exact Hf ].
Qed.

(** The loop head of the last iteration (counter 0, one operation done): its operation, then the exit. *)
Lemma lh0A : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s8v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  hworldA 1 fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh
    s m Σ r file dp (b :: d') ->
  frm0 fc -> croomP 0 r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s3v (wz (f ≫ 3 + 2147450880)) (wz 0) (wz (zlen (b :: d'))) s6v (wz JT_P) s8v (wz dp) s10v s11v
                 t3 t4 t5 t6)
            F (wz loopP_head) fc None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (run_ops_p gops hops gfuel r (ops_kP 0 (b :: d'))) s
    (fun y s' cf' => implMA bsegs node nstep obsF (epikP y) s'
       (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf') cf.
Proof.
  intros until cf. intros HW FRM ROOM FDO MST HA.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & _ & _ & _ & LOU & UT
                    & _ & _ & _ & _ & _ & MI & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _).
  pose proof (Forall_inv DRNG) as BR. cbv beta in BR.
  destruct (first_byte m dp b d' DATA ACC) as (BY & bsh & SHB0 & SHOK).
  assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
  unfold FUZZ_STACK_GZ, USTACK_TOP in LOU, UT.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  { intros ms <-. apply (hwp_disp usp sp1 f dp b 0 d' bsh j0 j16 j1 w8 (wz file)); try assumption; lia. }
  intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (a0' & a1' & a2' & ->) & Hc1'). clear Hc1.
  rewrite ops_kP0_cons. cbn [run_ops_p].
  eapply igbA.
  { eapply (CASES (b mod 26) ltac:(apply Z.mod_pos_bound; lia) 0%nat fs c s0st m00 Σ0 lo usp gp tp _ sp1 f vsh s m Σ
              r file dp b d') with (PMc := pin PMc (cfg_model cf)) (cf := c1).
    - lia.
    - reflexivity.
    - exact HW.
    - exact FRM.
    - exact ROOM.
    - exact (pin_fdfs_only PMc _ FDO).
    - exact (pin_mat_stable PMc _ MST).
    - exact Hc1'. }
  - intros [f' stop] s' cf' J.
    destruct J as (file' & Σ' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s3' & s4' & s5'
                   & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM' & HA').
    cbn [fst snd] in HW', ROOM', HA'.
    pose proof (hroomP0_room f' ROOM') as ROOM0.
    destruct stop.
    + rewrite GRET. apply (implMA_retF nstep).
      eapply (EPI 2%nat _ c s0st m00 Σ0 lo usp gp tp sp1 f vsh s' m' Σ' f' file' _ _ true)
        with (PMc := fun _ => True) (cf := cf');
        [exact HW' | exact FRM' | exact ROOM0 | lia | exact fdfs_only_true | exact mat_stable_true | exact HA'].
    + cbn [run_ops_p]. rewrite GRET. apply (implMA_retF nstep).
      change (Z.of_nat 0) with 0 in HA'.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf'));
        [exact mat_stable_true| exact (asta_pin RT Σ' _ _ cf' HA')| intros ms <-; apply hwp_join0|].
      intros c2 Hc2. destruct (asta_unpin RT Σ' _ _ _ c2 Hc2) as [Hc2' _].
      eapply (EPI 2%nat _ c s0st m00 Σ0 lo usp gp tp sp1 f vsh s' m' Σ' f' file' _ _ false)
        with (PMc := fun _ => True) (cf := c2);
        [exact HW' | exact FRM' | exact ROOM0 | lia | exact fdfs_only_true | exact mat_stable_true | exact Hc2'].
Qed.

(** The loop head of the first iteration (counter 1, no operation done): its operation, then the join, and the
    second loop head or the exit. *)
Lemma lh1A : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s6v s8v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  hworldA 0 fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh
    s m Σ r file dp (b :: d') ->
  frm0 fc -> hroomP 2 r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s3v (wz (f ≫ 3 + 2147450880)) (wz 1) (wz (zlen (b :: d'))) s6v (wz JT_P) s8v (wz dp) s10v s11v
                 t3 t4 t5 t6)
            F (wz loopP_head) fc None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (run_ops_p gops hops gfuel r (ops_kP 1 (b :: d'))) s
    (fun y s' cf' => implMA bsegs node nstep obsF (epikP y) s'
       (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf') cf.
Proof.
  intros until cf. intros HW FRM ROOM FDO MST HA.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & _ & _ & _ & LOU & UT
                    & _ & _ & _ & _ & _ & MI & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _).
  pose proof (Forall_inv DRNG) as BR. cbv beta in BR.
  destruct (first_byte m dp b d' DATA ACC) as (BY & bsh & SHB0 & SHOK).
  assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
  unfold FUZZ_STACK_GZ, USTACK_TOP in LOU, UT.
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
  { intros ms <-. apply (hwp_disp usp sp1 f dp b 1 d' bsh j0 j16 j1 w8 (wz file)); try assumption; lia. }
  intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (a0' & a1' & a2' & ->) & Hc1'). clear Hc1.
  rewrite ops_kP1_cons. cbn [run_ops_p].
  eapply igbA.
  { eapply (CASES (b mod 26) ltac:(apply Z.mod_pos_bound; lia) 1%nat fs c s0st m00 Σ0 lo usp gp tp _ sp1 f vsh s m Σ
              r file dp b d') with (PMc := pin PMc (cfg_model cf)) (cf := c1).
    - lia.
    - reflexivity.
    - exact HW.
    - exact FRM.
    - exact (croomP_of_hroomP 1 r ROOM ltac:(lia)).
    - exact (pin_fdfs_only PMc _ FDO).
    - exact (pin_mat_stable PMc _ MST).
    - exact Hc1'. }
  intros [f' stop] s' cf' J.
  destruct J as (file' & Σ' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s3' & s4' & s5'
                 & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM' & HA').
  cbn [fst snd] in HW', ROOM', HA'.
  assert (ROOM0 : gz_room f' 0).
  { destruct ROOM' as [U _]. intros g Hg. specialize (U g Hg).
    assert (E : Z.of_nat 1 * 2 ^ 61 = 2305843009213693952) by reflexivity. lia. }
  destruct stop.
  - rewrite GRET. apply (implMA_retF nstep).
    eapply (EPI 1%nat _ c s0st m00 Σ0 lo usp gp tp sp1 f vsh s' m' Σ' f' file' _ _ true)
      with (PMc := fun _ => True) (cf := cf');
      [exact HW' | exact FRM' | exact ROOM0 | lia | exact fdfs_only_true | exact mat_stable_true | exact HA'].
  - set (rest' := snd (dec_op_body (b mod 26) d')) in *. clearbody rest'.
    set (dp' := dp + zlen (b :: d') - zlen rest') in *. clearbody dp'.
    pose proof HW' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DPOS' & DLO' & DLEN' & _ & _ & _ & LOU' & UT'
                       & _).
    unfold FUZZ_STACK_GZ, USTACK_TOP in LOU', UT'.
    change (Z.of_nat 1) with 1 in HA'.
    destruct rest' as [|b2 d2].
    + cbn [ops_kP dec_op run_ops_p]. rewrite GRET. apply (implMA_retF nstep).
      change (zlen (@nil Z)) with 0 in HA', DLO'.
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf'));
        [exact mat_stable_true| exact (asta_pin RT Σ' _ _ cf' HA')| intros ms <-; apply hwp_join1e; lia|].
      intros c2 Hc2. destruct (asta_unpin RT Σ' _ _ _ c2 Hc2) as [Hc2' _].
      eapply (EPI 1%nat _ c s0st m00 Σ0 lo usp gp tp sp1 f vsh s' m' Σ' f' file' _ _ false)
        with (PMc := fun _ => True) (cf := c2);
        [exact HW' | exact FRM' | exact ROOM0 | lia | exact fdfs_only_true | exact mat_stable_true | exact Hc2'].
    + assert (ZL2 : 1 <= zlen (b2 :: d2)) by (rewrite zlen_consP; unfold zlen; lia).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ' (fun _ => True) (cfg_model cf'));
        [exact mat_stable_true| exact (asta_pin RT Σ' _ _ cf' HA')| intros ms <-; apply hwp_join1; lia|].
      intros c2 Hc2. destruct (asta_unpin RT Σ' _ _ _ c2 Hc2) as [Hc2' _].
      eapply (lh0A _ c s0st m00 Σ0 lo usp gp tp ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh
                s' m' Σ' f' file' dp' b2 d2)
        with (PMc := fun _ => True) (cf := c2);
        [exact HW' | exact FRM' | exact (croomP_of_hroomP 0 f' ROOM' ltac:(lia)) | exact fdfs_only_true
        | exact mat_stable_true | exact Hc2'].
Qed.

End LoopA.
