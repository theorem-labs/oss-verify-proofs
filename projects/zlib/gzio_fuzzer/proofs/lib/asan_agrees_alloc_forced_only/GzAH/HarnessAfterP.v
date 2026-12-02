(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessAfterP — gzopen's return on gzio_fuzzer's PATCHED ASan harness (GzH/HarnessLoop's [after_proof] on the patched harness)

    [hwp_after]: from gzopen's return with input left: the handle kept in s10, the loop counter 1, the jump table's
    address, the shadow base stored at sp1 + 72 (g14a; sp1 + 80 and a `li s2,79` on the old build), up to the first
    loop head, with the fake frame's shadow in s3.  [hwp_after_e]: with no input left, the handle kept in s10, then
    the exit with the result 0 (no store).  (Below, "+80" names the shadow base's slot; it is +72 on g14a.)

    [afterA]: the same at the A level, as implMA of the rest of fuzz_one_p after gzopen (the operations, then
    [epikP]), from the world at gzopen's return ([hworldA_j] with the slot +80 not stored yet; harness patch 05 stores
    every other frame slot before gzopen).
    - With input left, the store gives [hworldA 0] at the first loop head, and HarnessLoopP's [lh1A] runs the loop.
    - With no input left, the exit is reached with +80 still junk.  The epilogue does not read it (it reads +40, +48,
      +56, +64, +72, +128 and f + 120; s10 holds the handle), so it is stated over the weaker world: [epi_stmtA_j],
      with [hworldA_j] at +80 = any 8 bytes.  [epi_of_j] gives HarnessDefsP's [epi_stmtA] from it, for the loop. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit
  R_cache_defs R_isPoisoned RT_trans R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessLoopP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** gzopen's return with input left ([n] bytes, at [dp]). *)
Lemma hwp_after : forall (usp sp1 f n dp msz file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    (j80 : list byte),
  1 <= n < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells asegs m (sp1 + 72) [CB 8 j80] -> mem_inv asegs m ->
  evt asegs (fun ms => exists (m' : mem) (a0' : word),
      ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1 a2 a3 a4 a5 a6 a7
                   (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz 1) (wz n) (wz JT_P) (wz (sp1 + -64)) (wz dp)
                   (wz (f + 32)) (wz file) (wz 2147450880) t3 t4 t5 t6)
              F (wz loopP_head) fc None m' (seg_rom asegs)
      /\ munch [(sp1 + 72, sp1 + 80)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 72) [C8 (wz 2147450880)])
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz n) (wz msz) (wz (sp1 + -64)) (wz dp) (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom asegs)).
Proof.
  intros until j80. intros Hn Hs32 Hsl Hsu Hu47 H80 MI.
  unfold HW_RA_GO, loopP_head, JT_P.
  pose proof (munch_refl [(sp1 + 72, sp1 + 80)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  replace (sp1 + -96) with (sp1 - 96) by lia.
  (* g14a: no `li s2,79` (the multiplier is an immediate at the dispatch); the shadow base goes to sp1 + 72 *)
  zstep. zstep. ifF_p n. zstep. zstep. zstep. lstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact H80].
Qed.

(** gzopen's return with no input left: the handle kept in s10, the result 0, the exit; no store. *)
Lemma hwp_after_e : forall (usp sp1 f dp msz file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  evt asegs (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                         (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz 0) (wz msz) (wz (sp1 + -64)) (wz dp)
                         (wz 0) (wz file) (wz 2147450880) t3 t4 t5 t6)
                    F (wz loopP_exit) fc None m (seg_rom asegs)))
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz 0) (wz msz) (wz (sp1 + -64)) (wz dp) (wz (f + 32))
             s10 (wz 2147450880) t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros Hs32 Hsl Hsu Hu47.
  unfold HW_RA_GO, loopP_exit.
  replace (sp1 + -96) with (sp1 - 96) by lia.
  zstep. zstep. if_true. zstep. zstep.
  apply evt_done. reflexivity.
Qed.

(** ** The A level *)

(** [hcellsP] without its frame cells at [sp1]: the last VLA's base at sp1 + 128, the junk up to the saved
    registers, the saved registers, the fake frame's descriptor, the name and the shadow, the mode cell's VLA. *)
Definition hcellsP_rest (m : mem) (usp sp1 f : Z) (rsav : list word) : Prop :=
  (exists vb, rw_cells asegs m (sp1 + 128) [C8 (wz vb)] /\ vb_okP usp sp1 vb)
  /\ (exists jb, rw_cells asegs m (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb])
  /\ rw_cells asegs m (usp - 104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells asegs m f hw_hd
  /\ rw_cells asegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells asegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists jv, rw_cells asegs m (sp1 - 96) [CB 96 jv])
  /\ (exists je, rw_cells asegs m (f + 64) [CB 4 je])
  /\ (exists ve, rw_cells asegs m D_defs.ERRNO_A [C4 ve]).

(** The harness's memory before the loop's frame slot is stored (gzopen's return, and the exit when no operation
    ran): [c80] at the shadow base's slot +80. *)
Definition hcellsP_j (m : mem) (usp sp1 f : Z) (rsav : list word) (c80 : cell) : Prop :=
  (exists j0 j1 j2, rw_cells asegs m sp1
     [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f);
      c80; CB 8 j2; CB 32 j1; C8 (wz f)])
  /\ hcellsP_rest m usp sp1 f rsav.

Lemma hwa_rw_addr : forall (m : mem) A A' cs, A = A' -> rw_cells asegs m A cs -> rw_cells asegs m A' cs.
Proof. intros m A A' cs E H. subst A'. exact H. Qed.

Lemma hwa_size_map_C8 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; lia. Qed.

(** The frame at [A] in five pieces around its three 8-byte slots +40, +72, +80. *)
Lemma hwa_frame5_split : forall (m : mem) A (pA pB pC : list cell) (x40 x72 x80 : cell),
  cells_size pA = 40%nat -> cells_size pB = 24%nat -> csize x40 = 8%nat -> csize x72 = 8%nat -> csize x80 = 8%nat ->
  rw_cells asegs m A (pA ++ x40 :: pB ++ x72 :: x80 :: pC) ->
  rw_cells asegs m A pA /\ rw_cells asegs m (A + 40) [x40] /\ rw_cells asegs m (A + 48) pB
  /\ rw_cells asegs m (A + 72) [x72] /\ rw_cells asegs m (A + 80) [x80] /\ rw_cells asegs m (A + 88) pC.
Proof.
  intros m A pA pB pC x40 x72 x80 SA SB S40 S72 S80 H.
  apply (proj1 (rw_cells_app m A pA (x40 :: pB ++ x72 :: x80 :: pC))) in H as [HA H]. rewrite SA in H.
  apply (proj1 (rw_cells_app m _ [x40] (pB ++ x72 :: x80 :: pC))) in H as [H40 H]. cbn [cells_size] in H.
  rewrite S40 in H.
  apply (proj1 (rw_cells_app m _ pB (x72 :: x80 :: pC))) in H as [HB H]. rewrite SB in H.
  apply (proj1 (rw_cells_app m _ [x72] (x80 :: pC))) in H as [H72 H]. cbn [cells_size] in H. rewrite S72 in H.
  apply (proj1 (rw_cells_app m _ [x80] pC)) in H as [H80 HC]. cbn [cells_size] in HC. rewrite S80 in HC.
  split; [exact HA|].
  split; [eapply hwa_rw_addr; [| exact H40]; lia|].
  split; [eapply hwa_rw_addr; [| exact HB]; lia|].
  split; [eapply hwa_rw_addr; [| exact H72]; lia|].
  split; eapply hwa_rw_addr; [| exact H80 | | exact HC]; lia.
Qed.


(** The frame at [A] in two pieces around its 8-byte slot +72 (the shadow base's slot on the g14a build; +80 on the
    old one). *)
Lemma hwa_frame1_split : forall (m : mem) A (pA pC : list cell) (x80 : cell),
  cells_size pA = 72%nat -> csize x80 = 8%nat ->
  rw_cells asegs m A (pA ++ x80 :: pC) ->
  rw_cells asegs m A pA /\ rw_cells asegs m (A + 72) [x80] /\ rw_cells asegs m (A + 80) pC.
Proof.
  intros m A pA pC x80 SA S80 H.
  apply (proj1 (rw_cells_app m A pA (x80 :: pC))) in H as [HA H]. rewrite SA in H.
  apply (proj1 (rw_cells_app m _ [x80] pC)) in H as [H80 HC]. cbn [cells_size] in HC. rewrite S80 in HC.
  split; [exact HA|].
  split; eapply hwa_rw_addr; [| exact H80 | | exact HC]; lia.
Qed.

Lemma hwa_frame1_join : forall (m : mem) A (pA pC : list cell) (x80 : cell),
  cells_size pA = 72%nat -> csize x80 = 8%nat ->
  rw_cells asegs m A pA -> rw_cells asegs m (A + 72) [x80] -> rw_cells asegs m (A + 80) pC ->
  rw_cells asegs m A (pA ++ x80 :: pC).
Proof.
  intros m A pA pC x80 SA S80 HA H80 HC.
  apply (proj2 (rw_cells_app m A pA (x80 :: pC))). split; [exact HA|]. rewrite SA.
  apply (proj2 (rw_cells_app m _ [x80] pC)). cbn [cells_size]. rewrite S80.
  split; eapply hwa_rw_addr; [| exact H80 | | exact HC]; lia.
Qed.

(** hcellsP_j's frame run, its first 72 bytes (g14a: the fake frame's shadow is in s3, no frame cell). *)
Definition hwa_pA (sp1 f : Z) (j0 : list byte) : list cell :=
  [CB 32 j0; C8 (wz (f + 64)); C8 (wz sp1); C8 (wz (f + 32)); C8 (wz f); C8 (wz f)].

(** The stack from the VLA's base to [usp]: the VLA, the frame, the last VLA's base, the junk, the saved
    registers. *)
Lemma hwa_rest_stk : forall (m : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> stk asegs m sp1 (sp1 + 128) -> sp1 + 136 <= usp - 104 -> 96 <= sp1 ->
  stk asegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f rsav ((vb & VBC & _) & (jb & JB) & SAV & LEN & _ & _ & _ & (jv & VLA) & _ & _) STF H1 H2.
  pose proof (stk_of_rw_cells asegs m _ _ JB) as S1.
  pose proof (stk_of_rw_cells asegs m _ _ SAV) as S2.
  pose proof (stk_of_rw_cells asegs m _ _ VLA) as S3.
  pose proof (stk_of_rw_cells asegs m _ _ VBC) as S4.
  rewrite hwa_size_map_C8, LEN in S2. cbn [cells_size csize] in S1, S3, S4.
  rewrite Nat.add_0_r, Z2Nat.id in S1 by lia.
  replace (sp1 + 136 + (usp - 104 - (sp1 + 136))) with (usp - 104) in S1 by lia.
  replace (usp - 104 + Z.of_nat (8 * 13)) with usp in S2 by lia.
  replace (sp1 - 96 + Z.of_nat (96 + 0)) with sp1 in S3 by lia.
  replace (sp1 + 128 + Z.of_nat (8 + 0)) with (sp1 + 136) in S4 by lia.
  apply (stk_merge asegs m _ sp1 _ S3); [| lia].
  apply (stk_merge asegs m _ (sp1 + 128) _ STF); [| lia].
  apply (stk_merge asegs m _ (sp1 + 136) _ S4); [| lia].
  exact (stk_merge asegs m _ (usp - 104) _ S1 S2 ltac:(lia)).
Qed.

(** A write inside the frame's slots [sp1 + 40, sp1 + 88) keeps [hcellsP_rest]. *)
Lemma hwa_rest_store : forall (m m' : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> munch [(sp1 + 40, sp1 + 88)] m m' -> wmono asegs m m' ->
  sp1 + 136 <= usp - 104 -> usp <= 0x800000000000 -> 0 <= f -> f + 128 <= sp1 - 96 -> 0x7fff7f800000 <= sp1 ->
  hcellsP_rest m' usp sp1 f rsav.
Proof.
  intros m m' usp sp1 f rsav ((vb & VBC & VB) & (jb & JB) & SAV & LEN & HD & NM & SH & (jv & VLA) & (je & ERR)
    & (ve & ENO)) MU WM H1 H2 H3 H4 H5.
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Q : f / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
  assert (Q0 : 0 <= f / 8) by (apply Z.div_pos; lia).
  split; [exists vb; split; [| exact VB]; apply (rw_cells_transport asegs _ m m' _ _ VBC MU WM);
          cbn [cells_size csize disjoint_from Nat.add]; split; [right; lia | exact I]|].
  split; [exists jb; apply (rw_cells_transport asegs _ m m' _ _ JB MU WM); cbn [disjoint_from];
          split; [right; lia | exact I]|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ SAV MU WM); cbn [disjoint_from]; split; [right; lia | exact I]|].
  split; [exact LEN|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ HD MU WM); unfold hw_hd; cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ NM MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport asegs _ m m' _ _ SH MU WM); unfold hw_sh; cbn [cells_size csize disjoint_from Nat.add];
          rewrite E3; split; [left; lia | exact I]|].
  split; [exists jv; apply (rw_cells_transport asegs _ m m' _ _ VLA MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [exists je; apply (rw_cells_transport asegs _ m m' _ _ ERR MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  exists ve. apply (rw_cells_transport asegs _ m m' _ _ ENO MU WM). cbn [cells_size csize disjoint_from Nat.add].
  split; [left; lia | exact I].
Qed.

Section AfterA.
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
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation hpostA := (hpostA addr env frame cl_live cl_frames RT).
Local Notation epikP := (epikP gops hops gfuel).

(** HarnessDefsP's [hworldA] with its harness cells [hcellsP m ..] replaced by [CL m]. *)
Definition hworldA_c (CL : mem -> Prop) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  envA Σ0 c s0st m00 [] (wz usp) tp lo /\ ART RT Σ0 m00 /\ frame c s0st s m00 m (wz usp) ERRNO_IV
  /\ envA Σ (cl_push c (f, 1%nat)) s m (owned r) (wz (sp1 - 96)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ CL m
  /\ bytes_at asegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ (0 < zlen rest -> acc asegs m dp (zlen rest))
  /\ client (cl_push c (f, 1%nat)) s (wz (sp1 - 96)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo
  /\ zlen rest < 2 ^ 31
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 128 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 128 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv asegs m /\ stk asegs m lo (sp1 - 96)
  /\ rt_frames RT Σ = (f, 1%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ (length fs <= 1 + i)%nat
  /\ rt_credit RT Σ0 - rt_credit RT Σ + hpot r <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs)
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + live_used i)%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp /\ dp + zlen rest <= p + n)
  /\ (forall x, f <= x < f + 128 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 16 ->
        ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
  /\ rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 /\ vsh_okP vsh
  /\ usp <= rt_ceil RT Σ0
  /\ sz_ok r.

(** The world before the loop's frame slots are stored, with [c80] at the handle's slot. *)
Definition hworldA_j (c80 : cell) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  hworldA_c (fun m0 => hcellsP_j m0 usp sp1 f rsav c80) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
    rest.

Lemma hworldA_of_c : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest,
  hworldA_c (fun m0 => hcellsP m0 usp sp1 f rsav) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file
    dp rest ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest.
Proof. intros until rest. intros H. exact H. Qed.

(** The epilogue over the weaker world: [hworldA_j] with any 8 bytes at +80 (what the exit after an empty input
    has; the epilogue does not read +80). *)
Definition epi_stmtA_j : Prop :=
  forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (fx : option G) (file dp : Z) (rest : list Z)
    (stop : bool) (j80 : list byte) (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  hworldA_j (CB 8 j80) i fs c s0st m00 Σ0 lo usp tp
    (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh s m Σ fx file dp rest ->
  frm0 fc -> gz_room fx 0 -> (i <= 2)%nat -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
                 s2v (wz (f ≫ 3 + 2147450880)) s4v s5v s6v s7v s8v (wz (if stop then -1 else 0)) (wz file)
                 (wz 2147450880) t3 t4 t5 t6)
            F (wz loopP_exit) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (epikP (fx, stop)) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.

(** The loop's world gives the weaker one: the slot +80 forgotten. *)
Lemma hworldA_j_of : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest,
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  hworldA_j (CB 8 (cells_bytes [C8 (wz 2147450880)])) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
    rest.
Proof.
  intros until rest. intros HW.
  destruct HW as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & ((j0 & j1 & j2 & FR) & REST) & H9).
  unfold hworldA_j, hworldA_c.
  do 7 (split; [assumption|]). split; [| exact H9]. split; [| exact REST].
  pose proof (hwa_frame1_split m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (C8 (wz 2147450880)) eq_refl eq_refl FR)
    as (FA & F80 & FC).
  exists j0, j1, j2.
  exact (hwa_frame1_join m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (CB 8 (cells_bytes [C8 (wz 2147450880)]))
           eq_refl eq_refl FA (rw_C8_CB m _ _ F80) FC).
Qed.

Lemma epi_of_j : epi_stmtA_j ->
  epi_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot.
Proof.
  intros EJ. unfold epi_stmtA. intros until cf. intros HW FRM ROOM HI FDO MST HA.
  unfold epi_stmtA_j in EJ.
  apply (EJ i fs c s0st m00 Σ0 lo usp gp tp sp1 f vsh s m Σ fx file dp rest stop (cells_bytes [C8 (wz 2147450880)])
           ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6v
           s7v s8v t3 t4 t5 t6 F fc PMc cf);
    [apply hworldA_j_of; exact HW | exact FRM | exact ROOM | exact HI | exact FDO | exact MST | exact HA].
Qed.

(** Writes inside the frame's slots [sp1 + 40, sp1 + 88), with the stack from the VLA to [usp] whole, keep the world
    but its harness cells: the gz layer's [env] by popping to the entry's [usp] (GzEnvLaws' [law_pop]) and pushing
    back ([law_push]), the frame by [law_own_write] there, the handle (its blocks are outside the stack:
    [law_stack_sep]), the runtime (the slots are the harness's stack: [ART_of_munch]). *)
Lemma hworldA_c_store : forall (CL CL' : mem -> Prop) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem)
    (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem)
    (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) (W : list (Z * Z)),
  hworldA_c CL i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  stk asegs m (sp1 - 96) usp -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  (forall x, outside [(sp1 + 40, sp1 + 88)] x -> outside W x) -> CL' m' ->
  hworldA_c CL' i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until W. intros HW STK MU WM MI' SUB CLm'.
  destruct HW as (ENV0 & ART0 & FR & ENV & GZF & MOK & API & _ & DATA & DRNG & ACC & CLI & DPOS & DLO & DLEN & HSP
                  & S32 & U16 & LOU & UT & F0 & F64 & FLO & FHI & ARTm & MI & STK1 & FRS & SP0 & LFS & CR & LV & BSP
                  & BFK & BCR & BLV & INC & NFA & VSA & V12 & CEA).
  pose proof Hlaws as (_ & _ & L_sep & _ & L_own & L_push & L_pop & _ & _ & L_trans & L_mono & _).
  pose proof Hpush as (_ & _ & P_envin & _ & P_frout & _).
  set (c1 := cl_push c (f, 1%nat)) in *.
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  pose proof STK1 as (LO0 & _ & _).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (MU0 : munch [(sp1 + 40, sp1 + 88)] m m') by exact (munch_weaken W _ m m' SUB MU).
  assert (MUL : munch [(lo, usp)] m m').
  { apply (munch_weaken [(sp1 + 40, sp1 + 88)] _ m m'); [| exact MU0].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I]. }
  assert (MUO : munch ((lo, usp) :: fp_of addr (owned r)) m m').
  { apply (munch_weaken [(lo, usp)] _ m m'); [| exact MUL].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [exact Hx | exact I]. }
  pose proof ENV0 as (E0 & _). destruct ENV as (E1 & TPA & OWN & CLL & CLF & LEN).
  (* the entry's env at the pushed client: the fake frame lies below lo, and nothing is owned there *)
  assert (E0' : env c1 s0st m00 [] (wz usp) tp lo).
  { apply (P_envin c (f, 1%nat) s0st m00 [] (wz usp) tp lo E0); [| constructor |].
    - cbn [fst snd]. change (fs_size 1) with 128. pose proof FLO as B. pose proof BSP as B'. lia.
    - exact (proj2 (af_frames_align RT AF Σ m f 1%nat ARTm ltac:(rewrite FRS; left; reflexivity))). }
  assert (EU1 : env c1 s m (owned r) (wz usp) tp lo).
  { apply (L_pop c1 s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] E1 E0'); rewrite ?EU, ?ES;
      [lia | exact STK]. }
  assert (E1' : env c1 s m' (owned r) (wz (sp1 - 96)) tp lo).
  { apply (L_push c1 s m m' (owned r) (wz usp) (wz (sp1 - 96)) tp lo EU1); rewrite ?EU, ?ES;
      [lia | exact MUO | exact WM | exact MI']. }
  destruct (L_own c1 s m m' (owned r) (wz usp) tp lo EU1 ltac:(rewrite EU; exact MUO) WM MI') as [_ FR1].
  pose proof (L_trans c s0st s s m00 m m' (wz usp) ERRNO_IV FR
                (L_mono c s s m m' (wz usp) (wz usp) [] ERRNO_IV (P_frout c (f, 1%nat) s s m m' (wz usp) [] FR1)
                   (Z.le_refl _) (fun _ _ => I))) as FR'.
  pose proof (L_sep c1 s m (owned r) (wz usp) tp lo EU1) as SEP. rewrite EU in SEP.
  assert (GZF' : gzf s m' file r).
  { destruct r as [g|]; [| exact GZF].
    destruct (API g eq_refl) as (SRC & _ & _).
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' file g GZF SRC).
    eapply munch_keeps; [exact MUL | exact WM |].
    exact (outside_one_of _ lo usp SEP). }
  assert (DATA' : bytes_at asegs m' dp (gz_bytes rest)).
  { apply (bytes_at_transport asegs _ m m' _ _ DATA MU0). cbn [disjoint_from]. split; [| exact I].
    left. unfold gz_bytes, zlen in *. rewrite length_map. lia. }
  assert (ACC' : 0 < zlen rest -> acc asegs m' dp (zlen rest)).
  { intros Hn. apply (acc_transport _ m m' dp (zlen rest) (ACC Hn) MU0 Hn). cbn [disjoint_from]. split; [| exact I].
    left. unfold shad, SHB.
    assert (Q : (dp + zlen rest - 1) / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
    assert (Q0 : 0 <= dp / 8) by (apply Z.div_pos; lia).
    lia. }
  assert (ART' : ART RT Σ m').
  { apply (ART_of_munch RT AF Σ m m' _ lo ARTm ltac:(rewrite SP0; exact BSP) MU0 WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (STK' : stk asegs m' lo (sp1 - 96)).
  { apply (stk_transport_disjoint asegs _ m m' lo (sp1 - 96) STK1 MU0 WM). cbn [disjoint_from].
    split; [lia | exact I]. }
  exact (conj ENV0 (conj ART0 (conj FR' (conj (conj E1' (conj TPA (conj OWN (conj CLL (conj CLF LEN)))))
          (conj GZF' (conj MOK (conj API (conj CLm' (conj DATA' (conj DRNG (conj ACC' (conj CLI (conj DPOS
          (conj DLO (conj DLEN (conj HSP (conj S32 (conj U16 (conj LOU (conj UT (conj F0 (conj F64 (conj FLO
          (conj FHI (conj ART' (conj MI' (conj STK' (conj FRS (conj SP0 (conj LFS (conj CR (conj LV (conj BSP
          (conj BFK (conj BCR (conj BLV (conj INC (conj NFA (conj VSA (conj V12 CEA)))))))))))))))))))))))))))))))))))))))).
Qed.

(** The store after gzopen's return (the shadow base at +80) gives the loop's world. *)
Lemma hworldA_of_go : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem) (Σ : rts RT)
    (r : option G) (file dp : Z) (rest : list Z) (j80 : list byte),
  hworldA_j (CB 8 j80) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch [(sp1 + 72, sp1 + 80)] m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  rw_cells asegs m' (sp1 + 72) [C8 (wz 2147450880)] ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until j80. intros HW MU WM MI' C80.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((j0 & j1 & j2 & FR) & REST) & _ & _ & _ & _ & _ & _ & _
                    & HSP & _ & _ & LOU & UT & F0 & _ & FLO & _ & ARTm & _ & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 128 <= lo) by (pose proof FLO as B; pose proof BSP as B'; unfold STACK_WIN in B, B'; lia).
  pose proof (stk_of_rw_cells asegs m _ _ FR) as STF. cbn [cells_size csize Nat.add] in STF.
  replace (sp1 + Z.of_nat 128) with (sp1 + 128) in STF by lia.
  pose proof (hwa_frame1_split m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (CB 8 j80) eq_refl eq_refl FR)
    as (FA & _ & FC).
  pose proof (hwa_rest_stk m usp sp1 f rsav REST STF ltac:(lia) ltac:(lia)) as STK.
  assert (MU0 : munch [(sp1 + 40, sp1 + 88)] m m').
  { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _].
    split; [lia | exact I]. }
  apply hworldA_of_c.
  apply (hworldA_c_store (fun m0 => hcellsP_j m0 usp sp1 f rsav (CB 8 j80))
           (fun m0 => hcellsP m0 usp sp1 f rsav) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m m' Σ r
           file dp rest _ HW STK MU WM MI').
  - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I].
  - split.
    + exists j0, j1, j2.
      apply (hwa_frame1_join m' sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (C8 (wz 2147450880)) eq_refl eq_refl).
      * apply (rw_cells_transport asegs _ m m' _ _ FA MU WM). unfold hwa_pA.
        cbn [cells_size csize disjoint_from Nat.add]. repeat split; lia.
      * exact C80.
      * apply (rw_cells_transport asegs _ m m' _ _ FC MU WM). cbn [cells_size csize disjoint_from Nat.add].
        repeat split; lia.
    + apply (hwa_rest_store m m' usp sp1 f rsav REST MU0 WM); lia.
Qed.

Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot cs.
Hypothesis EPIJ : epi_stmtA_j.

(** gzopen's return (HarnessPro's AFTER on the patched build): the handle kept in s10, then the loop's first
    iteration (the shadow base stored), or the exit for an input with no operation byte; as implMA of the rest of
    fuzz_one_p. *)
Lemma afterA : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp msz : Z) (rest : list Z) (j80 : list byte)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (cf : config),
  hworldA_j (CB 8 j80) 0 fs c s0st m00 Σ0 lo usp tp (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)
    sp1 f vsh s m Σ r file dp rest ->
  frm0 fc -> open_ok r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                 (wz (msz - 1)) (wz (f ≫ 3 + 2147450880)) (wz sp1) (wz (zlen rest)) (wz msz) (wz (sp1 + -64)) (wz dp)
                 (wz (f + 32)) s10 (wz 2147450880) t3 t4 t5 t6)
            F (wz HW_RA_GO) fc None m (seg_rom asegs))) cf ->
  implMA asegs node nstep obsF (gbind gops (run_ops_p gops hops gfuel r (ops_kP 1 rest)) epikP) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.
Proof.
  intros until cf. intros HW FRM OPEN FDO MST HA.
  pose proof OPEN as [_ USED].
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((j0 & j1 & j2 & FR) & REST) & _ & _ & _ & _ & _ & _ & DLEN
                    & HSP & S32 & _ & LOU & UT & _ & _ & _ & _ & ARTm & MI & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  pose proof (hwa_frame1_split m sp1 (hwa_pA sp1 f j0) [CB 8 j2; CB 32 j1; C8 (wz f)] (CB 8 j80) eq_refl eq_refl FR)
    as (_ & F80 & _).
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroomP 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0 in HA.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. apply (hwp_after_e usp sp1 f dp msz file ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10 t3 t4 t5 t6 F fc
                             m); lia. }
    intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & <- & Hc1'). clear Hc1.
    assert (ROOM0 : gz_room r 0).
    { destruct ROOM as [U _]. intros g Hg. specialize (U g Hg).
      assert (E : Z.of_nat 2 * 2 ^ 61 = 4611686018427387904) by reflexivity. lia. }
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 [])) epikP s
             (fun y s' c' => y = (r, false) /\ s' = s /\ c' = c1)).
    { cbn [ops_kP dec_op run_ops_p]. rewrite GRET. apply (implMA_retF nstep). split; [reflexivity | split; reflexivity]. }
    intros y s' c' (-> & -> & ->).
    eapply (EPIJ 0%nat fs c s0st m00 Σ0 lo usp gp tp sp1 f vsh s m Σ r file dp [] false j80)
      with (PMc := pin PMc (cfg_model cf)) (cf := c1) (s3v := wz 0);
      [exact HW | exact FRM | exact ROOM0 | lia | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
      | exact Hc1'].
  - assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. apply (hwp_after usp sp1 f (zlen (b :: d')) dp msz file ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s10
                             t3 t4 t5 t6 F fc m j80); try assumption; lia. }
    intros c1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m' & a0' & -> & MU & WM & MI' & C80) & Hc1').
    clear Hc1.
    pose proof (hworldA_of_go 0 fs c s0st m00 Σ0 lo usp tp _ sp1 f vsh s m m' Σ r file dp (b :: d') j80 HW MU WM MI'
                  C80) as HW'.
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 (b :: d'))) epikP s
             (fun y s' cf' => implMA asegs node nstep obsF (epikP y) s'
                (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf')).
    { eapply (lh1A gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live
                cl_frames cl_push RT AF nstep Hnobs cr_of hpot GBIND GRET CASES (epi_of_j EPIJ) fs c s0st m00 Σ0 lo usp
                gp tp
                ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh s m' Σ r file dp b d')
        with (PMc := pin PMc (cfg_model cf)) (cf := c1);
        [exact HW' | exact FRM | exact ROOM | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
        | exact Hc1']. }
    intros y s' cf' H. exact H.
Qed.

End AfterA.
