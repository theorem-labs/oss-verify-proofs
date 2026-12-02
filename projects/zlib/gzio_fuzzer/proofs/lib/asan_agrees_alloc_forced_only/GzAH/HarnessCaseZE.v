(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCaseZE — the switch's case 25, zError(err), on gzio_fuzzer's PATCHED ASan harness

    [HarnessDefsP.case_stmtA] at 25.  The operation is GzioHarness's [GZError e], whose model is [ret (file, false)];
    the machine reads the error code's byte (if the input has one: its inline shadow check first), calls zError and
    jumps to the join.
    - zError (0x98b38) pushes a 16-byte frame for its report call, stores ra there, reads its table [z_errmsg]
      (0xc3f60, client statics, so the entry's shadow is 0) at index [2 - err] for err in -6..2, else 9, and returns
      ([zerror_callA], from its call at 0x869a4 to the join).
    - The frame write is in the free stack below the harness's sp ([sp1 - 96]): [hw_scratchA] carries the world
      across it (the env laws' [law_own_write] and [law_frame_mono] / [law_frame_trans], the handle by GzA/GzKeepA's
      [gzf_keeps], the harness's cells, the input and its shadow by disjointness, [ART] by [ZA_kit.ART_of_munch],
      from hworldA's [rt_sp0 RT Σ0 - STACK_WIN <= lo]); [scratch_joinA] lands on the join.
    - Section hypotheses beside HarnessCaseZ's: the env laws ([env_laws]) and the stream relations' keep laws
      ([zrd_keep_law], [zri_keep_law]), all instance laws plain's harness instance proves. *)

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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessCaseZ.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].

(** zError's entry and its table [z_errmsg] in the patched ASan image. *)
Definition ZA_ZERROR : Z := 0x998f0.
Definition ZERRMSG_A : Z := 0xc5e80.

(** Literal arithmetic in a register, computed (the stepper leaves shifts and masks of literals as they are). *)
Ltac zlit_norm1 :=
  match goal with
  | |- context [Z_to_bv 64 ?e] =>
      tryif is_Zlit e then fail else (let v := eval vm_compute in e in is_Zlit v; change e with v)
  end.
Ltac zlit_norm := repeat zlit_norm1.

(** [z_errmsg]'s 80 bytes lie in the image's segments. *)
Lemma zerrmsg_rom : forallb (fun i => match seg_rom asegs (wa (ZERRMSG_A + Z.of_nat i)) with Some _ => true | None => false end)
  (seq 0 80) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma mrd_image : forall (m : mem) a, seg_rom asegs a <> None ->
  mrd asegs m a = Some (match mrd asegs m a with Some b => b | None => z8 end).
Proof. intros m a H. unfold mrd. destruct (m a); [reflexivity|]. destruct (seg_rom asegs a); [reflexivity | congruence]. Qed.

(** An entry of [z_errmsg] reads whatever the memory holds there (the image's bytes, or bytes written since). *)
Lemma zerrmsg_entry : forall (m : mem) (idx : Z), 0 <= idx < 10 ->
  exists bs, ro_cells asegs m (ZERRMSG_A + 8 * idx) [CB 8 bs].
Proof.
  intros m idx Hi.
  set (A := ZERRMSG_A + 8 * idx).
  set (f := fun i : nat => match mrd asegs m (wa (A + Z.of_nat i)) with Some b => b | None => z8 end).
  exists (map f (seq 0 8)).
  assert (HR : forall i, (i < 8)%nat -> seg_rom asegs (wa (A + Z.of_nat i)) <> None).
  { intros i Hi8. pose proof zerrmsg_rom as R. rewrite forallb_forall in R.
    specialize (R (Z.to_nat (8 * idx) + i)%nat ltac:(apply in_seq; lia)).
    replace (ZERRMSG_A + Z.of_nat (Z.to_nat (8 * idx) + i)) with (A + Z.of_nat i) in R by (unfold A; lia).
    destruct (seg_rom asegs (wa (A + Z.of_nat i))); [discriminate | discriminate R]. }
  split; [cbn [cells_wf cell_wf]; split; [rewrite length_map, length_seq; reflexivity | exact I]|].
  cbn [cells_bytes cbytes]. rewrite app_nil_r.
  split; [unfold A, ZERRMSG_A; lia|]. split; [rewrite length_map, length_seq; unfold A, ZERRMSG_A; lia|].
  intros i Hi8. rewrite length_map, length_seq in Hi8.
  rewrite nth_error_map, (nth_error_nth' _ 0%nat) by (rewrite length_seq; lia). rewrite seq_nth by lia.
  cbn [option_map Nat.add]. exact (mrd_image m _ (HR i Hi8)).
Qed.

(** An entry's shadow byte is 0 (the table's zero shadow, [zsh]). *)
Lemma zerrmsg_shadow : forall (m : mem) (idx : Z), zsh asegs m ZERRMSG_A 10 -> 0 <= idx < 10 ->
  ro_cells asegs m (shad (ZERRMSG_A + 8 * idx)) [C1 z8].
Proof.
  intros m idx ZS Hi. unfold zsh in ZS.
  assert (N : nth_error (repeat z8 10) (Z.to_nat idx) = Some z8) by (apply nth_error_repeat; lia).
  pose proof (bytes_at_nth1 asegs m (shad ZERRMSG_A) (repeat z8 10) (Z.to_nat idx) z8 ZS N) as B.
  rewrite Z2Nat.id in B by lia.
  rewrite (shad_add8 ZERRMSG_A idx) by reflexivity.
  split; [split; exact I | exact B].
Qed.

(** zError at a literal index: the frame, the GOT's shadow base, the index, the entry's shadow check, the
    entry's load, the frame's release, the return and the jump to the join. *)
Ltac zerr_entry idx A S :=
  lazymatch goal with
  | ZS : zsh asegs ?m ZERRMSG_A 10 |- _ =>
      let bsE := fresh "bsE" in let RE := fresh "RE" in let RS := fresh "RS" in
      destruct (zerrmsg_entry m idx ltac:(lia)) as (bsE & RE);
      pose proof (zerrmsg_shadow m idx ZS ltac:(lia)) as RS;
      change (ZERRMSG_A + 8 * idx) with A in RE; change (shad (ZERRMSG_A + 8 * idx)) with S in RS;
      clear ZS
  end.
Ltac zerr_head :=
  lazymatch goal with
  | ST : stk asegs _ _ _ |- _ =>
      carve_frame 16%nat ST;
      lazymatch goal with FR : rw_cells _ _ _ [CB 16 _] |- _ =>
        apply (rw_cells_split_CB asegs _ _ [] 16 _ [] [8; 8]%nat) in FR; [| reflexivity]; cbn [mk_CB_cells app] in FR
      end
  end;
  zhide;
  zstep; zstep; lstep; zstep;
  lazymatch goal with G1 : ro_cells _ _ 811344 _, G2 : ro_cells _ _ 849016 _ |- _ =>
    lstep; clear G1; move G2 at bottom; lstep
  end.
Ltac zerr_tail sp :=
  zlit_norm; zstep; zstep; zstep; if_false;
  lstep; lstep; zstep;
  lazymatch goal with FR : rw_cells _ _ _ _, ST : stk asegs _ _ _ |- _ => release_frame FR ST sp end;
  zstep; zstep;
  apply evt_done; cbv beta; do 6 eexists; split; [reflexivity|];
  lazymatch goal with MU : munch _ _ _, WM : wmono _ _ _, ST : stk _ _ _ _ |- _ =>
    split; [exact MU|]; split; [exact WM|]; split; [assumption|]; exact ST
  end.

(** zError, from the harness's call at 0x869a4 with [err] in a0 to the join (0x86e04): its frame [sp - 16, sp)
    written, everything else as it was but ra and a0..a3. *)
Lemma zerror_callA : forall (lo sp e : Z)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo sp -> lo + 16 <= sp -> 0x7fff7f800000 <= lo -> sp + 16 <= USTACK_TOP ->
  client_consts m -> mem_inv asegs m -> zsh asegs m ZERRMSG_A 10 -> 0 <= e < 256 ->
  evt asegs (fun ms => exists (m1 : mem) (ra' a0' a1' a2' a3' : word),
      ms = MS (mkR ra' (wz sp) gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz loopP_join) fc None m1 (seg_rom asegs)
      /\ munch [(sp - 16, sp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo sp)
    (MS (mkR ra (wz sp) gp tp t0 t1 t2 s0 s1 (wz e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz 0x86a90) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros ST LO LOS SPH CC MI ZS RE0.
  destruct CC as (G1 & G2 & _ & _). unfold g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address in *.
  pose proof ST as (STa & STb & _).
  assert (EU : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; unfold USTACK_TOP in SPH; lia).
  pose proof (munch_refl [(sp - 16, sp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  unfold loopP_join.
  assert (EC : e = 0 \/ e = 1 \/ e = 2 \/ 3 <= e) by lia.
  destruct EC as [->|[->|[->|E3]]].
  - zerr_entry 2 810640 2147552210. zerr_head. zstep. zstep. zstep. if_true. do 8 zstep. zerr_tail sp.
  - zerr_entry 1 810632 2147552209. zerr_head. zstep. zstep. zstep. if_true. do 8 zstep. zerr_tail sp.
  - zerr_entry 0 810624 2147552208. zerr_head. zstep. zstep. zstep. if_true. do 8 zstep. zerr_tail sp.
  - zerr_entry 9 810696 2147552217. zerr_head. zstep. zstep. zstep.
    rewrite (swrap32_small (e + -3)) by lia.
    let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
    zstep. zstep. do 6 zstep. zerr_tail sp.
Qed.

(** Case 25 with no byte left: [err] is 0 (beqz s3 to 0x869a0, li a0 0), then zError. *)
Lemma case25_walk_0 : forall (lo usp sp1 f dp b k : Z)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v hd t3 t4 t5 t6 : word) F fc (m : mem),
  stk asegs m lo (sp1 - 96) -> lo + 16 <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 - 96 + 16 <= USTACK_TOP ->
  client_consts m -> mem_inv asegs m -> zsh asegs m ZERRMSG_A 10 ->
  evt asegs (fun ms => exists (m1 : mem) (ra' a0' a1' a2' a3' : word),
       ms = MS (mkR ra' (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1' a2' a3' a4 a5 a6 a7
                    (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P)
                    (wz (dp + zlen [b])) (wz dp) s9v hd (wz 2147450880) t3 t4 t5 t6)
               F (wz loopP_join) fc None m1 (seg_rom asegs)
       /\ munch [(sp1 - 96 - 16, sp1 - 96)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp1 - 96))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (@nil Z))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen [b])) (wz JT_P)
             (wz (dp + 1)) (wz dp) s9v hd (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x8686c) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros ST LO LOS SPH CC MI ZS.
  change (zlen (@nil Z)) with 0. change (zlen [b]) with 1.
  zstep. if_true. zstep.
  eapply evt_cut; [apply (zerror_callA lo (sp1 - 96) 0); assumption || lia |].
  intros ms' (m1 & ra' & a0' & a1' & a2' & a3' & -> & MU & WM & MI1 & ST1).
  apply evt_done. exists m1, ra', a0', a1', a2', a3'. split; [reflexivity|]. exact (conj MU (conj WM (conj MI1 ST1))).
Qed.

(** Case 25 with the error code's byte [e] at [dp + 1]: the byte's inline shadow check (shadow 0, or a partial
    count above the byte's offset, which the slow path at 0x870fc accepts), the byte, then zError. *)
Lemma case25_walk_e : forall (lo usp sp1 f dp b e k : Z) (d2 : list Z) (bsh : byte)
    (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v hd t3 t4 t5 t6 : word) F fc (m : mem),
  0 <= e < 256 -> 0 < dp -> dp + zlen (b :: e :: d2) <= lo -> zlen (b :: e :: d2) < 2 ^ 31 ->
  bytes_at asegs m (dp + 1) [Z_to_bv 8 e] -> bytes_at asegs m (shad (dp + 1)) [bsh] -> sh_ok bsh (dp + 1) ->
  stk asegs m lo (sp1 - 96) -> lo + 16 <= sp1 - 96 -> 0x7fff7f800000 <= lo -> sp1 - 96 + 16 <= USTACK_TOP ->
  client_consts m -> mem_inv asegs m -> zsh asegs m ZERRMSG_A 10 ->
  evt asegs (fun ms => exists (m1 : mem) (ra' a0' a1' a2' a3' : word),
       ms = MS (mkR ra' (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1' a2' a3' a4 a5 a6 a7
                    (wz (zlen d2)) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e :: d2))) (wz JT_P)
                    (wz (dp + zlen [b; e])) (wz dp) s9v hd (wz 2147450880) t3 t4 t5 t6)
               F (wz loopP_join) fc None m1 (seg_rom asegs)
       /\ munch [(sp1 - 96 - 16, sp1 - 96)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp1 - 96))
    (MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (zlen (e :: d2))) (wz (f ≫ 3 + 2147450880)) (wz k) (wz (zlen (b :: e :: d2))) (wz JT_P)
             (wz (dp + 1)) (wz dp) s9v hd (wz 2147450880) t3 t4 t5 t6)
        F (wz 0x8686c) fc None m (seg_rom asegs)).
Proof.
  intros until m. intros RE DP DLO DLEN BY SHB0 SHOK ST LO LOS SPH CC MI ZS.
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (unfold zlen; cbn [length]; lia).
  assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by (unfold zlen; cbn [length]; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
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
  assert (DPB : dp + 2 <= 2 ^ 47) by (unfold USTACK_TOP in SPH; lia).
  rewrite ZL1.
  zstep.
  let K := fresh "K" in if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia; [exfalso; lia | clear K].
  zstep. rewrite E3. zstep. zstep. rewrite (sxb_small bsh) by lia. zstep.
  destruct SHOK as [H0 | (H1 & H2)];
    [rewrite H0; if_false | ifT; zstep; rewrite EL; zstep; ifF_s; zstep].
  all: zstep; zstep; zstep; zstep; rewrite ?EB.
  all: replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia; change (zlen [b; e]) with 2.
  all: eapply evt_cut; [apply (zerror_callA lo (sp1 - 96) e); assumption || lia |].
  all: intros ms' (m1 & ra' & a0' & a1' & a2' & a3' & -> & MU & WM & MI1 & ST1).
  all: apply evt_done; exists m1, ra', a0', a1', a2', a3'; split; [reflexivity|]; exact (conj MU (conj WM (conj MI1 ST1))).
Qed.

Section Case25.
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
Variable cr_of : gz_fn -> Z.
Variable hpot : option G -> Z.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** The client's own memory, any part of it (plain GzH/HarnessPro's [L_csub]). *)
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
(** The env laws, and the stream relations' keep laws (the handle across zError's frame write). *)
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis ZRDK : zrd_keep_law asegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law asegs addr zri iblocks.
(** [cl_push]'s laws (HarnessDefsP): the loop's env is at the pushed client, the frame since the entry at [c]. *)
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).
Local Notation hw_skipA :=
  (HarnessCaseZ.hw_skipA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     cr_of hpot L_csub).
Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (GzContracts.owned dblocks iblocks).

(** [z_errmsg]'s ten entries are client statics (CLIENT_STATIC, outside RT_STATIC), so their shadow is zero. *)
Lemma zerrmsg_zsh : forall (Σ : rts RT) (m : mem), ART RT Σ m -> zsh asegs m ZERRMSG_A 10.
Proof.
  intros Σ m HA. apply zsh_of_acc; [reflexivity | unfold ZERRMSG_A; lia | unfold ZERRMSG_A; lia |].
  apply (af_acc_static RT AF Σ m ZERRMSG_A (8 * Z.of_nat 10)); [exact HA | unfold ZERRMSG_A; lia |].
  intros i Hi. change (8 * Z.of_nat 10) with 80 in Hi. unfold ZERRMSG_A. split; [| lia]. split.
  - exists 0xc5dc0, 0xc5fc0. split; [unfold CLIENT_STATIC; left; reflexivity | lia].
  - intros (l & h & Hin & Hx). unfold RT_STATIC in Hin.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

(** The world across a write in the free stack just below the harness's sp ([a, sp1 - 96), [lo <= a]): a callee's
    frame. *)
Lemma hw_scratchA : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (rest : list Z) (m1 : mem) (a : Z),
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  lo <= a -> munch [(a, sp1 - 96)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo (sp1 - 96) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m1 Σ r file dp rest.
Proof.
  intros until a. intros HW LA MU WM MI1 ST1.
  destruct HW as (E0 & A0 & FR & EN & GZF & MOK & API & HC & DATA & DRNG & ACC & CL & DPOS & DLO & DLEN & HW16).
  destruct HW16 as (S1 & S2 & S3 & S4 & S5 & F1 & F2 & F3 & F4 & AR & MI & STK & FRS & SP0 & LEN & CR & LV
                    & LOW & B2 & B3 & B4).
  pose proof LAWS as (_ & _ & L_sep & _ & L_own & _ & _ & _ & _ & L_trans & L_mono & _ & _ & _).
  pose proof EN as (ENV & _ & _ & _ & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  pose proof (af_sp0_range RT AF Σ0 m00 A0) as R0.
  unfold STACK_WIN, SEGTOP_A, USTACK_TOP in LOW, R0. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5. unfold STACK_WIN in F3.
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (EUU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  (* the env and the frame across the write *)
  assert (MUo : munch ((lo, bv_unsigned (wz (sp1 - 96))) :: fp_of addr (owned r)) m m1).
  { rewrite EUS. intros x Hx. apply MU. destruct Hx as [Hx _]. split; [lia | exact I]. }
  pose proof PUSH as (_ & _ & _ & _ & P_frout & _).
  destruct (L_own _ s m m1 _ (wz (sp1 - 96)) tp lo ENV MUo WM MI1) as [ENV1 FR1].
  assert (FR1u : frame (cl_push c (f, 1%nat)) s s m m1 (wz usp) ERRNO_IV).
  { apply (L_mono _ s s m m1 (wz usp) (wz (sp1 - 96)) [] ERRNO_IV); [exact FR1 | rewrite EUS, EUU; lia | intros x _; exact I]. }
  pose proof (L_trans c s0st s s m00 m m1 (wz usp) ERRNO_IV FR (P_frout c (f, 1%nat) s s m m1 (wz usp) ERRNO_IV FR1u))
    as FR'.
  (* the handle: what it owns lies outside the free stack *)
  assert (GZF1 : gzf s m1 file r).
  { destruct r as [g|].
    - apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks ZRDK ZRIK s s m m1 file g GZF).
      + exact (proj1 (API g eq_refl)).
      + apply (munch_keeps asegs [(a, sp1 - 96)] _ m m1 MU WM).
        pose proof (L_sep _ _ _ _ _ _ _ ENV) as SEP. rewrite EUS in SEP.
        intros x Hx. apply (outside_one_of (fp_of addr (gz_allocs dblocks iblocks g)) a (sp1 - 96)); [| exact Hx].
        eapply Forall_impl; [| exact SEP]. intros iv H. cbv beta in H. lia.
    - exact GZF. }
  (* the harness's cells: above sp, or in the fake frame and its shadow (below the stack window) *)
  assert (FS : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (HC1 : hcellsP m1 usp sp1 f rsav).
  { destruct HC as ((j0 & j1 & j2 & H1) & (vb & HV & VB) & (jb & H2) & H3 & H4 & H5 & H6 & H7 & (jv & H8) & (je & H9)
                    & (ve & H10)).
    pose proof errno_below as EB. unfold SEGTOP_A in EB.
    refine (conj (ex_intro _ j0 (ex_intro _ j1 (ex_intro _ j2 _))) (conj (ex_intro _ vb (conj _ VB)) (conj (ex_intro _ jb _) (conj _
              (conj H4 (conj _ (conj _ (conj _ (conj (ex_intro _ jv _) (conj (ex_intro _ je _) (ex_intro _ ve _))))))))))).
    all: eapply rw_cells_transport; [eassumption | exact MU | exact WM |].
    all: cbn [disjoint_from cells_size csize hw_hd hw_sh Nat.add]; split; [| exact I].
    all: try (right; lia).
    all: left; rewrite ?FS; Z.div_mod_to_equations; lia. }
  (* the input and its shadow lie below the stack *)
  assert (DATA1 : bytes_at asegs m1 dp (gz_bytes rest)).
  { eapply bytes_at_transport; [exact DATA | exact MU |]. cbn [disjoint_from]. split; [| exact I].
    left. unfold gz_bytes. rewrite length_map. unfold zlen in DLO. lia. }
  assert (ACC1 : 0 < zlen rest -> acc asegs m1 dp (zlen rest)).
  { intros Z1 j Hj. destruct (ACC Z1 j Hj) as (bb & HB & OK). exists bb. split; [| exact OK].
    eapply bytes_at_transport; [exact HB | exact MU |]. cbn [disjoint_from length]. split; [| exact I].
    left. unfold shad, SHB. Z.div_mod_to_equations. lia. }
  (* the runtime: the write is client stack *)
  assert (AR1 : ART RT Σ m1).
  { apply (ART_of_munch RT AF Σ m m1 [(a, sp1 - 96)] lo AR); [rewrite SP0; unfold STACK_WIN; lia | exact MU | exact WM |].
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. unfold aclient. left. unfold USTACK_TOP. lia. }
  refine (conj E0 (conj A0 (conj FR' (conj (conj ENV1 (proj2 EN)) (conj GZF1 (conj MOK (conj API (conj HC1
    (conj DATA1 (conj DRNG (conj ACC1 (conj CL (conj DPOS (conj DLO (conj DLEN (conj S1 (conj S2 (conj S3 (conj S4
    (conj S5 (conj F1 (conj F2 (conj F3 (conj F4 (conj AR1 (conj MI1 (conj ST1 (conj FRS (conj SP0 (conj LEN (conj CR
    (conj LV (conj LOW (conj B2 (conj B3 B4))))))))))))))))))))))))))))))))))).
Qed.

(** A case whose call wrote only the frame [sp1 - 112, sp1 - 96): at the join with the input at [dp + zlen pre]. *)
Lemma scratch_joinA : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z)
    (t0 t1 t2 a4 a5 a6 a7 s5v s8v s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (mo0 : Model) (c' : config),
  (k <= 1)%nat ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r ->
  ASTA RT Σ (pin PMc mo0)
    (fun ms => exists (m1 : mem) (ra' a0' a1' a2' a3' : word),
       ms = MS (mkR ra' (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1' a2' a3' a4 a5 a6 a7
                    (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) s5v (wz JT_P) (wz (dp + zlen pre))
                    s8v s9v (wz file) (wz 2147450880) t3 t4 t5 t6)
               F (wz loopP_join) fc None m1 (seg_rom asegs)
       /\ munch [(sp1 - 96 - 16, sp1 - 96)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (sp1 - 96))
    c' ->
  at_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest (r, false) s c'.
Proof.
  intros until c'. intros HK HW FRM ROOM HA.
  destruct (ASTA_unpack RT Σ _ _ c' HA) as (ms' & (m1 & ra' & a0' & a1' & a2' & a3' & -> & MU & WM & MI1 & ST1) & HA').
  pose proof (hw_skipA (1 - k) (2 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest
                ltac:(lia) HW) as HW2.
  pose proof HW2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & S1 & _ & _ & S4 & _).
  unfold FUZZ_STACK_GZ in S4.
  unfold HarnessDefsP.at_joinA.
  exists file, Σ, ra', t0, t1, t2, a0', a1', a2', a3', a4, a5, a6, a7, (wz (zlen rest)), (wz (f ≫ 3 + 2147450880)), (wz (Z.of_nat k)),
    s5v, (wz JT_P), (wz (dp + zlen pre)), s8v, s9v, t3, t4, t5, t6, F, fc, m1.
  cbn [fst snd].
  split; [apply (hw_scratchA (2 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file (dp + zlen pre) rest m1
                   (sp1 - 96 - 16) HW2); [lia | exact MU | exact WM | exact MI1 | exact ST1]|].
  split; [exact FRM|]. split; [exact (hroom_of_croomA k r ROOM)|].
  exact (asta_true RT Σ _ _ c' HA').
Qed.

(** Case 25, zError(err): err from the input's next byte, or 0 with none left. *)
Lemma case25A : case_stmtA 25.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & _ & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & AR & MI & STK & _ & SP0 & _ & _ & _ & LOW & _).
  pose proof (af_client_consts RT AF Σ m AR) as CC.
  pose proof (zerrmsg_zsh Σ m AR) as ZS.
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  change (wz (jtP 25)) with (wz 0x8686c) in HA.
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    2: { intros c' Hc'. apply (scratch_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] []
                                 t0 t1 t2 a4 a5 a6 a7 (wz (zlen [b])) (wz dp) s9v t3 t4 t5 t6 F fc PMc (cfg_model cf) c'
                                 HK HW FRM ROOM Hc'). }
    intros ms <-. apply (case25_walk_0 lo usp sp1 f dp b (Z.of_nat k)); try assumption; unfold USTACK_TOP; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of]. rewrite app_nil_r. rewrite GRET.
    replace (dp + zlen (b :: e :: d2) - zlen d2) with (dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen (b :: e :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 asegs m dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    2: { intros c' Hc'. apply (scratch_joinA k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] d2
                                 t0 t1 t2 a4 a5 a6 a7 (wz (zlen (b :: e :: d2))) (wz dp) s9v t3 t4 t5 t6 F fc PMc
                                 (cfg_model cf) c' HK HW FRM ROOM Hc'). }
    intros ms <-. apply (case25_walk_e lo usp sp1 f dp b e (Z.of_nat k) d2 bsh); try assumption; unfold USTACK_TOP; lia.
Qed.

End Case25.
