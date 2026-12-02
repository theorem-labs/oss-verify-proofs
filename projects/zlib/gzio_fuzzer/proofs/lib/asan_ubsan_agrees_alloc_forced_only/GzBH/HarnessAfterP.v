(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit R_cache_defs R_isPoisoned RT_trans R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require R_depot_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzSzA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessLoopP.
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

(** The frame's first run at [sp1] (HarnessDefsP's [hcellsP], its first conjunct), with the cells at sp1 + 8 and
    sp1 + 72 as parameters: [c8] is the complement of whences' address once the loop is entered, [c72] the handle
    once gzopen has returned and the first instruction after it has run. *)
Definition hframeP_j (sp1 f : Z) (j0 j16 j1 : list byte) (c8 c72 : cell) : list cell :=
  [CB 8 j0; c8; CB 8 j16; C8 (wz (f + 128)); C8 (wz sp1); C8 (wz f); C8 (wz f); C8 (wz (f + 64));
   C8 (wz (f + 32)); c72; C8 (wz 2147450880); CB 32 j1; C8 (wz f)].

(** gzopen's return with input left ([n] bytes, at [dp]): the handle stored at sp1 + 72, the complement of whences'
    address at sp1 + 8, the counter 1, the jump table's address; the first loop head. *)
Lemma hwp_after : forall (usp sp1 f n dp file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) (j0 j8 j16 j72 j1 : list byte),
  1 <= n < 2 ^ 31 -> sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  0 <= f -> f + 64 <= sp1 ->
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) (CB 8 j72)) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists (m' : mem) (a0' : word),
      ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) a0' a1 a2 a3 a4 a5 a6 a7
                   s2 s3 (wz 1) (wz n) s6 (wz JT_P) s8 (wz dp) s10 s11 t3 t4 t5 t6)
              F (wz loopP_head) fc None m' (seg_rom bsegs)
      /\ munch [(sp1 + 8, sp1 + 16); (sp1 + 72, sp1 + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' sp1
           (hframeP_j sp1 f j0 j16 j1 (C8 (wz (18446744073709551615 - (f + 64)))) (C8 (wz file))))
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (wz n) s6 s7 s8 (wz dp) s10 s11 t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom bsegs)).
Proof.
  intros until j1. intros Hn Hs32 Hsl Hsu Hu47 Hf0 Hf FR MI.
  unfold HW_RA_GO, loopP_head, JT_P. unfold hframeP_j in *.
  pose proof (munch_refl [(sp1 + 8, sp1 + 16); (sp1 + 72, sp1 + 80)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (sp1 + -96) with (sp1 - 96) by lia.
  assert (EX : Z.lxor (f + 64) 18446744073709551615 = 18446744073709551615 - (f + 64))
    by (apply lxor_ones64; lia).
  (* 0x86864 sd a0,72(s1): the handle; 0x86868 beqz s5: input left *)
  lstep. zstep. ifF_p n.
  (* 0x8686c ld a0,56(s1); not a0,a0; sd a0,8(s1): ~(f + 64) at sp1 + 8 *)
  lstep. zstep. rewrite EX. lstep.
  (* 0x86878 li s4,1; auipc a0; add s7,a0,1820: the counter, the jump table *)
  zstep. zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact FR].
Qed.

(** gzopen's return with no input left: the handle stored at sp1 + 72, the result 0 in s10, the exit. *)
Lemma hwp_after_e : forall (usp sp1 f dp file : Z)
    (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem) (j0 j8 j16 j72 j1 : list byte),
  sp1 mod 32 = 0 -> 0x7fff7f800000 <= sp1 -> sp1 + 136 <= usp -> usp < 2 ^ 47 ->
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) (CB 8 j72)) -> mem_inv bsegs m ->
  evt bsegs (fun ms => exists m' : mem,
      ms = MS (mkR ra (wz (sp1 - 96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                   s2 s3 s4 (wz 0) s6 s7 s8 (wz dp) (wz 0) s11 t3 t4 t5 t6)
              F (wz loopP_exit) fc None m' (seg_rom bsegs)
      /\ munch [(sp1 + 72, sp1 + 80)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
      /\ rw_cells bsegs m' sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) (C8 (wz file))))
    (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 (wz 0) s6 s7 s8 (wz dp) s10 s11 t3 t4 t5 t6)
        F (wz HW_RA_GO) fc None m (seg_rom bsegs)).
Proof.
  intros until j1. intros Hs32 Hsl Hsu Hu47 FR MI.
  unfold HW_RA_GO, loopP_exit. unfold hframeP_j in *.
  pose proof (munch_refl [(sp1 + 72, sp1 + 80)] m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  replace (sp1 + -96) with (sp1 - 96) by lia.
  (* 0x86864 sd a0,72(s1); beqz s5 (taken); 0x87634 li s10,0; j 87678 *)
  lstep. zstep. if_true. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI| exact FR].
Qed.

(** ** The A level *)

(** [hcellsP] without the frame's first run at [sp1]: the last VLA's base at sp1 + 128, the junk up to the saved
    registers, the saved registers, the fake frame's descriptor, the name and the shadow, the mode cell's VLA,
    whences' and errnum's bytes, musl's errno. *)
Definition hcellsP_rest (m : mem) (usp sp1 f : Z) (rsav : list word) : Prop :=
  (exists vb, rw_cells bsegs m (sp1 + 128) [C8 (wz vb)] /\ vb_okP usp sp1 vb)
  /\ (exists jb, rw_cells bsegs m (sp1 + 136) [CB (Z.to_nat (usp - 104 - (sp1 + 136))) jb])
  /\ rw_cells bsegs m (usp - 104) (map C8 rsav) /\ length rsav = 13%nat
  /\ rw_cells bsegs m f hw_hd
  /\ rw_cells bsegs m (f + 32) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))]
  /\ rw_cells bsegs m (f ≫ 3 + 2147450880) hw_sh
  /\ (exists jv, rw_cells bsegs m (sp1 - 96) [CB 96 jv])
  /\ (exists jw, rw_cells bsegs m (f + 64) [CB 20 jw])
  /\ (exists je, rw_cells bsegs m (f + 128) [CB 4 je])
  /\ (exists ve, rw_cells bsegs m D_defs.ERRNO_A [C4 ve]).

(** The harness's memory at gzopen's return, before the handle and the loop's cell are stored: [c8] at sp1 + 8 and
    [c72] at sp1 + 72. *)
Definition hcellsP_j (m : mem) (usp sp1 f : Z) (rsav : list word) (c8 c72 : cell) : Prop :=
  (exists j0 j16 j1, rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 c8 c72))
  /\ hcellsP_rest m usp sp1 f rsav.

Lemma hwa_rw_addr : forall (m : mem) A A' cs, A = A' -> rw_cells bsegs m A cs -> rw_cells bsegs m A' cs.
Proof. intros m A A' cs E H. subst A'. exact H. Qed.

Lemma hwa_size_map_C8 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; cbn [map cells_size csize length]; lia. Qed.

(** Any 8 bytes at sp1 + 8 are a word's (HarnessDefsP's [hcellsP] states that cell as a word). *)
Lemma hwa_frame_w8 : forall (m : mem) sp1 f (j0 j8 j16 j1 : list byte) (c72 : cell),
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (CB 8 j8) c72) ->
  rw_cells bsegs m sp1 (hframeP_j sp1 f j0 j16 j1 (C8 (le_bytes_to_word j8)) c72).
Proof.
  intros m sp1 f j0 j8 j16 j1 c72 H. pose proof H as [[WF _] _]. unfold hframeP_j in *.
  cbn [cells_wf cell_wf] in WF. destruct WF as (L0 & L8 & L16 & _ & _ & _ & _ & _ & _ & L72 & _ & L1 & _).
  apply (rw_cells_recast m sp1 _ _ H).
  - cbn [cells_wf cell_wf]. repeat split; assumption.
  - cbn [cells_bytes cbytes]. rewrite (R_depot_defs.dep_le8_of_bytes j8 L8). reflexivity.
Qed.

(** The stack from the VLA's base to [usp]: the VLA, the frame, the last VLA's base, the junk, the saved
    registers. *)
Lemma hwa_rest_stk : forall (m : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> stk bsegs m sp1 (sp1 + 128) -> sp1 + 136 <= usp - 104 -> 96 <= sp1 ->
  stk bsegs m (sp1 - 96) usp.
Proof.
  intros m usp sp1 f rsav ((vb & VBC & _) & (jb & JB) & SAV & LEN & _ & _ & _ & (jv & VLA) & _) STF H1 H2.
  pose proof (stk_of_rw_cells bsegs m _ _ JB) as S1.
  pose proof (stk_of_rw_cells bsegs m _ _ SAV) as S2.
  pose proof (stk_of_rw_cells bsegs m _ _ VLA) as S3.
  pose proof (stk_of_rw_cells bsegs m _ _ VBC) as S4.
  rewrite hwa_size_map_C8, LEN in S2. cbn [cells_size csize] in S1, S3, S4.
  rewrite Nat.add_0_r, Z2Nat.id in S1 by lia.
  replace (sp1 + 136 + (usp - 104 - (sp1 + 136))) with (usp - 104) in S1 by lia.
  replace (usp - 104 + Z.of_nat (8 * 13)) with usp in S2 by lia.
  replace (sp1 - 96 + Z.of_nat (96 + 0)) with sp1 in S3 by lia.
  replace (sp1 + 128 + Z.of_nat (8 + 0)) with (sp1 + 136) in S4 by lia.
  apply (stk_merge bsegs m _ sp1 _ S3); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 128) _ STF); [| lia].
  apply (stk_merge bsegs m _ (sp1 + 136) _ S4); [| lia].
  exact (stk_merge bsegs m _ (usp - 104) _ S1 S2 ltac:(lia)).
Qed.

(** A write inside the frame's first run [sp1, sp1 + 128) keeps [hcellsP_rest]. *)
Lemma hwa_rest_store : forall (m m' : mem) usp sp1 f rsav,
  hcellsP_rest m usp sp1 f rsav -> munch [(sp1, sp1 + 128)] m m' -> wmono bsegs m m' ->
  sp1 + 136 <= usp - 104 -> usp <= 0x800000000000 -> 0 <= f -> f + 256 <= sp1 - 96 -> 0x7fff7f800000 <= sp1 ->
  hcellsP_rest m' usp sp1 f rsav.
Proof.
  intros m m' usp sp1 f rsav ((vb & VBC & VB) & (jb & JB) & SAV & LEN & HD & NM & SH & (jv & VLA) & (jw & WH)
    & (je & ERR) & (ve & ENO)) MU WM H1 H2 H3 H4 H5.
  pose proof errno_below as EB. unfold SEGTOP_A in EB.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  assert (Q : f / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
  assert (Q0 : 0 <= f / 8) by (apply Z.div_pos; lia).
  split; [exists vb; split; [| exact VB]; apply (rw_cells_transport bsegs _ m m' _ _ VBC MU WM);
          cbn [cells_size csize disjoint_from Nat.add]; split; [right; lia | exact I]|].
  split; [exists jb; apply (rw_cells_transport bsegs _ m m' _ _ JB MU WM); cbn [disjoint_from];
          split; [right; lia | exact I]|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ SAV MU WM); cbn [disjoint_from]; split; [right; lia | exact I]|].
  split; [exact LEN|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ HD MU WM); unfold hw_hd; cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ NM MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [apply (rw_cells_transport bsegs _ m m' _ _ SH MU WM); unfold hw_sh; cbn [cells_size csize disjoint_from Nat.add];
          rewrite E3; split; [left; lia | exact I]|].
  split; [exists jv; apply (rw_cells_transport bsegs _ m m' _ _ VLA MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [exists jw; apply (rw_cells_transport bsegs _ m m' _ _ WH MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  split; [exists je; apply (rw_cells_transport bsegs _ m m' _ _ ERR MU WM); cbn [cells_size csize disjoint_from Nat.add];
          split; [left; lia | exact I]|].
  exists ve. apply (rw_cells_transport bsegs _ m m' _ _ ENO MU WM). cbn [cells_size csize disjoint_from Nat.add].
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
Hypothesis Hlaws : env_laws bsegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law bsegs addr zri iblocks.
Hypothesis Hpush : cl_push_laws addr env frame client cl_live cl_frames cl_push.

Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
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
  /\ envA Σ (cl_push c (f, 2%nat)) s m (owned r) (wz (sp1 - 96)) tp lo /\ gzf s m file r /\ mode_ok r /\ api_ok r
  /\ CL m
  /\ bytes_at bsegs m dp (gz_bytes rest) /\ Forall (fun x => 0 <= x < 256) rest
  /\ (0 < zlen rest -> acc bsegs m dp (zlen rest))
  /\ client (cl_push c (f, 2%nat)) s (wz (sp1 - 96)) dp (zlen rest) /\ 0 < dp /\ dp + zlen rest <= lo
  /\ zlen rest < 2 ^ 31
  /\ (sp1 = usp - 256 \/ sp1 = usp - 272) /\ sp1 mod 32 = 0 /\ usp mod 16 = 0
  /\ lo + FUZZ_STACK_GZ <= usp /\ usp + 16 <= USTACK_TOP
  /\ 0 < f /\ f mod 64 = 0 /\ f + 256 <= rt_sp0 RT Σ0 - STACK_WIN /\ (f + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ ART RT Σ m /\ mem_inv bsegs m /\ stk bsegs m lo (sp1 - 96)
  /\ rt_frames RT Σ = (f, 2%nat) :: rt_frames RT Σ0 /\ rt_sp0 RT Σ = rt_sp0 RT Σ0
  /\ (length fs <= 1 + i)%nat
  /\ rt_credit RT Σ0 - rt_credit RT Σ + hpot r <= HARNESS_FRAME_CR + fold_right Z.add 0 (map cr_of fs)
  /\ (length (rt_live RT Σ) <= length (rt_live RT Σ0) + live_used i)%nat
  /\ rt_sp0 RT Σ0 - STACK_WIN <= lo
  /\ (length (rt_frames RT Σ0) + FUZZ_FK_GZ <= FRAMES_MAX)%nat
  /\ FUZZ_CR_GZ <= rt_credit RT Σ0
  /\ Z.of_nat (length (rt_live RT Σ0)) + FUZZ_LIVE_GZ <= LIVE_MAX
  /\ (0 < zlen rest -> exists p n, In (p, n) (cl_live c) /\ p <= dp /\ dp + zlen rest <= p + n)
  /\ (forall x, f <= x < f + 256 \/ f ≫ 3 + 2147450880 <= x < f ≫ 3 + 2147450880 + 32 ->
        ~ aclient (rt_live RT Σ0) (rt_frames RT Σ0) (sp1 - 96) x)
  /\ rt_vsh RT Σ = vsh ++ zrun ((rt_ceil RT Σ0 - sp1) / 8) ++ rt_vsh RT Σ0 /\ vsh_okP vsh
  /\ usp <= rt_ceil RT Σ0
  /\ sz_ok r.

(** The world at gzopen's return, before the frame cells +8 and +72 are stored: [c8] and [c72] there. *)
Definition hworldA_j (c8 c72 : cell) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) : Prop :=
  hworldA_c (fun m0 => hcellsP_j m0 usp sp1 f rsav c8 c72) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
    rest.

Lemma hworldA_of_c : forall i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest,
  hworldA_c (fun m0 => hcellsP m0 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav) i fs c s0st m00 Σ0 lo
    usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest.
Proof. intros until rest. intros H. exact H. Qed.

(** Writes inside the frame's first run [sp1, sp1 + 128), with the stack from the VLA to [usp] whole, keep the world
    but its harness cells: the gz layer's [env] by popping to the entry's [usp] (GzEnvLaws' [law_pop]) and pushing
    back ([law_push]), the frame by [law_own_write] there, the handle (its blocks are outside the stack:
    [law_stack_sep]), the runtime (the cells are the harness's stack: [ART_of_munch]). *)
Lemma hworldA_c_store : forall (CL CL' : mem -> Prop) (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem)
    (Σ0 : rts RT) (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem)
    (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) (W : list (Z * Z)),
  hworldA_c CL i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  stk bsegs m (sp1 - 96) usp -> munch W m m' -> wmono bsegs m m' -> mem_inv bsegs m' ->
  (forall x, outside [(sp1, sp1 + 128)] x -> outside W x) -> CL' m' ->
  hworldA_c CL' i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until W. intros HW STK MU WM MI' SUB CLm'.
  destruct HW as (ENV0 & ART0 & FR & ENV & GZF & MOK & API & _ & DATA & DRNG & ACC & CLI & DPOS & DLO & DLEN & HSP
                  & S32 & U16 & LOU & UT & F0 & F64 & FLO & FHI & ARTm & MI & STK1 & FRS & SP0 & LFS & CR & LV & BSP
                  & BFK & BCR & BLV & INC & NFA & VSA & V12 & CEA).
  pose proof Hlaws as (_ & _ & L_sep & _ & L_own & L_push & L_pop & _ & _ & L_trans & L_mono & _).
  pose proof Hpush as (_ & _ & P_envin & _ & P_frout & _).
  set (c1 := cl_push c (f, 2%nat)) in *.
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  pose proof STK1 as (LO0 & _ & _).
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  assert (MU0 : munch [(sp1, sp1 + 128)] m m') by exact (munch_weaken W _ m m' SUB MU).
  assert (MUL : munch [(lo, usp)] m m').
  { apply (munch_weaken [(sp1, sp1 + 128)] _ m m'); [| exact MU0].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I]. }
  assert (MUO : munch ((lo, usp) :: fp_of addr (owned r)) m m').
  { apply (munch_weaken [(lo, usp)] _ m m'); [| exact MUL].
    intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [exact Hx | exact I]. }
  pose proof ENV0 as (E0 & _). destruct ENV as (E1 & TPA & OWN & CLL & CLF & LEN).
  (* the entry's env at the pushed client: the fake frame lies below lo, and nothing is owned there *)
  assert (E0' : env c1 s0st m00 [] (wz usp) tp lo).
  { apply (P_envin c (f, 2%nat) s0st m00 [] (wz usp) tp lo E0); [| constructor |].
    - cbn [fst snd]. change (fs_size 2) with 256. pose proof FLO as B. pose proof BSP as B'. lia.
    - exact (proj2 (af_frames_align RT AF Σ m f 2%nat ARTm ltac:(rewrite FRS; left; reflexivity))). }
  assert (EU1 : env c1 s m (owned r) (wz usp) tp lo).
  { apply (L_pop c1 s m (owned r) (wz usp) (wz (sp1 - 96)) tp lo s0st m00 [] E1 E0'); rewrite ?EU, ?ES;
      [lia | exact STK]. }
  assert (E1' : env c1 s m' (owned r) (wz (sp1 - 96)) tp lo).
  { apply (L_push c1 s m m' (owned r) (wz usp) (wz (sp1 - 96)) tp lo EU1); rewrite ?EU, ?ES;
      [lia | exact MUO | exact WM | exact MI']. }
  destruct (L_own c1 s m m' (owned r) (wz usp) tp lo EU1 ltac:(rewrite EU; exact MUO) WM MI') as [_ FR1].
  pose proof (L_trans c s0st s s m00 m m' (wz usp) ERRNO_IV FR
                (L_mono c s s m m' (wz usp) (wz usp) [] ERRNO_IV (P_frout c (f, 2%nat) s s m m' (wz usp) [] FR1)
                   (Z.le_refl _) (fun _ _ => I))) as FR'.
  pose proof (L_sep c1 s m (owned r) (wz usp) tp lo EU1) as SEP. rewrite EU in SEP.
  assert (GZF' : gzf s m' file r).
  { destruct r as [g|]; [| exact GZF].
    destruct (API g eq_refl) as (SRC & _ & _).
    apply (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m' file g GZF SRC).
    eapply munch_keeps; [exact MUL | exact WM |].
    exact (outside_one_of _ lo usp SEP). }
  assert (DATA' : bytes_at bsegs m' dp (gz_bytes rest)).
  { apply (bytes_at_transport bsegs _ m m' _ _ DATA MU0). cbn [disjoint_from]. split; [| exact I].
    left. unfold gz_bytes, zlen in *. rewrite length_map. lia. }
  assert (ACC' : 0 < zlen rest -> acc bsegs m' dp (zlen rest)).
  { intros Hn. apply (acc_transport _ m m' dp (zlen rest) (ACC Hn) MU0 Hn). cbn [disjoint_from]. split; [| exact I].
    left. unfold shad, SHB.
    assert (Q : (dp + zlen rest - 1) / 8 < 17592186044416) by (apply Z.div_lt_upper_bound; lia).
    assert (Q0 : 0 <= dp / 8) by (apply Z.div_pos; lia).
    lia. }
  assert (ART' : ART RT Σ m').
  { apply (ART_of_munch RT AF Σ m m' _ lo ARTm ltac:(rewrite SP0; exact BSP) MU0 WM).
    apply wclient_cons; [| apply wclient_nil]. intros x Hx. left. unfold USTACK_TOP. lia. }
  assert (STK' : stk bsegs m' lo (sp1 - 96)).
  { apply (stk_transport_disjoint bsegs _ m m' lo (sp1 - 96) STK1 MU0 WM). cbn [disjoint_from].
    split; [lia | exact I]. }
  exact (conj ENV0 (conj ART0 (conj FR' (conj (conj E1' (conj TPA (conj OWN (conj CLL (conj CLF LEN)))))
          (conj GZF' (conj MOK (conj API (conj CLm' (conj DATA' (conj DRNG (conj ACC' (conj CLI (conj DPOS
          (conj DLO (conj DLEN (conj HSP (conj S32 (conj U16 (conj LOU (conj UT (conj F0 (conj F64 (conj FLO
          (conj FHI (conj ART' (conj MI' (conj STK' (conj FRS (conj SP0 (conj LFS (conj CR (conj LV (conj BSP
          (conj BFK (conj BCR (conj BLV (conj INC (conj NFA (conj VSA (conj V12 CEA)))))))))))))))))))))))))))))))))))))))).
Qed.

(** The stores after gzopen's return (the handle at +72; with input left also ~(f + 64) at +8) give the loop's
    world: the frame's first run at [m'] with the handle and a word [w8] at +8 that is ~(f + 64) when [hcellsP]'s
    [live8] holds. *)
Lemma hworldA_of_go : forall (i : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT)
    (lo usp : Z) (tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m m' : mem) (Σ : rts RT)
    (r : option G) (file dp : Z) (rest : list Z) (j8 j72 : list byte) (W : list (Z * Z))
    (j0 j16 j1 : list byte) (w8 : word),
  hworldA_j (CB 8 j8) (CB 8 j72) i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp rest ->
  munch W m m' -> (forall x, outside [(sp1, sp1 + 128)] x -> outside W x) -> wmono bsegs m m' -> mem_inv bsegs m' ->
  rw_cells bsegs m' sp1 (hframeP_j sp1 f j0 j16 j1 (C8 w8) (C8 (wz file))) ->
  (((0 <? zlen rest) || (0 <? Z.of_nat i)) = true -> w8 = wz (18446744073709551615 - (f + 64))) ->
  hworldA i fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m' Σ r file dp rest.
Proof.
  intros until w8. intros HW MU SUB WM MI' FR' L8.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((k0 & k16 & k1 & FR) & REST) & _ & _ & _ & _ & _ & _ & _
                    & HSP & _ & _ & LOU & UT & F0 & _ & FLO & _ & ARTm & _ & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 256 <= lo) by (pose proof FLO as B; pose proof BSP as B'; unfold STACK_WIN in B, B'; lia).
  pose proof (stk_of_rw_cells bsegs m _ _ FR) as STF. unfold hframeP_j in STF. cbn [cells_size csize Nat.add] in STF.
  replace (sp1 + Z.of_nat 128) with (sp1 + 128) in STF by lia.
  pose proof (hwa_rest_stk m usp sp1 f rsav REST STF ltac:(lia) ltac:(lia)) as STK.
  assert (MU0 : munch [(sp1, sp1 + 128)] m m') by exact (munch_weaken W _ m m' SUB MU).
  apply hworldA_of_c.
  apply (hworldA_c_store (fun m0 => hcellsP_j m0 usp sp1 f rsav (CB 8 j8) (CB 8 j72))
           (fun m0 => hcellsP m0 usp sp1 f file ((0 <? zlen rest) || (0 <? Z.of_nat i)) rsav) i fs c s0st m00 Σ0 lo
           usp tp rsav sp1 f vsh s m m' Σ r file dp rest W HW STK MU WM MI' SUB).
  split.
  - exists j0, j16, j1, w8. split; [exact FR' | exact L8].
  - apply (hwa_rest_store m m' usp sp1 f rsav REST MU0 WM); lia.
Qed.

Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot cs.
Hypothesis EPI :
  epi_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
    cl_push RT nstep cr_of hpot.

(** gzopen's return: the handle stored in the frame, then the loop's first iteration (the loop's cell +8 stored), or
    the exit for an input with no operation byte; as implMA of the rest of fuzz_one_p.  The registers at the
    return: the handle in a0, the fake frame's shadow address in s2, the input left in s5 and its address in s9;
    the code reads no other one before it writes it. *)
Lemma afterA : forall (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z) (gp tp : word)
    (ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word) (sp1 f : Z) (vsh : list byte)
    (s : St) (m : mem) (Σ : rts RT) (r : option G) (file dp : Z) (rest : list Z) (j8 j72 : list byte)
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3v s4v s6v s7v s8v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  hworldA_j (CB 8 j8) (CB 8 j72) 0 fs c s0st m00 Σ0 lo usp tp
    (rsav_ofP ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) sp1 f vsh s m Σ r file dp rest ->
  frm0 fc -> open_ok r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc
    (eq (MS (mkR ra (wz (sp1 + -96)) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz file) a1 a2 a3 a4 a5 a6 a7
                 s3v (wz (f ≫ 3 + 2147450880)) s4v (wz (zlen rest)) s6v s7v s8v (wz dp) s10v s11v t3 t4 t5 t6)
            F (wz HW_RA_GO) fc None m (seg_rom bsegs))) cf ->
  implMA bsegs node nstep obsF (gbind gops (run_ops_p gops hops gfuel r (ops_kP 1 rest)) epikP) s
    (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf.
Proof.
  intros until cf. intros HW FRM OPEN FDO MST HA.
  pose proof OPEN as [_ USED].
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & ((j0 & j16 & j1 & FR) & REST) & _ & _ & _ & _ & _ & _ & DLEN
                    & HSP & S32 & _ & LOU & UT & F0 & _ & FLO & _ & ARTm & MI & _ & _ & SP0 & _ & _ & _ & BSP & _).
  pose proof (af_sp0_win RT AF Σ m ARTm) as SPW.
  assert (SPB : usp - 272 <= sp1 <= usp - 256) by (destruct HSP; lia).
  assert (LOU' : lo + 262144 <= usp) by exact LOU.
  assert (UT' : usp + 16 <= 140737488355328) by exact UT.
  assert (LOB : 0x7fff7f800000 <= lo) by (pose proof BSP as B; unfold STACK_WIN in B; lia).
  assert (FLO' : f + 256 <= lo) by (pose proof FLO as B; pose proof BSP as B'; unfold STACK_WIN in B, B'; lia).
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroomP 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0 in HA.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. eapply (hwp_after_e usp sp1 f dp file); first [exact FR | exact MI | lia]. }
    intros c1 Hc1. destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m' & -> & MU & WM & MI' & FR') & Hc1').
    clear Hc1.
    (* the cell +8 was not stored: its 8 bytes as a word; [live8] is false for an empty input at round 0 *)
    pose proof (hwa_frame_w8 m' sp1 f j0 j8 j16 j1 _ FR') as FR8.
    assert (L8 : ((0 <? zlen (@nil Z)) || (0 <? Z.of_nat 0)) = true ->
                 le_bytes_to_word j8 = wz (18446744073709551615 - (f + 64)))
      by (intros H; vm_compute in H; discriminate H).
    assert (SUB : forall x, outside [(sp1, sp1 + 128)] x -> outside [(sp1 + 72, sp1 + 80)] x).
    { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | exact I]. }
    pose proof (hworldA_of_go 0 fs c s0st m00 Σ0 lo usp tp _ sp1 f vsh s m m' Σ r file dp [] j8 j72 _ j0 j16 j1 _
                  HW MU SUB WM MI' FR8 L8) as HW'.
    assert (ROOM0 : gz_room r 0).
    { destruct ROOM as [U _]. intros g Hg. specialize (U g Hg).
      assert (E : Z.of_nat 2 * 2 ^ 61 = 4611686018427387904) by reflexivity. lia. }
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 [])) epikP s
             (fun y s' c' => y = (r, false) /\ s' = s /\ c' = c1)).
    { cbn [ops_kP dec_op run_ops_p]. rewrite GRET. apply (implMA_retF nstep). split; [reflexivity | split; reflexivity]. }
    intros y s' c' (-> & -> & ->).
    eapply (EPI 0%nat fs c s0st m00 Σ0 lo usp gp tp sp1 f vsh s m' Σ r file dp [] false)
      with (PMc := pin PMc (cfg_model cf)) (cf := c1);
      [exact HW' | exact FRM | exact ROOM0 | lia | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
      | exact Hc1'].
  - assert (ZL : 1 <= zlen (b :: d')) by (rewrite zlen_consP; unfold zlen; lia).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST| exact (asta_pin RT Σ PMc _ cf HA)| |].
    { intros ms <-. eapply (hwp_after usp sp1 f (zlen (b :: d')) dp file); first [exact FR | exact MI | lia]. }
    intros c1 Hc1.
    destruct (ASTA_unpack RT Σ _ _ c1 Hc1) as (ms1 & (m' & a0' & -> & MU & WM & MI' & FR') & Hc1').
    clear Hc1.
    assert (SUB : forall x, outside [(sp1, sp1 + 128)] x -> outside [(sp1 + 8, sp1 + 16); (sp1 + 72, sp1 + 80)] x).
    { intros x Hx. cbn [outside] in Hx |- *. destruct Hx as [Hx _]. split; [lia | split; [lia | exact I]]. }
    pose proof (hworldA_of_go 0 fs c s0st m00 Σ0 lo usp tp _ sp1 f vsh s m m' Σ r file dp (b :: d') j8 j72 _ j0 j16 j1
                  _ HW MU SUB WM MI' FR' (fun _ => eq_refl)) as HW'.
    apply (igbA gops nstep Hnobs GBIND _ _ (run_ops_p gops hops gfuel r (ops_kP 1 (b :: d'))) epikP s
             (fun y s' cf' => implMA bsegs node nstep obsF (epikP y) s'
                (hpostA ra0 (wz usp) gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo Σ0) cf')).
    { eapply (lh1A gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live
                cl_frames cl_push RT AF nstep Hnobs cr_of hpot GBIND GRET CASES EPI fs c s0st m00 Σ0 lo usp
                gp tp
                ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o sp1 f vsh s m' Σ r file dp b d')
        with (PMc := pin PMc (cfg_model cf)) (cf := c1);
        [exact HW' | exact FRM | exact ROOM | exact (pin_fdfs_only PMc _ FDO) | exact (pin_mat_stable PMc _ MST)
        | exact Hc1']. }
    intros y s' cf' H. exact H.
Qed.

End AfterA.
