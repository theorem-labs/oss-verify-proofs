(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: the fd/fs predicate PMfd also requires the channel-reader flag, and the stability premise on predicates of fds and fs also takes that flag; STACK_SPAN (0x5D0000 bytes) is the stack span the start state guarantees below sp, and call_ok's stack floor is measured by it instead of STACK_WIN; a stack range of rng_class may end at USTACK_TOP - 9 and a printed string's padding at USTACK_TOP - 8 (argv's strings now sit at the top of the start block) instead of USTACK_TOP - 16; taken in part from projects/simdjson/fuzz_ondemand/proofs/lib/A/RT_iface.v, lines 23-40, 93-97, 135, 488-492. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/RT_iface.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its addresses and numbers changed; 2414 of its 2435 lines of code are new or changed and 506 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzA/PGzgetcOkA.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: faster proof: each slow arithmetic step of gzgetc_genA and gzgetc2_genA is shown from the facts it needs only. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit I_lift I_lkit Zh_kit ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRead GzRel GzFrame GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import ImplMA GzContractsA GzReadContractsA GzKeepA GzReadKitA WalkA KitA
  PGzgetcA GzLibContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Str_tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GunHdA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzErrno14A.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** A read handle back as a read handle: its potential does not grow (GzPotA's [pot_keep]). *)
Lemma gc_pot_rd : forall {ptr DS IS : Type} (g g' : gzst ptr DS IS), g_mode g = GZ_READ -> g_mode g' = GZ_READ ->
  pot_keep (Some g) (Some g').
Proof.
  intros ptr DS IS g g' Hm Hm' ga gb E1 E2. injection E1 as <-. injection E2 as <-.
  split; [congruence|]. intros Hw. rewrite Hm in Hw. unfold GZ_READ, GZ_WRITE in Hw. lia.
Qed.

(** [pot_keep f (fst r)] at a return: the handle as it was, or a read handle back in read mode. *)
Local Ltac gc_pot :=
  cbn [fst snd];
  first [ exact (pot_keep_refl _)
        | (apply gc_pot_rd; first [ assumption | congruence
                                  | (cbn [pr_upd set_pos set_xnext set_have set_x set_past set_seek g_mode]; congruence) ]) ].

(** The model's head ([gz_head] on [pad0_14]) as PGzgetcA's head cells: the again word as its own cell. *)
Lemma gc_hd_of : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                        direct how start eof past level strategy reset skip seek err msg p pad1,
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1) ->
  rw_cells asegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd); C8 (wz path);
     C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p)));
     C4 (wz how); C4 (wz (g_again g)); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)].
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 H.
  assert (L : (16 <= length p)%nat) by (eapply head_cells_pad0_len; exact H).
  destruct (gunA_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  assert (E3 : firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g))).
  { rewrite (gunA_pad0_split g p L). exact (proj1 (proj2 (proj2 (gunA_pad0_4444 g _ _ _ _ L1 L2 L3 L4)))). }
  unfold gz_head in H, W. rewrite E3 in H, W.
  eapply rw_cells_recast; [exact H| |].
  - cbn [cells_wf cell_wf] in W |- *. tauto.
  - cbn [cells_bytes cbytes]. reflexivity.
Qed.

Lemma gc_hd_to : forall {ptr DS IS : Type} (g : gzst ptr DS IS) m A have nxt pos mode fd path size want inp outp
                        direct how start eof past level strategy reset skip seek err msg p pad1 (a : Z),
  a = g_again g -> (16 <= length p)%nat ->
  rw_cells asegs m A
    [C4 (wz have); CB 4 (firstn 4 (pad0_14 g p)); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd); C8 (wz path);
     C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); CB 4 (firstn 4 (skipn 4 (pad0_14 g p)));
     C4 (wz how); C4 (wz a); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
     C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 (pad0_14 g p))); C8 (wz msg)] ->
  rw_cells asegs m A (gz_head have nxt pos mode fd path size want inp outp direct how start eof past level strategy
                        reset skip seek err msg (pad0_14 g p) pad1).
Proof.
  intros ptr DS IS g m A have nxt pos mode fd path size want inp outp direct how start eof past level strategy reset
         skip seek err msg p pad1 a Ha L H. subst a.
  destruct (gunA_runs_len p L) as (L1 & L2 & L3 & L4).
  pose proof H as [[W _] _].
  assert (E3 : firstn 4 (skipn 8 (pad0_14 g p)) = le4 (wz (g_again g))).
  { rewrite (gunA_pad0_split g p L). exact (proj1 (proj2 (proj2 (gunA_pad0_4444 g _ _ _ _ L1 L2 L3 L4)))). }
  unfold gz_head. rewrite E3.
  eapply rw_cells_recast; [exact H| |].
  - cbn [cells_wf cell_wf] in W |- *. rewrite le4_length14. tauto.
  - cbn [cells_bytes cbytes]. reflexivity.
Qed.

Lemma gc_mbind_mret : forall {St A B : Type} (a : A) (f : A -> @M St B), mbind (mret a) f = f a.
Proof. intros. reflexivity. Qed.

Lemma gc_not_reading : forall {ptr DS IS : Type} (g : gzst ptr DS IS), not_reading g = true ->
  g_mode g <> GZ_READ \/ (g_err g <> 0 /\ g_err g <> -5 /\ g_again g = 0 /\ x_have (g_x g) = 0).
Proof.
  intros ptr DS IS g H. unfold not_reading in H. apply orb_true_iff in H. destruct H as [H|H].
  - left. intros E. rewrite E, Z.eqb_refl in H. discriminate H.
  - right. unfold read_blocked in H. apply andb_true_iff in H. destruct H as [H H3].
    apply andb_true_iff in H. destruct H as [H H2].
    apply negb_true_iff in H. apply orb_false_iff in H. destruct H as [H1 H1'].
    apply Z.eqb_neq in H1, H1'. apply Z.eqb_eq in H2, H3. unfold Z_OK, Z_BUF_ERROR in H1, H1'. repeat split; assumption.
Qed.

Ltac ul := unfold SEGTOP_A, STACK_WIN, USTACK_TOP, RT_STACK in *; lia.

Definition ret_st_fc (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v : word) (fc : bv 32) (m' : mem)
    (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F' (ret_pc ra) fc None m' (seg_rom asegs).

Definition stack_malloc_contract_fc (RT : rt_sig) (k : nat) : Prop :=
  forall (Σ : rts RT) PMc (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         F fc (m : mem) (lo : Z),
  fdfs_only PMc -> mat_stable PMc -> (k = 0 \/ k = 2 \/ k = 1)%nat -> tp = Z_to_bv 64 0x602418 ->
  (length (rt_frames RT Σ) < FRAMES_MAX)%nat -> 1 <= rt_credit RT Σ ->
  ART RT Σ m -> mem_inv asegs m -> call_ok RT Σ m sp lo ->
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                         t3 t4 t5 t6 F fc (e_stack_malloc k) m)))
    (fun c => exists (Σ' : rts RT) (f : Z),
       ASTA RT Σ' PMc (fun ms => exists m', ret_st_fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (Z_to_bv 64 f) fc m' ms
         /\ rt_after RT Σ' (bv_unsigned sp) lo m m' /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) m m'
         /\ wr_at asegs m' f (fs_size k - 8) /\ wr_at asegs m' (shad f) (fs_size k / 8)) c
       /\ rt_frames RT Σ' = (f, k) :: rt_frames RT Σ /\ rt_live RT Σ' = rt_live RT Σ /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ rt_credit RT Σ' = rt_credit RT Σ - 1 /\ 0 < f /\ f mod 64 = 0 /\ f + fs_size k < USTACK_TOP).

(** The form from RT_iface's [stack_malloc_contract] by name: on the stage (RT_RETST=1) it returns with the caller's
    fcsr, its [ret_st] word for word [ret_st_fc]. *)
Lemma stack_malloc_contract_fc_of : forall (RT : rt_sig) (k : nat), stack_malloc_contract RT k -> stack_malloc_contract_fc RT k.
Proof. intros RT k H. exact H. Qed.

Module GetcV.
Import ITree.Exc.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P.Str_tac.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP.GzCall.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Set Default Goal Selector "all".
Section Body.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (fd path size want inp outp direct how start eof past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte).

(** 1.4's head: the word [ag] (again) sits at offset 76, in pad0's bytes [8,12). *)
Local Notation hd have nxt pos mode ag err :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd); C8 (wz path);
   C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0));
   C4 (wz how); C4 (wz ag); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.
Lemma gzgetc_wfast3 : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (lo have nxt pos err P N : Z) (bt : byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  In (P, N) (rt_live RT Σ) -> P <= nxt < P + N ->
  rw_cells asegs m A (hd have nxt pos GZ_READ 0 err) -> ((err = 0 \/ err = -5) \/ (err <> 0 /\ err <> -5)) ->
  - 2 ^ 31 <= err < 2 ^ 31 -> 0 < have < 2 ^ 31 ->
  rw_cells asegs m nxt [C1 bt] -> (nxt + 1 <= A \/ A + 248 <= nxt) ->
  - 2 ^ 62 <= pos < 2 ^ 62 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' (m' : mem), ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned bt)) a1' a2' (wz (-5)) a4 a5 a6 a7 s2 (wz A) (wz nxt) s5
              (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz E) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' A (hd (have - 1) (nxt + 1) (pos + 1) GZ_READ 0 err)
      /\ munch [(A, A + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA LOW INA INP HnP GH Herr Ebnd HH Hb Hd HP MI. ggc_pcs_cases PCS.
  pose proof (af_live_range RT AF Σ m _ _ HA INP) as (P0 & Pe & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, USTACK_TOP, SEGTOP_A in Pe, SPR.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact INA| lia]).
  assert (LND : Z.land nxt 7 = nxt mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (keep_intro _ INP) as KP. clear INP.
  unfold GZ_READ in GH.
  zstep. br K0.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep.
  destruct Herr as [[-> | ->] | (Hne0 & Hne5)].
  1: (first [if_lit | br K4]; zstep; first [if_lit | br K4']).
  2: (first [if_lit | br K4]).
  3: (brf K4; [ (exfalso; apply mod64_int_eq_l in K4; [|lia|lia]; lia) |
      zstep; brf K4'; [ (exfalso; apply mod64_int_eq_l in K4'; [|lia|lia]; lia) |
      zstep; zstep; zstep; zstep; first [if_lit | br K4a];
      zstep; (rewrite sx32_wz by lia);
      zstep; first [if_lit | br K4b];
      zstep; zstep; zstep; first [if_lit | br K4c];
      zstep; (rewrite sx32_wz by lia);
      zstep; brf K4d; [ (exfalso; lia) | idtac ] ] ]).
  zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K6].
  zstep. zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia.
  zstep. br K8.
  zstep. zstep. first [if_lit | br K8'].
  zstep. zstep. ls.
  zstep. zstep. zstep. zstep. first [if_lit | br K9].
  zstep. zstep. ls.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K10].
  zstep. zstep. ls.
  zstep. zstep. zstep.
  (* the pending byte's shadow byte, read from the runtime at the current memory *)
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ P N HAc KP) (nxt - P) ltac:(lia)) as (b & HB & SB).
  replace (P + (nxt - P)) with nxt in HB, SB by lia.
  unfold shad in HB.
  replace (nxt / 8) with (Z.shiftr nxt 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD.
  cbn [firstn skipn] in RD.
  unfold sh_ok in SB.
  pose proof (Z.mod_pos_bound nxt 8 ltac:(lia)) as NM.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K11]; zstep
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K11; zstep; rewrite ?LND; zstep; brf K12;
      [ zstep | rewrite !signed_wz in K12 by lia; exfalso; lia ] ].
  apply evt_done; do 3 eexists; split; [reflexivity|].
  split; [exact GH|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.
End Body.
End GetcV.

Module GetcU.
Import ITree.Exc.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P.Str_tac.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzP.GzCall.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Definition ggc_pcs2 (B RA1 D E E2 RA2 STR : Z) : Prop :=
  (B = 0xa3648 /\ RA1 = 0xa36a8 /\ D = 0xa3740 /\ E = 0xa3884 /\ E2 = 0xa38c0 /\ RA2 = 0xa3864 /\ STR = 0x166e2).

Ltac ggc_pcs2_cases PCS :=
  destruct PCS as (-> & -> & -> & -> & -> & -> & ->).

Lemma ggc_pcs2_facts : forall B RA1 D E E2 RA2 STR, ggc_pcs2 B RA1 D E E2 RA2 STR ->
  0 < B < 2 ^ 20 /\ RA1 mod 2 = 0 /\ 0 < RA1 < 2 ^ 20 /\ RA2 mod 2 = 0 /\ 0 < RA2 < 2 ^ 20.
Proof. intros B RA1 D E E2 RA2 STR PCS. ggc_pcs2_cases PCS; repeat split; reflexivity. Qed.

Local Set Default Goal Selector "all".

(** The prologue for a 32-aligned sp: the frame, the GOT reads, the UAR flag (1), up to the jal to
    __asan_stack_malloc_0. *)
Lemma gzgetc2_wpro0 : forall (B RA1 D E E2 RA2 STR : Z) (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR -> stk asegs m lo usp -> lo <= usp - 96 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 0 -> client_consts m ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (j : list byte),
      ms = entry_st (wz RA1) (wz (usp + -96)) gp tp t0 t1 t2 (wz usp) (wz (usp + -96))
             (wz 64) (wz 849016) (wz 1) a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 96, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -96)
      /\ rw_cells asegs m1 (usp + -96) [C8 (wz 0); CB 16 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1;
                                         C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc B m).
Proof.
  intros until m. intros PCS ST LO LOS SPH S32 CC MI. ggc_pcs2_cases PCS.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 96, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 96%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 96 _ [] [8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 11 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -96)) by lia.
  replace (32 * ((usp + -96) / 32)) with (usp + -96) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2. zstep. zstep. if_false.
  zstep. zstep.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The same for an sp 16 above a 32-aligned address: the frame then sits 16 above the aligned sp. *)
Lemma gzgetc2_wpro16 : forall (B RA1 D E E2 RA2 STR : Z) (usp lo : Z) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                               t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR -> stk asegs m lo usp -> lo <= usp - 112 -> 0x7fff7f800000 <= lo -> usp < 2^63 -> usp mod 32 = 16 -> client_consts m ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists (m1 : mem) (jg j : list byte),
      ms = entry_st (wz RA1) (wz (usp + -112)) gp tp t0 t1 t2 (wz usp) (wz (usp + -112))
             (wz 64) (wz 849016) (wz 1) a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc (e_stack_malloc 0) m1
      /\ munch [(usp - 112, usp)] m m1 /\ wmono asegs m m1 /\ mem_inv asegs m1 /\ stk asegs m1 lo (usp + -112)
      /\ rw_cells asegs m1 (usp + -112) [CB 16 jg; C8 (wz 0); CB 16 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2;
                                          C8 s1; C8 s0; C8 ra])
    (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
       t3 t4 t5 t6 F fc B m).
Proof.
  intros until m. intros PCS ST LO LOS SPH S32 CC MI. ggc_pcs2_cases PCS.
  destruct CC as (G1 & G2 & G3 & G4).
  unfold entry_st, e_stack_malloc, g_GOT_shadow_offset_cell, g_shadow_memory_dynamic_address, g_GOT_detect_uar,
    g_detect_stack_use_after_return, SHB in *.
  pose proof ST as (STa & STb & _).
  pose proof (munch_refl [(usp - 112, usp)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (EU : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; lia).
  carve_frame 112%nat ST.
  apply (rw_cells_split_CB asegs _ _ [] 112 _ [] [16; 8; 16; 8; 8; 8; 8; 8; 8; 8; 8; 8]%nat) in FR; [| reflexivity].
  cbn [mk_CB_cells app] in FR.
  zhide.
  do 11 lstep.
  lstep. lstep. rewrite (land_m32 (usp + -96)) by lia.
  replace (32 * ((usp + -96) / 32)) with (usp + -112) by (Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. lstep. clear G3. lstep. clear G1. lstep. clear G4. lstep. clear G2. zstep. zstep. if_false.
  zstep. zstep.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST| exact FR].
Qed.

(** The fake frame's descriptor (its magic, the frame description string [STR], the function's pc [B]), the local
    byte's shadow (F1 F1 F1 F1 01 F3 F3 F3) and the released frame's shadow (F5). *)
Lemma gzgetc2_wfr : forall (B RA1 D E E2 RA2 STR : Z) (sp1 usp f : Z)
    (gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jx jh js : list byte),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> sp1 mod 32 = 0 -> 0 < sp1 -> sp1 + 16 <= usp -> usp < 2 ^ 47 ->
  f + 64 <= sp1 -> 0x7fff7f800000 <= sp1 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells asegs m (sp1 + 16) [CB 8 jx] -> rw_cells asegs m f [CB 24 jh] ->
  rw_cells asegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      ms = MS (mkR (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz (-1)) (wz STR) (wz B)
                   (wz (-13)) a4 a5 a6 a7 (wz f) s3 s4 (wz f) (wz 2147450880) (wz (f ≫ 3 + 2147450880))
                   s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz D) fc None m' (seg_rom asegs)
      /\ munch [(sp1 + 16, sp1 + 24); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (sp1 + 16) [C8 (wz f)] /\ rw_cells asegs m' f (ggc_hd B STR)
      /\ rw_cells asegs m' (f ≫ 3 + 2147450880) ggc_sh)
    (MS (mkR (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz f) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz 2147450880)
             s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz RA1) fc None m (seg_rom asegs)).
Proof.
  intros until js. intros PCS Hf0 Hf64 Hfh Hs32 Hs0 Hsu Hu47 Hfs Hsl Hfr HX HD HS MI.
  ggc_pcs2_cases PCS.
  apply (rw_cells_split_CB asegs _ _ [] 24 _ [] [8; 8; 8]%nat) in HD; [| reflexivity]. cbn [mk_CB_cells app] in HD.
  apply (rw_cells_split_CB asegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(sp1 + 16, sp1 + 24); (f, f + 24); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  zstep. zstep. zstep. br K0.
  do 24 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact HX|]. split; [exact HD| exact HS].
Qed.

(** The release, first half (from the body's end): the local byte's shadow F8, the descriptor's magic 0x45e0360e,
    the frame being a fake one, its shadow F5, up to the load of its flag pointer. *)
Lemma gzgetc2_wep1 : forall (B RA1 D E E2 RA2 STR : Z) (f : Z)
    (v ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (jh js : list byte),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  0 < f -> f mod 64 = 0 -> f + 64 < 2 ^ 47 -> (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f) ->
  rw_cells asegs m f [CB 8 jh] -> rw_cells asegs m (f ≫ 3 + 2147450880) [CB 8 js] -> mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v (wz (-11)) a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) s6
                   (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6) F (wz E2) fc None m' (seg_rom asegs)
      /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' f [C8 (wz 0x45e0360e)] /\ rw_cells asegs m' (f ≫ 3 + 2147450880) ggc_f5)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) s6 (wz (f ≫ 3 + 2147450880))
             s8 s9 s10 s11 t3 t4 t5 t6) F (wz E) fc None m (seg_rom asegs)).
Proof.
  intros until js. intros PCS Hf0 Hf64 Hfh Hfr HD HS MI.
  ggc_pcs2_cases PCS.
  apply (rw_cells_split_CB asegs _ _ [] 8 _ [] [1; 1; 1; 1; 1; 1; 1; 1]%nat) in HS; [| reflexivity].
  cbn [mk_CB_cells app] in HS.
  pose proof (munch_refl [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8)] m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
  assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (EF : bv_unsigned (wz f) = f) by (apply unsigned_lit; lia).
  zstep. ls. zstep. zstep. ls. zstep. br K0.
  do 9 ls.
  apply evt_done. eexists. split; [reflexivity|].
  split; [replace (f ≫ 3 + 2147450888) with (f ≫ 3 + 2147450880 + 8) by lia; exact MU|]. split; [exact WM|]. split; [exact MI|].
  split; [exact HD| exact HS].
Qed.

(** The release, second half: the flag byte cleared through the frame's flag pointer (at f + 56), the result,
    the saved registers, the return. *)
Lemma gzgetc2_wep2 : forall (B RA1 D E E2 RA2 STR : Z) (f fl usp : Z) (v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 : word)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m : mem) (b : byte),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  0 < f -> f + 64 < 2 ^ 47 -> 0 < fl -> fl + 1 <= usp - 96 -> usp < 2 ^ 47 ->
  ro_cells asegs m (f + 56) [C8 (wz fl)] -> rw_cells asegs m fl [C1 b] ->
  rw_cells asegs m (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra] ->
  mem_inv asegs m ->
  evt asegs (fun ms => exists m' : mem,
      ms = MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6 cs7 s8 s9 s10 s11
                   t3 t4 t5 t6) F (ret_pc cra) fc None m' (seg_rom asegs)
      /\ munch [(fl, fl + 1)] m m' /\ wmono asegs m m' /\ mem_inv asegs m' /\ rw_cells asegs m' fl [C1 (Z_to_bv 8 0)]
      /\ rw_cells asegs m' (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra])
    (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz E2) fc None m (seg_rom asegs)).
Proof.
  intros until b. intros PCS Hf0 Hfh Hl0 Hlu Hu47 RF HF HSV MI.
  ggc_pcs2_cases PCS.
  pose proof (munch_refl [(fl, fl + 1)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. ls. zstep. zstep.
  do 9 zstep. zstep. zstep.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact HF| exact HSV].
Qed.

(** The body, from the NULL test to the release or to the call of gz_read.  The state's shadow reads come from the
    runtime ([solve_load_shz]: the state is a live chunk, 8-aligned); the pending byte's shadow byte from [acc] on
    its buffer (a live chunk too). *)
Section Body.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (A : Z) (fd path size want inp outp direct how start eof past level strategy reset skip seek msg : Z).
Variables (pad0 pad1 : list byte).

(** 1.4's head: the word [ag] (again) sits at offset 76, in pad0's bytes [8,12). *)
Local Notation hd have nxt pos mode ag err :=
  [C4 (wz have); CB 4 (firstn 4 pad0); C8 (wz nxt); C8 (wz pos); C4 (wz mode); C4 (wz fd); C8 (wz path);
   C4 (wz size); C4 (wz want); C8 (wz inp); C8 (wz outp); C4 (wz direct); CB 4 (firstn 4 (skipn 4 pad0));
   C4 (wz how); C4 (wz ag); C8 (wz start); C4 (wz eof); C4 (wz past); C4 (wz level); C4 (wz strategy);
   C4 (wz reset); CB 4 pad1; C8 (wz skip); C4 (wz err); CB 4 (firstn 4 (skipn 12 pad0)); C8 (wz msg)].

Hypothesis HA0 : 0 < A.
Hypothesis HA8 : A mod 8 = 0.
Hypothesis HAh : A + 248 < 2 ^ 47.

Lemma gzgetc2_wnull : forall (B RA1 D E E2 RA2 STR : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  evt asegs (eq (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz E) fc None m (seg_rom asegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz 0) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom asegs)).
Proof using.
  intros until m. intros PCS. ggc_pcs2_cases PCS.
  zstep. first [if_lit | if_true].
  apply evt_done. reflexivity.
Qed.

(** Refused by 1.4's entry test: not reading, or a serious error with no stall and nothing buffered: -1. *)
Lemma gzgetc2_wnotread : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (have nxt pos mode ag err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) ->
  rw_cells asegs m A (hd have nxt pos mode ag err) -> - 2 ^ 31 <= mode < 2 ^ 31 -> - 2 ^ 31 <= err < 2 ^ 31 ->
  - 2 ^ 31 <= ag < 2 ^ 31 -> - 2 ^ 31 <= have < 2 ^ 31 ->
  (mode <> GZ_READ \/ (err <> 0 /\ err <> -5 /\ ag = 0 /\ have = 0)) -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' a3' s4', ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3' a4 a5 a6 a7 s2 (wz A) s4' s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz E) fc None m (seg_rom asegs))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA IN GH Hm He Hag Hh HN MI. ggc_pcs2_cases PCS.
  unfold GZ_READ in HN.
  zstep. br K0.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. brf K2.
  1: (apply evt_done; do 4 eexists; reflexivity).
  apply mod64_int_eq_l in K2; [|lia|lia].
  destruct HN as [HN|(HN1 & HN2 & HN3 & HN4)]; [exfalso; exact (HN K2)|].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep. brf K4.
  1: (exfalso; apply mod64_int_eq_l in K4; lia).
  zstep. brf K5.
  1: (exfalso; apply mod64_int_eq_l in K5; lia).
  subst ag have.
  zstep. zstep. zstep. zstep. first [if_lit | br K6].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K7].
  zstep. zstep. zstep. first [if_lit | br K8].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K9].
  apply evt_done; do 4 eexists; reflexivity.
Qed.

(** A byte pending in out: x.have, x.pos, x.next stepped; the byte's check passes on its buffer's shadow byte
    ([acc]: 0, or a partial granule covering it); the byte is the result (s3). *)
Lemma gzgetc2_wfast : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (lo have nxt pos err P N : Z) (bt : byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  In (P, N) (rt_live RT Σ) -> P <= nxt < P + N ->
  rw_cells asegs m A (hd have nxt pos GZ_READ 0 err) -> (err = 0 \/ err = -5) -> 0 < have < 2 ^ 31 ->
  rw_cells asegs m nxt [C1 bt] -> (nxt + 1 <= A \/ A + 248 <= nxt) ->
  - 2 ^ 62 <= pos < 2 ^ 62 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' (m' : mem), ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned bt)) a1' a2' (wz (-5)) a4 a5 a6 a7 s2 (wz A) (wz nxt) s5
              (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz E) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' A (hd (have - 1) (nxt + 1) (pos + 1) GZ_READ 0 err)
      /\ munch [(A, A + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA LOW INA INP HnP GH Herr HH Hb Hd HP MI. ggc_pcs2_cases PCS.
  pose proof (af_live_range RT AF Σ m _ _ HA INP) as (P0 & Pe & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, USTACK_TOP, SEGTOP_A in Pe, SPR.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact INA| lia]).
  assert (LND : Z.land nxt 7 = nxt mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (keep_intro _ INP) as KP. clear INP.
  unfold GZ_READ in GH.
  zstep. br K0.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep.
  destruct Herr as [-> | ->].
  1: (first [if_lit | br K4]; zstep; first [if_lit | br K4']).
  2: (first [if_lit | br K4]).
  zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K6].
  zstep. zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia.
  zstep. br K8.
  zstep. zstep. first [if_lit | br K8'].
  zstep. zstep. ls.
  zstep. zstep. zstep. zstep. first [if_lit | br K9].
  zstep. zstep. ls.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K10].
  zstep. zstep. ls.
  zstep. zstep. zstep.
  (* the pending byte's shadow byte, read from the runtime at the current memory *)
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ P N HAc KP) (nxt - P) ltac:(lia)) as (b & HB & SB).
  replace (P + (nxt - P)) with nxt in HB, SB by lia.
  unfold shad in HB.
  replace (nxt / 8) with (Z.shiftr nxt 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD.
  cbn [firstn skipn] in RD.
  unfold sh_ok in SB.
  pose proof (Z.mod_pos_bound nxt 8 ltac:(lia)) as NM.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K11]; zstep
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K11; zstep; rewrite ?LND; zstep; brf K12;
      [ zstep | rewrite !signed_wz in K12 by lia; exfalso; lia ] ].
  apply evt_done; do 3 eexists; split; [reflexivity|].
  split; [exact GH|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.

(** Nothing pending: the call of gz_read(state, f + 32, 1), the local byte at 32 in the fake frame. *)
Lemma gzgetc2_wtoread : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (f nxt pos err : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> In (A, 248) (rt_live RT Σ) -> 0 < f -> f + 64 < 2 ^ 47 ->
  rw_cells asegs m A (hd 0 nxt pos GZ_READ 0 err) -> (err = 0 \/ err = -5) -> mem_inv asegs m ->
  evt asegs (eq (MS (mkR (wz RA2) sp gp tp t0 t1 t2 s0 s1 (wz A) (wz (f + 32)) (wz 1) (wz (-5)) a4 a5 a6 a7 s2 (wz A)
                         (wz (f + 32)) (wz f) (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz GZ_RD_A) fc None m (seg_rom asegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 (wz f) (wz SHB) s7 s8 s9 s10 s11
             t3 t4 t5 t6) F (wz D) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA INA Hf0 Hfh GH Herr MI. ggc_pcs2_cases PCS.
  unfold GZ_READ in GH. unfold GZ_RD_A.
  zstep. br K0.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep.
  destruct Herr as [-> | ->].
  1: (first [if_lit | br K4]; zstep; first [if_lit | br K4']).
  2: (first [if_lit | br K4]).
  zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K6].
  zstep. zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K8].
  do 5 zstep.
  apply evt_done; reflexivity.
Qed.

(** gz_read returned 0 (nothing read): -1, the result already in s3. *)
Lemma gzgetc2_wafter : forall (B RA1 D E E2 RA2 STR : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  evt asegs (eq (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6) F (wz E) fc None m (seg_rom asegs)))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz RA2) fc None m (seg_rom asegs)).
Proof using.
  intros until m. intros PCS. ggc_pcs2_cases PCS.
  zstep. zstep. zstep. first [if_lit | if_true].
  apply evt_done. reflexivity.
Qed.

Lemma gzgetc2_wfast3 : forall (B RA1 D E E2 RA2 STR : Z) (Σ : rts RT) (lo have nxt pos err P N : Z) (bt : byte)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F fc (m : mem),
  ggc_pcs2 B RA1 D E E2 RA2 STR ->
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> In (A, 248) (rt_live RT Σ) ->
  In (P, N) (rt_live RT Σ) -> P <= nxt < P + N ->
  rw_cells asegs m A (hd have nxt pos GZ_READ 0 err) -> ((err = 0 \/ err = -5) \/ (err <> 0 /\ err <> -5)) ->
  - 2 ^ 31 <= err < 2 ^ 31 -> 0 < have < 2 ^ 31 ->
  rw_cells asegs m nxt [C1 bt] -> (nxt + 1 <= A \/ A + 248 <= nxt) ->
  - 2 ^ 62 <= pos < 2 ^ 62 -> mem_inv asegs m ->
  evt asegs (fun ms' => exists a1' a2' (m' : mem), ms' =
      MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (bv_unsigned bt)) a1' a2' (wz (-5)) a4 a5 a6 a7 s2 (wz A) (wz nxt) s5
              (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (wz E) fc None m' (seg_rom asegs)
      /\ rw_cells asegs m' A (hd (have - 1) (nxt + 1) (pos + 1) GZ_READ 0 err)
      /\ munch [(A, A + 136)] m m' /\ wmono asegs m m' /\ mem_inv asegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz A) s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz D) fc None m (seg_rom asegs)).
Proof using HAh HA8 HA0 AF.
  intros until m. intros PCS HA LOW INA INP HnP GH Herr Ebnd HH Hb Hd HP MI. ggc_pcs2_cases PCS.
  pose proof (af_live_range RT AF Σ m _ _ HA INP) as (P0 & Pe & _).
  pose proof (af_sp0_range RT AF Σ m HA) as SPR.
  unfold STACK_WIN, USTACK_TOP, SEGTOP_A in Pe, SPR.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch [(A, A + 136)] m m' -> wmono asegs m m' -> ART RT Σ m')
    by (intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' _ lo HA LOW MU' WM');
        apply wclient_cons; [| apply wclient_nil]; intros x Hx; right; right; left; exists A, 248; split; [exact INA| lia]).
  assert (LND : Z.land nxt 7 = nxt mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  pose proof (keep_intro _ INP) as KP. clear INP.
  unfold GZ_READ in GH.
  zstep. br K0.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K1].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. first [if_lit | br K2].
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K3].
  zstep. rewrite sx32_wz by lia.
  zstep. zstep. zstep. zstep.
  destruct Herr as [[-> | ->] | (Hne0 & Hne5)].
  1: (first [if_lit | br K4]; zstep; first [if_lit | br K4']).
  2: (first [if_lit | br K4]).
  3: (brf K4; [ (exfalso; apply mod64_int_eq_l in K4; [|lia|lia]; lia) |
      zstep; brf K4'; [ (exfalso; apply mod64_int_eq_l in K4'; [|lia|lia]; lia) |
      zstep; zstep; zstep; zstep; first [if_lit | br K4a];
      zstep; (rewrite sx32_wz by lia);
      zstep; first [if_lit | br K4b];
      zstep; zstep; zstep; first [if_lit | br K4c];
      zstep; (rewrite sx32_wz by lia);
      zstep; brf K4d; [ (exfalso; lia) | idtac ] ] ]).
  zstep. zstep. zstep. zstep. first [if_lit | br K5].
  zstep. rewrite sx32_wz by lia.
  zstep. first [if_lit | br K6].
  zstep. zstep. zstep. first [if_lit | br K7].
  zstep. rewrite sx32_wz by lia.
  zstep. br K8.
  zstep. zstep. first [if_lit | br K8'].
  zstep. zstep. ls.
  zstep. zstep. zstep. zstep. first [if_lit | br K9].
  zstep. zstep. ls.
  zstep. zstep. zstep. zstep. zstep. first [if_lit | br K10].
  zstep. zstep. ls.
  zstep. zstep. zstep.
  (* the pending byte's shadow byte, read from the runtime at the current memory *)
  pose proof (AM _ MU WM) as HAc.
  unfold keep in KP.
  destruct (proj2 (af_acc_live RT AF Σ _ P N HAc KP) (nxt - P) ltac:(lia)) as (b & HB & SB).
  replace (P + (nxt - P)) with nxt in HB, SB by lia.
  unfold shad in HB.
  replace (nxt / 8) with (Z.shiftr nxt 3) in HB by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (bytes_at_ov_read asegs _ _ _ 0 1 HB ltac:(cbn; lia)) as RD.
  rewrite Z.add_0_r in RD.
  cbn [firstn skipn] in RD.
  unfold sh_ok in SB.
  pose proof (Z.mod_pos_bound nxt 8 ltac:(lia)) as NM.
  destruct SB as [Sb0 | (Sb1 & Sb2)];
    [ assert (Eb : b = Z_to_bv 8 0) by (apply bv_eq; rewrite Sb0; reflexivity); subst b;
      zstep; zstep; first [if_lit | br K11]; zstep
    | assert (Es : sxb b = wz (bv_unsigned b))
        by (unfold sxb, bv_signed, bv_swrap, bv_wrap; change (bv_half_modulus 8) with 128;
            change (bv_modulus 8) with 256; f_equal; rewrite Z.mod_small by lia; lia);
      zstep; zstep; rewrite Es; br K11; zstep; rewrite ?LND; zstep; brf K12;
      [ zstep | rewrite !signed_wz in K12 by lia; exfalso; lia ] ].
  apply evt_done; do 3 eexists; split; [reflexivity|].
  split; [exact GH|]. split; [exact MU|]. split; [exact WM| exact MI].
Qed.
End Body.
End GetcU.

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : ggc_pcs B RA1 D E E2 RA2 STR.
Hypothesis SM0 : stack_malloc_contract_fc RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv asegs m.
Hypothesis STK0 : stk asegs m lo usp.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
Hypothesis TPA : tp = wz TP_A.

Definition ggc_saved : list cell := [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** What the head leaves at the NULL test: the runtime with the fake frame [f] pushed, the frame from [sp1] (its
    slot at [sp1 + 8] holding [f]) and the saved registers at [usp - 80], the fake frame's descriptor and the local
    byte's shadow, and the client's memory at [Σ] unchanged. *)
Definition GGC_H (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) : Prop :=
  rt_frames RT Σ1 = (f, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv asegs m3 /\ wmono asegs m m3
  /\ (sp1 = usp - 96 \/ sp1 = usp - 112) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 64 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk asegs m3 lo sp1
  /\ (exists j0 jg, rw_cells asegs m3 sp1 [CB 16 j0; C8 (wz f)]
                   /\ rw_cells asegs m3 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg])
  /\ rw_cells asegs m3 (usp + -72) ggc_saved
  /\ rw_cells asegs m3 f (ggc_hd B STR) /\ rw_cells asegs m3 (f ≫ 3 + 2147450880) ggc_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3.

Lemma ggc_head : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc B m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
       ASTA RT Σ1 PMc (eq (MS (mkR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR)
                                   (wz B) (wz (-13)) a4' a5' a6' a7' (wz f) a0 s4 (wz f) (wz SHB)
                                   (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3' t4' t5' t6')
                              F' (wz D) fc None m3 (seg_rom asegs))) cf
       /\ GGC_H Σ1 sp1 f m3).
Proof using TPA CRED FRMAX LOW USP16 USPH LOU STK0 MI0 HA0 MST FDO SM0 PCS RA2 E2 E AF.
  intros. intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R. pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.

  assert (MID : forall (sp1 : Z) (m1 : mem) (j0 jx jg : list byte),
    (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
    munch [(sp1, usp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo sp1 ->
    rw_cells asegs m1 sp1 [CB 16 j0; CB 8 jx] -> rw_cells asegs m1 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg] ->
    rw_cells asegs m1 (usp + -72) ggc_saved ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 849016) (wz 1)
                                   a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                                   (e_stack_malloc 0) m1)) cf ->
    rz asegs cf T).
  { intros sp1 m1 j0 jx jg HSP SP32 MU1 WM1 MI1 ST1 SL1 GAP1 SAV1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 sp1 HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside]. split; [| exact I].
      intros R. apply Ha. left. ul. }
    eapply (cps_realizes asegs _ _ _ cf).
    { eapply (SM0 Σ PMc (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 849016) (wz 1) a3 a4 a5 a6 a7
                s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST).
      - left; reflexivity.
      - rewrite TPA. reflexivity.
      - exact FRMAX.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
        clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & f & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2').
    clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 0) with 64 in WF2, WS2, FUT. change (64 - 8) with 56 in WF2. change (64 / 8) with 8 in WS2.
    assert (INF : In (f, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 f 0 ART2 INF) as (_ & FR1' & _ & FRA).
    change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_hi RT AF Σ1 m2 f 0 ART2 INF) as FPL. change (fs_size 0) with 64 in FPL.

    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); ul. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx.
      apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }

    destruct (wr_at_rw_CB m2 f 24 (wr_at_sub m2 f 56 f 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (shad f) 8 WS2 ltac:(lia)) as (js8 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 8) with 8%nat in SHF.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold shad, SHB in SHF. rewrite <- E3 in SHF.
    assert (STKL : forall y, sp1 <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp1 y) by (intros y Hy; left; ul).
    assert (SL2 : rw_cells asegs m2 sp1 [CB 16 j0; CB 8 jx]).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ SL1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (GAP2 : rw_cells asegs m2 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg]).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ GAP1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize] in Hy. rewrite Nat.add_0_r, Z2Nat.id in Hy by lia. lia. }
    assert (SAV2 : rw_cells asegs m2 (usp + -72) ggc_saved).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      unfold ggc_saved in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    change [CB 16 j0; CB 8 jx] with ([CB 16 j0] ++ [CB 8 jx]) in SL2.
    apply rw_cells_app in SL2 as (SLa & SLb). cbn [cells_size csize Nat.add] in SLb. change (Z.of_nat 16) with 16 in SLb.

    eapply (cps_realizes asegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      pose proof (ggc_pcs_facts _ _ _ _ _ _ _ PCS) as (PFB & PF1e & PF1 & PF2e & PF2). replace (ret_pc (wz RA1)) with (wz RA1) by (symmetry; apply ret_pc_even; [lia | exact PF1e]).
      exact (gzgetc_wfr B RA1 D E E2 RA2 STR sp1 usp f gp tp w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s2 a0 s4 s5 s7 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc m2
               jx jh js8 PCS F0' F64 ltac:(ul) SP32 ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) FPL SLb HDR SHF MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & SLb3 & HDR3 & SHF3) & Hc3'). clear Hc3.
    assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8) by (rewrite E3; Z.div_mod_to_equations; lia).
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
      apply wclient_cons; [intros x Hx; left; ul|].
      apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons; [| apply wclient_nil].
      intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
      change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (newframe_apart RT AF Σ Σ1 m2 f 0 usp x ART2 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
      change (fs_size 0) with 64 in N1, N2. rewrite (shad_add f 64) in N2 by lia. change (64 / 8) with 8 in N2.
      unfold shad, SHB in N2. rewrite <- E3 in N2.
      destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSP LOU; repeat split; ul. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (SLa3 : rw_cells asegs m3 sp1 [CB 16 j0]).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact SLa| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (GAP3 : rw_cells asegs m3 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg]).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact GAP2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
      rewrite Nat.add_0_r, Z2Nat.id by lia. ul. }
    assert (SAV3 : rw_cells asegs m3 (usp + -72) ggc_saved).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold ggc_saved.
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (STK3 : stk asegs m3 lo sp1) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; ul]).
    apply Hk. exists Σ1, sp1, f, m3, w0, w1, w2, e4, e5, e6, e7, w3, w4, w5, w6, F2. split; [exact Hc3'|].
    unfold GGC_H. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact CR1|].
    split; [exact ART3|]. split; [exact MI3|]. split; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]|].
    split; [exact HSP|]. split; [exact SP32|]. split; [exact F0'|]. split; [exact F64|]. split; [ul|].
    split; [exact FPL|]. split; [exact STK3|].
    split; [exists j0, jg; split; [apply (proj2 (rw_cells_app m3 sp1 [CB 16 j0] [C8 (wz f)])); split; [exact SLa3|];
                                    cbn [cells_size csize Nat.add]; change (Z.of_nat 16) with 16; exact SLb3| exact GAP3]|].
    split; [exact SAV3|]. split; [exact HDR3|]. split; [exact SHF3| exact AG03]. }

  destruct A32 as [A32|A32].
  - pose proof (gzgetc_wpro0 B RA1 D E E2 RA2 STR usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m PCS STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes asegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells asegs m1 (usp + -96) ([] ++ [C8 (wz 0); CB 16 j] ++ ggc_saved)) in FR1.
    apply rw_cells_merge in FR1.
    apply (rw_cells_split_CB asegs _ _ [] 24 _ ggc_saved [16; 8]%nat) in FR1; [| reflexivity].
    cbn [mk_CB_cells app] in FR1.
    destruct (proj1 (rw_cells_app m1 (usp + -96) [CB 16 _; CB 8 _] ggc_saved) FR1) as (FRa & SAV1).
    match type of SAV1 with rw_cells _ _ ?a _ => replace a with (usp + -72) in SAV1 by (cbn [cells_size csize Nat.add]; lia) end.
    replace (usp - 96) with (usp + -96) in MU1 by lia.
    refine (MID (usp + -96) m1 _ _ [] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa _ SAV1 cf1 Hc1').
    replace (Z.to_nat (usp + -72 - (usp + -96 + 24))) with 0%nat by lia. apply rw_cells_CB0; ul.
  - pose proof (gzgetc_wpro16 B RA1 D E E2 RA2 STR usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m PCS STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes asegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & jg0 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells asegs m1 (usp + -112) ([] ++ [CB 16 jg0; C8 (wz 0)] ++ ([CB 16 j] ++ ggc_saved))) in FR1.
    apply rw_cells_merge in FR1.
    apply (rw_cells_split_CB asegs _ _ [] 24 _ ([CB 16 j] ++ ggc_saved) [16; 8]%nat) in FR1; [| reflexivity].
    cbn [mk_CB_cells app] in FR1.
    destruct (proj1 (rw_cells_app m1 (usp + -112) [CB 16 _; CB 8 _] (CB 16 j :: ggc_saved)) FR1) as (FRa & FR2).
    match type of FR2 with rw_cells _ _ ?a _ => replace a with (usp + -88) in FR2 by (cbn [cells_size csize Nat.add]; lia) end.
    destruct (proj1 (rw_cells_app m1 (usp + -88) [CB 16 j] ggc_saved) FR2) as (GAP1 & SAV1).
    match type of SAV1 with rw_cells _ _ ?a _ => replace a with (usp + -72) in SAV1 by (cbn [cells_size csize Nat.add]; lia) end.
    replace (usp - 112) with (usp + -112) in MU1 by lia.
    refine (MID (usp + -112) m1 _ _ _ ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa _ SAV1 cf1 Hc1').
    replace (Z.to_nat (usp + -72 - (usp + -112 + 24))) with 16%nat by lia. replace (usp + -112 + 24) with (usp + -88) by lia. exact GAP1.
Qed.

End Head.

Section Head.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : GetcU.ggc_pcs2 B RA1 D E E2 RA2 STR.
Hypothesis SM0 : stack_malloc_contract_fc RT 0.
Variables (Σ : rts RT) (PMc : Model -> Prop).
Variables (ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem).
Variables (usp lo : Z).
Hypothesis FDO : fdfs_only PMc.
Hypothesis MST : mat_stable PMc.
Hypothesis HA0 : ART RT Σ m.
Hypothesis MI0 : mem_inv asegs m.
Hypothesis STK0 : stk asegs m lo usp.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis USP16 : usp mod 16 = 0.
Hypothesis LOW : rt_sp0 RT Σ - STACK_WIN <= lo.
Hypothesis FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat.
Hypothesis CRED : 1 <= rt_credit RT Σ.
Hypothesis TPA : tp = wz TP_A.

Definition ggc_saved2 : list cell := [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** What the head leaves at the NULL test: the runtime with the fake frame [f] pushed, the frame from [sp1] (its
    slot at [sp1 + 8] holding [f]) and the saved registers at [usp - 80], the fake frame's descriptor and the local
    byte's shadow, and the client's memory at [Σ] unchanged. *)
Definition GGC_H2 (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) : Prop :=
  rt_frames RT Σ1 = (f, 0%nat) :: rt_frames RT Σ /\ rt_live RT Σ1 = rt_live RT Σ /\ rt_sp0 RT Σ1 = rt_sp0 RT Σ
  /\ rt_vsh RT Σ1 = rt_vsh RT Σ
  /\ rt_credit RT Σ1 = rt_credit RT Σ - 1
  /\ ART RT Σ1 m3 /\ mem_inv asegs m3 /\ wmono asegs m m3
  /\ (sp1 = usp - 96 \/ sp1 = usp - 112) /\ sp1 mod 32 = 0
  /\ 0 < f /\ f mod 64 = 0 /\ f + 64 <= rt_sp0 RT Σ - STACK_WIN /\ (f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f)
  /\ stk asegs m3 lo sp1
  /\ (exists j0 jg, rw_cells asegs m3 sp1 [CB 16 j0; C8 (wz f)]
                   /\ rw_cells asegs m3 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg])
  /\ rw_cells asegs m3 (usp + -72) ggc_saved2
  /\ rw_cells asegs m3 f (ggc_hd B STR) /\ rw_cells asegs m3 (f ≫ 3 + 2147450880) ggc_sh
  /\ agree_on (aclient (rt_live RT Σ) (rt_frames RT Σ) usp) m m3.

Lemma ggc_head2 : forall t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
  cps asegs (ASTA RT Σ PMc (eq (entry_st ra (wz usp) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                                         s10 s11 t3 t4 t5 t6 F fc B m)))
    (fun cf => exists (Σ1 : rts RT) (sp1 f : Z) (m3 : mem) (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) F',
       ASTA RT Σ1 PMc (eq (MS (mkR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR)
                                   (wz B) (wz (-13)) a4' a5' a6' a7' (wz f) a0 s4 (wz f) (wz SHB)
                                   (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3' t4' t5' t6')
                              F' (wz D) fc None m3 (seg_rom asegs))) cf
       /\ GGC_H2 Σ1 sp1 f m3).
Proof using TPA CRED FRMAX LOW USP16 USPH LOU STK0 MI0 HA0 MST FDO SM0 PCS RA2 E2 E AF.
  intros. intros T c Hc Hk.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R. pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  assert (A32 : usp mod 32 = 0 \/ usp mod 32 = 16) by (clear - USP16; Z.div_mod_to_equations; lia).
  assert (EUSP : bv_unsigned (wz usp) = usp) by (apply unsigned_lit; ul).
  assert (CC : client_consts m) by exact (af_client_consts RT AF Σ m HA0).
  assert (LOS : 0x7fff7f800000 <= lo) by ul.

  assert (MID : forall (sp1 : Z) (m1 : mem) (j0 jx jg : list byte),
    (sp1 = usp - 96 \/ sp1 = usp - 112) -> sp1 mod 32 = 0 ->
    munch [(sp1, usp)] m m1 -> wmono asegs m m1 -> mem_inv asegs m1 -> stk asegs m1 lo sp1 ->
    rw_cells asegs m1 sp1 [CB 16 j0; CB 8 jx] -> rw_cells asegs m1 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg] ->
    rw_cells asegs m1 (usp + -72) ggc_saved2 ->
    forall cf, ASTA RT Σ PMc (eq (entry_st (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 849016) (wz 1)
                                   a3 a4 a5 a6 a7 s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
                                   (e_stack_malloc 0) m1)) cf ->
    rz asegs cf T).
  { intros sp1 m1 j0 jx jg HSP SP32 MU1 WM1 MI1 ST1 SL1 GAP1 SAV1 cf Hcf. clear A32.
    assert (EUB : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; ul).
    assert (ART1 : ART RT Σ m1).
    { apply (af_frame RT AF Σ m m1 sp1 HA0 ltac:(ul)); [| exact WM1]. intros a Ha. apply MU1. cbn [outside]. split; [| exact I].
      intros R. apply Ha. left. ul. }
    eapply (cps_realizes asegs _ _ _ cf).
    { eapply (SM0 Σ PMc (wz RA1) (wz sp1) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz 64) (wz 849016) (wz 1) a3 a4 a5 a6 a7
                s2 a0 s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 lo FDO MST).
      - left; reflexivity.
      - rewrite TPA. reflexivity.
      - exact FRMAX.
      - exact CRED.
      - exact ART1.
      - exact MI1.
      - unfold call_ok. rewrite EUB. split; [exact ST1|]. split; [exact LOW|]. split; [ul|]. split; [ul|].
        clear - SP32. Z.div_mod_to_equations. lia. }
    { exact Hcf. }
    intros cf2 (Σ1 & f & Hc2 & FRS1 & LV1 & SP1 & VS1 & CR1 & F0' & F64 & FUT).
    destruct (ASTA_unpack RT Σ1 _ _ cf2 Hc2) as (ms2 & (m2 & RS2 & (ART2 & MI2 & WM2 & ST2) & PR2 & WF2 & WS2) & Hc2').
    clear Hc2.
    destruct RS2 as (w0 & w1 & w2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & F2 & ->).
    rewrite EUB in ST2, PR2.
    change (fs_size 0) with 64 in WF2, WS2, FUT. change (64 - 8) with 56 in WF2. change (64 / 8) with 8 in WS2.
    assert (INF : In (f, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
    pose proof (af_frames_range RT AF Σ1 m2 f 0 ART2 INF) as (_ & FR1' & _ & FRA).
    change (fs_size 0) with 64 in FR1', FRA. rewrite SP1 in FR1'.
    pose proof (af_frames_hi RT AF Σ1 m2 f 0 ART2 INF) as FPL. change (fs_size 0) with 64 in FPL.

    set (AC := aclient (rt_live RT Σ) (rt_frames RT Σ) usp).
    assert (ACL : forall x, AC x -> usp <= x \/ x < lo).
    { intros x Hx. exact (aclient_low' RT AF Σ m _ _ usp lo x HA0 LOW (fun e H => H) (fun e H => H) Hx). }
    assert (AG01 : agree_on AC m m1).
    { apply (agree_of_munch _ _ _ _ MU1). intros x Hx. cbn [outside]. split; [| exact I]. destruct (ACL x Hx); ul. }
    assert (AG12 : agree_on AC m1 m2).
    { apply (agree_of_pres _ _ _ _ _ _ PR2). intros x Hx.
      apply (aclient_mono (rt_live RT Σ) (rt_frames RT Σ) usp); [exact Hx| intros e He; exact He| intros e He; exact He| lia]. }

    destruct (wr_at_rw_CB m2 f 24 (wr_at_sub m2 f 56 f 24 WF2 ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh & HDR).
    destruct (wr_at_rw_CB m2 (shad f) 8 WS2 ltac:(lia)) as (js8 & SHF).
    change (Z.to_nat 24) with 24%nat in HDR. change (Z.to_nat 8) with 8%nat in SHF.
    assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    unfold shad, SHB in SHF. rewrite <- E3 in SHF.
    assert (STKL : forall y, sp1 <= y < usp -> aclient (rt_live RT Σ) (rt_frames RT Σ) sp1 y) by (intros y Hy; left; ul).
    assert (SL2 : rw_cells asegs m2 sp1 [CB 16 j0; CB 8 jx]).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ SL1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize Nat.add] in Hy. lia. }
    assert (GAP2 : rw_cells asegs m2 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg]).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ GAP1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      cbn [cells_size csize] in Hy. rewrite Nat.add_0_r, Z2Nat.id in Hy by lia. lia. }
    assert (SAV2 : rw_cells asegs m2 (usp + -72) ggc_saved2).
    { apply (rw_cells_agree_nw asegs m1 m2 _ _ SAV1). apply (agree_of_pres _ _ _ _ _ _ PR2). intros y Hy. apply STKL.
      unfold ggc_saved2 in Hy. cbn [cells_size csize Nat.add] in Hy. lia. }
    change [CB 16 j0; CB 8 jx] with ([CB 16 j0] ++ [CB 8 jx]) in SL2.
    apply rw_cells_app in SL2 as (SLa & SLb). cbn [cells_size csize Nat.add] in SLb. change (Z.of_nat 16) with 16 in SLb.

    eapply (cps_realizes asegs _ _ T cf2). 2: exact Hc2'.
    { eapply (asta_evt' RT AF Σ1 PMc _ _ MST). intros ms0 <-.
      pose proof (GetcU.ggc_pcs2_facts _ _ _ _ _ _ _ PCS) as (PFB & PF1e & PF1 & PF2e & PF2). replace (ret_pc (wz RA1)) with (wz RA1) by (symmetry; apply ret_pc_even; [lia | exact PF1e]).
      exact (GetcU.gzgetc2_wfr B RA1 D E E2 RA2 STR sp1 usp f gp tp w0 w1 w2 e1 e2 e3 e4 e5 e6 e7 s2 a0 s4 s5 s7 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc m2
               jx jh js8 PCS F0' F64 ltac:(ul) SP32 ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) ltac:(ul) FPL SLb HDR SHF MI2). }
    cbv beta. intros cf3 Hc3.
    destruct (ASTA_unpack RT Σ1 _ _ cf3 Hc3) as (ms3 & (m3 & -> & MU3 & WM3 & MI3 & SLb3 & HDR3 & SHF3) & Hc3'). clear Hc3.
    assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    assert (Hf8 : 8 * (f ≫ 3) <= f < 8 * (f ≫ 3) + 8) by (rewrite E3; Z.div_mod_to_equations; lia).
    assert (ART3 : ART RT Σ1 m3).
    { apply (ART_of_munch RT AF Σ1 m2 m3 _ lo ART2 ltac:(rewrite SP1; exact LOW) MU3 WM3).
      apply wclient_cons; [intros x Hx; left; ul|].
      apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
      apply wclient_cons; [| apply wclient_nil].
      intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
      change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
    assert (AG23 : agree_on AC m2 m3).
    { apply (agree_of_munch _ _ _ _ MU3). intros x Hx. cbn [outside].
      destruct (newframe_apart RT AF Σ Σ1 m2 f 0 usp x ART2 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
      change (fs_size 0) with 64 in N1, N2. rewrite (shad_add f 64) in N2 by lia. change (64 / 8) with 8 in N2.
      unfold shad, SHB in N2. rewrite <- E3 in N2.
      destruct (ACL x Hx) as [K|K]; clear - N1 N2 K HSP LOU; repeat split; ul. }
    assert (AG03 : agree_on AC m m3) by (eapply agree_trans; [eapply agree_trans; [exact AG01| exact AG12]| exact AG23]).
    assert (SLa3 : rw_cells asegs m3 sp1 [CB 16 j0]).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact SLa| exact MU3| exact WM3|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (GAP3 : rw_cells asegs m3 (sp1 + 24) [CB (Z.to_nat (usp + -72 - (sp1 + 24))) jg]).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact GAP2| exact MU3| exact WM3|]. cbn [cells_size csize disjoint_from].
      rewrite Nat.add_0_r, Z2Nat.id by lia. ul. }
    assert (SAV3 : rw_cells asegs m3 (usp + -72) ggc_saved2).
    { eapply (rw_cells_transport asegs _ m2 m3); [exact SAV2| exact MU3| exact WM3|]. unfold ggc_saved2.
      cbn [cells_size csize Nat.add disjoint_from]. ul. }
    assert (STK3 : stk asegs m3 lo sp1) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| cbn [disjoint_from]; ul]).
    apply Hk. exists Σ1, sp1, f, m3, w0, w1, w2, e4, e5, e6, e7, w3, w4, w5, w6, F2. split; [exact Hc3'|].
    unfold GGC_H2. split; [exact FRS1|]. split; [exact LV1|]. split; [exact SP1|]. split; [exact VS1|]. split; [exact CR1|].
    split; [exact ART3|]. split; [exact MI3|]. split; [eapply wmono_trans; [eapply wmono_trans; [exact WM1| exact WM2]| exact WM3]|].
    split; [exact HSP|]. split; [exact SP32|]. split; [exact F0'|]. split; [exact F64|]. split; [ul|].
    split; [exact FPL|]. split; [exact STK3|].
    split; [exists j0, jg; split; [apply (proj2 (rw_cells_app m3 sp1 [CB 16 j0] [C8 (wz f)])); split; [exact SLa3|];
                                    cbn [cells_size csize Nat.add]; change (Z.of_nat 16) with 16; exact SLb3| exact GAP3]|].
    split; [exact SAV3|]. split; [exact HDR3|]. split; [exact SHF3| exact AG03]. }

  destruct A32 as [A32|A32].
  - pose proof (GetcU.gzgetc2_wpro0 B RA1 D E E2 RA2 STR usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m PCS STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes asegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells asegs m1 (usp + -96) ([] ++ [C8 (wz 0); CB 16 j] ++ ggc_saved2)) in FR1.
    apply rw_cells_merge in FR1.
    apply (rw_cells_split_CB asegs _ _ [] 24 _ ggc_saved2 [16; 8]%nat) in FR1; [| reflexivity].
    cbn [mk_CB_cells app] in FR1.
    destruct (proj1 (rw_cells_app m1 (usp + -96) [CB 16 _; CB 8 _] ggc_saved2) FR1) as (FRa & SAV1).
    match type of SAV1 with rw_cells _ _ ?a _ => replace a with (usp + -72) in SAV1 by (cbn [cells_size csize Nat.add]; lia) end.
    replace (usp - 96) with (usp + -96) in MU1 by lia.
    refine (MID (usp + -96) m1 _ _ [] ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa _ SAV1 cf1 Hc1').
    replace (Z.to_nat (usp + -72 - (usp + -96 + 24))) with 0%nat by lia. apply rw_cells_CB0; ul.
  - pose proof (GetcU.gzgetc2_wpro16 B RA1 D E E2 RA2 STR usp lo ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                  F fc m PCS STK0 ltac:(ul) LOS ltac:(ul) A32 CC MI0) as W.
    eapply (cps_realizes asegs _ _ T c (asta_evt' RT AF Σ PMc _ _ MST (fun ms0 (E : _ = ms0) => eq_ind _ (evt asegs _) W ms0 E)) Hc).
    intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms1 & (m1 & jg0 & j & -> & MU1 & WM1 & MI1 & ST1 & FR1) & Hc1').
    clear Hc1 W.
    change (rw_cells asegs m1 (usp + -112) ([] ++ [CB 16 jg0; C8 (wz 0)] ++ ([CB 16 j] ++ ggc_saved2))) in FR1.
    apply rw_cells_merge in FR1.
    apply (rw_cells_split_CB asegs _ _ [] 24 _ ([CB 16 j] ++ ggc_saved2) [16; 8]%nat) in FR1; [| reflexivity].
    cbn [mk_CB_cells app] in FR1.
    destruct (proj1 (rw_cells_app m1 (usp + -112) [CB 16 _; CB 8 _] (CB 16 j :: ggc_saved2)) FR1) as (FRa & FR2).
    match type of FR2 with rw_cells _ _ ?a _ => replace a with (usp + -88) in FR2 by (cbn [cells_size csize Nat.add]; lia) end.
    destruct (proj1 (rw_cells_app m1 (usp + -88) [CB 16 j] ggc_saved2) FR2) as (GAP1 & SAV1).
    match type of SAV1 with rw_cells _ _ ?a _ => replace a with (usp + -72) in SAV1 by (cbn [cells_size csize Nat.add]; lia) end.
    replace (usp - 112) with (usp + -112) in MU1 by lia.
    refine (MID (usp + -112) m1 _ _ _ ltac:(lia) ltac:(clear - A32; Z.div_mod_to_equations; lia) MU1 WM1 MI1 ST1 FRa _ SAV1 cf1 Hc1').
    replace (Z.to_nat (usp + -72 - (usp + -112 + 24))) with 16%nat by lia. replace (usp + -112 + 24) with (usp + -88) by lia. exact GAP1.
Qed.

End Head.

(** The tail: from the body's end (0xa1fc0), the release's first half, the frame's release in the runtime
    ([af_frame_release]: its flag byte), the second half, to gzgetc's return, at the runtime with the frame popped. *)
Section Tail.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : ggc_pcs B RA1 D E E2 RA2 STR.
Variables (Σ2 : rts RT) (PMc : Model -> Prop).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 : word).
Variables (usp lo f : Z) (fr : list (Z * nat)).
Hypothesis MST : mat_stable PMc.
Hypothesis FRS2 : rt_frames RT Σ2 = (f, 0%nat) :: fr.
Hypothesis LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F64 : f mod 64 = 0.
Hypothesis FLO : f + 64 <= lo.
Hypothesis FPL : f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f.

Lemma ggc_tail : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv asegs m4 ->
  rw_cells asegs m4 f [CB 8 jh] -> rw_cells asegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells asegs m4 (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra] ->
  cps asegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) s6
                                         (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz E) fc None m4 (seg_rom asegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom asegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv asegs m6 /\ wmono asegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells asegs m6 (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
Proof using FPL FLO F64 F0 USPH LOU LOW2 FRS2 MST lo PCS STR RA2 E2 D RA1 B AF.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes asegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzgetc_wep1 B RA1 D E E2 RA2 STR f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js PCS F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells asegs m5 (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
  { eapply (rw_cells_transport asegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes asegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (gzgetc_wep2 B RA1 D E E2 RA2 STR f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s3 s4 (wz f) s6 (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             PCS F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans asegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

End Tail.

Section Tail.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variables (B RA1 D E E2 RA2 STR : Z).
Hypothesis PCS : GetcU.ggc_pcs2 B RA1 D E E2 RA2 STR.
Variables (Σ2 : rts RT) (PMc : Model -> Prop).
Variables (cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 : word).
Variables (usp lo f : Z) (fr : list (Z * nat)).
Hypothesis MST : mat_stable PMc.
Hypothesis FRS2 : rt_frames RT Σ2 = (f, 0%nat) :: fr.
Hypothesis LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo.
Hypothesis LOU : lo + 112 + RT_STACK <= usp.
Hypothesis USPH : usp + 16 <= USTACK_TOP.
Hypothesis F0 : 0 < f.
Hypothesis F64 : f mod 64 = 0.
Hypothesis FLO : f + 64 <= lo.
Hypothesis FPL : f + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= f.

Lemma ggc_tail2 : forall (v ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    F fc (m4 : mem) (jh js : list byte),
  ART RT Σ2 m4 -> mem_inv asegs m4 ->
  rw_cells asegs m4 f [CB 8 jh] -> rw_cells asegs m4 (f ≫ 3 + 2147450880) [CB 8 js] ->
  rw_cells asegs m4 (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra] ->
  cps asegs (ASTA RT Σ2 PMc (eq (MS (mkR ra sp gp tp t0 t1 t2 (wz usp) s1 v a1 a2 a3 a4 a5 a6 a7 (wz f) s3 s4 (wz f) s6
                                         (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
                                    F (wz E) fc None m4 (seg_rom asegs))))
    (fun cf => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 PMc (eq (MS (mkR cra (wz usp) gp tp t0 t1 t2 cs0 cs1 v (wz fl) a2 a3 a4 a5 a6 a7 cs2 cs3 cs4 cs5 cs6
                                   cs7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (ret_pc cra) fc None m6 (seg_rom asegs))) cf
       /\ rt_frames RT Σ3 = fr /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv asegs m6 /\ wmono asegs m4 m6
       /\ munch [(f, f + 8); (f ≫ 3 + 2147450880, f ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells asegs m6 (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
Proof using FPL FLO F64 F0 USPH LOU LOW2 FRS2 MST lo PCS STR RA2 E2 D RA1 B AF.
  intros until js. intros ART4 MI4 HD4 SH4 SAV4. intros T c Hc Hk.
  assert (E3 : f ≫ 3 = f / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof (af_sp0_range RT AF Σ2 m4 ART4) as SP0R. pose proof (af_sp0_win RT AF Σ2 m4 ART4) as SPW.
  assert (Hsh : 0 <= f ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
  assert (INF : In (f, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
  eapply (cps_realizes asegs _ _ T c). 2: exact Hc.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (GetcU.gzgetc2_wep1 B RA1 D E E2 RA2 STR f v ra sp gp tp t0 t1 t2 (wz usp) s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s6 s8 s9 s10 s11 t3 t4 t5 t6 F fc m4
             jh js PCS F0 F64 ltac:(ul) FPL HD4 SH4 MI4). }
  (* the walk's end *)
  cbv beta. intros c5 Hc5.
  destruct (ASTA_unpack RT Σ2 _ _ c5 Hc5) as (ms5 & (m5 & -> & MU5 & WM5 & MI5 & HD5 & SH5) & Hc5'). clear Hc5.
  assert (ART5 : ART RT Σ2 m5).
  { apply (ART_of_munch RT AF Σ2 m4 m5 _ lo ART4 LOW2 MU5 WM5).
    apply wclient_cons; [intros x Hx; right; right; right; left; exists f, 0%nat; split; [exact INF| change (fs_size 0) with 64; lia]|].
    apply wclient_cons; [| apply wclient_nil].
    intros x Hx; right; right; right; right; exists f, 0%nat; split; [exact INF|].
    change (fs_size 0) with 64. rewrite (shad_add f 64) by lia. change (64 / 8) with 8. unfold shad, SHB. rewrite <- E3. lia. }
  destruct (af_frame_release RT AF Σ2 m5 f 0 fr ART5 FRS2) as (Σ3 & fl & FL1 & FLN & FL0 & FLH & RF & CONT).
  change (fs_size 0) with 64 in RF. replace (f + 64 - 8) with (f + 56) in RF by lia.
  assert (SAV5 : rw_cells asegs m5 (usp + -72) [C8 cs7; C8 cs6; C8 cs5; C8 cs4; C8 cs3; C8 cs2; C8 cs1; C8 cs0; C8 cra]).
  { eapply (rw_cells_transport asegs _ m4 m5); [exact SAV4| exact MU5| exact WM5|]. cbn [cells_size csize Nat.add disjoint_from]. ul. }
  eapply (cps_realizes asegs _ _ T c5). 2: exact Hc5'.
  { eapply (asta_evt' RT AF Σ2 PMc _ _ MST). intros ms0 <-.
    exact (GetcU.gzgetc2_wep2 B RA1 D E E2 RA2 STR f fl usp v cra cs0 cs1 cs2 cs3 cs4 cs5 cs6 cs7 ra sp gp tp t0 t1 t2 s1 (wz (-11)) a2 a3 a4 a5 a6 a7
             s3 s4 (wz f) s6 (wz (f ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6 F fc m5 (Z_to_bv 8 1)
             PCS F0 ltac:(ul) FL0 ltac:(ul) ltac:(ul) RF FL1 SAV5 MI5). }
  (* the return *)
  cbv beta. intros c6 Hc6.
  destruct (ASTA_unpack RT Σ2 _ _ c6 Hc6) as (ms6 & (m6 & -> & MU6 & WM6 & MI6 & FL6 & SAV6) & Hc6'). clear Hc6.
  destruct (CONT m6 MU6 WM6 FL6) as (ART6 & FRS3 & LV3 & SP3 & VS3 & CR3 & AL3 & ARTM3).
  apply Hk. exists Σ3, m6, fl.
  split; [exact (ASTA_switch RT Σ2 Σ3 PMc _ _ Hc6' AL3 ARTM3)|].
  split; [exact FRS3|]. split; [exact LV3|]. split; [exact SP3|]. split; [exact VS3|]. split; [exact CR3|].
  split; [exact ART6|]. split; [exact MI6|]. split; [exact (wmono_trans asegs _ _ _ WM5 WM6)|].
  split.
  { intros a Ha. cbn [outside] in Ha. destruct Ha as (O1 & O2 & O3 & _).
    rewrite (MU6 a ltac:(cbn [outside]; split; [exact O3| exact I])).
    apply MU5. cbn [outside]. split; [exact O1|]. split; [exact O2| exact I]. }
  split; [exact FLN|]. split; [exact FL0|]. split; [exact FLH| exact SAV6].
Qed.

End Tail.

(** The contract: gzgetc's walk between head and tail, by its model path. *)
Section Main.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable gfuel : nat.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis Hpcr : pc_of FGz_read = GZ_RD_A.
Hypothesis Hs0 : 0 <= stack_of FGz_read.
Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variables (cl_live : Cl -> list (Z * Z)) (cl_frames : Cl -> list (Z * nat)).
Variable rd_eof : St -> Z -> Prop.
Hypothesis Hlaws : env_laws asegs addr env frame client.
Hypothesis Hzrd : zrd_keep_law asegs addr zrd dblocks.
Hypothesis Hzri : zri_keep_law asegs addr zri iblocks.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Hypothesis SM0 : stack_malloc_contract_fc RT 0.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Hypothesis Hcr0 : 0 <= cr_of FGz_read.
Hypothesis HlawA : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis law_errno_cellA : errno_cell_lawA addr env.

Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation gzh := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rapi := (res_api asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation rdok := (GzReadContracts.rd_ok rd_eof).

(** The finish: from the body's end, the tail, then the contract's post. The env comes back by [law_A_keep] from
    the entry ([Σ], [m]) and the current point ([Σ2], [m4]): the fake frame is fresh at [Σ], the flag byte is
    outside the client's memory at [Σ2]. *)
Lemma ggc_finish : forall (B RA1 D E E2 RA2 STR cr : Z) (lv : nat)
    (f0 : option G) (file : Z) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (sp1 fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s6' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  ggc_pcs B RA1 D E E2 RA2 STR ->
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv asegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  stk asegs m4 lo (bv_unsigned sp + -72) ->
  rw_cells asegs m4 (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells asegs m4 fA [CB 8 jh] -> rw_cells asegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps asegs (fp_of addr (owned (fst r))) m4 m' -> wmono asegs m4 m' ->
     rapi f0 1 file r s' m' v /\ rdok (fst r) s' /\ pot_keep f0 (fst r)) ->
  frm0 fc' ->
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s3'
                                         s4' (wz fA) s6' (wz (fA ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz E) fc' None m4 (seg_rom asegs))) cf4 ->
  implMA asegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post asegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                    c s m lo ERRNO_IV [] (fun r => owned (fst r))
                                    (fun r s'' m' a0' => rapi f0 1 file r s'' m' a0' /\ rdok (fst r) s'' /\ pot_keep f0 (fst r)
                                                         /\ errno_cellA m') r s'' ms'
                                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof using HlawA AF Hlaws client law_errno_cellA.
  intros until cf4. intros PCS FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4 STK4 SAV4 HD4
    SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom asegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv asegs m6 /\ wmono asegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells asegs m6 (usp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  - eapply cps_conseq.
    + exact (ggc_tail RT AF B RA1 D E E2 RA2 STR PCS Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s6' s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps asegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk asegs m6 lo usp).
    { apply (stk_merge asegs m6 lo (usp + -72) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells asegs _ _ _ SAV6) as S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        destruct (HR m6 KEEP WM6) as (R1 & R2 & R3). split; [exact R1| split; [exact R2| split; [exact R3|]]].
        (* 1.4: errno's cell at m6, from law_errno_cellA at Henv6 (tp = TP_A) *)
        destruct (law_errno_cellA _ _ _ _ _ _ _ Henv6 (proj1 (proj2 Henv4))) as ([e0 Er0] & _). exists e0.
        assert (ETP0 : bv_unsigned tp = TP_A)
          by (rewrite (proj1 (proj2 Henv4)); apply unsigned_lit; unfold TP_A; clear; lia).
        rewrite ETP0 in Er0. exact Er0.
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

Lemma ggc_finish2 : forall (B RA1 D E E2 RA2 STR cr : Z) (lv : nat)
    (f0 : option G) (file : Z) (r : option G * Z) (s s' : St) (c : Cl) (Σ Σ2 : rts RT)
    (PMc : Model -> Prop) (mo0 : Model) (m m4 : mem) (sp1 fA lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (ra' sp' t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s6' t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32)
    (v : word) (jh js : list byte) (cf4 : config),
  GetcU.ggc_pcs2 B RA1 D E E2 RA2 STR ->
  fdfs_only PMc -> mat_stable PMc ->
  env_A addr env cl_live cl_frames RT Σ c s m (owned f0) sp tp lo -> ART RT Σ m -> call_ok RT Σ m sp lo ->
  lo + 112 + RT_STACK <= bv_unsigned sp ->
  rt_frames RT Σ2 = (fA, 0%nat) :: rt_frames RT Σ -> rt_sp0 RT Σ2 = rt_sp0 RT Σ -> rt_vsh RT Σ2 = rt_vsh RT Σ ->
  rt_credit RT Σ - cr <= rt_credit RT Σ2 -> (length (rt_live RT Σ2) <= length (rt_live RT Σ) + lv)%nat ->
  live_keep addr (rt_live RT Σ) (rt_live RT Σ2) (owned f0) (owned (fst r)) ->
  0 < fA -> fA mod 64 = 0 -> fA + 64 <= rt_sp0 RT Σ - STACK_WIN -> (fA + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= fA) ->
  (forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)) ->
  ART RT Σ2 m4 -> mem_inv asegs m4 ->
  env_A addr env cl_live cl_frames RT Σ2 c s' m4 (owned (fst r)) sp tp lo -> frame c s s' m m4 sp ERRNO_IV ->
  stk asegs m4 lo (bv_unsigned sp + -72) ->
  rw_cells asegs m4 (bv_unsigned sp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  rw_cells asegs m4 fA [CB 8 jh] -> rw_cells asegs m4 (fA ≫ 3 + 2147450880) [CB 8 js] ->
  (forall m', keeps asegs (fp_of addr (owned (fst r))) m4 m' -> wmono asegs m4 m' ->
     rapi f0 1 file r s' m' v /\ rdok (fst r) s' /\ pot_keep f0 (fst r)) ->
  frm0 fc' ->
  ASTA RT Σ2 (pin PMc mo0) (eq (MS (mkR ra' sp' gp tp t0 t1 t2 (wz (bv_unsigned sp)) s1' v a1 a2 a3 a4 a5 a6 a7 (wz fA) s3'
                                         s4' (wz fA) s6' (wz (fA ≫ 3 + 2147450880)) s8 s9 s10 s11 t3 t4 t5 t6)
                                    F' (wz E) fc' None m4 (seg_rom asegs))) cf4 ->
  implMA asegs node nstep obsF (mret r) s'
    (fun r s'' cf' => exists Σ' : rts RT,
       ASTA RT Σ' (fun _ => True)
                  (fun ms' => gz_post asegs (env_A addr env cl_live cl_frames RT Σ') frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                    c s m lo ERRNO_IV [] (fun r => owned (fst r))
                                    (fun r s'' m' a0' => rapi f0 1 file r s'' m' a0' /\ rdok (fst r) s'' /\ pot_keep f0 (fst r)
                                                         /\ errno_cellA m') r s'' ms'
                                  /\ rt_after_f RT Σ' (bv_unsigned sp) lo m (ms_mem ms')) cf'
       /\ rt_frames RT Σ' = rt_frames RT Σ /\ rt_credit RT Σ - cr <= rt_credit RT Σ' /\ rt_sp0 RT Σ' = rt_sp0 RT Σ
       /\ rt_vsh RT Σ' = rt_vsh RT Σ
       /\ (length (rt_live RT Σ') <= length (rt_live RT Σ) + lv)%nat
       /\ live_keep addr (rt_live RT Σ) (rt_live RT Σ') (owned f0) (owned (fst r)))
    cf4.
Proof using HlawA AF Hlaws client law_errno_cellA.
  intros until cf4. intros PCS FDO MST Henv0 HA0 Hcall LOU FRS2 SP2 VS2 CR2 LV2 LK2 F0 F64 FLO FPL FRESH HA4 MI4 Henv4 Hfr4 STK4 SAV4 HD4
    SH4 HR Hfc HC4.
  pose proof Hcall as (ST0 & LOW & _ & USPH & _).
  pose proof (af_sp0_win RT AF Σ m HA0) as SPW.
  pose proof (af_sp0_range RT AF Σ m HA0) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOW2 : rt_sp0 RT Σ2 - STACK_WIN <= lo) by (rewrite SP2; exact LOW).
  assert (FLO' : fA + 64 <= lo) by lia.
  assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  apply implMA_ret_cps with
    (P' := fun c' => exists (Σ3 : rts RT) (m6 : mem) (fl : Z),
       ASTA RT Σ3 (pin PMc mo0) (eq (MS (mkR ra (wz usp) gp tp t0 t1 t2 s0 s1 v (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                                              s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                         F' (ret_pc ra) fc' None m6 (seg_rom asegs))) c'
       /\ rt_frames RT Σ3 = rt_frames RT Σ /\ rt_live RT Σ3 = rt_live RT Σ2 /\ rt_sp0 RT Σ3 = rt_sp0 RT Σ2
       /\ rt_vsh RT Σ3 = rt_vsh RT Σ2
       /\ rt_credit RT Σ3 = rt_credit RT Σ2
       /\ ART RT Σ3 m6 /\ mem_inv asegs m6 /\ wmono asegs m4 m6
       /\ munch [(fA, fA + 8); (fA ≫ 3 + 2147450880, fA ≫ 3 + 2147450880 + 8); (fl, fl + 1)] m4 m6
       /\ ~ aclient (rt_live RT Σ2) (rt_frames RT Σ2) USTACK_TOP fl /\ 0 < fl /\ fl + 1 <= rt_sp0 RT Σ2 - STACK_WIN
       /\ rw_cells asegs m6 (usp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
  - eapply cps_conseq.
    + exact (ggc_tail2 RT AF B RA1 D E E2 RA2 STR PCS Σ2 (pin PMc mo0) ra s0 s1 s2 s3 s4 s5 s6 s7 usp lo fA (rt_frames RT Σ)
               (pin_mat_stable PMc mo0 MST) FRS2 LOW2 LOU ltac:(ul) F0 F64 FLO' FPL
               v ra' sp' gp tp t0 t1 t2 s1' a1 a2 a3 a4 a5 a6 a7 s3' s4' s6' s8 s9 s10 s11 t3 t4 t5 t6 F' fc' m4 jh js
               HA4 MI4 HD4 SH4 SAV4).
    + intros c0 <-. exact HC4.
    + intros c' H. exact H.
  - intros c' (Σ3 & m6 & fl & HC6 & FRS3 & LV3 & SP3 & VS3 & CR3 & HA6 & MI6 & WM6 & MU6 & FLN & FL0 & FLH & SAV6).
    destruct (asta_unpin RT Σ2 PMc mo0 _ cf4 HC4) as [_ Ho4].
    destruct (asta_unpin RT Σ3 PMc mo0 _ c' HC6) as [HC6' Ho6].
    split; [exact (obsF_trans' _ _ _ (obsF_sym' _ _ Ho4) Ho6)|].
    (* the writes of the tail: outside the owned blocks and outside the client's memory at both states *)
    pose proof Henv4 as (_ & _ & OWN & CLL2 & _ & BD4).
    pose proof Henv0 as (_ & _ & _ & _ & CLF0 & _).
    assert (INF : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2; left; reflexivity).
    pose proof (af_frames_range RT AF Σ2 m4 fA 0 HA4 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
    pose proof (af_fshadow_apart RT AF Σ2 m4 fA 0 HA4 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
    rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
    assert (Hsh : 0 <= fA ≫ 3 < 2 ^ 44) by (rewrite E3; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; ul]).
    unfold shad, SHB in FSA, FRESH. rewrite <- E3 in FSA, FRESH.
    assert (KEEP : keeps asegs (fp_of addr (owned (fst r))) m4 m6).
    { intros x Hx. split; [| intros Hw; exact (WM6 _ Hw)].
      destruct (outside_dec (fp_of addr (owned (fst r))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
        [exfalso; exact (Hx O)|].
      unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2.
      rewrite Forall_forall in OWN. pose proof (OWN pn Hpn) as Hl.
      pose proof (FRA _ _ Hl) as D1. pose proof (FSA _ _ Hl) as D2.
      assert (D3 : ~ (addr (fst pn) <= fl < addr (fst pn) + snd pn)).
      { intros Hf. apply FLN. right; right; left. exists (addr (fst pn)), (snd pn). split; [exact Hl| exact Hf]. }
      apply MU6. cbn [outside]. subst lo' hi'. repeat split; lia. }
    assert (STK6 : stk asegs m6 lo usp).
    { apply (stk_merge asegs m6 lo (usp + -72) usp); [| | ul].
      - eapply stk_transport_disjoint; [exact STK4| exact MU6| exact WM6|]. cbn [disjoint_from]. ul.
      - pose proof (stk_of_rw_cells asegs _ _ _ SAV6) as S. cbn [cells_size csize Nat.add] in S.
        replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
    assert (AGR : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                    aclient (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned sp) (bv_unsigned a) ->
                    outside (fp_of addr (owned (fst r))) (bv_unsigned a) -> m6 a = m4 a).
    { intros a Hc0 Hc2 _. apply MU6. cbn [outside]. destruct (FRESH _ Hc0) as [N1 N2].
      assert (N3 : bv_unsigned a <> fl).
      { intros Efl. rewrite Efl in Hc2. apply FLN. destruct Hc2 as [H|[H|[H|[H|H]]]].
        - exfalso. fold usp in H. ul.
        - right; left; exact H.
        - right; right; left; exact H.
        - right; right; right; left; exact H.
        - right; right; right; right; exact H. }
      repeat split; lia. }
    destruct (HlawA Σ Σ2 c s m (owned f0) sp tp lo s' m4 m6 (owned (fst r)) sp Henv0 HA0 (Z.le_refl _) Henv4 HA4 AGR WM6
                MI6 STK6) as [Henv6 Hfr6].
    exists Σ3. split.
    + apply (asta_mono RT Σ3 (fun _ => True) _ _ c' (asta_true RT Σ3 PMc _ c' HC6')). intros ms <-. split.
      * unfold gz_post. do 18 eexists. split; [rewrite <- ESP; reflexivity|]. split; [exact Hfc|].
        split; [split; [exact Henv6| split; [exact (proj1 (proj2 Henv4))|
                  split; [rewrite LV3; exact OWN| split; [rewrite LV3; exact CLL2| split; [rewrite FRS3; exact CLF0| rewrite LV3; exact BD4]]]]]|].
        split; [exact (Ltrans _ _ _ _ _ _ _ _ _ Hfr4 (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr6 (Z.le_refl _) (fun _ _ => I)))|].
        split; [apply keeps_nil|].
        destruct (HR m6 KEEP WM6) as (R1 & R2 & R3). split; [exact R1| split; [exact R2| split; [exact R3|]]].
        (* 1.4: errno's cell at m6, from law_errno_cellA at Henv6 (tp = TP_A) *)
        destruct (law_errno_cellA _ _ _ _ _ _ _ Henv6 (proj1 (proj2 Henv4))) as ([e0 Er0] & _). exists e0.
        assert (ETP0 : bv_unsigned tp = TP_A)
          by (rewrite (proj1 (proj2 Henv4)); apply unsigned_lit; unfold TP_A; clear; lia).
        rewrite ETP0 in Er0. exact Er0.
      * cbn [ms_mem]. split; [exact HA6|]. split; [exact MI6| exact STK6].
    + split; [exact FRS3|]. split; [rewrite CR3; exact CR2|]. split; [rewrite SP3; exact SP2|
      split; [rewrite VS3; exact VS2| split; [rewrite LV3; exact LV2| rewrite LV3; exact LK2]]].
Qed.

(** The instance laws the paths use besides [law_A_keep]: 8-aligned owned blocks (ASan's allocator gives 16), the
    owned blocks below the stack ([GzEnvLaws.law_heap_below]), the stream relations framed at [asegs] (as GzR.PRead
    takes them at [psegs]), and gz_read's contract on an empty [out] ([GzReadContractsA.gz_read0_stmtA]). *)
Hypothesis Halign : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => fst iv mod 8 = 0) (fp_of addr O).
Hypothesis Hheap : law_heap_below addr env.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono asegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.
Hypothesis READ0 :
  gz_read0_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames rd_eof RT nstep
    fk_of cr_of lv_of.
Hypothesis AFW : forall (Σ : rts RT) (m : mem) (f : Z) (k : nat), ART RT Σ m -> In (f, k) (rt_frames RT Σ) ->
  wr_at asegs m f (fs_size k - 8) /\ wr_at asegs m (shad f) (fs_size k / 8).

Theorem gzgetc_genA : forall (fn : gz_fn) (B RA1 D E E2 RA2 STR : Z), ggc_pcs B RA1 D E E2 RA2 STR -> pc_of fn = B ->
  112 + RT_STACK <= stack_of fn -> 112 + stack_of FGz_read <= stack_of fn ->
  (fk_of FGz_read + 1 <= fk_of fn)%nat -> cr_of FGz_read + 1 <= cr_of fn -> (lv_of FGz_read <= lv_of fn)%nat ->
  gzgetc_at_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
    rd_eof RT nstep fk_of cr_of lv_of fn.
Proof using AFW READ0 zri_frame zrd_frame Hheap Halign HlawA Hcr0 Hnobs SM0 AF Hzri Hzrd Hlaws client Hs0 Hpcr gbind_mbind gret_mret law_errno_cellA.
  intros fn B RA1 D E E2 RA2 STR PCS Hpc Hstk1 Hstk2 Hfk Hcr Hlv.
  pose proof (ggc_pcs_facts _ _ _ _ _ _ _ PCS) as (PFB & PF1e & PF1 & PF2e & PF2).
  unfold gzgetc_at_stmtA, gz_contract_A, call_contract_A. intros f file Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk' Hcr' Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Hrok & _).
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  (* 1.4: errno's cell at any env at tp, and below lo (law_errno_cellA) *)
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  assert (ELO : TP_A + -160 <= lo).
  { destruct (law_errno_cellA _ _ _ _ _ _ _ Henv0 Htp) as (_ & _ & Hlo0 & _). rewrite ETP0 in Hlo0. exact Hlo0. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOU : lo + 112 + RT_STACK <= usp) by lia.
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by lia.
  assert (CRED : 1 <= rt_credit RT Σ) by lia.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo0 cf HAp); [| split; reflexivity].
  eapply cps_conseq;
    [exact (ggc_head RT AF B RA1 D E E2 RA2 STR PCS SM0 Σ (pin PMc mo0) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
              (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HART MI ST0 LOU USPH USP16 LOW FRMAX CRED Htp
              t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    | intros c0 H; exact H |].
  intros c3 (Σ1 & sp1 & fA & m3 & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA3 & HH).
  do 2 eexists. split; [exact HA3|].
  destruct HH as (FRS1 & LV1 & SP1 & VS1 & CR1 & ART3 & MI3 & WM3 & HSP & SP32 & F0 & F64 & FLO & FPL & STK3 & (j0 & jg & SL3 & GAP3)
                  & SAV3 & HD3 & SH3 & AG03).
  (* the client's chunks and frames at Σ1: the same chunks, one more frame *)
  assert (CL1 : incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned f))%nat)
    by (split; [rewrite LV1; exact Hcl| split; [rewrite FRS1; apply incl_tl; exact Hcf| rewrite LV1; exact Hbd]]).
  (* the fake frame is fresh at Σ *)
  assert (FRESH : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 fA 0 usp x ART3 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
    change (fs_size 0) with 64 in N1, N2. rewrite (shad_add fA 64) in N2 by lia. change (64 / 8) with 8 in N2. split; assumption. }
  (* the frame from sp1, writable, and the stack to usp *)
  assert (STK3' : stk asegs m3 lo (usp + -72)).
  { apply (stk_merge asegs m3 lo sp1 (usp + -72)); [exact STK3| | destruct HSP; subst sp1; lia].
    apply (stk_merge asegs m3 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells asegs _ _ _ SL3) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells asegs _ _ _ GAP3) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
  assert (STK3u : stk asegs m3 lo usp).
  { apply (stk_merge asegs m3 lo (usp + -72) usp); [exact STK3'| | lia].
    pose proof (stk_of_rw_cells asegs _ _ _ SAV3) as S. unfold ggc_saved in S. cbn [cells_size csize Nat.add] in S.
    replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
  (* the env at m3, by law_A_keep from the entry *)
  destruct (HlawA Σ Σ c s m (owned f) sp tp lo s m m3 (owned f) sp Henv HART (Z.le_refl _) Henv HART
              (fun a H _ _ => AG03 a H) WM3 MI3 STK3u) as [Henv3 Hfr3].
  (* the fake frame's first word and its shadow, as 8-byte blocks *)
  assert (HD3' : rw_cells asegs m3 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
  { unfold ggc_hd in HD3. change [C8 (wz 0x41b58ab3); C8 (wz STR); C8 (wz B)]
      with ([C8 (wz 0x41b58ab3)] ++ [C8 (wz STR); C8 (wz B)]) in HD3.
    apply rw_cells_app in HD3 as (HD3a & _). exact (rw_C8_CB m3 fA _ HD3a). }
  assert (SH3' : rw_cells asegs m3 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
  { apply (rw_cells_merge asegs m3 _ [] ggc_sh []) in SH3. exact SH3. }
  assert (CR1' : rt_credit RT Σ - cr_of fn <= rt_credit RT Σ1) by lia.
  assert (LV1' : (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of fn)%nat) by (rewrite LV1; lia).
  assert (GSAV3 : rw_cells asegs m3 (usp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    by exact SAV3.
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgetc. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. exact (gzgetc_wnull B RA1 D E E2 RA2 STR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR)
                             (wz B) (wz (-13)) a4' a5' a6' a7' (wz fA) s4 (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                             s8 s9 s10 s11 t3' t4' t5' t6' F' fc m3 PCS). }
    intros c4 HA4.
    eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) None 0 (None, -1) s s c Σ Σ1 PMc mo0 m m3 sp1 fA lo).
    - exact PCS.
    - exact Hfd.
    - exact Hms.
    - exact Henv.
    - exact HART.
    - exact Hcall.
    - exact LOU.
    - exact FRS1.
    - exact SP1.
    - exact VS1.
    - exact CR1'.
    - exact LV1'.
    - exact (live_keep_eq _ _ _ _ LV1).
    - exact F0.
    - exact F64.
    - exact FLO.
    - exact FPL.
    - exact FRESH.
    - exact ART3.
    - exact MI3.
    - split; [exact Henv3| split; [exact Htp| split; [constructor| exact CL1]]].
    - exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    - exact STK3'.
    - exact GSAV3.
    - exact HD3'.
    - exact SH3'.
    - intros m' _ _. split; [| split; [intros g' Eg; discriminate Eg| exact (pot_keep_refl _)]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [lia|]. split; [exact (gz_step_same None 1 ltac:(lia))| intros g' Eg; discriminate Eg].
    - exact Hfc.
    - exact HA4. }
  (* a handle: carried to m3 (its blocks are live, so the client's memory at Σ), its head cells *)
  assert (KEEP03 : keeps asegs (fp_of addr (owned (Some g))) m m3).
  { intros x Hx. split; [| intros Hw; exact (WM3 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    apply AG03. right; right; left. exists (addr (fst pn)), (snd pn).
    split; [rewrite Forall_forall in Hlive; exact (Hlive pn Hpn)| lia]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m3 file g Hf
                (proj1 (Hapi g eq_refl)) KEEP03) as Hf3.
  pose proof Hf3 as Hf3'. destruct Hf3' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (api_er (Some g) Hapi) as Her.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ1)) by (rewrite LV1; inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ1 m3 _ _ ART3 INA) as (HAp0 & HAe & _).
  assert (Henv3' : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) sp tp lo).
  { split; [exact Henv3| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
  unfold gzgetc. cbv beta iota. destruct (not_reading g) eqn:Enr.
  - (* not reading, or a fatal error: -1 *)
    rewrite gret_mret.
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _ & _ & _ & _ & _ & _ & Ok25).
    unfold in_int in Ok4, Ok18, Ok25.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. eapply (gzgetc_wnotread RT AF);
        [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | exact (gc_hd_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead)
        | lia | lia | lia | lia | exact (gc_not_reading g Enr) | exact MI3 ]. }
    intros c4 HA4x. destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & a3x & s4x & ->) & HA4). clear HA4x.
    eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g, -1) s s c Σ Σ1 PMc mo0 m m3 sp1
              fA lo).
    + exact PCS.
    + exact Hfd.
    + exact Hms.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + exact LOU.
    + exact FRS1.
    + exact SP1.
    + exact VS1.
    + exact CR1'.
    + exact LV1'.
    + exact (live_keep_eq _ _ _ _ LV1).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + exact FRESH.
    + exact ART3.
    + exact MI3.
    + exact Henv3'.
    + exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    + exact STK3'.
    + exact GSAV3.
    + exact HD3'.
    + exact SH3'.
    + intros m' K' _. split; [| split; [exact Hrok| gc_pot]].
      unfold res_api, res_file. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m3 m' _ g Hf3
                               (proj1 (Hapi g eq_refl)) K')]|].
      split; [lia|]. split; [exact (gz_step_same (Some g) 1 ltac:(lia))| exact Hapi].
    + exact Hfc.
    + exact HA4.
  - destruct (pi_reading g Enr) as [Hm Hbl].
    destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hob8 & Hjunk & Hbufe & Hagain).
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & _ & _ & _ & _ &
                        Ok23 & _).
    unfold in_int in Ok1, Ok3, Ok4, Ok18.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hhead as Hhd0. apply gc_hd_of in Hhd0.
    assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
    rewrite Hagain in Hhd0.
    assert (RU : read_unstall gops g = gret gops g) by (unfold read_unstall; rewrite Hagain; reflexivity).
    rewrite RU, gret_mret, gbind_mbind, gc_mbind_mret. cbv beta.
    destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
    + (* nothing pending: gz_read(state, f + 32, 1), which reads nothing *)
      replace (negb (x_have (g_x g) =? 0)) with false by (rewrite Hh0; reflexivity). cbv iota.
      rewrite gbind_mbind.
      rewrite Hm, Hh0 in Hhd0.
      assert (Herr0 : g_err g = 0 \/ g_err g = -5).
      { destruct (pi_unblocked g Hbl) as [Ez|[Ez|Ez]]; [exact Ez| exfalso; exact (Ez Hagain)| exfalso; exact (Ez Hh0)]. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (gzgetc_wtoread RT AF);
          [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | exact F0 | ul | exact Hhd0 | exact Herr0 | exact MI3 ]. }
      intros c5 HA5. rewrite <- Hpcr in HA5.
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
      assert (Henv5 : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) (wz sp1) tp lo).
      { split; [| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]].
        apply (Lpush c s m3 m3 (owned (Some g)) sp (wz sp1) tp lo Henv3); [rewrite ESP1; destruct HSP; subst sp1; ul| | |].
        - apply munch_refl.
        - apply wmono_refl.
        - exact MI3. }
      eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
      * (* 1.4: A2's gz_read0_stmtA (GzReadContractsA ) asks 0 <= Bf < 2 ^ 63 (the fake frame's byte) *)
        exact (READ0 g (addr (g_self g)) (fA + 32) 1 ltac:(lia) Hh0 ltac:(ul)).
      * exact Henv5.
      * cbv beta. split; [| split; [reflexivity| split; [reflexivity| exact (ECA _ _ _ _ _ _ Henv3)]]].
        split; [split; [exact Hf3| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok].
      * constructor.
      * rewrite ESP1. destruct HSP; subst sp1; lia.
      * rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
      * exact Hfc.
      * exact (pin_fdfs_only PMc mo0 Hfd).
      * exact (pin_mat_stable PMc mo0 Hms).
      * exact ART3.
      * unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [exact LOW1|].
        split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
      * rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). destruct HSP; subst sp1; lia.
      * rewrite FRS1. cbn [length]. lia.
      * lia.
      * rewrite LV1. lia.
      * exact HA5.
      * intros [g1 got] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
        destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
        unfold gz_post in Hpost.
        destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m4 &
                           -> & Hfc2 & Henv4 & Hfr4 & Hk4 & Hres).
        destruct Hres as (Ee0 & Egot & (Hgf4 & Her1 & Hrok1) & Hm1 & Hused & Hfd1 & Hp1 & _). cbn [fst snd] in *. subst got e0.
        cbn [ms_mem] in Haft. destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4.
        cbv beta iota. rewrite gret_mret.
        replace (ret_pc (wz RA2)) with (wz RA2) in HC'
          by (symmetry; apply ret_pc_even; [lia | exact PF2e]).
        (* gz_read's return carries no model predicate: re-pin there *)
        eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                  (asta_pin RT Σ2 _ _ cf' HC')).
        { intros ms <-. exact (gzgetc_wafter B RA1 D E E2 RA2 STR (wz RA2) (wz sp1) gp tp v0 v1 v2 (wz usp) (wz sp1) e1 e2 e3 e4 e5 e6 e7
                                 (wz fA) (wz (addr (g_self g))) (wz (fA + 32)) (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                                 s8 s9 s10 s11 v3 v4 v5 v6 F2 fc2 m4 PCS). }
        intros c6 HA6x.
        destruct (ASTA_unpack RT Σ2 _ _ c6 HA6x) as (ms6 & <- & HA6). clear HA6x.
        (* the frame from sp1 is gzgetc's own: gz_read left it (law_frame_above) *)
        assert (AGF : forall a0 cs, rw_cells asegs m3 a0 cs -> sp1 <= a0 -> rw_cells asegs m4 a0 cs).
        { intros a0' cs Hc Ha. apply (rw_cells_agree_nw asegs m3 m4 _ _ Hc). intros y1 Hy1.
          apply (Labove c s s' m3 m4 (wz sp1) ERRNO_IV y1 Hfr4); [rewrite ESP1; lia|].
          unfold ERRNO_IV. cbn [outside]. split; [destruct HSP; subst sp1; lia| exact I]. }
        pose proof (AGF _ _ SL3 ltac:(lia)) as SL4. pose proof (AGF _ _ GAP3 ltac:(lia)) as GAP4.
        pose proof (AGF _ _ GSAV3 ltac:(destruct HSP; subst sp1; lia)) as SAV4.
        assert (STKF4 : stk asegs m4 sp1 (usp + -72)).
        { apply (stk_merge asegs m4 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
          - pose proof (stk_of_rw_cells asegs _ _ _ SL4) as S. cbn [cells_size csize Nat.add] in S. exact S.
          - pose proof (stk_of_rw_cells asegs _ _ _ GAP4) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
        assert (STK4' : stk asegs m4 lo (usp + -72)) by (apply (stk_merge asegs m4 lo sp1 (usp + -72)); [exact STK4| exact STKF4| destruct HSP; subst sp1; lia]).
        assert (STK4s : stk asegs m4 sp1 usp).
        { apply (stk_merge asegs m4 sp1 (usp + -72) usp); [exact STKF4| | destruct HSP; subst sp1; lia].
          pose proof (stk_of_rw_cells asegs _ _ _ SAV4) as S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
        pose proof Henv4 as (Henv4a & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4).
        pose proof (Lpop c s' m4 (owned (Some g1)) sp (wz sp1) tp lo s m (owned (Some g)) Henv4a Henv0
                      ltac:(rewrite ESP1; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1; exact STK4s)) as Henv6.
        assert (INF2 : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; left; reflexivity).
        destruct (AFW Σ2 m4 fA 0 ART4 INF2) as [Wf Ws]. change (fs_size 0) with 64 in Wf, Ws.
        change (64 - 8) with 56 in Wf. change (64 / 8) with 8 in Ws.
        unfold shad, SHB in Ws. replace (fA / 8) with (fA ≫ 3) in Ws by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        destruct (wr_at_rw_CB m4 fA 8 (wr_at_sub m4 fA 56 fA 8 Wf ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh4 & HD4).
        destruct (wr_at_rw_CB m4 (fA ≫ 3 + 2147450880) 8 Ws ltac:(lia))
          as (js4 & SH4).
        change (Z.to_nat 8) with 8%nat in HD4, SH4.
        eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g1, -1) s s' c Σ Σ2
                  (fun _ => True) (cfg_model cf') m m4 sp1 fA lo) with (v := wz (-1)).
        -- exact PCS.
        -- exact fdfs_only_true.
        -- exact mat_stable_true.
        -- exact Henv.
        -- exact HART.
        -- exact Hcall.
        -- exact LOU.
        -- rewrite FRS2. exact FRS1.
        -- rewrite SP2. exact SP1.
        -- rewrite VS2. exact VS1.
        -- lia.
        -- rewrite LV1 in LV2. lia.
        -- exact (live_keep_trans _ _ _ _ _ _ _ (live_keep_eq _ _ _ _ LV1) LK2).
        -- exact F0.
        -- exact F64.
        -- exact FLO.
        -- exact FPL.
        -- exact FRESH.
        -- exact ART4.
        -- exact MI4.
        -- split; [exact Henv6| split; [exact Htp4| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]].
        -- exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I))
                    (Lmono c s s' m3 m4 sp (wz sp1) ERRNO_IV ERRNO_IV Hfr4 ltac:(rewrite ESP1; destruct HSP; subst sp1; lia)
                       (fun x H => H))).
        -- exact STK4'.
        -- exact SAV4.
        -- exact HD4.
        -- exact SH4.
        -- intros m' K' _. cbn [fst snd]. split; [| split; [exact Hrok1| gc_pot]].
           unfold res_api, res_file. cbn [fst snd].
           destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
           split; [split; [rewrite gzw_wz; reflexivity|
                           exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s' s' m4 m' _ g1
                                    Hgf4 (fun Ha => False_ind _ (Ha Eain1)) K')]|].
           split; [lia|]. split; [|exact (pf_api_read g1 Her1 Hm1)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1| split; [lia| lia]]].
        -- exact Hfc2.
        -- exact HA6.
    + (* a byte pending in out: returned at once *)
      replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
      cbv iota zeta. rewrite gret_mret.
      specialize (Hhv Hh).
      assert (Hol : out_live g) by (split; [clear - Hhv Ok1 Ok2 Hh; lia| left; exact Hm]).
      pose proof Hfields as (_ & Fout & Fnxt & _).
      destruct (Fout Hol) as (po & Eout & Eoutp).
      pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
      pose proof Hmem as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
      pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out. cbv iota in Hlo_out.
      assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g))).
      { apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
      assert (Dpo : addr (g_self g) + GZ_STATE_SIZE <= addr po \/ addr po + zlen (b_data (g_out g)) <= addr (g_self g)).
      { pose proof Hdisj as Dj.
        change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                              :: fp_of addr (gz_owned dblocks iblocks g))) in Dj.
        destruct Dj as [Dj _]. rewrite Forall_forall in Dj. pose proof (Dj _ Hpo) as Dj'. cbn [fst snd] in Dj'. clear - Dj'; lia. }
      assert (INP : In (addr po, zlen (b_data (g_out g))) (rt_live RT Σ1)).
      { rewrite LV1. rewrite Forall_forall in Hlive.
        exact (Hlive (po, zlen (b_data (g_out g))) (or_intror (in_owned_out dblocks iblocks g po (proj1 Hol) Eout))). }
      assert (Hxn : 0 <= x_next (g_x g) < zlen (b_data (g_out g))) by (clear - Hhv Hlo_out Hh Ok1 Ok2; lia).
      destruct (pr_u8arr_splitA m3 outp (gz_bytes (b_data (g_out g))) (x_next (g_x g)) Hob
                  ltac:(unfold gz_bytes; rewrite length_map; unfold zlen in Hxn; lia)) as [_ Hrest].
      rewrite (pg_skipn_cons (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) ltac:(unfold zlen in Hxn; lia)) in Hrest.
      destruct (pr_u8arr_splitA m3 (outp + x_next (g_x g)) _ 1 Hrest ltac:(cbn [length]; lia)) as [Hc _].
      change (Z.to_nat 1) with 1%nat in Hc. cbn [firstn] in Hc.
      pose proof (pg_cb1A _ _ _ Hc) as Hb1. rewrite <- Enxt in Hb1.
      pose proof (Hroom g eq_refl) as Hroom'. unfold POS_MAX in Hroom'.
      assert (Hpos1 : x_pos (g_x g) + 1 <= POS_MAX).
      { unfold POS_MAX. destruct (g_seek g =? 0); lia. }
      assert (Hc8 : 0 <= lget (b_data (g_out g)) (x_next (g_x g)) < 256)
        by exact (pg_nth_byte (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) Hob8).
      rewrite Hm in Hhd0.
      assert (Herr3 : (g_err g = 0 \/ g_err g = -5) \/ (g_err g <> 0 /\ g_err g <> -5))
        by (destruct (Z.eq_dec (g_err g) 0) as [e0|e0]; [left; left; exact e0|]; destruct (Z.eq_dec (g_err g) (-5)) as [e5|e5]; [left; right; exact e5| right; split; assumption]).
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (GetcV.gzgetc_wfast3 RT AF) with (nxt := nxt) (P := addr po) (N := zlen (b_data (g_out g))).
        - exact HAp0.
        - exact HA8.
        - first [ (clear - HAe HAp0; ul) | ul ].
        - exact PCS.
        - exact ART3.
        - exact LOW1.
        - exact INA.
        - exact INP.
        - first [ (clear - Enxt Eoutp Hxn; lia) | lia ].
        - exact Hhd0.
        - exact Herr3.
        - first [ (clear - Ok18; lia) | lia ].
        - first [ (clear - Ok1 Hh; lia) | lia ].
        - exact Hb1.
        - first [ (clear - Dpo Hxn Enxt Eoutp; unfold GZ_STATE_SIZE in *; lia) | (unfold GZ_STATE_SIZE in *; lia) ].
        - first [ (clear - Ok3 Hpos1; unfold POS_MAX in *; lia) | (unfold POS_MAX in *; lia) ].
        - exact MI3. }
      intros c4 HA4x.
      destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & m4 & -> & GH4 & MU4 & WM4 & MI4) & HA4). clear HA4x.
      pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
      unfold GZ_STATE_SIZE in HAlo.
      assert (ART4 : ART RT Σ1 m4).
      { apply (ART_of_munch RT AF Σ1 m3 m4 _ lo ART3 LOW1 MU4 WM4).
        apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists (addr (g_self g)), 248.
        split; [exact INA| lia]. }
      assert (Hgf4 : gzh s m4 (addr (g_self g)) (Some (pr_upd g 1))).
      { apply gc_hd_to with (seek := g_seek g) (a := 0) in GH4; [| symmetry; exact Hagain | exact L16].
        rewrite <- Hm in GH4.
        exact (pr_rel_hdA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                 s m3 m4 g (pr_upd g 1) (addr (g_self g)) nxt (nxt + 1) inp outp start skip ni no ti to how eof past past
                 rst ao pad0 pad1 p1 p2 eq_refl (pr_upd_ok g 1 Hgok Her Hm ltac:(lia) Hpos1) Hnz Hhi Eain Hzs Hfields
                 Hmem Hz Hdisj Hrng MU4 WM4 GH4
                 (pr_upd_fields addr g 1 inp outp nxt start skip ni no how eof past rst ao Hfields Hm ltac:(lia))
                 Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
      assert (STK4u : stk asegs m4 lo usp).
      { eapply stk_transport_disjoint; [exact STK3u| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      assert (AGR4 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of addr (owned (Some g))) (bv_unsigned a) -> m4 a = m a).
      { intros a Hac _ Ho. cbn [outside fp_of map owned gz_allocs fst snd] in Ho. destruct Ho as [Ho _].
        rewrite (MU4 a ltac:(cbn [outside]; split; [unfold GZ_STATE_SIZE in Ho; clear - Ho; lia| exact I])). exact (AG03 a Hac). }
      destruct (HlawA Σ Σ c s m (owned (Some g)) sp tp lo s m m4 (owned (Some g)) sp Henv HART (Z.le_refl _) Henv HART
                  AGR4 (wmono_trans asegs _ _ _ WM3 WM4) MI4 STK4u) as [Henv4 Hfr4].
      assert (Henv4' : env_A addr env cl_live cl_frames RT Σ1 c s m4 (owned (Some (pr_upd g 1))) sp tp lo).
      { split; [exact Henv4| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
      assert (INF : In (fA, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
      pose proof (af_frames_range RT AF Σ1 m3 fA 0 ART3 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
      pose proof (af_fshadow_apart RT AF Σ1 m3 fA 0 ART3 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
      rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
      assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      unfold shad, SHB in FSA. rewrite <- E3 in FSA.
      pose proof (FRA _ _ INA) as DA1. pose proof (FSA _ _ INA) as DA2.
      assert (HD4 : rw_cells asegs m4 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
      { eapply (rw_cells_transport asegs _ m3 m4); [exact HD3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA1; lia. }
      assert (SH4 : rw_cells asegs m4 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
      { eapply (rw_cells_transport asegs _ m3 m4); [exact SH3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA2; lia. }
      assert (SAV4 : rw_cells asegs m4 (usp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply (rw_cells_transport asegs _ m3 m4); [exact GSAV3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        lia. }
      assert (STK4' : stk asegs m4 lo (usp + -72)).
      { eapply stk_transport_disjoint; [exact STK3'| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      eapply (ggc_finish B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g))
                (Some (pr_upd g 1), lget (b_data (g_out g)) (x_next (g_x g))) s s c Σ Σ1
                PMc mo0 m m4 sp1 fA lo) with (v := wz (bv_unsigned (Z_to_bv 8 (lget (b_data (g_out g)) (x_next (g_x g)))))) .
      * exact PCS.
      * exact Hfd.
      * exact Hms.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * exact LOU.
      * exact FRS1.
      * exact SP1.
      * exact VS1.
      * exact CR1'.
      * exact LV1'.
      * exact (live_keep_eq _ _ _ _ LV1).
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * exact FRESH.
      * exact ART4.
      * exact MI4.
      * exact Henv4'.
      * exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr4 (Z.le_refl _) (fun _ _ => I)).
      * exact STK4'.
      * exact SAV4.
      * exact HD4.
      * exact SH4.
      * intros m' K' _. cbn [fst snd]. split.
        -- unfold res_api, res_file. cbn [fst snd].
           split; [split; [rewrite gzw_wz; f_equal; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                           apply Z.mod_small; exact Hc8|]|].
           { exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m4 m' _ (pr_upd g 1) Hgf4
                      (fun Ha => False_ind _ (Ha Eain)) K'). }
           split; [lia|]. split; [|exact (pf_api_read (pr_upd g 1) (pr_upd_er g 1 Her Hm ltac:(lia)) Hm)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [reflexivity|]. split; [reflexivity|]. unfold gz_used.
           cbn [pr_upd set_xnext set_pos set_have set_x g_x g_seek g_skip x_pos x_have x_next]. destruct (g_seek g =? 0); lia.
        -- split; [exact (pr_rd_same rd_eof g (pr_upd g 1) s Hrok eq_refl eq_refl)| gc_pot].
      * exact Hfc.
      * exact HA4.
Qed.

Theorem gzgetc2_genA : forall (fn : gz_fn) (B RA1 D E E2 RA2 STR : Z), GetcU.ggc_pcs2 B RA1 D E E2 RA2 STR -> pc_of fn = B ->
  112 + RT_STACK <= stack_of fn -> 112 + stack_of FGz_read <= stack_of fn ->
  (fk_of FGz_read + 1 <= fk_of fn)%nat -> cr_of FGz_read + 1 <= cr_of fn -> (lv_of FGz_read <= lv_of fn)%nat ->
  gzgetc_at_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
    rd_eof RT nstep fk_of cr_of lv_of fn.
Proof using AFW READ0 zri_frame zrd_frame Hheap Halign HlawA Hcr0 Hnobs SM0 AF Hzri Hzrd Hlaws client Hs0 Hpcr gbind_mbind gret_mret law_errno_cellA.
  intros fn B RA1 D E E2 RA2 STR PCS Hpc Hstk1 Hstk2 Hfk Hcr Hlv.
  pose proof (GetcU.ggc_pcs2_facts _ _ _ _ _ _ _ PCS) as (PFB & PF1e & PF1 & PF2e & PF2).
  unfold gzgetc_at_stmtA, gz_contract_A, call_contract_A. intros f file Hapi Hroom.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc m c s lo Σ PMc cf Henv Hpre _ Hlo Hsp Hfc Hfd Hms HART Hcall Hceil Hfk' Hcr' Hlvr HA.
  destruct Hpre as ([Hf Ha0] & Hrok & _).
  rewrite Hpc in HA.
  pose proof Henv as (Henv0 & Htp & Hlive & Hcl & Hcf & Hbd).
  pose proof Hcall as (ST0 & LOW & LRT & USPH & USP16).
  pose proof Hlaws as (Lmi & Lstk & Lssep & Lperm & Lown & Lpush & Lpop & Lloc & Lrefl & Ltrans & Lmono & Labove & Lcsep & Lcw).
  (* 1.4: errno's cell at any env at tp, and below lo (law_errno_cellA) *)
  assert (ETP0 : bv_unsigned tp = TP_A) by (rewrite Htp; apply unsigned_lit; unfold TP_A; clear; lia).
  assert (ECA : forall c0 s0' m0 O0 sp0 lo0, env c0 s0' m0 O0 sp0 tp lo0 -> errno_cellA m0).
  { intros c0 s0' m0 O0 sp0 lo0 E0. destruct (law_errno_cellA _ _ _ _ _ _ _ E0 Htp) as ([e0 Er0] & _).
    exists e0. rewrite ETP0 in Er0. exact Er0. }
  assert (ELO : TP_A + -160 <= lo).
  { destruct (law_errno_cellA _ _ _ _ _ _ _ Henv0 Htp) as (_ & _ & Hlo0 & _). rewrite ETP0 in Hlo0. exact Hlo0. }
  pose proof (Lmi _ _ _ _ _ _ _ Henv0) as MI.
  pose proof (af_sp0_win RT AF Σ m HART) as SPW. pose proof (af_sp0_range RT AF Σ m HART) as SP0R.
  set (usp := bv_unsigned sp) in *.
  assert (ESP : sp = wz usp) by (symmetry; apply Z_to_bv_bv_unsigned).
  assert (LOU : lo + 112 + RT_STACK <= usp) by lia.
  assert (FRMAX : (length (rt_frames RT Σ) < FRAMES_MAX)%nat) by lia.
  assert (CRED : 1 <= rt_credit RT Σ) by lia.
  set (mo0 := cfg_model cf).
  pose proof (asta_pin RT Σ PMc _ cf HA) as HAp. fold mo0 in HAp. rewrite ESP in HAp.
  apply (implMA_rt RT nstep Hnobs _ _ _ _ PMc mo0 cf HAp); [| split; reflexivity].
  eapply cps_conseq;
    [exact (ggc_head2 RT AF B RA1 D E E2 RA2 STR PCS SM0 Σ (pin PMc mo0) ra gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m usp lo
              (pin_fdfs_only PMc mo0 Hfd) (pin_mat_stable PMc mo0 Hms) HART MI ST0 LOU USPH USP16 LOW FRMAX CRED Htp
              t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)
    | intros c0 H; exact H |].
  intros c3 (Σ1 & sp1 & fA & m3 & t0' & t1' & t2' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & HA3 & HH).
  do 2 eexists. split; [exact HA3|].
  destruct HH as (FRS1 & LV1 & SP1 & VS1 & CR1 & ART3 & MI3 & WM3 & HSP & SP32 & F0 & F64 & FLO & FPL & STK3 & (j0 & jg & SL3 & GAP3)
                  & SAV3 & HD3 & SH3 & AG03).
  (* the client's chunks and frames at Σ1: the same chunks, one more frame *)
  assert (CL1 : incl (cl_live c) (rt_live RT Σ1) /\ incl (cl_frames c) (rt_frames RT Σ1)
                /\ (length (rt_live RT Σ1) <= length (cl_live c) + length (owned f))%nat)
    by (split; [rewrite LV1; exact Hcl| split; [rewrite FRS1; apply incl_tl; exact Hcf| rewrite LV1; exact Hbd]]).
  (* the fake frame is fresh at Σ *)
  assert (FRESH : forall x, aclient (rt_live RT Σ) (rt_frames RT Σ) usp x -> ~ (fA <= x < fA + 64) /\ ~ (shad fA <= x < shad fA + 8)).
  { intros x Hx. destruct (newframe_apart RT AF Σ Σ1 m3 fA 0 usp x ART3 FRS1 LV1 SP1 ltac:(ul) Hx) as [N1 N2].
    change (fs_size 0) with 64 in N1, N2. rewrite (shad_add fA 64) in N2 by lia. change (64 / 8) with 8 in N2. split; assumption. }
  (* the frame from sp1, writable, and the stack to usp *)
  assert (STK3' : stk asegs m3 lo (usp + -72)).
  { apply (stk_merge asegs m3 lo sp1 (usp + -72)); [exact STK3| | destruct HSP; subst sp1; lia].
    apply (stk_merge asegs m3 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
    - pose proof (stk_of_rw_cells asegs _ _ _ SL3) as S. cbn [cells_size csize Nat.add] in S. exact S.
    - pose proof (stk_of_rw_cells asegs _ _ _ GAP3) as S. cbn [cells_size csize] in S.
      rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
      replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
  assert (STK3u : stk asegs m3 lo usp).
  { apply (stk_merge asegs m3 lo (usp + -72) usp); [exact STK3'| | lia].
    pose proof (stk_of_rw_cells asegs _ _ _ SAV3) as S. unfold ggc_saved2 in S. cbn [cells_size csize Nat.add] in S.
    replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
  (* the env at m3, by law_A_keep from the entry *)
  destruct (HlawA Σ Σ c s m (owned f) sp tp lo s m m3 (owned f) sp Henv HART (Z.le_refl _) Henv HART
              (fun a H _ _ => AG03 a H) WM3 MI3 STK3u) as [Henv3 Hfr3].
  (* the fake frame's first word and its shadow, as 8-byte blocks *)
  assert (HD3' : rw_cells asegs m3 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
  { unfold ggc_hd in HD3. change [C8 (wz 0x41b58ab3); C8 (wz STR); C8 (wz B)]
      with ([C8 (wz 0x41b58ab3)] ++ [C8 (wz STR); C8 (wz B)]) in HD3.
    apply rw_cells_app in HD3 as (HD3a & _). exact (rw_C8_CB m3 fA _ HD3a). }
  assert (SH3' : rw_cells asegs m3 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
  { apply (rw_cells_merge asegs m3 _ [] ggc_sh []) in SH3. exact SH3. }
  assert (CR1' : rt_credit RT Σ - cr_of fn <= rt_credit RT Σ1) by lia.
  assert (LV1' : (length (rt_live RT Σ1) <= length (rt_live RT Σ) + lv_of fn)%nat) by (rewrite LV1; lia).
  assert (GSAV3 : rw_cells asegs m3 (usp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])
    by exact SAV3.
  destruct f as [g|].
  2:{ (* NULL: -1 *)
    destruct Hf as [Hfile _]. cbn in Hfile. subst file a0.
    unfold gzgetc. rewrite gret_mret.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. exact (GetcU.gzgetc2_wnull B RA1 D E E2 RA2 STR (wz RA1) (wz sp1) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz (-1)) (wz STR)
                             (wz B) (wz (-13)) a4' a5' a6' a7' (wz fA) s4 (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                             s8 s9 s10 s11 t3' t4' t5' t6' F' fc m3 PCS). }
    intros c4 HA4.
    eapply (ggc_finish2 B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) None 0 (None, -1) s s c Σ Σ1 PMc mo0 m m3 sp1 fA lo).
    - exact PCS.
    - exact Hfd.
    - exact Hms.
    - exact Henv.
    - exact HART.
    - exact Hcall.
    - exact LOU.
    - exact FRS1.
    - exact SP1.
    - exact VS1.
    - exact CR1'.
    - exact LV1'.
    - exact (live_keep_eq _ _ _ _ LV1).
    - exact F0.
    - exact F64.
    - exact FLO.
    - exact FPL.
    - exact FRESH.
    - exact ART3.
    - exact MI3.
    - split; [exact Henv3| split; [exact Htp| split; [constructor| exact CL1]]].
    - exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    - exact STK3'.
    - exact GSAV3.
    - exact HD3'.
    - exact SH3'.
    - intros m' _ _. split; [| split; [intros g' Eg; discriminate Eg| exact (pot_keep_refl _)]].
      unfold res_api, res_file. cbn [fst snd]. split; [split; [rewrite gzw_wz; reflexivity| exact I]|].
      split; [lia|]. split; [exact (gz_step_same None 1 ltac:(lia))| intros g' Eg; discriminate Eg].
    - exact Hfc.
    - exact HA4. }
  (* a handle: carried to m3 (its blocks are live, so the client's memory at Σ), its head cells *)
  assert (KEEP03 : keeps asegs (fp_of addr (owned (Some g))) m m3).
  { intros x Hx. split; [| intros Hw; exact (WM3 _ Hw)].
    destruct (outside_dec (fp_of addr (owned (Some g))) (bv_unsigned x)) as [O|(lo' & hi' & Hin & Hr)];
      [exfalso; exact (Hx O)|].
    unfold fp_of in Hin. apply in_map_iff in Hin as (pn & Epn & Hpn). injection Epn as Eq1 Eq2. subst lo' hi'.
    apply AG03. right; right; left. exists (addr (fst pn)), (snd pn).
    split; [rewrite Forall_forall in Hlive; exact (Hlive pn Hpn)| lia]. }
  pose proof (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m m3 file g Hf
                (proj1 (Hapi g eq_refl)) KEEP03) as Hf3.
  pose proof Hf3 as Hf3'. destruct Hf3' as [[Hfile Hrel] Hok]. destruct (Hok g eq_refl) as [Hgok [Hnz Hhi]].
  subst file. subst a0.
  pose proof (api_er (Some g) Hapi) as Her.
  assert (INA : In (addr (g_self g), 248) (rt_live RT Σ1)) by (rewrite LV1; inversion Hlive; assumption).
  pose proof (Halign _ _ _ _ _ _ _ Henv0) as HAL. inversion HAL as [|? ? HA8 _]. cbn [fst] in HA8.
  pose proof (af_live_range RT AF Σ1 m3 _ _ ART3 INA) as (HAp0 & HAe & _).
  assert (Henv3' : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) sp tp lo).
  { split; [exact Henv3| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
  unfold gzgetc. cbv beta iota. destruct (not_reading g) eqn:Enr.
  - (* not reading, or a fatal error: -1 *)
    rewrite gret_mret.
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok18 & _ & _ & _ & _ & _ & _ & Ok25).
    unfold in_int in Ok4, Ok18, Ok25.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
    { intros ms <-. eapply (GetcU.gzgetc2_wnotread RT AF);
        [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | exact (gc_hd_of _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hhead)
        | lia | lia | lia | lia | exact (gc_not_reading g Enr) | exact MI3 ]. }
    intros c4 HA4x. destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & a3x & s4x & ->) & HA4). clear HA4x.
    eapply (ggc_finish2 B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g, -1) s s c Σ Σ1 PMc mo0 m m3 sp1
              fA lo).
    + exact PCS.
    + exact Hfd.
    + exact Hms.
    + exact Henv.
    + exact HART.
    + exact Hcall.
    + exact LOU.
    + exact FRS1.
    + exact SP1.
    + exact VS1.
    + exact CR1'.
    + exact LV1'.
    + exact (live_keep_eq _ _ _ _ LV1).
    + exact F0.
    + exact F64.
    + exact FLO.
    + exact FPL.
    + exact FRESH.
    + exact ART3.
    + exact MI3.
    + exact Henv3'.
    + exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I)).
    + exact STK3'.
    + exact GSAV3.
    + exact HD3'.
    + exact SH3'.
    + intros m' K' _. split; [| split; [exact Hrok| gc_pot]].
      unfold res_api, res_file. cbn [fst snd].
      split; [split; [rewrite gzw_wz; reflexivity|
                      exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m3 m' _ g Hf3
                               (proj1 (Hapi g eq_refl)) K')]|].
      split; [lia|]. split; [exact (gz_step_same (Some g) 1 ltac:(lia))| exact Hapi].
    + exact Hfc.
    + exact HA4.
  - destruct (pi_reading g Enr) as [Hm Hbl].
    destruct (Her g eq_refl Hm) as (Ehow & Edir & Eain & Heof & Hhv & Hsize & Hwant & Hfdn & Herr & Hz0 & Hz1 & Hmok & Hob8 & Hjunk & Hbufe & Hagain).
    pose proof Hgok as (Ok1 & Ok2 & Ok3 & Ok4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ok16 & _ & Ok18 & _ & _ & _ & _ &
                        Ok23 & _).
    unfold in_int in Ok1, Ok3, Ok4, Ok18.
    destruct Hrel as (nxt & inp & outp & start & skip & ni & no & ti & to & how & eof & past & rst & ao & pad0 & pad1 &
                      p1 & p2 & Hhead & Hzs & Hfields & Hmem & Hz & Hdisj & Hrng).
    pose proof Hhead as Hhd0. apply gc_hd_of in Hhd0.
    assert (L16 : (16 <= length pad0)%nat) by (eapply head_cells_pad0_len; exact Hhead).
    rewrite Hagain in Hhd0.
    assert (RU : read_unstall gops g = gret gops g) by (unfold read_unstall; rewrite Hagain; reflexivity).
    rewrite RU, gret_mret, gbind_mbind, gc_mbind_mret. cbv beta.
    destruct (Z.eq_dec (x_have (g_x g)) 0) as [Hh0|Hh].
    + (* nothing pending: gz_read(state, f + 32, 1), which reads nothing *)
      replace (negb (x_have (g_x g) =? 0)) with false by (rewrite Hh0; reflexivity). cbv iota.
      rewrite gbind_mbind.
      rewrite Hm, Hh0 in Hhd0.
      assert (Herr0 : g_err g = 0 \/ g_err g = -5).
      { destruct (pi_unblocked g Hbl) as [Ez|[Ez|Ez]]; [exact Ez| exfalso; exact (Ez Hagain)| exfalso; exact (Ez Hh0)]. }
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (GetcU.gzgetc2_wtoread RT AF);
          [ exact HAp0 | exact HA8 | ul | exact PCS | exact ART3 | exact INA | exact F0 | ul | exact Hhd0 | exact Herr0 | exact MI3 ]. }
      intros c5 HA5. rewrite <- Hpcr in HA5.
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      assert (ESP1 : bv_unsigned (wz sp1) = sp1) by (apply unsigned_lit; destruct HSP; subst sp1; ul).
      assert (Henv5 : env_A addr env cl_live cl_frames RT Σ1 c s m3 (owned (Some g)) (wz sp1) tp lo).
      { split; [| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]].
        apply (Lpush c s m3 m3 (owned (Some g)) sp (wz sp1) tp lo Henv3); [rewrite ESP1; destruct HSP; subst sp1; ul| | |].
        - apply munch_refl.
        - apply wmono_refl.
        - exact MI3. }
      eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
      * (* 1.4: A2's gz_read0_stmtA (GzReadContractsA ) asks 0 <= Bf < 2 ^ 63 (the fake frame's byte) *)
        exact (READ0 g (addr (g_self g)) (fA + 32) 1 ltac:(lia) Hh0 ltac:(ul)).
      * exact Henv5.
      * cbv beta. split; [| split; [reflexivity| split; [reflexivity| exact (ECA _ _ _ _ _ _ Henv3)]]].
        split; [split; [exact Hf3| reflexivity]|]. split; [exact Hm|]. split; [exact Her| exact Hrok].
      * constructor.
      * rewrite ESP1. destruct HSP; subst sp1; lia.
      * rewrite ESP1. clear - SP32. Z.div_mod_to_equations. lia.
      * exact Hfc.
      * exact (pin_fdfs_only PMc mo0 Hfd).
      * exact (pin_mat_stable PMc mo0 Hms).
      * exact ART3.
      * unfold call_ok. rewrite ESP1. split; [exact STK3|]. split; [exact LOW1|].
        split; [destruct HSP; subst sp1; ul|]. split; [destruct HSP; subst sp1; ul|]. clear - SP32. Z.div_mod_to_equations. lia.
      * rewrite ESP1, (rt_ceil_vsh RT Σ Σ1 VS1). destruct HSP; subst sp1; lia.
      * rewrite FRS1. cbn [length]. lia.
      * lia.
      * rewrite LV1. lia.
      * exact HA5.
      * intros [g1 got] s' cf' (Σ2 & HC & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
        destruct (ASTA_unpack RT Σ2 _ _ cf' HC) as (ms' & (Hpost & Haft) & HC'). clear HC.
        unfold gz_post in Hpost.
        destruct Hpost as (v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & F2 & fc2 & m4 &
                           -> & Hfc2 & Henv4 & Hfr4 & Hk4 & Hres).
        destruct Hres as (Ee0 & Egot & (Hgf4 & Her1 & Hrok1) & Hm1 & Hused & Hfd1 & Hp1 & _). cbn [fst snd] in *. subst got e0.
        cbn [ms_mem] in Haft. destruct Haft as (ART4 & MI4 & STK4). rewrite ESP1 in STK4.
        cbv beta iota. rewrite gret_mret.
        replace (ret_pc (wz RA2)) with (wz RA2) in HC'
          by (symmetry; apply ret_pc_even; [lia | exact PF2e]).
        (* gz_read's return carries no model predicate: re-pin there *)
        eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf') _ _ cf' mat_stable_true
                  (asta_pin RT Σ2 _ _ cf' HC')).
        { intros ms <-. exact (GetcU.gzgetc2_wafter B RA1 D E E2 RA2 STR (wz RA2) (wz sp1) gp tp v0 v1 v2 (wz usp) (wz sp1) e1 e2 e3 e4 e5 e6 e7
                                 (wz fA) (wz (addr (g_self g))) (wz (fA + 32)) (wz fA) (wz SHB) (wz (fA ≫ 3 + 2147450880))
                                 s8 s9 s10 s11 v3 v4 v5 v6 F2 fc2 m4 PCS). }
        intros c6 HA6x.
        destruct (ASTA_unpack RT Σ2 _ _ c6 HA6x) as (ms6 & <- & HA6). clear HA6x.
        (* the frame from sp1 is gzgetc's own: gz_read left it (law_frame_above) *)
        assert (AGF : forall a0 cs, rw_cells asegs m3 a0 cs -> sp1 <= a0 -> rw_cells asegs m4 a0 cs).
        { intros a0' cs Hc Ha. apply (rw_cells_agree_nw asegs m3 m4 _ _ Hc). intros y1 Hy1.
          apply (Labove c s s' m3 m4 (wz sp1) ERRNO_IV y1 Hfr4); [rewrite ESP1; lia|].
          unfold ERRNO_IV. cbn [outside]. split; [destruct HSP; subst sp1; lia| exact I]. }
        pose proof (AGF _ _ SL3 ltac:(lia)) as SL4. pose proof (AGF _ _ GAP3 ltac:(lia)) as GAP4.
        pose proof (AGF _ _ GSAV3 ltac:(destruct HSP; subst sp1; lia)) as SAV4.
        assert (STKF4 : stk asegs m4 sp1 (usp + -72)).
        { apply (stk_merge asegs m4 sp1 (sp1 + 24) (usp + -72)); [| | destruct HSP; subst sp1; lia].
          - pose proof (stk_of_rw_cells asegs _ _ _ SL4) as S. cbn [cells_size csize Nat.add] in S. exact S.
          - pose proof (stk_of_rw_cells asegs _ _ _ GAP4) as S. cbn [cells_size csize] in S.
            rewrite Nat.add_0_r, Z2Nat.id in S by (destruct HSP; subst sp1; lia).
            replace (sp1 + 24 + (usp + -72 - (sp1 + 24))) with (usp + -72) in S by lia. exact S. }
        assert (STK4' : stk asegs m4 lo (usp + -72)) by (apply (stk_merge asegs m4 lo sp1 (usp + -72)); [exact STK4| exact STKF4| destruct HSP; subst sp1; lia]).
        assert (STK4s : stk asegs m4 sp1 usp).
        { apply (stk_merge asegs m4 sp1 (usp + -72) usp); [exact STKF4| | destruct HSP; subst sp1; lia].
          pose proof (stk_of_rw_cells asegs _ _ _ SAV4) as S. cbn [cells_size csize Nat.add] in S.
          replace (usp + -72 + Z.of_nat 72) with usp in S by lia. exact S. }
        pose proof Henv4 as (Henv4a & Htp4 & Hlive4 & Hcl4 & Hcf4 & Hbd4).
        pose proof (Lpop c s' m4 (owned (Some g1)) sp (wz sp1) tp lo s m (owned (Some g)) Henv4a Henv0
                      ltac:(rewrite ESP1; destruct HSP; subst sp1; lia) ltac:(rewrite ESP1; exact STK4s)) as Henv6.
        assert (INF2 : In (fA, 0%nat) (rt_frames RT Σ2)) by (rewrite FRS2, FRS1; left; reflexivity).
        destruct (AFW Σ2 m4 fA 0 ART4 INF2) as [Wf Ws]. change (fs_size 0) with 64 in Wf, Ws.
        change (64 - 8) with 56 in Wf. change (64 / 8) with 8 in Ws.
        unfold shad, SHB in Ws. replace (fA / 8) with (fA ≫ 3) in Ws by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
        destruct (wr_at_rw_CB m4 fA 8 (wr_at_sub m4 fA 56 fA 8 Wf ltac:(lia) ltac:(lia) ltac:(lia)) ltac:(lia)) as (jh4 & HD4).
        destruct (wr_at_rw_CB m4 (fA ≫ 3 + 2147450880) 8 Ws ltac:(lia))
          as (js4 & SH4).
        change (Z.to_nat 8) with 8%nat in HD4, SH4.
        eapply (ggc_finish2 B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g)) (Some g1, -1) s s' c Σ Σ2
                  (fun _ => True) (cfg_model cf') m m4 sp1 fA lo) with (v := wz (-1)).
        -- exact PCS.
        -- exact fdfs_only_true.
        -- exact mat_stable_true.
        -- exact Henv.
        -- exact HART.
        -- exact Hcall.
        -- exact LOU.
        -- rewrite FRS2. exact FRS1.
        -- rewrite SP2. exact SP1.
        -- rewrite VS2. exact VS1.
        -- lia.
        -- rewrite LV1 in LV2. lia.
        -- exact (live_keep_trans _ _ _ _ _ _ _ (live_keep_eq _ _ _ _ LV1) LK2).
        -- exact F0.
        -- exact F64.
        -- exact FLO.
        -- exact FPL.
        -- exact FRESH.
        -- exact ART4.
        -- exact MI4.
        -- split; [exact Henv6| split; [exact Htp4| split; [exact Hlive4| split; [exact Hcl4| split; [exact Hcf4| exact Hbd4]]]]].
        -- exact (Ltrans _ _ _ _ _ _ _ _ _ (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr3 (Z.le_refl _) (fun _ _ => I))
                    (Lmono c s s' m3 m4 sp (wz sp1) ERRNO_IV ERRNO_IV Hfr4 ltac:(rewrite ESP1; destruct HSP; subst sp1; lia)
                       (fun x H => H))).
        -- exact STK4'.
        -- exact SAV4.
        -- exact HD4.
        -- exact SH4.
        -- intros m' K' _. cbn [fst snd]. split; [| split; [exact Hrok1| gc_pot]].
           unfold res_api, res_file. cbn [fst snd].
           destruct (Her1 g1 eq_refl Hm1) as (_ & _ & Eain1 & _).
           split; [split; [rewrite gzw_wz; reflexivity|
                           exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s' s' m4 m' _ g1
                                    Hgf4 (fun Ha => False_ind _ (Ha Eain1)) K')]|].
           split; [lia|]. split; [|exact (pf_api_read g1 Her1 Hm1)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [rewrite Hm1; exact (eq_sym Hm)| split; [exact Hfd1| split; [lia| lia]]].
        -- exact Hfc2.
        -- exact HA6.
    + (* a byte pending in out: returned at once *)
      replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
      cbv iota zeta. rewrite gret_mret.
      specialize (Hhv Hh).
      assert (Hol : out_live g) by (split; [clear - Hhv Ok1 Ok2 Hh; lia| left; exact Hm]).
      pose proof Hfields as (_ & Fout & Fnxt & _).
      destruct (Fout Hol) as (po & Eout & Eoutp).
      pose proof (Fnxt Hol (fun _ => Hh)) as Enxt.
      pose proof Hmem as (_ & Hmout & _). pose proof (Hmout Hol) as Hob.
      pose proof (Ok23 Hol) as Hlo_out. rewrite Hm, Z.eqb_refl in Hlo_out. cbv iota in Hlo_out.
      assert (Hpo : In (addr po, addr po + zlen (b_data (g_out g))) (fp_of addr (gz_owned dblocks iblocks g))).
      { apply (in_fp addr _ (po, zlen (b_data (g_out g)))). apply in_owned_out; [exact (proj1 Hol)| exact Eout]. }
      assert (Dpo : addr (g_self g) + GZ_STATE_SIZE <= addr po \/ addr po + zlen (b_data (g_out g)) <= addr (g_self g)).
      { pose proof Hdisj as Dj.
        change (ivs_disjoint ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                              :: fp_of addr (gz_owned dblocks iblocks g))) in Dj.
        destruct Dj as [Dj _]. rewrite Forall_forall in Dj. pose proof (Dj _ Hpo) as Dj'. cbn [fst snd] in Dj'. clear - Dj'; lia. }
      assert (INP : In (addr po, zlen (b_data (g_out g))) (rt_live RT Σ1)).
      { rewrite LV1. rewrite Forall_forall in Hlive.
        exact (Hlive (po, zlen (b_data (g_out g))) (or_intror (in_owned_out dblocks iblocks g po (proj1 Hol) Eout))). }
      assert (Hxn : 0 <= x_next (g_x g) < zlen (b_data (g_out g))) by (clear - Hhv Hlo_out Hh Ok1 Ok2; lia).
      destruct (pr_u8arr_splitA m3 outp (gz_bytes (b_data (g_out g))) (x_next (g_x g)) Hob
                  ltac:(unfold gz_bytes; rewrite length_map; unfold zlen in Hxn; lia)) as [_ Hrest].
      rewrite (pg_skipn_cons (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) ltac:(unfold zlen in Hxn; lia)) in Hrest.
      destruct (pr_u8arr_splitA m3 (outp + x_next (g_x g)) _ 1 Hrest ltac:(cbn [length]; lia)) as [Hc _].
      change (Z.to_nat 1) with 1%nat in Hc. cbn [firstn] in Hc.
      pose proof (pg_cb1A _ _ _ Hc) as Hb1. rewrite <- Enxt in Hb1.
      pose proof (Hroom g eq_refl) as Hroom'. unfold POS_MAX in Hroom'.
      assert (Hpos1 : x_pos (g_x g) + 1 <= POS_MAX).
      { unfold POS_MAX. destruct (g_seek g =? 0); lia. }
      assert (Hc8 : 0 <= lget (b_data (g_out g)) (x_next (g_x g)) < 256)
        by exact (pg_nth_byte (b_data (g_out g)) (Z.to_nat (x_next (g_x g))) Hob8).
      rewrite Hm in Hhd0.
      assert (Herr3 : (g_err g = 0 \/ g_err g = -5) \/ (g_err g <> 0 /\ g_err g <> -5))
        by (destruct (Z.eq_dec (g_err g) 0) as [e0|e0]; [left; left; exact e0|]; destruct (Z.eq_dec (g_err g) (-5)) as [e5|e5]; [left; right; exact e5| right; split; assumption]).
      assert (LOW1 : rt_sp0 RT Σ1 - STACK_WIN <= lo) by (rewrite SP1; exact LOW).
      eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc mo0 _ _ c3 Hms HA3).
      { intros ms <-. eapply (GetcU.gzgetc2_wfast3 RT AF) with (nxt := nxt) (P := addr po) (N := zlen (b_data (g_out g))).
        - exact HAp0.
        - exact HA8.
        - first [ (clear - HAe HAp0; ul) | ul ].
        - exact PCS.
        - exact ART3.
        - exact LOW1.
        - exact INA.
        - exact INP.
        - first [ (clear - Enxt Eoutp Hxn; lia) | lia ].
        - exact Hhd0.
        - exact Herr3.
        - first [ (clear - Ok18; lia) | lia ].
        - first [ (clear - Ok1 Hh; lia) | lia ].
        - exact Hb1.
        - first [ (clear - Dpo Hxn Enxt Eoutp; unfold GZ_STATE_SIZE in *; lia) | (unfold GZ_STATE_SIZE in *; lia) ].
        - first [ (clear - Ok3 Hpos1; unfold POS_MAX in *; lia) | (unfold POS_MAX in *; lia) ].
        - exact MI3. }
      intros c4 HA4x.
      destruct (ASTA_unpack RT Σ1 _ _ c4 HA4x) as (ms4 & (a1x & a2x & m4 & -> & GH4 & MU4 & WM4 & MI4) & HA4). clear HA4x.
      pose proof (Hheap _ _ _ _ _ _ _ Henv0) as HHB. inversion HHB as [|? ? HAlo _]. cbn [snd] in HAlo.
      unfold GZ_STATE_SIZE in HAlo.
      assert (ART4 : ART RT Σ1 m4).
      { apply (ART_of_munch RT AF Σ1 m3 m4 _ lo ART3 LOW1 MU4 WM4).
        apply wclient_cons; [| apply wclient_nil]. intros y0 Hy0. right; right; left. exists (addr (g_self g)), 248.
        split; [exact INA| lia]. }
      assert (Hgf4 : gzh s m4 (addr (g_self g)) (Some (pr_upd g 1))).
      { apply gc_hd_to with (seek := g_seek g) (a := 0) in GH4; [| symmetry; exact Hagain | exact L16].
        rewrite <- Hm in GH4.
        exact (pr_rel_hdA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks zrd_frame zri_frame
                 s m3 m4 g (pr_upd g 1) (addr (g_self g)) nxt (nxt + 1) inp outp start skip ni no ti to how eof past past
                 rst ao pad0 pad1 p1 p2 eq_refl (pr_upd_ok g 1 Hgok Her Hm ltac:(lia) Hpos1) Hnz Hhi Eain Hzs Hfields
                 Hmem Hz Hdisj Hrng MU4 WM4 GH4
                 (pr_upd_fields addr g 1 inp outp nxt start skip ni no how eof past rst ao Hfields Hm ltac:(lia))
                 Eain eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
      assert (STK4u : stk asegs m4 lo usp).
      { eapply stk_transport_disjoint; [exact STK3u| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      assert (AGR4 : forall a : word, aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       aclient (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (bv_unsigned a) ->
                       outside (fp_of addr (owned (Some g))) (bv_unsigned a) -> m4 a = m a).
      { intros a Hac _ Ho. cbn [outside fp_of map owned gz_allocs fst snd] in Ho. destruct Ho as [Ho _].
        rewrite (MU4 a ltac:(cbn [outside]; split; [unfold GZ_STATE_SIZE in Ho; clear - Ho; lia| exact I])). exact (AG03 a Hac). }
      destruct (HlawA Σ Σ c s m (owned (Some g)) sp tp lo s m m4 (owned (Some g)) sp Henv HART (Z.le_refl _) Henv HART
                  AGR4 (wmono_trans asegs _ _ _ WM3 WM4) MI4 STK4u) as [Henv4 Hfr4].
      assert (Henv4' : env_A addr env cl_live cl_frames RT Σ1 c s m4 (owned (Some (pr_upd g 1))) sp tp lo).
      { split; [exact Henv4| split; [exact Htp| split; [rewrite LV1; exact Hlive| exact CL1]]]. }
      assert (INF : In (fA, 0%nat) (rt_frames RT Σ1)) by (rewrite FRS1; left; reflexivity).
      pose proof (af_frames_range RT AF Σ1 m3 fA 0 ART3 INF) as (_ & _ & _ & FRA). change (fs_size 0) with 64 in FRA.
      pose proof (af_fshadow_apart RT AF Σ1 m3 fA 0 ART3 INF) as (FSA & _). change (fs_size 0) with 64 in FSA.
      rewrite (shad_add fA 64) in FSA by lia. change (64 / 8) with 8 in FSA.
      assert (E3 : fA ≫ 3 = fA / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
      unfold shad, SHB in FSA. rewrite <- E3 in FSA.
      pose proof (FRA _ _ INA) as DA1. pose proof (FSA _ _ INA) as DA2.
      assert (HD4 : rw_cells asegs m4 fA [CB 8 (cells_bytes [C8 (wz 0x41b58ab3)])]).
      { eapply (rw_cells_transport asegs _ m3 m4); [exact HD3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA1; lia. }
      assert (SH4 : rw_cells asegs m4 (fA ≫ 3 + 2147450880) [CB 8 (cells_bytes ggc_sh)]).
      { eapply (rw_cells_transport asegs _ m3 m4); [exact SH3'| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        clear - DA2; lia. }
      assert (SAV4 : rw_cells asegs m4 (usp + -72) [C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply (rw_cells_transport asegs _ m3 m4); [exact GSAV3| exact MU4| exact WM4|]. cbn [cells_size csize Nat.add disjoint_from].
        lia. }
      assert (STK4' : stk asegs m4 lo (usp + -72)).
      { eapply stk_transport_disjoint; [exact STK3'| exact MU4| exact WM4|]. cbn [disjoint_from]. lia. }
      eapply (ggc_finish2 B RA1 D E E2 RA2 STR (cr_of fn) (lv_of fn) (Some g) (addr (g_self g))
                (Some (pr_upd g 1), lget (b_data (g_out g)) (x_next (g_x g))) s s c Σ Σ1
                PMc mo0 m m4 sp1 fA lo) with (v := wz (bv_unsigned (Z_to_bv 8 (lget (b_data (g_out g)) (x_next (g_x g)))))) .
      * exact PCS.
      * exact Hfd.
      * exact Hms.
      * exact Henv.
      * exact HART.
      * exact Hcall.
      * exact LOU.
      * exact FRS1.
      * exact SP1.
      * exact VS1.
      * exact CR1'.
      * exact LV1'.
      * exact (live_keep_eq _ _ _ _ LV1).
      * exact F0.
      * exact F64.
      * exact FLO.
      * exact FPL.
      * exact FRESH.
      * exact ART4.
      * exact MI4.
      * exact Henv4'.
      * exact (Lmono _ _ _ _ _ sp sp [] ERRNO_IV Hfr4 (Z.le_refl _) (fun _ _ => I)).
      * exact STK4'.
      * exact SAV4.
      * exact HD4.
      * exact SH4.
      * intros m' K' _. cbn [fst snd]. split.
        -- unfold res_api, res_file. cbn [fst snd].
           split; [split; [rewrite gzw_wz; f_equal; rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
                           apply Z.mod_small; exact Hc8|]|].
           { exact (gzf_keeps addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks Hzrd Hzri s s m4 m' _ (pr_upd g 1) Hgf4
                      (fun Ha => False_ind _ (Ha Eain)) K'). }
           split; [lia|]. split; [|exact (pf_api_read (pr_upd g 1) (pr_upd_er g 1 Her Hm ltac:(lia)) Hm)].
           split; [intros Eg; discriminate Eg|]. intros ga gb Eg1 Eg2. injection Eg1 as <-. injection Eg2 as <-.
           split; [reflexivity|]. split; [reflexivity|]. unfold gz_used.
           cbn [pr_upd set_xnext set_pos set_have set_x g_x g_seek g_skip x_pos x_have x_next]. destruct (g_seek g =? 0); lia.
        -- split; [exact (pr_rd_same rd_eof g (pr_upd g 1) s Hrok eq_refl eq_refl)| gc_pot].
      * exact Hfc.
      * exact HA4.
Qed.

(** gzgetc (0xa1dd8) and gzgetc_ (0xa20d0): the instance's pc table, stack budgets and fake-stack resources. *)
Hypothesis Hpc0 : pc_of FGzgetc = 0xa32d0.
Hypothesis Hpc1 : pc_of FGzgetc_ = 0xa3648.
(* gzgetc and gzgetc_ first clear a stall, `if (state->again) gz_error(state, Z_OK,
   NULL)`, and then read, so they call gz_error as well as gz_read.  Its
   pc is PGzclose_wA's; it runs inside the same frame as gz_read; on the path that calls both, the costs add: its
   fake frames under gzgetc's own (one more), its credit and live chunks beside gz_read's (as PGzungetcOkA /
   PGzgetsOkA write it), with gz_error's own contract (HERR, PGzclose_wA's line). *)
Hypothesis Hpce : pc_of FGz_error = 0x889f8.
Hypothesis Hstk0 : 112 + RT_STACK <= stack_of FGzgetc /\ 112 + stack_of FGz_read <= stack_of FGzgetc
                   /\ 112 + stack_of FGz_error <= stack_of FGzgetc.
Hypothesis Hstk1 : 112 + RT_STACK <= stack_of FGzgetc_ /\ 112 + stack_of FGz_read <= stack_of FGzgetc_
                   /\ 112 + stack_of FGz_error <= stack_of FGzgetc_.
Hypothesis Hres0 : (fk_of FGz_read + 1 <= fk_of FGzgetc)%nat /\ (fk_of FGz_error + 1 <= fk_of FGzgetc)%nat
                   /\ 0 <= cr_of FGz_error /\ cr_of FGz_read + cr_of FGz_error + 1 <= cr_of FGzgetc
                   /\ (lv_of FGz_read + lv_of FGz_error <= lv_of FGzgetc)%nat.
Hypothesis Hres1 : (fk_of FGz_read + 1 <= fk_of FGzgetc_)%nat /\ (fk_of FGz_error + 1 <= fk_of FGzgetc_)%nat
                   /\ 0 <= cr_of FGz_error /\ cr_of FGz_read + cr_of FGz_error + 1 <= cr_of FGzgetc_
                   /\ (lv_of FGz_read + lv_of FGz_error <= lv_of FGzgetc_)%nat.
Hypothesis HERR : gz_error_stmtA gops pc_of stack_of addr env frame cl_live cl_frames RT nstep fk_of cr_of lv_of.

Theorem gzgetc_okA : gzgetc_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
                       rd_eof RT nstep fk_of cr_of lv_of.
Proof using Hres0 Hstk0 Hpc0 AFW READ0 zri_frame zrd_frame Hheap Halign HlawA Hcr0 Hnobs SM0 AF Hzri Hzrd Hlaws client Hs0 Hpcr gbind_mbind gret_mret Hpce HERR law_errno_cellA.
  apply (gzgetc_genA FGzgetc 0xa32d0 0xa3330 0xa33c8 0xa350c 0xa3548 0xa34ec 0x1af66);
    [repeat split | exact Hpc0 | exact (proj1 Hstk0) | exact (proj1 (proj2 Hstk0)) | exact (proj1 Hres0)
    | destruct Hres0 as (_ & _ & Ce & Cs & _); clear - Ce Cs; lia | destruct Hres0 as (_ & _ & _ & _ & Lv); clear - Lv; lia].
Qed.

Theorem gzgetc__okA : gzgetc__stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame cl_live cl_frames
                        rd_eof RT nstep fk_of cr_of lv_of.
Proof using Hres1 Hstk1 Hpc1 AFW READ0 zri_frame zrd_frame Hheap Halign HlawA Hcr0 Hnobs SM0 AF Hzri Hzrd Hlaws client Hs0 Hpcr gbind_mbind gret_mret Hpce HERR law_errno_cellA.
  apply (gzgetc2_genA FGzgetc_ 0xa3648 0xa36a8 0xa3740 0xa3884 0xa38c0 0xa3864 0x166e2);
    [repeat split | exact Hpc1 | exact (proj1 Hstk1) | exact (proj1 (proj2 Hstk1)) | exact (proj1 Hres1)
    | destruct Hres1 as (_ & _ & Ce & Cs & _); clear - Ce Cs; lia | destruct Hres1 as (_ & _ & _ & _ & Lv); clear - Lv; lia].
Qed.

End Main.
