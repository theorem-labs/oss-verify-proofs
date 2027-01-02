(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; comments are brought up to date. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Arr asan_agrees_alloc_forced_only.Lib.Bytes asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.RegsEquiv
  asan_agrees_alloc_forced_only.Lib.Image.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.StrFun
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Str_tac
  asan_agrees_alloc_forced_only.P.InitMem asan_agrees_alloc_forced_only.P.Startup_glue.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import F_memset F_memcpy Startup_B Startup_A Startup_C Exit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Export asan_agrees_alloc_forced_only.P.Rnd.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.World Require Import Tgt_example_dict_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.StoreFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Import ListNotations.
Open Scope bv_scope.
Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac clear_big := repeat match goal with
  | H : rw_cells _ _ _ _ |- _ => clear H
  | H : ro_cells _ _ _ _ |- _ => clear H
  | H : bytes_at _ _ _ _ |- _ => clear H
  | H : u8arr _ _ _ _ |- _ => clear H
  | H : u32arr _ _ _ _ |- _ => clear H
  | H : u64arr _ _ _ _ |- _ => clear H
  | H : u8ro _ _ _ _ |- _ => clear H
  | H : stk _ _ _ _ |- _ => clear H
  | H : munch _ _ _ |- _ => clear H
  | H : wmono _ _ _ |- _ => clear H
  | H : mem_inv _ _ |- _ => clear H
  end.
Local Ltac tslia ::= first [ exact I | clear_big; first [ tlia | split; [ tlia | exact I ] ] ].

Notation usegs := Image.usegs.

Section AtMain.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid : word).

  Context {RN__ : RunRnd}.
  Notation usp0 := (bv_unsigned sp0).

  Definition crt_written : list (Z * Z) :=
    [(0x2da40, 0x2da41); (0x3dae0, 0x5dbb8); (0x3dae8, 0x5dbb8); (0x5dbc0, 0x5dbf0); (0x5de18, 0x5de20); (0x5de28, 0x5dea8)]%Z.

  Definition img_at : list byte :=
    build_stack_bytes run_la Tgt_example_dict_fuzzer_ubsan.M.phdrs
      (Z_to_bv 64 (Z.of_N Tgt_example_dict_fuzzer_ubsan.M.init_pc)) sp0 (ed_top run_draw)
      argv envp run_execfn uid run_gid run_hw run_draw.

  Definition at_main : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
                      (t P0 : Z) (pg : word) (m' : word -> option byte),
    ms' = MS (mkR (Z_to_bv 64 0x23578) (Z_to_bv 64 (usp0 + -48)) (Z_to_bv 64 0x10800) (Z_to_bv 64 0x3dbb0)
                 t0 t1 t2 (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (argc argv))
                 (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                 (Z_to_bv 64 0x15b80) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             bvmap_empty (Z_to_bv 64 0x15b80) (Z_to_bv 32 0) None m' (seg_rom usegs)
    /\ mem_inv usegs m'
    /\ stk usegs m' (usp0 - 6144513) (usp0 + -48)

    /\ rw_cells usegs m' 0x3dae8 [C8 (Z_to_bv 64 0x3dae8); C8 (Z_to_bv 64 0x3dae8); C8 (Z_to_bv 64 0x3dae8); C8 z64; C4 (Z_to_bv 64 t)]

    /\ rw_cells usegs m' 0x3db0c [C4 z64]

    /\ rw_cells usegs m' 0x3db10 [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 0x3db60);
                                 CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 0x5de70); CB 24 (repeat (Z_to_bv 8 0) 24); C8 rr_guard;
                                 C8 (Z_to_bv 64 0x3dbc0); CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]

    /\ rw_cells usegs m' 0x5de38 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64]

    /\ rw_cells usegs m' 0x5de40 [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 z64; C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 z64;
                                 C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)]

    /\ rw_cells usegs m' 0x5dbb8 [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]

    /\ rw_cells usegs m' 0x5de20 [C8 z64]
    /\ rw_cells usegs m' 0x5de28 [C8 pg; C8 (Z_to_bv 64 P0)]
    /\ rw_cells usegs m' 0x5dea0 [C8 run_hw]
    /\ rw_cells usegs m' 0x3dae0 [C8 (Z_to_bv 64 (envp_addr sp0 argv))]
    /\ rw_cells usegs m' 0x2da38 [C4 (Z_to_bv 64 0x20000)]
    /\ rw_cells usegs m' 0x5de18 [C8 rr_guard]

    /\ rw_cells usegs m' 0x2c798 [C8 z64]
    /\ rw_cells usegs m' 0x2c7a0 [C8 (Z_to_bv 64 0x15b80); C8 (Z_to_bv 64 0x23258); C8 (Z_to_bv 64 0x239c0); C8 z64]
    /\ rw_cells usegs m' 0x2c7c0 [C8 (Z_to_bv 64 0x238f4); C8 z64]
    /\ rw_cells usegs m' 0x2c7d0 [C8 (Z_to_bv 64 0x2c780)]
    /\ rw_cells usegs m' 0x2c7d8 [C8 z64]
    /\ rw_cells usegs m' 0x2c7e8 [C8 (Z_to_bv 64 0x2c6d0)]     (* 1.4 UBSan: there is no GOT slot for _length_code; this conjunct holds the z_errmsg slot *)
    /\ rw_cells usegs m' 0x2c7f0 [C8 (Z_to_bv 64 0x3dae0); C8 (Z_to_bv 64 0x5de30); C8 (Z_to_bv 64 0x5de28)]
    /\ rw_cells usegs m' 0x2c808 [C8 (Z_to_bv 64 0x2c628); C8 (Z_to_bv 64 0x2c620)]
    /\ rw_cells usegs m' 0x2c818 [C8 (Z_to_bv 64 0x5de18)]
    /\ rw_cells usegs m' 0x2c820 [C8 (Z_to_bv 64 0x2c630); C8 (Z_to_bv 64 0x2c628)]

    /\ rw_cells usegs m' 0x2c620 [C8 (Z_to_bv 64 0x15a7c)]
    /\ rw_cells usegs m' 0x2c628 [C8 (Z_to_bv 64 0x15af0)]
    /\ rw_cells usegs m' 0x2c780 [C8 (Z_to_bv 64 0x2d858)]

    /\ rw_cells usegs m' 0x2da40 [C1 (Z_to_bv 8 1)]
    /\ rw_cells usegs m' 0x2da88 [C1 (Z_to_bv 8 0)]
    /\ rw_cells usegs m' 0x5de10 [C4 z64]

    /\ rw_cells usegs m' 0x2da30 [C8 (Z_to_bv 64 0x2d948)]
    /\ rw_cells usegs m' 0x2d940 [C8 (Z_to_bv 64 0x2d858)]
    /\ rw_cells usegs m' 0x5e258 [C8 z64]
    /\ rw_cells usegs m' 0x5e268 [C8 z64]
    /\ stdout_file m' stdout_init
    /\ stderr_file m'

    /\ bytes_at usegs m' usp0 img_at
    /\ wr_at usegs m' usp0 (Z.of_nat (length img_at))
    /\ nth_error (argv_ptrs (ed_top run_draw) argv envp run_execfn) 0 = Some (Z_to_bv 64 P0)

    /\ (forall a : word, (0x2c000 <= bv_unsigned a < 0x5f000)%Z -> outside crt_written (bv_unsigned a) -> m' a = None)
    /\ (0 < t < 4194304)%Z.
End AtMain.

Ltac img_chunk NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells usegs m A cs);
  [ apply (rw_cells_recast usegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 usegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha; lia | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Ltac img_chunk' NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  let nbs := eval vm_compute in (Z.of_nat (length bs)) in
  assert (H : rw_cells usegs m A cs);
  [ apply (rw_cells_recast usegs m A [CB (length bs) bs] cs);
    [ apply (rw_cells_image0 usegs m A bs);
      [ intros a Ha; apply NONE; change (Z.of_nat (length bs)) with nbs in Ha; cbn [outside]; lia | vm_compute; reflexivity | lia | change (Z.of_nat (length bs)) with nbs; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Section Proof.
  Variables (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation uid := (in_uid inp).
  Notation gid := (in_gid inp).
  Notation hw := (in_hwcap inp).
  Notation la := (launch_auxv inp sp0 mbase).
  Hypothesis VSP : valid_sp sp0.
  Hypothesis VARGV : valid_argv argv.
  Hypothesis VENVP : valid_envp envp.
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp0 brk0 mbase draw) inp.
  Notation ph := Tgt_example_dict_fuzzer_ubsan.M.phdrs.
  Notation pentry := (Z_to_bv 64 (Z.of_N Tgt_example_dict_fuzzer_ubsan.M.init_pc)).
  Notation usp0 := (bv_unsigned sp0).
  Notation rrn := (run_rnd_of inp sp0 mbase draw).
  Notation img := (@img_at sp0 argv envp uid rrn).

  Lemma run_geom : geom_ok (la_rseq la) sp0 (ed_top draw) argv envp execfn.
  Proof. exact (geom_of_launch Sv48 inp sp0 brk0 mbase draw LOK). Qed.

  Lemma run_launch_ok : launch_ok la sp0 (ed_top draw) argv envp execfn.
  Proof. split; [exact run_geom | exact (top_of_launch inp sp0 brk0 mbase draw LOK)]. Qed.

  Lemma img_len : Z.of_nat (length img) = (bv_unsigned (ed_top draw) - usp0)%Z.
  Proof. exact (img_length la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw run_geom). Qed.

  Lemma sp_facts : (stack_max_size <= usp0)%Z /\ (usp0 + Z.of_nat (length img) <= 2^64)%Z /\
                    (usp0 mod 16 = 0)%Z /\ (0x7fff80000000 <= usp0 <= 0x800000000000)%Z.
  Proof.
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    destruct VSP as (L & H & M). unfold sp_window_lo, sp_window_hi, stack_max_size in *. lia.
  Qed.

  Lemma wlo_facts : (usp0 - stack_max_size <= stack_window_lo (in_kernel inp) mbase draw
                     <= usp0 + 2244095 - stack_max_size)%Z.
  Proof.
    split; [exact (stack_window_lo_ge_sp inp sp0 brk0 mbase draw LOK)|].
    exact (stack_window_lo_valid inp sp0 brk0 mbase draw VLAUNCH LOK).
  Qed.

  Theorem startup_spec :
    impl usegs (at_node usegs) (enode NSetTid dec_set_tid) (epost (fun _ => @at_main sp0 argv envp uid rrn))
         (init_ms usegs Tgt_example_dict_fuzzer_ubsan.M.init_pc Tgt_example_dict_fuzzer_ubsan.M.phdrs sp0 mbase draw inp).
  Proof.
    destruct sp_facts as (SPLO & IMGHI & SP16 & SPW). destruct wlo_facts as (WLO1 & WLO2).
    pose proof img_len as IL. pose proof (top_of_launch inp sp0 brk0 mbase draw LOK) as TW.
    pose proof run_geom as GEO.
    unfold init_ms, mkR_init.
    set (m := wrap_mem inp mbase ph pentry sp0 draw).
    change (Z.of_N Tgt_example_dict_fuzzer_ubsan.M.init_pc) with 0x15a34%Z.
    unfold stack_max_size in *.
    assert (NONE : forall a : word, (bv_unsigned a < 0x5f000)%Z -> m a = None).
    { intros a Ha. apply init_none; lia. }
    pose proof (init_stk usegs inp mbase ph pentry sp0 draw (usp0 - 6144513) ltac:(lia) ltac:(lia)) as ST. fold m in ST.
    assert (IMGTOP : (usp0 + Z.of_nat (length (entry_stack_image inp mbase ph pentry sp0 draw)) <= UTOP)%Z).
    { change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img).
      unfold sp_window_hi, UTOP in *. lia. }
    pose proof (init_mem_inv' usegs inp mbase ph pentry sp0 draw 0x5f000 ltac:(lia) ltac:(lia) IMGTOP
                  ltac:(change (segs_top usegs) with 0x5f000%Z; lia)) as MI.
    fold m in MI.
    pose proof (init_stack_bytes usegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as IMG.
    fold m in IMG. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in IMG.
    pose proof (init_stack_wr usegs inp mbase ph pentry sp0 draw
                  ltac:(change (length (entry_stack_image inp mbase ph pentry sp0 draw)) with (length img); lia)) as WR.
    fold m in WR. change (entry_stack_image inp mbase ph pentry sp0 draw) with img in WR.
    destruct (img_pieces usegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO)
      as (ARGC & ARGV & ENV & AUXW & RNDB & _ & _ & _).
    rewrite (pauxv_auxv_words la pentry sp0 (ed_top draw) argv envp execfn uid gid hw) in ENV. clear AUXW.
    (* the store transport proves ENV disjoint from the start-up's stores only on the unfolded address *)
    unfold envp_addr in ENV.

    destruct VARGV as (VA1 & VA2 & VA3 & VA4 & VA5).
    assert (Harg0 : exists arg0, nth_error argv 0 = Some arg0).
    { destruct (in_argv inp) as [|a ?] eqn:EA0; [try rewrite EA0 in VA1; cbn in VA1; lia | exists a; reflexivity]. }
    destruct Harg0 as [arg0 Harg0].
    destruct (img_argv_string usegs la ph pentry sp0 (ed_top draw) argv envp execfn uid gid hw draw m IMG GEO 0 arg0 Harg0)
      as (P0 & HP0 & P0LO & P0HI & STR).
    pose proof (proj1 (Forall_forall _ _) VA4 arg0 (nth_error_In _ _ Harg0)) as NONUL0. cbn beta in NONUL0.
    assert (NONUL : Forall (fun b : byte => bv_unsigned b <> 0%Z) arg0).
    { apply Forall_forall. intros b Hb E0. apply NONUL0. replace (Z_to_bv 8 0) with b; [exact Hb|]. apply bv_eq. rewrite E0. reflexivity. }
    pose proof (envp_ptrs_nz (la_rseq la) sp0 (ed_top draw) argv envp execfn GEO) as EPS.

    (* the canary's 8 bytes: AT_RANDOM's first half, [rnd_lo] of the draw (so [rr_guard] of the run) *)
    assert (RND : bytes_at usegs m (rnd_addr (la_rseq la) sp0 argv envp) (le8 (rnd_lo (ed_random draw)))).
    { rewrite at_random_bytes_split, !Z_to_bv_bv_unsigned in RNDB. apply bytes_at_app in RNDB. exact (proj1 RNDB). }
    pose proof (head_len_ge (la_rseq la) argv envp) as HLG.
    pose proof (str_base_ge _ _ _ _ _ _ GEO) as SBG.
    assert (ASZ : (160 <= auxv_size (la_rseq la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq la); lia).
    assert (RLO : (usp0 <= rnd_addr (la_rseq la) sp0 argv envp)%Z).
    { unfold rnd_addr, argc, envc in *. lia. }

    img_chunk NONE m 0x5de28%Z [C8 z64; C8 z64] G2.
    img_chunk NONE m 0x5dea0%Z [C8 z64] HW.
    img_chunk NONE m 0x3dae0%Z [C8 z64] ENVC.
    img_chunk NONE m 0x5de20%Z [C8 z64] SI.
    img_chunk NONE m 0x5de38%Z (libc_cells (Z_to_bv 8 0) z64 z64 z64 z64) LC.
    img_chunk NONE m 0x3dae8%Z (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) TDC.
    img_chunk NONE m 0x5dbb8%Z [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64] MT.
    img_chunk NONE m 0x2da38%Z [C4 (Z_to_bv 64 0x20000)] DS.
    img_chunk NONE m 0x5de18%Z [CB 8 (repeat (Z_to_bv 8 0) 8)] GU.
    img_chunk NONE m 0x2c7f0%Z [C8 (Z_to_bv 64 0x3dae0); C8 (Z_to_bv 64 0x5de30); C8 (Z_to_bv 64 0x5de28)] GOT3.
    img_chunk NONE m 0x2c818%Z [C8 (Z_to_bv 64 0x5de18)] GG.
    img_chunk NONE m 0x2c798%Z [C8 z64] GD.
    img_chunk NONE m 0x2c7a0%Z [C8 (Z_to_bv 64 0x15b80); C8 (Z_to_bv 64 0x23258); C8 (Z_to_bv 64 0x239c0); C8 z64] GOT0.
    img_chunk NONE m 0x2c808%Z [C8 (Z_to_bv 64 0x2c628); C8 (Z_to_bv 64 0x2c620)] GIN.
    img_chunk NONE m 0x2c620%Z [C8 (Z_to_bv 64 0x15a7c)] INA.
    img_chunk NONE m 0x2da40%Z [C1 (Z_to_bv 8 0)] INI.
    unfold libc_cells in LC. unfold td_cells in TDC.
    assert (HC : argc argv = Z.of_nat (length argv)) by reflexivity.
    assert (HE : envc envp = Z.of_nat (length envp)) by reflexivity.
    assert (P0GE : (usp0 + 184 <= P0)%Z).
    { unfold argc, envc in *. lia. }
    pose proof (munch_refl [(usp0 - 6144513, usp0); (0x2da40, 0x2da41); (0x3dae0, 0x5dbb8); (0x3dae8, 0x5dbb8); (0x5dbc0, 0x5dbf0); (0x5de18, 0x5de20);
                            (0x5de28, 0x5dea8)]%Z m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    clearbody m.

    change (id (bytes_at usegs m usp0 img)) in IMG. change (id (wr_at usegs m usp0 (Z.of_nat (length img)))) in WR.
    iprefix.

    do 7 lstep.

    pose proof (bytes_at_read usegs m usp0 _ 0 4 ARGC ltac:(lia) ltac:(rewrite length_le8; lia)) as RD.
    change (firstn 4 (skipn (Z.to_nat 0) (le8 (Z_to_bv 64 (argc argv))))) with (le4 (Z_to_bv 64 (argc argv))) in RD.
    let a := cur_mem_addr in replace (wa (usp0 + 0)) with a in RD by (unfold wa; rewrite Z.add_0_r; try reflexivity; symmetry; apply Z_to_bv_bv_unsigned).
    lstep. clear RD.
    replace (Z_to_bv 64 (Z.land usp0 18446744073709551600)) with sp0.
    2:{ change 18446744073709551600%Z with (2^64 - 2^4)%Z. rewrite land_align_down by lia.
        change (2^4)%Z with 16%Z. rewrite SP16, Z.sub_0_r. symmetry. apply Z_to_bv_bv_unsigned. }
    replace (sx32 (Z_to_bv 64 (argc argv))) with (Z_to_bv 64 (argc argv)).
    2:{ unfold sx32. f_equal. unfold argc. rewrite unsigned_lit by lia. symmetry. apply swrap32_small. lia. }
    steps_to 0x234d4%Z.

    carve_frame 32%nat ST.
    do 8 lstep.

    pose proof (rd_u64s_g usegs _ (usp0 + 8) _ 0 _ (Z_to_bv 64 (usp0 + 8)) ARGV ltac:(rewrite nth_error_app1 by (rewrite argv_ptrs_length; lia); exact HP0) ltac:(unfold wa; f_equal; lia)) as RD.
    lstep. clear RD ARGV.
    do 3 lstep.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (envp_addr sp0 argv))
      by (unfold envp_addr; f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).

    clear ARGC RNDB.
    lstep. name_sp sp0 (-32)%Z.
    icallk (init_libc_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (usp0 - 6144513)%Z
              (envp_addr sp0 argv) (envp_ptrs (ed_top draw) argv envp execfn) (rnd_addr (la_rseq la) sp0 argv envp)
              (rnd_lo (ed_random draw)) uid hw P0 arg0 _ _ _ _ _ la pentry gid (Z_to_bv 64 (xfn_base (ed_top draw) argv envp execfn))).
    all: lazymatch goal with
         | |- forall _, _ => ipost usegs; unname_sp
         | |- Forall _ _ => first [exact EPS | exact NONUL]
         | |- _ => unname_sp; first [ hyp_by_addr | exact ENV | reflexivity | unfold envp_addr; lia ]
         end.
    rename PC into ST.
    unfold td_cells, rtd_cells, libc_cells, envp_addr in *.

    repeat match goal with
           | H : bytes_at _ _ _ (u64s _ ++ _) |- _ => clear H
           | H : bytes_at _ _ P0 _ |- _ => clear H
           | H : bytes_at _ _ (rnd_addr _ _ _ _) _ |- _ => clear H
           end.
    clear EPS NONUL NONUL0 VA2 VA3 VA4 P0HI RLO HLG SBG ASZ.

    steps_to 0x23530%Z. release_frame FR ST (bv_unsigned sp0). astep.

    carve_frame 48%nat ST. steps_to 0x23488%Z.

    carve_frame 32%nat ST. steps_to 0x15a7c%Z.

    carve_frame 16%nat ST. steps_to 0x15aec%Z. release_frame FR1 ST (usp0 + -80)%Z. astep.
    steps_to 0x234d0%Z. release_frame FR0 ST (usp0 + -48)%Z. astep.

    steps_to 0x15b80%Z.
    replace (Z_to_bv 64 (usp0 + 8 + Z.shiftl (argc argv) 3 + 8)) with (Z_to_bv 64 (usp0 + 8 * (argc argv + 2)))
      by (f_equal; rewrite Z.shiftl_mul_pow2 by lia; lia).

    unfold id in IMG, WR.
    lazymatch type of MU with munch ?W m ?mf =>
      apply (bytes_at_transport usegs W m mf usp0 img) in IMG; [| exact MU | cbn [disjoint_from]; lia];
      apply (wr_at_transport usegs m mf) in WR; [| exact WM] end.

    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mf _) =>
      assert (NONE' : forall a : word, (bv_unsigned a < 0x5f000)%Z ->
                outside [(usp0 - 6144513, usp0); (0x2da40, 0x2da41); (0x3dae0, 0x5dbb8); (0x3dae8, 0x5dbb8); (0x5dbc0, 0x5dbf0); (0x5de18, 0x5de20);
                         (0x5de28, 0x5dea8)]%Z (bv_unsigned a) -> mf a = None)
        by (intros a Ha Ho; rewrite (MU a Ho); apply NONE; exact Ha);
      img_chunk' NONE' mf 0x2c7c0%Z [C8 (Z_to_bv 64 0x238f4); C8 z64] GCX;
      img_chunk' NONE' mf 0x2c7d0%Z [C8 (Z_to_bv 64 0x2c780)] GSE;
      img_chunk' NONE' mf 0x2c7d8%Z [C8 z64] GFZ;
      img_chunk' NONE' mf 0x2c7e8%Z [C8 (Z_to_bv 64 0x2c6d0)] GDF;
      img_chunk' NONE' mf 0x2c820%Z [C8 (Z_to_bv 64 0x2c630); C8 (Z_to_bv 64 0x2c628)] GFI;
      img_chunk' NONE' mf 0x2c628%Z [C8 (Z_to_bv 64 0x15af0)] FIA;
      img_chunk' NONE' mf 0x2c780%Z [C8 (Z_to_bv 64 0x2d858)] SEP;
      img_chunk' NONE' mf 0x2da88%Z [C1 (Z_to_bv 8 0)] FIN;
      img_chunk' NONE' mf 0x5de10%Z [C4 z64] EXL;
      img_chunk' NONE' mf 0x2da30%Z [C8 (Z_to_bv 64 0x2d948)] SOU;
      img_chunk' NONE' mf 0x2d940%Z [C8 (Z_to_bv 64 0x2d858)] SEU;
      img_chunk' NONE' mf 0x5e258%Z [C8 z64] SIN;
      img_chunk' NONE' mf 0x5e268%Z [C8 z64] OFL;
      img_chunk' NONE' mf 0x2d948%Z (file_cells (Z_to_bv 64 5) 0 0 0 0x261b0 0x5e280 1024 1 z64 10 (repeat (Z_to_bv 8 0) 80)) SOF;
      img_chunk' NONE' mf 0x5e280%Z [CB 1024 (repeat (Z_to_bv 8 0) 1024)] SBUF;
      img_chunk' NONE' mf 0x2d858%Z (file_cells (Z_to_bv 64 5) 0 0 0 0x26018 0x5e278 0 2 z64 0xffffffff (repeat (Z_to_bv 8 0) 80)) SEF
    end.

    lazymatch goal with TD : rw_cells _ _ 0x3dae8 _ |- _ =>
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in TD; destruct TD as [TDa TD];
      apply (proj1 (rw_cells_app _ _ _ [_] _)) in TD; destruct TD as [ERR TDb] end.
    match type of ERR with rw_cells _ _ ?A _ => replace A with 0x3db0c%Z in ERR by reflexivity end.
    match type of TDb with rw_cells _ _ ?A _ => replace A with 0x3db10%Z in TDb by reflexivity end.
    lazymatch goal with L : rw_cells _ _ 0x5de38 _ |- _ =>
      rewrite envp_ptrs_length in L;
      replace (usp0 + 8 * (argc argv + 2) + 8 * (Z.of_nat (length envp) + 1))%Z with (auxv_addr sp0 argv envp) in L
        by (unfold auxv_addr; lia);
      apply (proj1 (rw_cells_app _ _ _ [_;_;_;_;_] _)) in L; destruct L as [LCa LCb] end.
    match type of LCb with rw_cells _ _ ?A _ => replace A with 0x5de40%Z in LCb by reflexivity end.
    apply evt_done. unfold at_main, envp_addr. cbn [run_draw run_hw run_la run_execfn run_gid run_rnd_of].
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [cbv delta [mkR]; reflexivity|].
    repeat match goal with |- _ /\ _ => split end.
    all: lazymatch goal with
         | |- stdout_file _ _ =>
             exists (Z_to_bv 64 5), z64, (repeat (Z_to_bv 8 0) 80), (repeat (Z_to_bv 8 0) 1024);
             cbn [so_active so_first so_lbf_nl so_buf stdout_init zlength length to_bytes map firstn];
             split; [exact SOF|]; split; [reflexivity|]; split; [exact SBUF|]; split; [reflexivity|];
             split; [apply (proj1 (Z.leb_le _ _)); vm_compute; reflexivity|]; intros _; reflexivity
         | |- stderr_file _ => exists (Z_to_bv 64 5), z64, 0%Z, 0%Z, (repeat (Z_to_bv 8 0) 80); exact SEF
         | |- nth_error _ _ = _ => exact HP0
         | |- wr_at _ _ _ _ => exact WR
         | |- forall _, _ => intros a Ha Hout; rewrite (MU a); [apply NONE; lia|];
                              unfold crt_written in Hout; cbn [outside] in Hout |- *; lia
         | |- _ => first [hyp_by_addr | lia]
         end.
  Qed.
End Proof.
