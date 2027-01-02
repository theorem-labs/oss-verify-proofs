(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* ZL2W/UA_rt_df0wA.v (g-residue,           ; RtM2FileA): UA_rt_entry_plan's segment Df0 with the frame premise
   weakened to the frame's first word.  lfa_df0_stmt takes the frame's 1568 bytes as cells ([C8 xh; CB 1560 jf])
   only to carry them to its post; the walk writes the first word and the plan's shadow and reads the locals at
   S1 + 56.  On the fake-stack arm the frame's tail is the runtime's and no call keeps it, so RtM2FileA cannot give
   the strong premise at the dispatch; it gives this one.  The proof is lfa_df0_proof's, with the frame's tail
   dropped.
               (               group A10a,           ): PORTED to the v6 walk (UA_rt_entry_plan         ).  The
   statement is the v6 lfa_df0_stmt with [C8 xh] for the frame (premise and post): the v6 code reads F2 from s4
   and the locals at S1 + 56 (ro_cells), so the old lfa_top_end / pad / save-frame premises are gone, as in
   lfa_df0_stmt.  Proof: lfa_df0_proof's. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 Asan.ZL2W.UA_run_end Asan.ZL2W.UA_rt_piece AsanOnly.ZL2W.UA_rt_entry_plan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageA.rta_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Local Ltac fix_lit_store :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?v)) _) =>
      change (Z_to_le_bytes 8 v) with (le8 (wz v)); mem_after_store
  end.
Local Ltac fix_b248 :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 ?v)) _) =>
      first [ rewrite lfa_le1_m8 | idtac "CHG_FAIL" ]; first [ mem_after_store | idtac "MAS_FAIL"; fail 1 ]
  end.
Local Ltac solve_load ::=
  first [ solve_load_sh1 psegs | solve_load_shzR psegs | solve_load_shzL psegs | solve_load_base | solve_load_image ].

(** Segment Df0w: as Df0, the frame premise its first word only *)
Definition lfa_df0w_stmt : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s7 s8 s9 t3 t4 t5 t6 : word)
         (x64 xh : word) (jz : list byte)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo S1 FR P F2 FM : Z),
    lfa_geo S1 FR ->
    stk psegs m lo (bv_unsigned sp) ->
    lo <= bv_unsigned sp ->
    (F2 <> 0 -> bv_unsigned sp = S1) ->
    (F2 = 0 -> bv_unsigned sp = FR) ->
    0 <= F2 < 2 ^ 64 ->
    ro_cells psegs m (S1 + 56) [C8 (wz (FR + 1072)); C8 x64; C8 (wz P); C8 (wz 0)] ->
    rw_cells psegs m FR [C8 xh] ->
    rw_cells psegs m (shad FR + 134) [CB 54 jz] ->
    ro_cells psegs m (FR + 1072 + 28) [C4 (wz FM)] ->
    1 <= FM < 2 ^ 31 ->
    0 <= P < 2 ^ 64 ->
    lfa_apart [(shad FR + 134, 54)] [(FR, 8)] ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (m' : mem),
                 ((F2 <> 0 /\ ms' = MS (mkR (wz (lfa_ret_ff)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (F2)) (wz 1568) a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F2) (wz SHB) (wz (FR + 32)) (wz 0) s8 (wz (P)) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_fsfree) fc None m' (seg_rom psegs))
                  \/ (F2 = 0 /\ ms' = MS (mkR (wz (lfa_ret_ms)) sp gp tp t0 t1 t2 s0 (wz (S1)) (wz (shad FR)) (wz 196) a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F2) (wz SHB) (wz (FR + 32)) (wz 0) s8 (wz (P)) (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
                          F (wz lfa_memset) fc None m' (seg_rom psegs)))
                 /\ rw_cells psegs m' FR [C8 (wz 0x45e0360e)]
                 /\ rw_cells psegs m' (shad FR + 134) [CB 54 (repeat (lfa_b 248) 54)]
                 /\ stk psegs m' lo (bv_unsigned sp)
                 /\ munch [(FR, FR + 8); (shad FR + 134, shad FR + 188)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (S1)) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (shad FR)) (wz F2) (wz SHB) (wz (FR + 32)) s7 s8 s9 (wz (FR + 448)) (wz FR) t3 t4 t5 t6)
          F (wz lfa_dispatch) fc None m (seg_rom psegs)).


Theorem lfa_df0w_proof : lfa_df0w_stmt.
Proof.
  unfold lfa_df0w_stmt, lfa_dispatch, lfa_ret_ff, lfa_ret_ms, lfa_fsfree, lfa_memset. intros until FM.
  intros GEO ST LO HF1 HF0 RF2 CUR FRH ZS CFM RFM RP AP MI.
  destruct GEO as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
  pose proof (G7 (shad FR, 196) (FR, 1568) (or_introl eq_refl) (or_introl eq_refl)) as D1.
  pose proof (G7 (shad FR, 196) (S1, 88) (or_introl eq_refl) (or_intror (or_introl eq_refl))) as D2.
  cbn [fst snd] in D1, D2.
  replace (FR + 1072 + 28) with (FR + 1100) in CFM by lia.
  destruct (lfa_cb_to_c1 _ _ _ _ _ ZS) as [LZ ZS1]; clear ZS.
  do 54 (destruct jz as [|? jz]; [cbn in LZ; discriminate|]).
  destruct jz; [|cbn in LZ; lia]. clear LZ. cbn [map] in ZS1.
  pose proof (munch_refl [(FR, FR + 8); (shad FR + 134, shad FR + 188)]%Z m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  assert (HF : True -> rw_cells psegs m FR [C8 xh]) by (intros; exact FRH). clear FRH.
  zstep. zstep. rewrite ?U_run_init.ri_sx32_small by lia.
  zstep. zstep. zstep. if_cases KA; zify_cond KA; [exfalso; lia|].
  zstep. if_cases KB; zify_cond KB; [|exfalso; lia].
  pose proof (HF I) as FRH; clear HF.
  zstep.
  zstep; fix_b248.
  do 53 (zstep; try fix_b248).
  zstep. zstep.
  zstep; try fix_lit_store; try mem_after_store.
  zstep. if_cases KC; zify_cond KC.
  - (* F2 = 0: the shadow clear *)
    zstep. zstep. zstep.
    apply evt_done. eexists. split; [right; split; [lia|reflexivity]|].
    split; [exact FRH|].
    split; [apply (lfa_c1_to_cb psegs _ _ (repeat (lfa_b 248) 54)); exact ZS1|].
    split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
  - zstep. zstep. zstep.
    apply evt_done. eexists. split; [left; split; [lia|reflexivity]|].
    split; [exact FRH|].
    split; [apply (lfa_c1_to_cb psegs _ _ (repeat (lfa_b 248) 54)); exact ZS1|].
    split; [exact ST|]. split; [exact MU|]. split; [exact WM|exact MI].
Qed.
