(* r2 (pc-inflate           ,           s3): rtb_sd_case6fw: the plan S may also sit on the ASan fake arm below lo, as in A's UA_rt_sd_kit r2 (B's image top         ) *)
(** * ZL2W.UB_rt_sd_c6w — the c6 case with the format byte AND the window byte fixed (          , speed-up of c6f0 / c6f2: one file per window residue) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA2 UB_rt_settings_decode UB_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_rt_settings_decode UB_rt_cur UU_rt_cur U_run_init UB_rt_piece
  UU_rt_piece UA_rt_piece.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6d.

Definition rtb_sd_case6fw (fk D wk : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = 6)%nat -> (forall b, nth_error bs 2 = Some b -> bv_unsigned b mod 3 = fk) ->
    (forall b, nth_error bs 3 = Some b -> bv_unsigned b mod D = wk) ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 < S -> S mod 4 = 0 -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 < p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UB_rt_cur.rtb_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 -> acc psegs m rtb_strategy_table 20 ->
    bv_unsigned sp <= C ->
    (bv_unsigned sp <= S \/ (S + 28 <= lo /\ (S + 28 <= 65536 \/ 6287360 <= S)
                             /\ (S + 28 <= shad 0 \/ (shad 140737488355328 <= S /\ C + 16 <= 140737488355328
                                                     /\ p + 6 <= 140737488355328)))) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad rtb_strategy_table + 4 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 80, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rtb_settings_decode_entry) fc None m (seg_rom psegs)).

(** the window premise is discharged by the residue of the window byte, so the join needs nothing new *)
Lemma c6f_of_w (fk D : Z) : 0 < D -> (forall wk, 0 <= wk < D -> rtb_sd_case6fw fk D wk) ->
  rtb_sd_case6f fk.
Proof.
  intros HD HW. unfold rtb_sd_case6f.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk HF.
  assert (HB : exists b3, nth_error bs 3 = Some b3)
    by (destruct bs as [|? [|? [|? [|b3 ?]]]]; cbn [length] in Hk; try lia; exists b3; reflexivity).
  destruct HB as [b3 HB].
  pose proof (Z.mod_pos_bound (bv_unsigned b3) D HD) as RB.
  refine (HW (bv_unsigned b3 mod D) RB ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo C S p n bs junk Hk HF _).
  intros b Hb. rewrite HB in Hb. injection Hb as <-. reflexivity.
Qed.
