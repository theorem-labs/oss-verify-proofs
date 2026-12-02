(** * ZL2W.UA_rt_sd_sxr — the c6 branches split once more, by the remainder of b5 (          ,           ).
      A c6 branch (placement, format, window fixed) walks once per value of b5 mod K, K = rm_k fk wk (the modulus
      iwbits_of uses), and at K = 16 one file took 972 s (UA_rt_sd_c6_p0f0w0).  Here: the case with b5 mod K in
      [lo, hi), and the lemma that puts two halves back together. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA2 UA_rt_settings_decode UA_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require U_rt_settings_decode UA_run_end UU_rt_cur U_run_init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import UA_rt_sd_sx.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the modulus of b5 in iwbits_of, at format fk and window case wk *)
Definition rm_k (fk wk : Z) : Z :=
  let window := if fk =? 0 then 8 + wk else 9 + wk in
  let w := if (fk =? 0) && (window <? 9) then 9 else window in
  let span := 16 - w in
  if fk =? 1 then span else 2 * (span + 1).

Definition rta_sd_casePFWR (k : nat) (j : nat) (fk wk lo5 hi5 : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = k)%nat -> sd_hide (sps_sel j (bv_unsigned sp) lo S C p) -> (forall b, nth_error bs 2 = Some b -> sd_hide (bv_unsigned b mod 3 = fk)) -> (forall b, nth_error bs 3 = Some b -> sd_hide (if fk =? 0 then bv_unsigned b mod 8 = wk else bv_unsigned b mod 7 = wk)) -> (forall b, nth_error bs 5 = Some b -> sd_hide (lo5 <= bv_unsigned b mod rm_k fk wk < hi5)) ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 16 -> rta_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 <= C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 <= S -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 <= p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UA_run_end.rta_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 -> acc psegs m rta_strategy_table 20 ->
    bv_unsigned sp <= C ->
    (bv_unsigned sp <= S \/ (S + 28 <= lo /\ (S + 28 <= 65536 \/ 6275072 <= S)
                             /\ (S + 28 <= shad 0
                                 \/ (shad 140737488355328 <= S /\ C + 16 <= 140737488355328
                                     /\ p + 6 <= 140737488355328)))) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad rta_strategy_table + 4 <= lo ->
    mem_inv psegs m ->
    evt psegs (fun ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
                 ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          F (ret_pc ra) fc None m' (seg_rom psegs)
                 /\ munch [(bv_unsigned sp - 16, bv_unsigned sp); (C, C + 16); (S, S + 28)] m m'
                 /\ wmono psegs m m' /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp)
                 /\ rw_cells psegs m' C [C8 (wz (p + Z.min n 6)); C8 (wz (n - Z.min n 6))]
                 /\ rw_cells psegs m' S
                      (U_rt_settings_decode.settings_cells (fst (settings_decode (map (fun b => bv_unsigned b) bs)))))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz rta_settings_decode_entry) fc None m (seg_rom psegs)).

(** two halves of b5's remainder give the branch *)
Lemma casePFWR_to_casePFW : forall k j fk wk m, (6 <= k)%nat -> 0 < rm_k fk wk ->
  rta_sd_casePFWR k j fk wk 0 m -> rta_sd_casePFWR k j fk wk m (rm_k fk wk) -> rta_sd_casePFW k j fk wk.
Proof.
  intros k j fk wk m Hk6 HK H0 H1. unfold rta_sd_casePFW. intros until junk. intros Hk HS HF HW.
  assert (HB : exists b5, nth_error bs 5 = Some b5).
  { destruct bs as [|? [|? [|? [|? [|? [|b5 ?]]]]]]; cbn [length] in Hk; try lia. exists b5. reflexivity. }
  destruct HB as [b5 HB].
  pose proof (Z.mod_pos_bound (bv_unsigned b5) (rm_k fk wk) HK) as MB.
  destruct (Z_lt_ge_dec (bv_unsigned b5 mod rm_k fk wk) m) as [L|L].
  - unfold rta_sd_casePFWR in H0.
    eapply H0; [ exact Hk | exact HS | exact HF | exact HW
               | intros b Hb; rewrite HB in Hb; injection Hb as <-; unfold sd_hide; lia | .. ]; eassumption.
  - unfold rta_sd_casePFWR in H1.
    eapply H1; [ exact Hk | exact HS | exact HF | exact HW
               | intros b Hb; rewrite HB in Hb; injection Hb as <-; unfold sd_hide; lia | .. ]; eassumption.
Qed.
