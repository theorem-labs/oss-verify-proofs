(** * ZL2W.UB_rt_sd_sx — the both-image settings_decode cases split by placement of the plan S (pc-inflate           ,           s3).  NEW.
      The kit's rtb_sd_case (and the c6 copies rtb_sd_case6f / rtb_sd_case6fw) now let the plan S sit on the ASan
      fake arm below lo, as A's UA_rt_sd_kit r2 does; a case then walks once per placement, so each walk leaf is
      split into one file per placement (UB_rt_sd_<leaf>_p<j>), as           's UA_rt_sd_sx does for A.  Here: the
      placements, the split of the widened premise, the case statements with the placement fixed by a hidden
      premise, and the three lemmas that join the placements. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitA2 UB_rt_settings_decode UB_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require U_rt_settings_decode UB_rt_cur UU_rt_cur U_run_init UB_rt_piece
  UU_rt_piece UA_rt_piece.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import UB_rt_sd_c6d UB_rt_sd_c6w.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** a wrapper lia does not look into: the fixed placement stays out of the walk's arithmetic until the
    placement split reads it *)
Definition sd_hide (P : Prop) : Prop := P.

(** the four placements the widened premise leaves (shad 0 = 2147450880, shad UTOP = 17594333495296, UTOP =
    140737488355328, B's image [       ,         )): at or above sp; below lo under the image; below lo between the
    image and the shadow; below lo above the shadow *)
Definition sps_sel (j : nat) (sp lo S C p : Z) : Prop :=
  match j with
  | O => sp <= S
  | 1%nat => S + 28 <= lo /\ S + 28 <= 65536 /\ S + 28 <= 2147450880
  | 2%nat => S + 28 <= lo /\ 6287360 <= S /\ S + 28 <= 2147450880
  | _ => S + 28 <= lo /\ 6287360 <= S /\ 17594333495296 <= S /\ C + 16 <= 140737488355328
         /\ p + 6 <= 140737488355328
  end.

Lemma sps_split : forall sp lo S C p,
  (sp <= S \/ (S + 28 <= lo /\ (S + 28 <= 65536 \/ 6287360 <= S)
               /\ (S + 28 <= shad 0 \/ (shad 140737488355328 <= S /\ C + 16 <= 140737488355328
                                       /\ p + 6 <= 140737488355328)))) ->
  exists j, (j <= 3)%nat /\ sd_hide (sps_sel j sp lo S C p).
Proof.
  intros sp lo S C p SPS. unfold sd_hide.
  change (shad 0) with 2147450880 in SPS. change (shad 140737488355328) with 17594333495296 in SPS.
  destruct SPS as [SPS|(SPL & [SPI|SPI] & [SPH|(SPH & SPCU & SPPU)])].
  - exists O. split; [lia|]. exact SPS.
  - exists 1%nat. split; [lia|]. cbn [sps_sel]. lia.
  - exfalso. lia.
  - exists 2%nat. split; [lia|]. cbn [sps_sel]. lia.
  - exists 3%nat. split; [lia|]. cbn [sps_sel]. lia.
Qed.

Definition rtb_sd_caseP (k : nat) (j : nat) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = k)%nat -> sd_hide (sps_sel j (bv_unsigned sp) lo S C p) ->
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

Definition rtb_sd_case6fP (fk : Z) (j : nat) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = 6)%nat -> sd_hide (sps_sel j (bv_unsigned sp) lo S C p) -> (forall b, nth_error bs 2 = Some b -> bv_unsigned b mod 3 = fk) ->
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

Definition rtb_sd_case6fwP (fk D wk : Z) (j : nat) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = 6)%nat -> sd_hide (sps_sel j (bv_unsigned sp) lo S C p) -> (forall b, nth_error bs 2 = Some b -> bv_unsigned b mod 3 = fk) ->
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

Lemma caseP_to_case : forall k, (forall j, (j <= 3)%nat -> rtb_sd_caseP k j) -> rtb_sd_case k.
Proof.
  intros k H. unfold rtb_sd_case. intros until junk.
  intros Hk ST LO LOG E0 E1 C0 CA CH S0 SA SH CUR DAT LEN SET Hp Hp2 Hn G ZS AP AS AT SPC SPS.
  destruct (sps_split (bv_unsigned sp) lo S C p SPS) as (j & Hj & HS).
  pose proof (H j Hj) as Hc. unfold rtb_sd_caseP in Hc.
  eapply Hc; first [ exact HS | eassumption ].
Qed.

Lemma case6fP_to_case6f : forall fk, (forall j, (j <= 3)%nat -> rtb_sd_case6fP fk j) -> rtb_sd_case6f fk.
Proof.
  intros fk H. unfold rtb_sd_case6f. intros until junk.
  intros Hk HF ST LO LOG E0 E1 C0 CA CH S0 SA SH CUR DAT LEN SET Hp Hp2 Hn G ZS AP AS AT SPC SPS.
  destruct (sps_split (bv_unsigned sp) lo S C p SPS) as (j & Hj & HS).
  pose proof (H j Hj) as Hc. unfold rtb_sd_case6fP in Hc.
  eapply Hc; first [ exact HS | eassumption ].
Qed.

Lemma case6fwP_to_case6fw : forall fk D wk, (forall j, (j <= 3)%nat -> rtb_sd_case6fwP fk D wk j) ->
  rtb_sd_case6fw fk D wk.
Proof.
  intros fk D wk H. unfold rtb_sd_case6fw. intros until junk.
  intros Hk HF HW ST LO LOG E0 E1 C0 CA CH S0 SA SH CUR DAT LEN SET Hp Hp2 Hn G ZS AP AS AT SPC SPS.
  destruct (sps_split (bv_unsigned sp) lo S C p SPS) as (j & Hj & HS).
  pose proof (H j Hj) as Hc. unfold rtb_sd_case6fwP in Hc.
  eapply Hc; first [ exact HS | eassumption ].
Qed.
