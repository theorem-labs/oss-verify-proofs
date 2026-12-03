(** * ZL2W.UA_rt_sd_sx — the ASan settings_decode cases split by branch (          ,           ,           s1).
      A case walks once per placement of the plan S (the four branches of rta_sd_case's placement premise that
      survive), per format (b2 mod 3) and per window case (b3 mod 8 at format 0, b3 mod 7 otherwise), and the
      one-file cases ran 3-4x over the 900 s cap (c4 2,452 s, c5 3,858 s, c6 over 7,200 s per format).  Here: the
      case with the branch fixed by hidden premises, and the three lemmas that put the branches back together.
      The case files UA_rt_sd_c<k>_p<j>[f<fk>[w<wk>]] each walk one branch; UA_rt_sd_c<k> keeps sda_c<k>. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Arr Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require Import RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA2 UA_rt_settings_decode UA_rt_sd_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require U_rt_settings_decode UA_run_end UU_rt_cur U_run_init.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** a wrapper lia does not look into: a fixed branch's fact stays out of the walk's arithmetic until a case
    split reads it *)
Definition sd_hide (P : Prop) : Prop := P.

(** the four placements of the plan S that rta_sd_case's premise leaves (shad 0 = 2147450880, shad UTOP =
    17594333495296, UTOP = 140737488355328): at or above sp; below lo in the low image gap; below lo between the
    image and the shadow; below lo above the shadow *)
Definition sps_sel (j : nat) (sp lo S C p : Z) : Prop :=
  match j with
  | O => sp <= S
  | 1%nat => S + 28 <= lo /\ S + 28 <= 65536 /\ S + 28 <= 2147450880
  | 2%nat => S + 28 <= lo /\ 6275072 <= S /\ S + 28 <= 2147450880
  | _ => S + 28 <= lo /\ 6275072 <= S /\ 17594333495296 <= S /\ C + 16 <= 140737488355328
         /\ p + 6 <= 140737488355328
  end.

Definition rta_sd_caseP (k : nat) (j : nat) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = k)%nat -> sd_hide (sps_sel j (bv_unsigned sp) lo S C p) ->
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

Definition rta_sd_casePF (k : nat) (j : nat) (fk : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = k)%nat -> sd_hide (sps_sel j (bv_unsigned sp) lo S C p) -> (forall b, nth_error bs 2 = Some b -> sd_hide (bv_unsigned b mod 3 = fk)) ->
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

Definition rta_sd_casePFW (k : nat) (j : nat) (fk wk : Z) : Prop :=
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (length bs = k)%nat -> sd_hide (sps_sel j (bv_unsigned sp) lo S C p) -> (forall b, nth_error bs 2 = Some b -> sd_hide (bv_unsigned b mod 3 = fk)) -> (forall b, nth_error bs 3 = Some b -> sd_hide (if fk =? 0 then bv_unsigned b mod 8 = wk else bv_unsigned b mod 7 = wk)) ->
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

(** the placement premise picks one of the four branches *)
Lemma caseP_to_case : forall k, (forall j, (j <= 3)%nat -> rta_sd_caseP k j) -> rta_sd_case k.
Proof.
  intros k H. unfold rta_sd_case. intros until junk.
  intros Hk ST LO LOG E0 E1 C0 CA CH S0 SH CUR DAT LEN SET Hp Hp2 Hn G ZS AP AS AT SPC SPS.
  change (shad 0) with 2147450880 in SPS. change (shad 140737488355328) with 17594333495296 in SPS.
  assert (SEL : exists j, (j <= 3)%nat /\ sps_sel j (bv_unsigned sp) lo S C p).
  { destruct SPS as [SPS|(SPL & [SPI|SPI] & [SPH|(SPH & SPCU & SPPU)])].
    - exists O. split; [lia|]. exact SPS.
    - exists 1%nat. split; [lia|]. cbn. lia.
    - exfalso. lia.
    - exists 2%nat. split; [lia|]. cbn. lia.
    - exists 3%nat. split; [lia|]. cbn. lia. }
  destruct SEL as (j & Hj & HS).
  pose proof (H j Hj) as Hc. unfold rta_sd_caseP in Hc.
  eapply Hc; first [ exact HS | eassumption ].
Qed.

(** the format byte b2 mod 3 is one of 0, 1, 2 *)
Lemma casePF_to_caseP : forall k j, (3 <= k)%nat -> (forall fk, 0 <= fk < 3 -> rta_sd_casePF k j fk) ->
  rta_sd_caseP k j.
Proof.
  intros k j Hk3 H. unfold rta_sd_caseP. intros until junk. intros Hk HS.
  assert (HB : exists b2, nth_error bs 2 = Some b2).
  { destruct bs as [|? [|? [|b2 ?]]]; cbn [length] in Hk; try lia. exists b2. reflexivity. }
  destruct HB as [b2 HB].
  pose proof (H (bv_unsigned b2 mod 3) ltac:(apply Z.mod_pos_bound; lia)) as Hc. unfold rta_sd_casePF in Hc.
  eapply Hc; [ exact Hk | exact HS | intros b Hb; rewrite HB in Hb; injection Hb as <-; reflexivity | .. ];
    eassumption.
Qed.

(** the window byte b3 mod 8 (format 0) or mod 7 (formats 1, 2) is one of its residues *)
Lemma casePFW_to_casePF : forall k j fk, (4 <= k)%nat ->
  (forall wk, 0 <= wk < (if fk =? 0 then 8 else 7) -> rta_sd_casePFW k j fk wk) -> rta_sd_casePF k j fk.
Proof.
  intros k j fk Hk4 H. unfold rta_sd_casePF. intros until junk. intros Hk HS HF.
  assert (HB : exists b3, nth_error bs 3 = Some b3).
  { destruct bs as [|? [|? [|? [|b3 ?]]]]; cbn [length] in Hk; try lia. exists b3. reflexivity. }
  destruct HB as [b3 HB].
  pose proof (H (if fk =? 0 then bv_unsigned b3 mod 8 else bv_unsigned b3 mod 7)
                ltac:(destruct (fk =? 0); apply Z.mod_pos_bound; lia)) as Hc.
  unfold rta_sd_casePFW in Hc.
  eapply Hc; [ exact Hk | exact HS | exact HF
             | intros b Hb; rewrite HB in Hb; injection Hb as <-; unfold sd_hide; destruct (fk =? 0); reflexivity
             | .. ]; eassumption.
Qed.
