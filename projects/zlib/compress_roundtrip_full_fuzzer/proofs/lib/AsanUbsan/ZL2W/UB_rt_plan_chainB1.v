(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_chainB1 — NEW (       ,           ; the RT-both harness chain merge,           s1): the plan
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
      chain's prefix on the both image, from rt_settings_decode's call (the state segments 2b / 2a leave) through the
      mode and nd bytes (two rt_u8 calls) to the deflate steps' loop head ([dinvB] at K = 0).  UU_rt_plan_chainA's
      pc_prefixU in shape, at the both image's frame (the plan at FB + 1072, the cursor at S1 + 136, the callees at SP). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanUbsan.ZL2W.UB_rt_cur
  AsanUbsan.ZL2W.UB_rt_alloc AsanUbsan.ZL2W.UB_rt_piece AsanUbsan.ZL2W.UB_rt_entry_plan
  AsanUbsan.ZL2W.UB_rt_plan_chainB0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.UB_rt_settings_decode
  AsanUbsan.ZL2W.UB_rt_settings_decode_pf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(**           (speed, proof change only;         's cure in UU_rt_plan_chainA v6): the cursor-length facts carry
    Z.min / Z.to_nat and each one doubles lia's cases. [liaB] drops the length facts of lists the goal does not name
    first; this file's [sfp] (footprint inclusion, never about lengths) drops every Z.min / Z.to_nat fact first. Both
    fall back to the old tactic, and both close their goal, so no other goal sees the clear. *)
Local Ltac clr_lenB := repeat match goal with
  | Hc : context [Z.min] |- _ => clear Hc
  | Hc : context [Z.to_nat] |- _ => clear Hc
  end.
Local Ltac clr_lenxB := repeat match goal with
  | Hc : length ?l = _ |- _ => lazymatch goal with |- context [l] => fail | _ => clear Hc end
  end.
Local Ltac liaB := first [ (clr_lenxB; lia) | lia ].
Local Ltac sfp ::= let x := fresh "x" in let H := fresh "H" in
  intros x H; cbn [outside] in *; repeat split; try exact I; first [ (clr_lenB; lia) | lia ].

(** rt_settings_decode at any plan address: the frozen statement when the plan lies at or above sp, the variant
    otherwise *)
Lemma pcb_sd :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo C S p n : Z) (bs junk : list byte),
    (bv_unsigned sp <= S \/ rtb_settings_decode_stmtF) ->
    stk psegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> rtb_shadow_dyn + 8 <= lo ->
    a0 = wz C -> a1 = wz S ->
    0 < C -> C mod 8 = 0 -> C + 16 <= 2 ^ 64 -> 0 < S -> S mod 4 = 0 -> S + 28 <= 2 ^ 64 ->
    rw_cells psegs m C [C8 (wz p); C8 (wz n)] ->
    ro_cells psegs m p (map C1 bs) -> length bs = Z.to_nat (Z.min n 6) ->
    rw_cells psegs m S [CB 28 junk] ->
    0 < p -> p + 6 < 2 ^ 64 -> 0 <= n < 2 ^ 64 ->
    UB_rt_cur.rtb_shadow_cells m ->
    zshR psegs m C 2 -> acc psegs m p (Z.min n 6) -> acc psegs m S 28 ->
    acc psegs m UB_rt_settings_decode.rtb_strategy_table 20 ->
    bv_unsigned sp <= C ->
    (bv_unsigned sp <= S \/ (S + 28 <= lo /\ (S + 28 <= pcb_img_lo \/ pcb_img_hi <= S)
                              /\ (S + 28 <= shad 0 \/ (shad UTOP <= S /\ C + 16 <= UTOP /\ p + 6 <= UTOP)))) ->
    (bv_unsigned sp <= p \/ p + 6 <= lo) ->
    (C + 16 <= p \/ p + 6 <= C) -> (S + 28 <= p \/ p + 6 <= S) -> (C + 16 <= S \/ S + 28 <= C) ->
    shad C + 2 <= lo -> shad p + 2 <= lo -> shad S + 5 <= lo -> shad UB_rt_settings_decode.rtb_strategy_table + 4 <= lo ->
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
Proof.
  intros until junk. intros SDX. intros.
  destruct SDX as [LE|SDF].
  - pose proof UB_rt_settings_decode_pf.rtb_settings_decode_proof_h as SDH.
    unfold UB_rt_settings_decode.rtb_settings_decode_stmt in SDH. eapply SDH; eassumption.
  - unfold rtb_settings_decode_stmtF in SDF. eapply SDF; eassumption.
Qed.

(** ** The deflate steps' loop head *)

(** at the call of step [K]'s first rt_piece: the registers as segments 4l / 4i1 leave them (v6: s4 = &d[K].flush, s5 =
    8 - K steps left, the table and its complement in s8 / s9, s2 / s10 carried), the cursor, the settings and the mode / nd cells from
    the input's prefix, steps [0, K) written and equal to the first [K] of [steps_of 8 dflush_of c3], the rest of the
    deflate slots unwritten, ni / the inflate slots / the take-out slot untouched; the writes since m0 inside WRB *)
Definition dinvB (gp tp s2 s10 : word) (Fr : bvmap 5 word) (fc : bv 32) (lo SP0 S1 FB FK SP D SZ : Z) (m0 : mem)
    (bs : list byte) (K : nat) (ms : machine_state) : Prop :=
  exists (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : mem) (P N : Z) (rest : list byte)
         (st : rt_settings) (mb bd : Z) (c3 : list Z) (done : list rt_step),
    ms = MS (mkR (wz lfb_ret_d1) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz 65536) a2 a3 a4 a5 a6 a7
                 s2 (wz (shad FB)) (wz (FB + 1136 + 24 * Z.of_nat K)) (wz (8 - Z.of_nat K)) (wz 205) (wz SHB) (wz lfb_dtab) (wz (-1 - lfb_dtab)) s10 (wz FB) t3 t4 t5 t6)
           Fr (wz rtb_piece_entry) fc None m (seg_rom psegs)
    /\ (K <= 7)%nat
    /\ curB m S1 P N rest /\ D <= P /\ P + N = D + SZ
    /\ pfx (map (fun b => bv_unsigned b) bs) st mb bd c3
    /\ steps_of RT_STEPS dflush_of c3
       = (done ++ fst (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)),
          snd (steps_of (8 - K) dflush_of (map (fun b => bv_unsigned b) rest)))
    /\ length done = K
    /\ rw_cells psegs m (FB + 1072) (settings_cells st)
    /\ rw_cells psegs m (FB + 1100) [C4 (wz (lfb_fm mb)); C4 (wz (lfb_fl mb)); C4 (wz (lfb_n8 bd))]
    /\ (forall k, (0 <= k < K)%nat ->
          rw_cells psegs m (FB + 1120 + 24 * Z.of_nat k) (step_cells (nth k done dflt_step)))
    /\ (forall k, (K <= k < 8)%nat -> slot_junk m (FB + 1120 + 24 * Z.of_nat k))
    /\ rw_cells psegs m (S1 + 64) [C8 (wz (-1 - (FB + 1120))); C8 (wz (FB + 1120))]
    /\ itailB m S1 FB
    /\ munch (WRB S1 FB SP) m0 m /\ wmono psegs m0 m /\ mem_inv psegs m.

(** ** The prefix *)

Theorem pcb_prefix : forall (gp tp t0 t1 t2 a2 a4 a6 a7 s4 s5 s6 t3 t4 t5 t6 : word) (Fr : bvmap 5 word)
    (fc : bv 32) (m : mem) (lo SP0 S1 FB FK SP D SZ : Z) (bs jk j64 j96 j128 : list byte),
  (SP <= FB + 1072 \/ rtb_settings_decode_stmtF) ->
  keepB m lo SP0 S1 FB FK SP D SZ bs ->
  rw_cells psegs m FB [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk] ->
  rw_cells psegs m (shad FB) [CB 196 lfb_sh1] ->
  rw_cells psegs m (S1 + 24) (lfb_loc FB FK D SZ j64 j96 j128) ->
  evt psegs (dinvB gp tp (wz (FB + 512)) (wz (FB + 448)) Fr fc lo SP0 S1 FB FK SP D SZ m bs 0)
    (MS (mkR (wz lfb_ret_sd) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (FB + 1072)) a2
             (wz rtb_entry_entry) a4 (wz FK) a6 a7 (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz SZ) (wz D) (wz (FB + 448)) (wz FB) t3 t4 t5 t6)
        Fr (wz rtb_settings_decode_entry) fc None m (seg_rom psegs)).
Proof.
  intros until j128. intros SDX K FRH FSH LOC.
  pose proof K as (C & SH & L & AD & AI & AS & DAT & LEN & HD & HSZ & HDL & AC & FAP).
  pose proof (geoB m lo SP0 S1 FB FK SP C L) as G.
  destruct G as (GS1 & GS2 & GS3 & GS4 & GS5 & GS6 & GR & GF & GFM & GF0 & GSF & GSO & GDY & GFA & GLO & GSP).
  pose proof (geoB_fr m lo SP0 S1 FB FK SP C L) as (GR1 & GR2).
  pose proof C as (_ & _ & _ & _ & _ & _ & _ & ST & _ & _ & _ & _ & _ & SC & ZC & MI).
  assert (SHL : forall x k, 0 <= x -> 0 <= k -> x + 8 * k < SP0 -> shad x + k < lo).
  { intros x k X0 K0 XK. rewrite <- pca_shad_add8. apply SH. lia. }
  (* the frame block and its plan slots *)
  change [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
    with ([C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry)] ++ [CB 1544 jk]) in FRH.
  apply rwc_app in FRH. destruct FRH as [FRH3 FRJ]. cbn [cells_size csize] in FRJ.
  assert (FRJ' : rw_cells psegs m (FB + 24) [CB 1544 jk]) by (eapply rwc_eq; [exact FRJ| lia]).
  pose proof (rwc_bounds _ _ _ FRJ') as (FB0 & FBH). cbn [cells_size csize] in FBH.
  destruct (fb_split m FB jk FRJ') as ((j0 & FS) & (x0 & x1 & FM) & (xnd & FND) & (xni & FNI) & FD & FI).
  destruct (loc_split m S1 FB FK D SZ j64 j96 j128 LOC) as (L24 & L32 & L64 & L80 & L96 & L128 & L136).
  pose proof (plan_shB m FB FSH) as ZP.
  assert (ACS0 : acc psegs m (FB + 1072) (8 * Z.of_nat 54)).
  { apply acc_zero_run; [Z.div_mod_to_equations; lia| lia| exact ZP]. }
  change (8 * Z.of_nat 54) with 432 in ACS0.
  assert (ACS : acc psegs m (FB + 1072) 28) by (eapply acc_sub; [exact ACS0| lia| lia]).
  (* the cursor's first six bytes *)
  destruct (cur_cut m D SZ bs 6 DAT LEN HSZ) as (DAT6 & L6 & DATR & LR).
  change (Z.of_nat 6) with 6 in L6, DATR, LR.
  assert (AC6 : acc psegs m D (Z.min SZ 6)) by (eapply acc_sub; [exact AC| lia| lia]).
  assert (ZC2 : zshR psegs m (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZC. }
  assert (USP : bv_unsigned (wz SP) = SP) by (apply unsigned_lit; lia).
  assert (SHD : shad D + 2 <= lo) by (pose proof (SHL D 1 ltac:(lia) ltac:(lia) ltac:(lia)); lia).
  assert (SHT : shad UB_rt_settings_decode.rtb_strategy_table + 4 <= lo).
  { pose proof (SHL UB_rt_settings_decode.rtb_strategy_table 3
                  ltac:(unfold UB_rt_settings_decode.rtb_strategy_table; lia) ltac:(lia)
                  ltac:(unfold UB_rt_settings_decode.rtb_strategy_table, rtb_shadow_dyn in *; lia)). lia. }
  (* rt_settings_decode(&cur, &plan) *)
  eapply evt_cut.
  { apply (pcb_sd (wz lfb_ret_sd) (wz SP) gp tp t0 t1 t2 (wz SP0) (wz S1) (wz (S1 + 136)) (wz (FB + 1072))
                  a2 (wz rtb_entry_entry) a4 (wz FK) a6 a7 (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz SZ) (wz D) (wz (FB + 448)) (wz FB) t3 t4 t5 t6 Fr fc m lo (S1 + 136) (FB + 1072) D SZ (firstn 6 bs) j0);
      rewrite ?USP;
      first [ reflexivity | assumption | lia | (unfold shad in *; Z.div_mod_to_equations; lia) | idtac ].
    (* left: the plan against sp and the input, by arm *)
    all: destruct (Z.eq_dec FK 0) as [E|E];
      [ destruct (GR E) as (EFB & _ & _); lia
      | destruct (GF E) as [EFB ESP]; destruct (GFA E) as [B|B]; [ | lia ];
        destruct (FAP E B) as (FPR & FIMG & FSHD);
        pose proof (FPR (D, SZ) ltac:(unfold protB; cbn [In]; right; right; right; right; left; reflexivity)) as X;
        cbn [fst snd] in X;
        first [ lia
              | (right; split; [lia|]; split; [lia|];
                 destruct FSHD as [Y|(Y1 & Y2 & Y3)]; [left; lia| right; split; [lia| split; lia]]) ] ]. }
  intros ms1 (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 &
              -> & MU1 & WM1 & MI1 & ST1 & CUR1 & SET1).
  rewrite USP in MU1, ST1.
  rewrite ret_pc_even by (unfold lfb_ret_sd; first [lia| reflexivity]).
  destruct (sd_cut bs) as [SDF0 _]. rewrite SDF0 in SET1.
  assert (SHC : forall P, 0 <= P -> P + 8 <= lo -> shad P + 2 <= lo).
  { intros P0 HP0 HP1. pose proof (SHL P0 1 ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
  (* the context at m1 *)
  assert (MW1 : munch (WRB S1 FB SP) m m1) by (eapply munch_weaken; [| exact MU1]; unfold WRB; sfp).
  destruct (keep_now m m1 lo SP0 S1 FB FK SP D SZ bs K MW1 WM1 MI1) as (CX1 & _ & _ & _ & DAT1 & AC1).
  pose proof CX1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SC1 & ZZ1 & _).
  (* segment 2z: on to rt_u8 (the mode byte) *)
  pose proof lfb_s2z_proof as S2z. unfold lfb_s2z_stmt in S2z.
  eapply evt_cut; [eapply S2z; exact CX1|]. intros ms2 E2. cbv beta in E2. subst ms2.
  (* rt_u8: the mode byte *)
  destruct (cur_cut m1 D SZ bs 6 DAT1 LEN HSZ) as (_ & _ & DR1 & LR1).
  change (Z.of_nat 6) with 6 in DR1, LR1.
  destruct (cur_cut m1 (D + Z.min SZ 6) (SZ - Z.min SZ 6) (skipn 6 bs) 1 DR1 LR1 ltac:(lia))
    as (DB1 & LB1 & _ & _).
  change (Z.of_nat 1) with 1 in LB1.
  assert (ZC1 : zshR psegs m1 (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZZ1. }
  assert (SHP1 : shad (D + Z.min SZ 6) + 2 <= lo) by (apply SHC; lia).
  eapply evt_cut.
  { apply (rtb_u8c_spec (wz lfb_ret_u1) gp tp t0' t1' t2' (wz SP0) (wz S1) a1' a2' a3' a4' a5' a6' a7' (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz SZ) (wz D) (wz (FB + 448)) (wz FB) t3' t4' t5' t6' Fr fc m1 SP lo
             (S1 + 136) (D + Z.min SZ 6) (SZ - Z.min SZ 6) (firstn 1 (skipn 6 bs)));
      first [ reflexivity | assumption | lia | (intros; lia) | (unfold shad in *; Z.div_mod_to_equations; lia)
            | (eapply acc_sub; [exact AC1| lia| lia]) ]. }
  intros ms3 (a1u & a2u & a3u & a4u & a5u & a6u & a7u & m3 & -> & MU3 & WM3 & MI3 & ST3 & CUR3).
  rewrite ret_pc_even by (unfold lfb_ret_u1; first [lia| reflexivity]).
  destruct (u8_byte (firstn 1 (skipn 6 bs))) as [b1 Eb1]. rewrite Eb1.
  assert (MW3 : munch (WRB S1 FB SP) m m3).
  { eapply munch_trans; [exact MW1|]. eapply munch_weaken; [| exact MU3]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m m1 m3 WM1 WM3) as WW3.
  destruct (keep_now m m3 lo SP0 S1 FB FK SP D SZ bs K MW3 WW3 MI3) as (CX3 & _ & _ & _ & DAT3 & AC3).
  (* segment 3: the mode byte stored, on to rt_u8 (the nd byte) *)
  assert (FM3 : rw_cells psegs m3 (FB + 1100) [C4 x0; C4 x1]).
  { eapply rw_cells_transport; [eapply rw_cells_transport; [exact FM| exact MU1| exact WM1|]| exact MU3| exact WM3|];
      cbn [disjoint_from cells_size csize]; repeat split; liaB. }
  pose proof lfb_s3_proof as S3. unfold lfb_s3_stmt in S3.
  eapply evt_cut; [eapply S3; [exact CX3| exact FM3]|].
  intros ms4 (m4 & -> & FM4 & MU4 & WM4 & MI4).
  assert (MW4 : munch (WRB S1 FB SP) m m4).
  { eapply munch_trans; [exact MW3|]. eapply munch_weaken; [| exact MU4]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m m3 m4 WW3 WM4) as WW4.
  destruct (keep_now m m4 lo SP0 S1 FB FK SP D SZ bs K MW4 WW4 MI4) as (CX4 & _ & _ & _ & DAT4 & AC4).
  pose proof CX4 as (_ & _ & _ & _ & _ & _ & _ & ST4 & _ & _ & _ & _ & _ & SC4 & ZZ4 & _).
  (* rt_u8: the nd byte *)
  assert (CUR4 : rw_cells psegs m4 (S1 + 136)
                   [C8 (wz (D + Z.min SZ 6 + Z.min (SZ - Z.min SZ 6) 1));
                    C8 (wz (SZ - Z.min SZ 6 - Z.min (SZ - Z.min SZ 6) 1))]).
  { eapply rw_cells_transport; [exact CUR3| exact MU4| exact WM4|]. cbn [disjoint_from cells_size csize].
    repeat split; liaB. }
  destruct (cur_cut m4 D SZ bs 6 DAT4 LEN HSZ) as (_ & _ & DR4 & LR4).
  change (Z.of_nat 6) with 6 in DR4, LR4.
  destruct (cur_cut m4 (D + Z.min SZ 6) (SZ - Z.min SZ 6) (skipn 6 bs) 1 DR4 LR4 ltac:(lia))
    as (_ & _ & DR4b & LR4b).
  change (Z.of_nat 1) with 1 in DR4b, LR4b.
  destruct (cur_cut m4 (D + Z.min SZ 6 + Z.min (SZ - Z.min SZ 6) 1) (SZ - Z.min SZ 6 - Z.min (SZ - Z.min SZ 6) 1)
              (skipn 1 (skipn 6 bs)) 1 DR4b LR4b ltac:(lia)) as (DB2 & LB2 & _ & _).
  change (Z.of_nat 1) with 1 in LB2.
  assert (ZC4 : zshR psegs m4 (S1 + 136) 2).
  { replace (S1 + 136) with (S1 + 128 + 8) by lia. apply zshR_tail. exact ZZ4. }
  assert (SHP2 : shad (D + Z.min SZ 6 + Z.min (SZ - Z.min SZ 6) 1) + 2 <= lo) by (apply SHC; lia).
  eapply evt_cut.
  { apply (rtb_u8c_spec (wz lfb_ret_u2) gp tp t0' t1' t2' (wz SP0) (wz S1) (wz (lfb_fm (bv_unsigned b1))) a2u a3u
             a4u a5u a6u a7u (wz (FB + 512)) (wz (shad FB)) s4 s5 s6 (wz SHB) (wz SZ) (wz D) (wz (FB + 448)) (wz FB) t3' t4' t5' t6' Fr fc
             m4 SP lo (S1 + 136) (D + Z.min SZ 6 + Z.min (SZ - Z.min SZ 6) 1)
             (SZ - Z.min SZ 6 - Z.min (SZ - Z.min SZ 6) 1) (firstn 1 (skipn 1 (skipn 6 bs))));
      first [ reflexivity | assumption | lia | (intros; lia) | (unfold shad in *; Z.div_mod_to_equations; lia)
            | (eapply acc_sub; [exact AC4| lia| lia]) ]. }
  intros ms5 (a1v & a2v & a3v & a4v & a5v & a6v & a7v & m5 & -> & MU5 & WM5 & MI5 & ST5 & CUR5).
  rewrite ret_pc_even by (unfold lfb_ret_u2; first [lia| reflexivity]).
  destruct (u8_byte (firstn 1 (skipn 1 (skipn 6 bs)))) as [b2 Eb2]. rewrite Eb2.
  assert (MW5 : munch (WRB S1 FB SP) m m5).
  { eapply munch_trans; [exact MW4|]. eapply munch_weaken; [| exact MU5]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m m4 m5 WW4 WM5) as WW5.
  destruct (keep_now m m5 lo SP0 S1 FB FK SP D SZ bs K MW5 WW5 MI5) as (CX5 & _ & _ & _ & DAT5 & AC5).
  (* what the prefix wrote before segment 4l: [(SP - 80, SP); (S1 + 136, S1 + 152); (FB + 1072, FB + 1108)] *)
  set (Wp := [(SP - 80, SP); (S1 + 136, S1 + 152); (FB + 1072, FB + 1108)]).
  assert (MP5 : munch Wp m m5).
  { eapply munch_trans; [eapply munch_trans; [eapply munch_trans|]|].
    - eapply munch_weaken; [| exact MU1]. unfold Wp; sfp.
    - eapply munch_weaken; [| exact MU3]. unfold Wp; sfp.
    - eapply munch_weaken; [| exact MU4]. unfold Wp; sfp.
    - eapply munch_weaken; [| exact MU5]. unfold Wp; sfp. }
  (* segment 4l: nd stored, the deflate loop starts *)
  destruct (rwc_w8 m (S1 + 64) 16 j64 0 L64 ltac:(lia)) as [x64 H64].
  destruct (rwc_w8 m (S1 + 64) 16 j64 8 L64 ltac:(lia)) as [x72 H72].
  assert (C64 : rw_cells psegs m5 (S1 + 64) [C8 x64; C8 x72]).
  { change [C8 x64; C8 x72] with ([C8 x64] ++ [C8 x72]).
    apply (rwc_join _ _ (S1 + 72)); [| |cbn [cells_size csize]; lia].
    - eapply rw_cells_transport; [eapply rwc_eq; [exact H64| lia]| exact MP5| exact WW5|].
      unfold Wp; cbn [disjoint_from cells_size csize]; repeat split; liaB.
    - eapply rw_cells_transport; [eapply rwc_eq; [exact H72| lia]| exact MP5| exact WW5|].
      unfold Wp; cbn [disjoint_from cells_size csize]; repeat split; liaB. }
  assert (CND : rw_cells psegs m5 (FB + 1108) [C4 xnd]).
  { eapply rw_cells_transport; [exact FND| exact MP5| exact WW5|].
    unfold Wp; cbn [disjoint_from cells_size csize]; repeat split; liaB. }
  pose proof lfb_s4l_proof as S4l. unfold lfb_s4l_stmt in S4l.
  eapply evt_cut; [eapply S4l; [exact CX5| exact C64| exact CND]|].
  intros ms6 (m6 & -> & C64' & CND' & MU6 & WM6 & MI6).
  apply evt_done.
  assert (MW6 : munch (WRB S1 FB SP) m m6).
  { eapply munch_trans; [exact MW5|]. eapply munch_weaken; [| exact MU6]. unfold WRB; sfp. }
  pose proof (wmono_trans psegs m m5 m6 WW5 WM6) as WW6.
  destruct (keep_now m m6 lo SP0 S1 FB FK SP D SZ bs K MW6 WW6 MI6) as (CX6 & _ & _ & _ & DAT6' & AC6').
  (* the whole prefix's footprint, for the cells of m untouched since *)
  set (Wf := [(SP - 80, SP); (S1 + 136, S1 + 152); (FB + 1072, FB + 1112); (S1 + 64, S1 + 80)]).
  assert (MF6 : munch Wf m m6).
  { eapply munch_trans; [eapply munch_weaken; [| exact MP5]; unfold Wp, Wf; sfp|].
    eapply munch_weaken; [| exact MU6]. unfold Wf; sfp. }
  (* the cursor's bytes at m6 *)
  destruct (cur_cut m6 D SZ bs 6 DAT6' LEN HSZ) as (_ & _ & DR6 & LR6).
  change (Z.of_nat 6) with 6 in DR6, LR6.
  destruct (cur_cut m6 (D + Z.min SZ 6) (SZ - Z.min SZ 6) (skipn 6 bs) 1 DR6 LR6 ltac:(lia))
    as (_ & _ & DR6b & LR6b).
  change (Z.of_nat 1) with 1 in DR6b, LR6b.
  destruct (cur_cut m6 (D + Z.min SZ 6 + Z.min (SZ - Z.min SZ 6) 1) (SZ - Z.min SZ 6 - Z.min (SZ - Z.min SZ 6) 1)
              (skipn 1 (skipn 6 bs)) 1 DR6b LR6b ltac:(lia)) as (_ & _ & DR6c & LR6c).
  change (Z.of_nat 1) with 1 in DR6c, LR6c.
  unfold dinvB. change (Z.of_nat 0) with 0. rewrite Z.mul_0_r, Z.add_0_r, Z.sub_0_r.
  do 13 eexists.
  exists m6, (D + Z.min SZ 6 + Z.min (SZ - Z.min SZ 6) 1 + Z.min (SZ - Z.min SZ 6 - Z.min (SZ - Z.min SZ 6) 1) 1),
         (SZ - Z.min SZ 6 - Z.min (SZ - Z.min SZ 6) 1 - Z.min (SZ - Z.min SZ 6 - Z.min (SZ - Z.min SZ 6) 1) 1),
         (skipn 1 (skipn 1 (skipn 6 bs))), (fst (settings_decode (map (fun b => bv_unsigned b) bs))),
         (bv_unsigned b1), (bv_unsigned b2), (map (fun b => bv_unsigned b) (skipn 1 (skipn 1 (skipn 6 bs)))), [].
  split; [reflexivity|].
  split; [lia|].
  split.
  { split; [eapply rw_cells_transport; [exact CUR5| exact MU6| exact WM6|];
            cbn [disjoint_from cells_size csize]; repeat split; lia|].
    split; [exact DR6c|]. split; [exact LR6c|]. split; lia. }
  split; [lia|]. split; [lia|].
  split.
  { destruct (sd_cut bs) as [SDF SDS].
    destruct (u8_rd8 (skipn 6 bs)) as [R1F R1S]. destruct (u8_rd8 (skipn 1 (skipn 6 bs))) as [R2F R2S].
    exists (snd (settings_decode (map (fun b => bv_unsigned b) bs))),
           (map (fun b => bv_unsigned b) (skipn 1 (skipn 6 bs))).
    split; [apply surjective_pairing|]. rewrite SDS.
    split; [rewrite <- R1S, <- Eb1, R1F; apply surjective_pairing|].
    rewrite <- R2S, <- Eb2, R2F; apply surjective_pairing. }
  split; [cbn [app]; apply surjective_pairing|].
  split; [reflexivity|].
  split.
  { set (Wq := [(SP - 16, SP); (S1 + 136, S1 + 152); (FB + 1100, FB + 1112); (S1 + 64, S1 + 80)]).
    assert (MQ6 : munch Wq m1 m6).
    { eapply munch_trans; [eapply munch_trans; [eapply munch_trans|]|].
      - eapply munch_weaken; [| exact MU3]. unfold Wq; sfp.
      - eapply munch_weaken; [| exact MU4]. unfold Wq; sfp.
      - eapply munch_weaken; [| exact MU5]. unfold Wq; sfp.
      - eapply munch_weaken; [| exact MU6]. unfold Wq; sfp. }
    pose proof (wmono_trans psegs m1 m5 m6 (wmono_trans psegs m1 m4 m5 (wmono_trans psegs m1 m3 m4 WM3 WM4) WM5) WM6)
      as WQ6.
    eapply rw_cells_transport; [exact SET1| exact MQ6| exact WQ6|].
    unfold Wq; cbn [disjoint_from settings_cells cells_size csize]; repeat split; liaB. }
  split.
  { change [C4 (wz (lfb_fm (bv_unsigned b1))); C4 (wz (lfb_fl (bv_unsigned b1))); C4 (wz (lfb_n8 (bv_unsigned b2)))]
      with ([C4 (wz (lfb_fm (bv_unsigned b1))); C4 (wz (lfb_fl (bv_unsigned b1)))] ++ [C4 (wz (lfb_n8 (bv_unsigned b2)))]).
    apply (rwc_join _ _ (FB + 1108)); [| exact CND' | cbn [cells_size csize]; lia].
    eapply rw_cells_transport; [eapply rw_cells_transport; [exact FM4| exact MU5| exact WM5|]| exact MU6| exact WM6|];
      cbn [disjoint_from cells_size csize]; repeat split; liaB. }
  split; [intros k Hk; lia|].
  split.
  { intros k Hk. eapply sj_xport; [apply FD; lia| exact MF6| exact WW6|].
    unfold Wf; cbn [disjoint_from]; repeat split; liaB. }
  split; [exact C64'|].
  split.
  { apply (itailB_xport Wf m m6 S1 FB); [| exact MF6| exact WW6| | |].
    - split; [exists xni; exact FNI|]. split; [exact FI|].
      destruct (rwc_w8 m (S1 + 128) 8 j128 0 L128 ltac:(lia)) as [xo HO]. exists xo. eapply rwc_eq; [exact HO| lia].
    - unfold Wf; cbn [disjoint_from]; repeat split; liaB.
    - intros k Hk. unfold Wf; cbn [disjoint_from]; repeat split; liaB.
    - unfold Wf; cbn [disjoint_from]; repeat split; liaB. }
  split; [exact MW6|]. split; [exact WW6| exact MI6].
Qed.
