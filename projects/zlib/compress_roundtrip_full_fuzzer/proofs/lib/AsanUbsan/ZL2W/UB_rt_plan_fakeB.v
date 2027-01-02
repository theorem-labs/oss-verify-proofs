(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.UB_rt_plan_fakeB — NEW (       ,           ; the RT-both harness chain merge,           s1): the FAKE arm
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
      of the plan part on the both image (__asan_stack_malloc handed out a fake frame FF): UB_rt_plan_chainB's
      [pcb_fake_obl], the B twin of UA_rt_plan_fakeA.pcf_fake.

    On the fake arm the frame is FF (LF1: below lo, apart from its shadow), the callees run at sp = S1, and the tail
    is UB_rt_plan_chainB.pcb_tail at FK = FF; rt_settings_decode's plan FF + 1072 lies below sp, so the tail takes
    UB_rt_plan_chainB0.rtb_settings_decode_stmtF, a NAMED Section hypothesis here as A's rta_settings_decode_stmtF is
    in UA_rt_plan_fakeA.
    - segment 2b's walk with the header-only frame footprint is UB_rt_plan_fakeB0.lfb_s2b_proofT;
    - [pcb_fake]: segment 1's return through the hand-out, 2b, the tail, to RtM3DefsPB.plan_postB on the fake arm. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzP.GzCall.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Asan.ZL2W.RtKitA2 Core.ZL2W.U_rt_u16 Core.ZL2W.U_rt_u16c Core.ZL2W.U_rt_piece Core.ZL2W.U_run_init
  Core.ZL2W.U_inflate_call Core.ZL2W.U_cells_conv Core.ZL2W.U_deflate_step Core.ZL2W.U_rt_entry_plan
  Core.ZL2W.U_rt_settings_decode Core.ZL2W.UU_rt_cur Asan.ZL2W.UA_rt_u16 AsanUbsan.ZL2W.UB_rt_cur
  AsanUbsan.ZL2W.UB_rt_alloc AsanUbsan.ZL2W.UB_rt_piece AsanUbsan.ZL2W.UB_rt_entry_plan AsanUbsan.ZL2W.RtM2ShB
  AsanUbsan.ZL2W.RtM2FsB AsanUbsan.ZL2W.RtM3DefsPB AsanUbsan.ZL2W.UB_rt_plan_chainB0 AsanUbsan.ZL2W.UB_rt_plan_chainB1
  AsanUbsan.ZL2W.UB_rt_plan_chainB2 AsanUbsan.ZL2W.UB_rt_plan_chainB3 AsanUbsan.ZL2W.UB_rt_plan_chainB4
  AsanUbsan.ZL2W.UB_rt_plan_chainB AsanUbsan.ZL2W.UB_rt_plan_fakeB0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_plan_chain
  AsanUbsan.ZL2W.UB_rt_settings_decode.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Notation psegs := RtImageB.rtb_psegs.
Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** the fake frame's own bytes and the shadow of user space are apart, so a shadow byte of a byte outside the frame
    misses __asan_stack_malloc's footprint (UA_rt_plan_fakeA.pcf_sh_out at the both image) *)
Lemma pcb_sh_out : forall FF x, 0 < FF -> FF mod 32 = 0 -> (FF + 1568 <= shad 0 \/ shad UTOP <= FF) ->
  0 <= x < UTOP -> (x < FF \/ FF + 1568 <= x) ->
  outside [(FF + 24, FF + 32); (shad FF, shad FF + 196)] (shad x).
Proof.
  intros FF x F0 FM FS Hx Ho. cbn [outside].
  assert (A : shad 0 <= shad x /\ shad x + 1 <= shad UTOP) by (unfold shad, UTOP in *; Z.div_mod_to_equations; lia).
  split; [lia|]. split; [| exact I]. unfold shad in *. Z.div_mod_to_equations. lia.
Qed.

(** the shadow of user space spans shad 0 .. shad UTOP *)
Lemma pcb_shad_u : forall x, 0 <= x < UTOP -> shad 0 <= shad x /\ shad x + 1 <= shad UTOP.
Proof.
  intros x Hx. split; [apply pca_shad_mono; lia|]. unfold shad, UTOP in *. Z.div_mod_to_equations. lia.
Qed.

(** a fake frame outside the shadow of user space: a user byte's shadow byte misses the frame's first n bytes *)
Lemma pcb_hs : forall FF n x, (FF + 1568 <= shad 0 \/ shad UTOP <= FF) -> n <= 1568 -> 0 <= x < UTOP ->
  FF + n <= shad x \/ shad x + 1 <= FF.
Proof. intros FF n x H Hn Hx. pose proof (pcb_shad_u x Hx). lia. Qed.

(** ... and the k + 1 shadow bytes from shad x miss the whole frame *)
Lemma pcb_shr : forall FF x k, (FF + 1568 <= shad 0 \/ shad UTOP <= FF) -> 0 <= x -> 0 <= k -> x + 8 * k < UTOP ->
  shad x + k + 1 <= FF \/ FF + 1568 <= shad x.
Proof.
  intros FF x k H H0 Hk Hx. pose proof (pcb_shad_u x ltac:(lia)) as A.
  pose proof (pcb_shad_u (x + 8 * k) ltac:(lia)) as B. rewrite (pca_shad_add8 x k) in B. lia.
Qed.

Section PCF.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable ffr : Cl -> St -> Z -> Prop.
Variable ffrel : St -> mem -> Prop.
Variable ffcells : Cl -> Z -> list (Z * Z).
Variable ffheld : Cl -> St -> mem -> Z -> Prop.
Hypothesis LF8 : law_ffheld_frame env frame ffcells ffheld.
Hypothesis LF9 : law_ffcells_apart env client ffr ffcells.
Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis L_cmono : forall c s sp sp' a n,
  client c s sp a n -> bv_unsigned sp' <= bv_unsigned sp -> client c s sp' a n.
Hypothesis L_csub : forall c s sp A n A2 n2, client c s sp A n -> A <= A2 -> A2 + n2 <= A + n -> 0 <= n2 ->
  client c s sp A2 n2.
Hypothesis L_cown : forall c s0 s m O (sp : word) tp lo (fp : word) A n,
  env c s0 m O sp tp lo -> bv_unsigned fp <= A -> A + n <= bv_unsigned sp -> client c s fp A n.
Hypothesis LSE : law_sha_env env.
Hypothesis LSF : law_sha_frame frame client.
Hypothesis LSP : law_sha_place env client.
Hypothesis LSFREE : law_sha_free env frame.
Hypothesis LSOWN : law_sha_own env frame ffr.
Hypothesis LFP : law_ff_place env ffr.
Hypothesis LFC : law_ff_client client ffr.
(** rt_settings_decode with the plan below lo (the B form of           's variant; proved by a re-walk of
    UB_rt_settings_decode_pf, not here) *)
Hypothesis SDF : rtb_settings_decode_stmtF.

Lemma pcf_shl_envB : forall c s m (sp tp : word) lo, env c s m [] sp tp lo -> 0 <= lo < bv_unsigned sp ->
  forall x, 0 <= x < bv_unsigned sp -> shad x < lo.
Proof.
  intros c s m sp tp lo E HL x Hx.
  pose proof LAWS as (L_mi & _ & _ & _ & _ & L_push & _).
  pose proof (bv_unsigned_in_range 64 sp) as SR. unfold bv_modulus in SR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SR.
  assert (UL : bv_unsigned (wz lo) = lo) by (apply unsigned_lit; lia).
  assert (EL : env c s m [] (wz lo) tp lo).
  { eapply L_push; [exact E| rewrite UL; lia| apply munch_refl| apply wmono_refl| eapply L_mi; exact E]. }
  assert (CL : client c s (wz lo) lo (bv_unsigned sp - lo)) by (eapply L_cown; [exact E| rewrite UL; lia| lia]).
  destruct (Z_lt_ge_dec x lo) as [Hl|Hl].
  - pose proof (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) lo EL CL ltac:(lia)) as H.
    pose proof (pca_shad_mono x lo ltac:(lia)). lia.
  - exact (LSP c s m [] (wz lo) tp lo lo (bv_unsigned sp - lo) x EL CL ltac:(lia)).
Qed.

(** The fake arm, from the fake-stack call's return with a0 = FF: segment 2b, then the tail, to the plan's post *)
Theorem pcb_fake : pcb_fake_obl env frame client ffr ffrel ffcells ffheld.
Proof.
  unfold pcb_fake_obl.
  intros A k Q ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m c s lo D SZ bs jx m1 s' m2 FF
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc E0 SPA SPB LO0 LOSP HD HSZ HDL DAT LEN CLI AC ZF K TOPI MU1 WM1 MI1
    FRM E2 FR2 FF0 FFB FFM FFR2 [jf FFC] [jsh FFS] FFa FFd FFb FFc HLD.
  (* the slot's runtime cells lie below lo, apart from the shadow of user space and from client ranges above lo *)
  assert (OC : forall a, (lo <= a \/ (exists x, 0 <= x < UTOP /\ a = shad x)
                          \/ (exists (sp' : word) A n, lo <= bv_unsigned sp' /\ client c s' sp' A n /\ A <= a < A + n)) ->
                 outside (ffcells c FF) a).
  { intros a Ha. eapply (ffcells_out env client ffr ffcells LF9); [exact E2| exact FFR2|].
    destruct Ha as [H|[H|H]]; [right; right; left; exact H| right; right; right; right; exact H|
                               right; right; right; left; exact H]. }
  pose proof LAWS as (L_mi & L_stk & L_ssep & L_perm & L_own & L_push & L_pop & L_floc & L_frefl & L_ftr & L_fmono &
                      L_above & L_csep & L_cwr).
  pose proof CLAWS as (L_cfr & L_ckeep & L_cstk).
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  pose proof (pcf_shl_envB c s m sp tp lo E0 ltac:(lia)) as SHL.
  assert (UT : bv_unsigned sp <= UTOP)
    by (apply (pcf_stk_utop m lo (bv_unsigned sp)); [exact (L_stk _ _ _ _ _ _ _ E0)| exact (L_mi _ _ _ _ _ _ _ E0)| lia]).
  set (SP0 := bv_unsigned sp) in *.
  set (S1 := Z.land (SP0 - 256) (-32)) in *.
  assert (ES1 : S1 = Z.land (SP0 - 256) (-32)) by reflexivity.
  pose proof (lfb_land32 (SP0 - 256)) as PB. rewrite <- ES1 in PB.
  assert (S1R : SP0 - 287 <= S1 <= SP0 - 256 /\ S1 mod 32 = 0).
  { rewrite PB. pose proof (Z.mod_pos_bound (SP0 - 256) 32 ltac:(lia)). pose proof (Z.div_mod (SP0 - 256) 32 ltac:(lia)).
    split; [lia|]. rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
  destruct S1R as [S1R S1M].
  assert (US1 : bv_unsigned (wz S1) = S1) by (apply unsigned_lit; lia).
  destruct (LSE _ _ _ _ _ _ _ E2) as ((SC2 & _ & TB2) & DYN).
  destruct (LFP _ _ _ _ _ _ _ _ E2 FFR2) as (FFL & FFSL & FFSB).
  unfold rta_ff_size, rta_ff_sh, rta_img_lo, rta_img_hi in *.
  assert (F8 : FF mod 8 = 0) by (clear - FFM; Z.div_mod_to_equations; lia).
  assert (SHO : shad (S1 + 128) + 3 <= lo).
  { pose proof (SHL (S1 + 128 + 8 * 2) ltac:(lia)) as H. rewrite pca_shad_add8 in H. lia. }
  assert (SHFS : shad FF + 196 <= shad (S1 + 128)).
  { pose proof (pca_shad_add8 FF 196) as H. pose proof (pca_shad_mono (FF + 8 * 196) (S1 + 128) ltac:(lia)). lia. }
  assert (SH0 : shad 0 = 2147450880) by (unfold shad, SHB; reflexivity).
  (* segment 1's writes keep env at sp; env at S1; the call's return, popped back to sp *)
  assert (MU1' : munch ((lo, SP0) :: fp_of addr []) m m1) by (eapply munch_weaken; [| exact MU1]; sfp).
  destruct (L_own c s m m1 [] sp tp lo E0 MU1' WM1 MI1) as [E1 F01].
  assert (E1S : env c s m1 [] (wz S1) tp lo)
    by (eapply L_push; [exact E0| rewrite US1; lia| exact MU1'| exact WM1| exact MI1]).
  assert (STM : stk psegs m lo SP0) by exact (L_stk _ _ _ _ _ _ _ E0).
  assert (STU1 : stk psegs m1 S1 SP0).
  { pose proof (pca_stk_wmono m m1 lo SP0 STM WM1) as H. exact (proj2 (stk_split psegs m1 lo S1 SP0 H ltac:(lia))). }
  assert (AB : forall a, S1 <= a < SP0 -> m2 (wa a) = m1 (wa a)).
  { intros a Ha. apply (L_above c s s' m1 m2 (wz S1) _ (wa a) FR2); [rewrite US1, wa_unsigned by lia; lia|].
    rewrite wa_unsigned by lia. apply outside_app_fs; [cbn [outside]; split; [lia| split; [lia| exact I]]|].
    apply OC. left. lia. }
  assert (STU2 : stk psegs m2 S1 SP0) by exact (pca_stk_agree m1 m2 S1 SP0 AB STU1).
  assert (E2' : env c s' m2 [] sp tp lo)
    by (eapply L_pop; [exact E2| exact E0| rewrite US1; lia| rewrite US1; exact STU2]).
  set (XF := [sha_of FF 1568; (FF, FF + 1568)]).
  set (XF2 := XF ++ ffcells c FF).
  assert (SOF : sha_of FF 1568 = (shad FF, shad FF + 196)) by exact (pcb_sha_of FF F8).
  assert (FRC : frame c s s' m1 m2 sp XF2).
  { eapply L_fmono; [exact FR2| rewrite US1; lia|]. intros x Hx. unfold XF2 in Hx.
    destruct (outside_app_fs_inv _ _ _ Hx) as [Hx1 Hx2]. apply outside_app_fs; [| exact Hx2].
    unfold XF in Hx1. rewrite SOF in Hx1. cbn [outside] in Hx1 |- *. destruct Hx1 as (H1 & H2 & _).
    split; [lia| split; [lia| exact I]]. }
  assert (UP : forall (sa sb : St) (ma mb : mem), frame c sa sb ma mb sp XF -> frame c sa sb ma mb sp XF2).
  { intros sa sb ma mb H. eapply L_fmono; [exact H| lia|]. intros x Hx. exact (proj1 (outside_app_fs_inv _ _ _ Hx)). }
  assert (STK2 : stk psegs m2 lo S1) by (pose proof (L_stk _ _ _ _ _ _ _ E2) as H; rewrite US1 in H; exact H).
  pose proof (L_mi _ _ _ _ _ _ _ E2) as MI2.
  destruct (pca_stk_cb m2 S1 SP0 (S1 + 24) 128 STU2 ltac:(lia) ltac:(lia)) as [jl JL].
  assert (P0 : lfb_p0 D = D) by (unfold lfb_p0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  assert (N0 : lfb_n0 D SZ = SZ) by (unfold lfb_n0; destruct (Z.eqb_spec D 0); [lia| reflexivity]).
  (* the input and its shadow, and the cursor's shadow, at m2 *)
  assert (DAT2 : ro_cells psegs m2 D (map C1 bs)).
  { assert (DAT1 : ro_cells psegs m1 D (map C1 bs))
      by (eapply ro_cells_transport; [exact DAT| exact MU1| rewrite pca_cs_c1, LEN, Z2Nat.id by lia; dj]).
    apply (pca_ro_agree m1 m2 D _); [| exact DAT1]. intros i Hi. rewrite pca_cs_c1, LEN, Z2Nat.id in Hi by lia.
    eapply (L_ckeep c s s' m1 m2 (wz S1) _ D SZ (wa (D + i)) FR2);
      [eapply L_cmono; [exact CLI| rewrite US1; lia]| rewrite wa_unsigned by lia; lia|].
    rewrite wa_unsigned by lia. apply outside_app_fs; [cbn [outside]; split; [lia| split; [lia| exact I]]|].
    apply OC. right. right. exists (wz S1), D, SZ. split; [rewrite US1; lia|].
    split; [eapply L_cfr; [exact FR2| eapply L_cmono; [exact CLI| rewrite US1; lia]]| lia]. }
  assert (AC2 : acc psegs m2 D SZ).
  { assert (AC1 : acc psegs m1 D SZ).
    { eapply acc_munch_lo; [exact MU1| | | exact AC]; [intros x Hx; apply SHL; lia| repeat constructor; cbn; lia]. }
    apply (pca_acc_agree m1 m2 D SZ); [| exact AC1]. intros x Hx.
    apply (LSF c s s' m1 m2 (wz S1) _ D SZ x FR2); [eapply L_cmono; [exact CLI| rewrite US1; lia]| lia|].
    apply outside_app_fs; [exact (pcb_sh_out FF x FF0 FFM FFc ltac:(lia) ltac:(lia))|].
    apply OC. right. left. exists x. split; [lia| reflexivity]. }
  assert (ZO2 : zshR psegs m2 (S1 + 128) 3).
  { assert (Z0 : zshR psegs m (S1 + 128) 3).
    { apply pca_zsh_run; [Z.div_mod_to_equations; lia| lia| change (Z.of_nat 3) with 3; lia|].
      intros i Hi. change (Z.of_nat 3) with 3 in Hi. apply ZF; [lia| lia| Z.div_mod_to_equations; lia]. }
    assert (Z1 : zshR psegs m1 (S1 + 128) 3).
    { eapply zshR_munch; [exact Z0| exact MU1|]. change (Z.of_nat 3) with 3. dj. }
    apply (pca_zshR_agree m1 m2 (S1 + 128) 3); [| exact Z1]. intros i Hi. change (Z.of_nat 3) with 3 in Hi.
    rewrite <- (pca_shad_add8 (S1 + 128) i).
    apply (LSF c s s' m1 m2 (wz S1) _ (S1 + 128) 24 (S1 + 128 + 8 * i) FR2);
      [eapply L_cown; [exact E0| rewrite US1; lia| lia]| lia|].
    apply outside_app_fs; [exact (pcb_sh_out FF (S1 + 128 + 8 * i) FF0 FFM FFc ltac:(lia) ltac:(lia))|].
    apply OC. right. left. exists (S1 + 128 + 8 * i). split; [lia| reflexivity]. }
  (* segment 2b, then the tail, as one evt *)
  eapply (implM_evt psegs _ s' Q (fun ms4 => exists (jk j64 j96 j128 : list byte) (m3 : mem),
      rw_cells psegs m3 (shad FF) [CB 196 lfb_sh1]
      /\ rw_cells psegs m3 FF [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
      /\ rw_cells psegs m3 (S1 + 24) (lfb_loc FF FF D SZ j64 j96 j128)
      /\ stk psegs m3 lo S1
      /\ munch [(FF, FF + 24); (S1 + 24, S1 + 152); (shad FF, shad FF + 196)] m2 m3
      /\ wmono psegs m2 m3 /\ mem_inv psegs m3 /\ keepB m3 lo SP0 S1 FF FF S1 D SZ bs
      /\ dpostB gp tp (wz (FF + 512)) (wz (FF + 448)) F fc lo SP0 S1 FF FF S1 D SZ m3 bs ms4)).
  { eapply evt_cut.
    { apply (lfb_s2b_proofT gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 F fc m2 lo SP0 S1 FF
               D SZ jsh jl jf);
        first [exact STK2| exact ES1| exact FFC| exact FFS| exact JL| exact SC2| exact MI2| exact DYN| exact FFSB
              | assumption| (left; lia)| lia]. }
    intros ms3 (jk & j64 & j96 & j128 & a2x & a4x & m3 & -> & HD3 & SH3 & LOC3 & ST3 & MU3 & WM3 & MI3).
    rewrite P0, N0 in *.
    (* the shadow of user space misses the frame's header write *)
    assert (HS : forall x, 0 <= x < UTOP -> FF + 24 <= shad x \/ shad x + 1 <= FF)
      by (intros x Hx; exact (pcb_hs FF 24 x FFc ltac:(lia) Hx)).
    assert (KP3 : keepB m3 lo SP0 S1 FF FF S1 D SZ bs).
    { split; [|split; [exact SHL|split; [exact LOSP|]]].
      - unfold lfb_ctx. split; [lia|]. split; [lia|]. split; [exact SPA|]. split; [exact ES1|]. split; [lia|].
        split; [intros E; lia|]. split; [intros _; split; [reflexivity| split; [reflexivity| split; [exact FFM| left; lia]]]|].
        split; [exact ST3|]. split; [lia|]. split; [exact DYN|]. split; [lia|]. split; [exact SHO|].
        split; [left; exact SHFS|].
        split; [|split; [eapply zshR_munch; [exact ZO2| exact MU3|]; change (Z.of_nat 3) with 3; cbn [disjoint_from];
                          pose proof (HS (S1 + 128) ltac:(lia)) as Q1; pose proof (HS (S1 + 128 + 8 * 2) ltac:(lia)) as Q2;
                          rewrite (pca_shad_add8 (S1 + 128) 2) in Q2; repeat split; lia| exact MI3]].
        unfold UB_rt_cur.rtb_shadow_cells in SC2 |- *. destruct SC2 as [G1 G2].
        split; [eapply ro_cells_transport; [exact G1| exact MU3|]| eapply ro_cells_transport; [exact G2| exact MU3|]];
          unfold rtb_got_shadow, rtb_shadow_dyn in *; cbn [disjoint_from cells_size csize];
          pose proof (pca_shad_mono 0 FF ltac:(lia)); repeat split; lia.
      - destruct TB2 as (T1 & T2 & T3).
        (* the tables lie in the image below the runtime's shadow-offset cell, so below lo (A's sha_tables_1f) *)
        assert (TK : forall tbl, 0x10000 <= tbl -> tbl + 20 <= 0xca178 -> acc psegs m2 tbl 20 -> acc psegs m3 tbl 20).
        { intros tbl H0 H1 HA. eapply acc_munch; [exact MU3| | exact HA]. intros i Hi.
          pose proof (HS (tbl + i) ltac:(unfold UTOP; lia)) as K1.
          assert (K2 : shad (tbl + i) + 1 <= shad FF \/ shad FF + 196 <= shad (tbl + i))
            by (clear - FFb FFM Hi H0 H1; unfold shad; Z.div_mod_to_equations; lia).
          pose proof (SHL (tbl + i) ltac:(unfold rtb_shadow_dyn in DYN; lia)) as K3.
          cbn [disjoint_from]. repeat split; lia. }
        split; [apply TK; [unfold lfb_dtab; lia| unfold lfb_dtab; lia| exact T2]|].
        split; [apply TK; [unfold lfb_itab; lia| unfold lfb_itab; lia| exact T3]|].
        split; [apply TK; [unfold UB_rt_settings_decode.rtb_strategy_table; lia
                          | unfold UB_rt_settings_decode.rtb_strategy_table; lia| exact T1]|].
        split.
        { eapply ro_cells_transport; [exact DAT2| exact MU3|]. rewrite pca_cs_c1, LEN, Z2Nat.id by lia.
          cbn [disjoint_from]; repeat split; lia. }
        split; [exact LEN|]. split; [exact HD|]. split; [exact HSZ|]. split; [exact HDL|].
        split.
        { eapply acc_munch; [exact MU3| | exact AC2]. intros i Hi.
          pose proof (HS (D + i) ltac:(lia)) as H1.
          pose proof (SHL (D + i) ltac:(lia)) as H2.
          assert (H3 : shad (D + i) + 1 <= shad FF \/ shad FF + 196 <= shad (D + i))
            by (clear - FFa FFM Hi HSZ; unfold shad; Z.div_mod_to_equations; lia).
          cbn [disjoint_from]. repeat split; lia. }
        intros _ _. split.
        + intros r IN. unfold protB in IN. cbn [In] in IN.
          destruct IN as [E | [E | [E | [E | [E | [E | [E | [E | [E | E]]]]]]]]]; try contradiction; subst r;
            cbn [fst snd].
          * pose proof (pcb_shr FF (S1 + 128) 2 FFc ltac:(lia) ltac:(lia) ltac:(lia)). lia.
          * unfold rtb_got_shadow. lia.
          * unfold rtb_shadow_dyn. lia.
          * lia.
          * lia.
          * pose proof (Z.mul_div_le SZ 8 ltac:(lia)). pose proof (Z.div_pos SZ 8 ltac:(lia) ltac:(lia)).
            pose proof (pcb_shr FF D (SZ / 8 + 1) FFc ltac:(lia) ltac:(lia) ltac:(lia)). lia.
          * pose proof (pcb_shr FF lfb_dtab 2 FFc ltac:(unfold lfb_dtab; lia) ltac:(lia)
                          ltac:(unfold lfb_dtab, UTOP; lia)). lia.
          * pose proof (pcb_shr FF lfb_itab 2 FFc ltac:(unfold lfb_itab; lia) ltac:(lia)
                          ltac:(unfold lfb_itab, UTOP; lia)). lia.
          * pose proof (pcb_shr FF UB_rt_settings_decode.rtb_strategy_table 2 FFc
                          ltac:(unfold UB_rt_settings_decode.rtb_strategy_table; lia) ltac:(lia)
                          ltac:(unfold UB_rt_settings_decode.rtb_strategy_table, UTOP; lia)). lia.
        + split; [unfold pcb_img_lo, pcb_img_hi; lia|].
          destruct FFc as [X|X]; [left; lia| right; split; [lia| split; lia]]. }
    eapply evt_mono.
    { apply (pcb_tail gp tp t0 t1 t2 a2x a4x a6 a7 s4 s5 s6 t3 t4 t5 t6 F fc m3 lo SP0 S1 FF FF S1 D SZ bs jk
               j64 j96 j128); [right; exact SDF| exact KP3| exact HD3| exact SH3| exact LOC3]. }
    intros ms4 H4. exists jk, j64, j96, j128, m3.
    split; [exact SH3|]. split; [exact HD3|]. split; [exact LOC3|]. split; [exact ST3|]. split; [exact MU3|].
    split; [exact WM3|]. split; [exact MI3|]. split; [exact KP3| exact H4]. }
  intros ms4 (jk & j64 & j96 & j128 & m3 & SH3 & HD3 & LOC3 & ST3 & MU3 & WM3 & MI3 & KP3 & DP).
  destruct DP as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m4 & P & N & rest &
                  pl & -> & EPD & DAT4 & LEN4 & HDP4 & HPN4 & HP4 & HN4 & OUT4 & CUR4 & PLC & C64 & MU4 & WM4 & MI4).
  (* env across segment 2b: the header (client memory by LF2), the frame's shadow (LA6's fake case), the locals *)
  assert (MU3s : munch ([(FF, FF + 24)] ++ [(shad FF, shad FF + 196)] ++ [(S1 + 24, S1 + 152)]) m2 m3)
    by (eapply munch_weaken; [| exact MU3]; cbn [app]; sfp).
  destruct (pca_munch_split _ _ m2 m3 MU3s WM3 MI2 MI3) as (mx & MUa & MUb & WMa & WMb & MIx).
  destruct (pca_munch_split _ _ mx m3 MUb WMb MIx MI3) as (my & MUc & MUd & WMc & WMd & MIy).
  assert (CLH : client c s' sp FF 24) by (apply (LFC c s' sp FF FF 24 FFR2); unfold rta_ff_size; lia).
  destruct (L_cwr c s' m2 mx [] sp tp lo FF 24 E2' CLH MUa WMa MIx) as [Ex Fx].
  assert (OWNF : (lo <= FF /\ FF + 1568 <= SP0) \/ (ffr c s' FF /\ 1568 = rta_ff_size))
    by (right; split; [exact FFR2| reflexivity]).
  destruct (LSOWN c s' mx my [] sp tp lo FF 1568 [(shad FF, shad FF + 196)] Ex ltac:(lia) OWNF
              MUc ltac:(rewrite SOF; sfp) WMc MIy) as [Ey Fy].
  destruct (L_own c s' my m3 [] sp tp lo Ey ltac:(eapply munch_weaken; [| exact MUd]; sfp) WMd MI3) as [E3 F3].
  (* env across the tail: the plan (client memory by LF2), the callees' frames and the spill slots *)
  assert (MU4s : munch ([(FF + 1072, FF + 1504)] ++ [(S1 - 80, S1); (S1 + 64, S1 + 80); (S1 + 128, S1 + 152)]) m3 m4)
    by (eapply munch_weaken; [| exact MU4]; unfold WRB; cbn [app]; sfp).
  destruct (pca_munch_split _ _ m3 m4 MU4s WM4 MI3 MI4) as (mz & MUe & MUf & WMe & WMf & MIz).
  assert (CLP : client c s' sp (FF + 1072) 432) by (apply (LFC c s' sp FF (FF + 1072) 432 FFR2); unfold rta_ff_size; lia).
  destruct (L_cwr c s' m3 mz [] sp tp lo (FF + 1072) 432 E3 CLP ltac:(eapply munch_weaken; [| exact MUe]; sfp) WMe MIz)
    as [Ez Fz].
  destruct (L_own c s' mz m4 [] sp tp lo Ez ltac:(eapply munch_weaken; [| exact MUf]; sfp) WMf MI4) as [E4 F4].
  assert (G01 : frame c s s m m1 sp XF) by (eapply L_fmono; [exact F01| lia| intros x _; exact I]).
  assert (Gx : frame c s' s' m2 mx sp XF).
  { eapply L_fmono; [exact Fx| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
    split; [lia| exact I]. }
  assert (Gy : frame c s' s' mx my sp XF).
  { eapply L_fmono; [exact Fy| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
    split; [exact (proj1 Hx)| exact I]. }
  assert (G3 : frame c s' s' my m3 sp XF) by (eapply L_fmono; [exact F3| lia| intros x _; exact I]).
  assert (Gz : frame c s' s' m3 mz sp XF).
  { eapply L_fmono; [exact Fz| lia|]. intros x Hx. unfold XF in Hx. rewrite SOF in Hx. cbn [outside] in *.
    split; [lia| exact I]. }
  assert (G4 : frame c s' s' mz m4 sp XF) by (eapply L_fmono; [exact F4| lia| intros x _; exact I]).
  assert (GT : frame c s' s' m2 m4 sp XF).
  { eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [eapply L_ftr; [exact Gx| exact Gy]| exact G3]| exact Gz]| exact G4]. }
  assert (FALL : frame c s s' m m4 sp XF2).
  { eapply L_ftr; [eapply L_ftr; [exact (UP _ _ _ _ G01)| exact FRC]| exact (UP _ _ _ _ GT)]. }
  (* the slot is still held at the dispatch (LF8 over GT, LF9 placing the cells apart from it) *)
  assert (HLD4 : ffheld c s' m4 FF).
  { eapply (ffheld_carry env frame client ffr ffcells ffheld LF8 LF9); [exact E2'| exact E4| exact FFR2| exact HLD|
      exact GT|].
    intros x Hx. unfold XF. rewrite SOF. unfold rta_ff_size, rta_ff_sh in Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & _). split; [exact H2| split; [exact H1| exact I]]. }
  (* the free stack's shadow below S1 stays zero *)
  assert (ZF4 : zfree m4 lo S1).
  { intros a Ha1 Ha2 Ha3.
    pose proof (SHL a ltac:(lia)) as H1.
    assert (H3 : shad FF + 196 <= shad a).
    { pose proof (pca_shad_add8 FF 196) as H. pose proof (pca_shad_mono (FF + 8 * 196) a ltac:(lia)). lia. }
    pose proof (pcb_hs FF 1568 a FFc ltac:(lia) ltac:(lia)) as H4.
    assert (Z1 : zshR psegs m1 a 1).
    { eapply zshR_munch; [exact (ZF a ltac:(lia) ltac:(lia) Ha3)| exact MU1|]. change (Z.of_nat 1) with 1. dj. }
    assert (Z2 : zshR psegs m2 a 1).
    { eapply (LSFREE c s s' m1 m2 [] (wz S1) tp lo _ a); [exact E1S| exact FR2| lia| rewrite US1; lia| exact Ha3|
      | exact Z1].
      apply outside_app_fs; [exact (pcb_sh_out FF a FF0 FFM FFc ltac:(lia) ltac:(lia))|].
      apply OC. right. left. exists a. split; [lia| reflexivity]. }
    assert (Z3 : zshR psegs m3 a 1) by (eapply zshR_munch; [exact Z2| exact MU3| change (Z.of_nat 1) with 1; dj]).
    eapply zshR_munch; [exact Z3| exact MU4|]. unfold WRB. change (Z.of_nat 1) with 1. dj. }
  (* the post at the dispatch *)
  rewrite EPD.
  apply (K s' _ pl rest EPD).
  destruct (loc_split m3 S1 FF FF D SZ j64 j96 j128 LOC3) as (L24 & L32 & _ & L80 & L96 & _ & _).
  assert (XW : forall A cs, rw_cells psegs m3 A cs -> disjoint_from (WRB S1 FF S1) A (Z.of_nat (cells_size cs)) ->
                 rw_cells psegs m4 A cs)
    by (intros A0 cs H Dj; eapply rw_cells_transport; [exact H| exact MU4| exact WM4| exact Dj]).
  change [C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry); CB 1544 jk]
    with ([C8 (wz 0x41b58ab3); C8 (wz lfb_desc); C8 (wz rtb_entry_entry)] ++ [CB 1544 jk]) in HD3.
  apply rwc_app in HD3. destruct HD3 as [HH HB]. cbn [cells_size csize] in HB.
  assert (HB' : rw_cells psegs m3 (FF + 24) [CB 1544 jk]) by (eapply rwc_eq; [exact HB| lia]).
  destruct (fb_rest m3 FF jk HB') as [HJF HJT].
  assert (SV1 : rw_cells psegs m1 (SP0 - 104) (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply rwc_app in TOPI. destruct TOPI as [_ T]. cbn [cells_size csize] in T. eapply rwc_eq; [exact T| lia]. }
  assert (SV2 : rw_cells psegs m2 (SP0 - 104) (lfb_saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)).
  { apply (pca_rw_agree m1 m2 (SP0 - 104) _); [| exact SV1]. intros i Hi. unfold lfb_saved in Hi.
    cbn [cells_size csize] in Hi. apply AB. lia. }
  assert (STU4 : stk psegs m4 S1 SP0)
    by exact (pca_stk_wmono m2 m4 S1 SP0 STU2 (wmono_trans psegs m2 m3 m4 WM3 WM4)).
  destruct (pca_stk_cb m4 S1 SP0 S1 24 STU4 ltac:(lia) ltac:(lia)) as [j0 J0].
  destruct (pca_stk_cb m4 S1 SP0 (S1 + 152) (Z.to_nat (SP0 - 104 - (S1 + 152))) STU4 ltac:(lia) ltac:(lia))
    as [jg JG].
  unfold plan_postB.
  exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', (wz (FF + 1328 + 24 * 7 + 24)), (wz 0),
    (wz 205), (wz lfb_itab), (wz (-1 - lfb_itab)), t3', t4', t5', t6', F, fc, m4, S1, FF, FF, P, N,
    j96, (firstn 1048 jk), (firstn 64 (skipn 1480 jk)), j0, jg.
  replace (lfb_sp FF S1) with S1 by (unfold lfb_sp; rewrite (proj2 (Z.eqb_neq FF 0)) by lia; reflexivity).
  replace (fcellsB ffcells c FF FF) with (ffcells c FF) by (unfold fcellsB; rewrite (proj2 (Z.eqb_neq FF 0)) by lia;
                                                         reflexivity).
  split; [unfold SP0; rewrite Z_to_bv_bv_unsigned; reflexivity|].
  split; [exact FRM|]. split; [exact EPD|].
  split; [destruct (keep_now m3 m4 lo SP0 S1 FF FF S1 D SZ bs KP3 MU4 WM4 MI4) as (CX4 & _); exact CX4|].
  split; [lia|]. split; [lia|].
  split; [right; split; [lia| split; [exact FFR2| split; [lia| split; [lia| exact FFc]]]]|].
  split.
  { apply pcb_loc_join; [| | exact C64| | | exact OUT4| exact CUR4].
    - apply XW; [exact L24| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [exact L32| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [exact L80| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [exact L96| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]. }
  split; [exact J0|]. split; [exact JG|].
  split.
  { apply XW; [eapply rw_cells_transport; [exact SV2| exact MU3| exact WM3|];
               unfold lfb_saved; cbn [disjoint_from cells_size csize]; repeat split; lia|
               unfold WRB, lfb_saved; cbn [disjoint_from cells_size csize]; repeat split; lia]. }
  split.
  { unfold m3b_hdr. apply (rwc_join _ _ (FF + 24)); [| | cbn [cells_size csize]; lia].
    - apply XW; [exact HH| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia].
    - apply XW; [eapply rwc_eq; [exact HJF| lia]| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]. }
  split; [exact PLC|].
  split; [apply XW; [exact HJT| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]|].
  split; [apply XW; [exact SH3| unfold WRB; cbn [disjoint_from cells_size csize]; repeat split; lia]|].
  split; [exact DAT4|]. split; [exact LEN4|]. split; [exact HP4|]. split; [lia|]. split; [lia|].
  split.
  { destruct (keep_now m3 m4 lo SP0 S1 FF FF S1 D SZ bs KP3 MU4 WM4 MI4) as (_ & _ & _ & _ & _ & AC4).
    eapply acc_sub; [exact AC4| lia| lia]. }
  split; [eapply L_csub; [exact (L_cfr _ _ _ _ _ _ _ _ _ FALL CLI)| lia| lia| lia]|].
  split; [exact E4|]. split; [exact FALL|].
  split; [exact ZF4| right; exact HLD4].
Qed.

End PCF.
