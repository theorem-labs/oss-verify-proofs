(* SPDX-License-Identifier: MIT *)
(** * GzAH.HarnessCase114 — the switch's case 11/4, gzprintf(file, cell), the input as the format, on gzio_fuzzer's
    PATCHED ASan harness

    The operation is GzioHarness's [GPrintfFmt (vla_peek S rest)]: a zero-filled cell of [S] bytes (1 to 16: the
    input's next bytes, at most [S - 1], the rest zero), each '%' made '!', gzprintf(file, the C string it holds)
    with no argument, the result dropped.
    - [c114_main]: from 0x86ef4: the VLA ([VLA_OPEN_Z]), the poison ([APOIS]), the fill and the '%' loop
      (GzAH/HarnessCase114F), gzprintf by the refund-form [gzprintf_stmtAr] at the VLA's sp, the format
      in memory at or above sp ([IcptSnA.fmt_inA]'s second form, GzFPA's printf first pass), its credit by
      [CR_PRINTF_A], the unpoison ([AUNPOIS]), the cell's end, the join; the world by GzAH/HarnessVlaW's
      [vla_world_preF] and [vla_world_post].
    - [c11_4A_0] / [c11_4A_e]: from the case's target with the selector 4 (GzAH/HarnessCase11S's [c11_selA]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit
  ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import KitA ImplMA GzContractsA WalkA GzReadContractsA I_alloca GzKeepA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require IcptSnA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzC3 Require GzPrintf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzCreditA GzSzA GzWriteContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAH Require Import HarnessA HarnessProP HarnessDefsP HarnessKitA HarnessWalkS HarnessVlaK
  HarnessVlaW HarnessFStoreA HarnessCase1W HarnessCase1 HarnessCase11W HarnessCase11S HarnessCase114W HarnessCase114F
  HarnessCase11Pre.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(** GzFPA's printf first pass (IcptSnA.P1A, its copy) takes a format with no '%' (plain GzH/HarnessPct's [pass1_nopct]). *)
Lemma lit_run_nopctA : forall fmt, Forall (fun c => 0 < c < 256 /\ c <> 37) fmt ->
  IcptSnA.P1A.lit_run (fmt ++ [0]) = fmt.
Proof.
  induction fmt as [|c f IH]; intros H; [reflexivity|].
  inversion H as [|? ? [Hc H37] Hf]; subst.
  cbn [app IcptSnA.P1A.lit_run].
  replace ((c =? 0) || (c =? 37)) with false by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; lia).
  rewrite IH by exact Hf. reflexivity.
Qed.

Lemma pass1_nopctA : forall fmt, Forall (fun c => 0 < c < 256 /\ c <> 37) fmt -> zlen fmt <= 2147483647 ->
  IcptSnA.P1A.pass1_ok (fmt ++ [0]) = true.
Proof.
  intros fmt H L. unfold IcptSnA.P1A.pass1_ok.
  rewrite lit_run_nopctA by exact H.
  replace (skipn (length fmt) (fmt ++ [0])) with [0] by (rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  replace (IcptSnA.P1A.zlength fmt
             <=? IcptSnA.P1A.INT_MAX) with true; [reflexivity|].
  symmetry. apply Z.leb_le. unfold IcptSnA.P1A.INT_MAX.
  unfold zlen in L. unfold IcptSnA.P1A.zlength. lia.
Qed.

(** A list with no '%' (plain GzH/HarnessPct's [no_percent_range] / [upto_nul_nopct]). *)
Lemma no_percent_rangeA : forall l, Forall (fun c => 0 <= c < 256) l ->
  Forall (fun c => 0 <= c < 256 /\ c <> 37) (no_percent l).
Proof.
  intros l H. unfold no_percent. induction H as [|x l Hx Hl IH]; cbn [map]; constructor; [|exact IH].
  destruct (Z.eqb_spec x 37); lia.
Qed.

Lemma upto_nul_nopctA : forall l, Forall (fun c => 0 <= c < 256 /\ c <> 37) l ->
  Forall (fun c => 0 < c < 256 /\ c <> 37) (upto_nul l).
Proof.
  induction l as [|x l IH]; intros H; [constructor|].
  inversion H as [|? ? Hx Hl]; subst.
  cbn [upto_nul]. destruct (Z.eqb_spec x 0); [constructor|]. constructor; [lia | apply IH; exact Hl].
Qed.

(** The loop over all of a cell's bytes but its last zero: the cell with no '%'. *)
Lemma skipn_lastA : forall (l : list Z) n, length l = S n -> skipn n l = [nth n l 0].
Proof.
  intros l. induction l as [|x l IH]; intros [|n] H; cbn [length] in H; try lia.
  - destruct l; cbn in H; [reflexivity | lia].
  - cbn [skipn nth]. apply IH. lia.
Qed.

Lemma pct_uptoA_all : forall (l : list Z) n, length l = S n -> nth n l 0 = 0 -> pct_uptoA n l = no_percent l.
Proof.
  intros l n HL H0. unfold pct_uptoA.
  transitivity (no_percent (firstn n l ++ skipn n l)); [| rewrite firstn_skipn; reflexivity].
  unfold no_percent. rewrite map_app. f_equal.
  rewrite (skipn_lastA l n HL), H0. reflexivity.
Qed.

Section Case114.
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
Variable wr_ok : St -> Z -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
(** The write side's credit terms (GzAW/GzCreditA). *)
Variables (C K : Z) (phi : DS -> Z) (PHI0 : Z).
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws asegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** A VLA case calls from below the harness's sp: room for the largest VLA (case 19's 64 KiB) under every callee. *)
Hypothesis STKV : forall fn, stack_of fn + 0x10200 <= FUZZ_STACK_GZ.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law asegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law asegs addr zri iblocks.
(** The temp file's write facts off any env (HarnessEpiP's [L_wr_env]). *)
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
(** The runtime's alloca calls (GzA/I_alloca) and its interceptors' memset and memcpy. *)
Hypothesis APOIS : alloca_poison_contract RT.
Hypothesis AUNPOIS : allocas_unpoison_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
(** The model's cell hooks on the ASan instance (GzInst/GzSt's [g_vla_open] / [g_vla_close]): a zero-filled cell
    gives [vla_bytes v []]; its end does nothing. *)
Hypothesis VLA_OPEN_Z : forall B (v : vla) (k : list Z -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA asegs node nstep obsF (k (vla_bytes v [])) s Q cf ->
  implMA asegs node nstep obsF (gbind gops (h_vla_open hops (VZero v)) k) s Q cf.
Hypothesis VLA_CLOSE_A : forall B (k : unit -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA asegs node nstep obsF (k tt) s Q cf -> implMA asegs node nstep obsF (gbind gops (h_vla_close hops) k) s Q cf.
(** gzprintf's entry, its A statement, credit and refund (as GzAH/HarnessCase113), and the five texts (PFS_A). *)
Hypothesis PC_PRINTF : pc_of FGzprintf = HW_GZPRINTF.
Hypothesis GZPRINTF : gzprintf_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
  env frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C K phi PHI0.
Hypothesis CR_PRINTF_A : forall (f : option G) (n : Z), 0 <= n <= GzPrintf.SN_TEXT_MAX ->
  gz_room f GzPrintf.SN_TEXT_MAX -> mode_ok f -> api_ok f ->
  cr_flusho C K phi PHI0 (cr_of FGz_init) f + (C + K) * n + 1 + 2 * cr_of FGz_error <= hpot f + cr_of FGzprintf.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo C K phi f.
Hypothesis PFS_A : pf_someA gops.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation gzf := (gzf asegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation envA := (env_A addr env cl_live cl_frames RT).
Local Notation owned := (GzContracts.owned dblocks iblocks).
Local Notation hw_fstoreA :=
  (hw_fstoreA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot LAWS PUSH LAWK ZRDK ZRIK).
Local Notation vla_poison_pre :=
  (vla_poison_pre addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot).
Local Notation vla_world_pre :=
  (vla_world_pre addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot LAWS CLAWS PUSH LAWK ZRDK ZRIK).
Local Notation vla_world_preF :=
  (vla_world_preF addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot LAWS CLAWS PUSH LAWK ZRDK ZRIK).
Local Notation vla_world_post :=
  (vla_world_post addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 LAWK FDROP ZRDK ZRIK).
Local Notation c1_world_postE :=
  (c1_world_postE addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 LAWK ZRDK ZRIK).

(** The sub-operation from 0x86ef4, where its two size paths meet, for a cell of [S] bytes (1 to 16); harness patch
    05: the handle in s2 there, back in s10 after the memcpy. *)
Lemma c114_main : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (S : Z)
    (ra t0 t1 t2 a3 a4 a5 a6 a7 s5v s8v s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (ms0 : machine_state) (cf : config),
  (k <= 1)%nat -> 1 <= S <= 16 -> 0 < zlen pre ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  evt asegs (fun ms => exists (m0 : mem) (j0a j1a : list byte) (a0' a1' a2' : word),
      ms = c114_mid_st sp1 usp f (Z.of_nat k) (dp + zlen pre) (zlen rest) S (wz file) ra gp tp t0 t1 t2 a0' a1' a2' a3
             a4 a5 a6 a7 s5v s8v s9v t3 t4 t5 t6 F fc m0
      /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0
      /\ hframe m0 sp1 f j0a j1a (le8 (wz file))) ms0 ->
  implMA asegs node nstep obsF (run_op_p gops hops gfuel r (GPrintfFmt (vla_peek S rest))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf.
Proof using PFS_A HPOT_BACK CR_PRINTF_A GZPRINTF PC_PRINTF VLA_CLOSE_A VLA_OPEN_Z MCPY MSET AUNPOIS APOIS L_wr_env ZRIK ZRDK FDROP LAWK STKV HPOT0 STKB LV24 CRED L_csub PUSH CLAWS LAWS GRET GBIND PHI0 phi K C stack_of pc_of lv_of fk_of Hnobs AF wr_ok.
  intros until cf. intros HK HS HPRE HW FRM ROOM FDO MST HA WALK.
  pose proof PFS_A as (_ & _ & _ & _ & PFSF).
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (pre ++ rest) FGzprintf ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of hpot CRED (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
                (pre ++ rest) FGzprintf ltac:(lia) HW) as BCr.
  pose proof HW as (E0 & A0 & _ & _ & _ & _ & _ & HC0 & DATA & DRNG & ACC0 & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _ & _ & _ & INC & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  assert (RB : vla_R S = 32) by (clear - HS; unfold vla_R; Z.div_mod_to_equations; lia).
  (* lia's load (each call here sees the whole context): sp1's two choices as bounds, its alignment behind dfact,
     the world's facts no goal here reads cleared *)
  assert (S1B : usp - 272 <= sp1 <= usp - 256) by (destruct S1; lia).
  assert (S2h : dfact (sp1 mod 32 = 0)) by exact S2.
  clear S1 S2 S3 F2 F4.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _ & _).
  destruct HC0 as ((j0 & j1 & j2 & HF) & (vb & HV & VB) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP, STACK_WIN in S4, S5, LOW, W0.
  (* the input left, and the copy *)
  set (dq := dp + zlen pre) in *. assert (Edq : dq = dp + zlen pre) by reflexivity.
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  pose proof (vz_len_range S rest ltac:(lia)) as (VL1 & VL2).
  set (len := vz_len S rest) in *. assert (Elen : len = vz_len S rest) by reflexivity.
  set (cpy := firstn (Z.to_nat len) rest) in *.
  assert (LCP : length cpy = Z.to_nat len) by (unfold cpy; rewrite length_firstn; unfold zlen in VL2; lia).
  set (cell := vla_bytes (vla_peek S rest) []) in *.
  assert (ECELL : cell = cpy ++ repeat 0 (Z.to_nat (S - 1 - len)) ++ [0]) by exact (vzero_cell S rest ltac:(lia)).
  assert (CPR : Forall (fun x => 0 <= x < 256) cpy).
  { unfold cpy. apply Forall_app in DRNG. destruct DRNG as [_ DR]. apply Forall_forall. intros y Hy.
    apply (proj1 (Forall_forall _ _) DR). rewrite <- (firstn_skipn (Z.to_nat len) rest). apply in_or_app. left.
    exact Hy. }
  cbn [run_op_p run_op].
  (* the handle into the frame's cell at sp1 + 80 (WALK), the VLA and its probe, to __asan_alloca_poison *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
            (fun ms => exists (a2 : word) (m0 m' : mem) (j0a j1a jp : list byte),
                 ms = entry_st (wz C114_RA1) (wz (sp1 - 160 - vla_R S)) gp tp t0 t1 t2 (wz usp) (wz sp1)
                        (wz (sp1 - 128 - vla_R S)) (wz S) a2 a3 a4 a5 a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880))
                        (wz (Z.of_nat k)) (wz (sp1 - 160 - vla_R S)) (wz JT_P) (wz dq) (wz (sp1 - 96))
                        (wz (sp1 - 128 - vla_R S)) (wz S) (wz 2147450880) t3 t4 t5 t6 F fc e_apoison m'
                 /\ munch [(sp1 + 80, sp1 + 88)] m m0 /\ wmono asegs m m0 /\ mem_inv asegs m0
                 /\ hframe m0 sp1 f j0a j1a (le8 (wz file))
                 /\ munch [(sp1 - 4192, sp1 - 96)] m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
                 /\ stk asegs m' lo (sp1 - 4192) /\ rw_cells asegs m' (sp1 - 4192) [C8 (wz 0); CB 4088 jp]));
    [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
  { intros ms <-. eapply evt_cut; [exact WALK |].
    intros ms1 (m0 & j0a & j1a & a0' & a1' & a2' & -> & MU0 & WM0 & MI0 & HF0).
    assert (ST0 : stk asegs m0 lo (sp1 - 96)).
    { apply (stk_transport_disjoint asegs _ m m0 lo (sp1 - 96) STK MU0 WM0). cbn [disjoint_from]. split; [lia | exact I]. }
    eapply evt_mono; [eapply c114_vla with (lo := lo); [exact S2h | lia | lia | lia | exact HS | exact ST0 | exact MI0] |].
    intros ms2 (m' & jp & -> & MU1 & WM1 & MI1 & ST1 & FR1). exists a2', m0, m', j0a, j1a, jp.
    split; [reflexivity |]. split; [exact MU0 |]. split; [exact WM0 |]. split; [exact MI0 |]. split; [exact HF0 |].
    split; [exact MU1 |]. split; [exact WM1 |]. split; [exact MI1 |]. split; [exact ST1 | exact FR1]. }
  intros c1 HA1.
  apply VLA_OPEN_Z. fold cell. cbv beta.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (a2 & m0 & m1 & j0a & j1a & jp & -> & MU0 & WM0 & MI0 & HF0 & MU1
              & WM1 & MI1 & ST1 & FR1) & HA1').
  clear HA1.
  (* the world across the handle's store into the frame's [j2] *)
  assert (MU0' : munch [(sp1 + 80, sp1 + 80 + 8)] m m0) by (replace (sp1 + 80 + 8) with (sp1 + 88) by lia; exact MU0).
  pose proof (hw_fstoreA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) m0 (sp1 + 80) 8
                j0a j1a (le8 (wz file)) HW ltac:(lia) MU0' WM0 MI0 HF0) as HW0.
  pose proof HW0 as (_ & _ & _ & _ & _ & _ & _ & HC00 & DATA0 & _).
  destruct HC00 as (_ & (vb0 & HV0 & VB0) & _).
  pose proof (vla_poison_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp (pre ++ rest)
                S m1 jp HW0 ltac:(lia) MU1 WM1 MI1 ST1 FR1) as (A32 & SPA & CEIL1 & CEIL2 & AR1 & COK1).
  set (V := sp1 - 160 - vla_R S) in *. assert (EV : V = sp1 - 160 - vla_R S) by reflexivity.
  set (A := sp1 - 128 - vla_R S) in *. assert (EA : A = sp1 - 128 - vla_R S) by reflexivity.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  (* the poison, by its contract *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ PMc (cfg_model cf) c1 HA1').
  2: { destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1') as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (APOIS Σ (pin PMc (cfg_model cf)) (wz C114_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz S)
             a2 a3 a4 a5 a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
             (wz V) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz A) (wz S) (wz 2147450880) t3 t4 t5 t6 F fc m1 A S
             lo (pin_mat_stable PMc _ MST) eq_refl eq_refl A32 ltac:(lia) SPA CEIL1 CEIL2 AR1 MI1 COK1). }
  { intros c0 E. exact E. }
  intros c2 (Σ1 & VSp & LVp & FRSp & SPp & CRp & ALp & HA2).
  eexists Σ1, _. split; [exact HA2 |].
  (* the base into the last-VLA cell, then __asan_memset's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc (cfg_model cf) _
            (fun ms => exists m2 m3 : mem,
                 rt_after RT Σ1 (bv_unsigned (wz V)) lo m1 m2
                 /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz V)) m1 m2
                 /\ (exists (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
                       ms = entry_st (wz C114_RA2) (wz V) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz A) (wz 0) (wz S)
                              a3' a4' a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                              (wz V) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz A) (wz S) (wz 2147450880)
                              t3' t4' t5' t6' F' fc e_asan_memset m3)
                 /\ munch [(sp1 + 128, sp1 + 136)] m2 m3 /\ wmono asegs m2 m3 /\ mem_inv asegs m3
                 /\ rw_cells asegs m3 (sp1 + 128) [C8 (wz V)])); [exact MST | exact HA2 | |].
  { intros ms (v & m2 & RET & RAF2 & RP2).
    destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite (ret_pc_even C114_RA1) by (unfold C114_RA1; lia).
    pose proof RAF2 as (_ & MI2 & _ & _).
    assert (AG12 : forall x : word, sp1 - 96 <= bv_unsigned x < 2 ^ 47 -> m2 x = m0 x).
    { intros x Hx. rewrite RP2 by (rewrite EVu; left; unfold USTACK_TOP; lia). apply MU1. cbn [outside].
      split; [lia | exact I]. }
    assert (HF2 : hframe m2 sp1 f j0a j1a (le8 (wz file))).
    { unfold hframe. apply (rw_cells_agree_nw asegs m0 m2 sp1 _ HF0). intros x Hx. apply AG12.
      cbn [cells_size csize Nat.add] in Hx. lia. }
    assert (HV2 : rw_cells asegs m2 (sp1 + 128) [C8 (wz vb0)]).
    { apply (rw_cells_agree_nw asegs m0 m2 _ _ HV0). intros x Hx. apply AG12. cbn [cells_size csize Nat.add] in Hx. lia. }
    eapply evt_mono; [eapply (c114_store_memset sp1 usp f V A vb0 S (wz file) j0a j1a (le8 (wz file))); [exact HF2 | exact HV2
      | exact MI2 | lia | lia | lia] |].
    intros ms' (m3 & -> & MU3 & WM3 & MI3 & CELL3 & _). exists m2, m3.
    split; [exact RAF2 |]. split; [exact RP2 |].
    split; [exists t0', t1', t2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity |].
    split; [exact MU3 |]. split; [exact WM3 |]. split; [exact MI3 | exact CELL3]. }
  intros c3 HA3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3) as (ms3 & (m2 & m3 & RAF2 & RP2 & (t0' & t1' & t2' & a3' & a4' & a5' & a6'
              & a7' & t3' & t4' & t5' & t6' & F' & ->) & MU3 & WM3 & MI3 & CELL3) & HA3'). clear HA3.
  pose proof (vla_world_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp (pre ++ rest) S m1 m2 m3
                jp Σ1 ltac:(lia) HW0 MU1 WM1 FR1 VSp LVp FRSp SPp RAF2 RP2 MU3 WM3 MI3 CELL3)
    as (EN3 & FR3 & GZF3 & HC3 & VLA3 & AR3 & STK3 & CE1 & AG & WM03).
  (* the cell [A, A + S): addressable after the poison *)
  assert (ACC3 : forall mm, ART RT Σ1 mm -> acc asegs mm A S).
  { intros mm ARmm. apply (apois_acc RT AF Σ1 mm A S (rt_ceil RT Σ) (rt_vsh RT Σ) ARmm VSp);
      [rewrite CE1; lia | lia | lia | lia | exact CEIL1]. }
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof PUSH as (P1 & _ & _ & _ & _ & _ & _ & _ & _).
  (* the copy's source: the input left, in a live chunk, kept since the case's start *)
  destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2).
  assert (INL : In (p, n) (rt_live RT Σ1)) by (rewrite LVp; apply ICL; rewrite P1; exact IN).
  unfold gz_bytes in DATA0. rewrite map_app in DATA0. apply bytes_at_app in DATA0. destruct DATA0 as [_ DATA0].
  rewrite length_map in DATA0. fold (gz_bytes rest) in DATA0.
  replace (dp + Z.of_nat (length pre)) with dq in DATA0 by (unfold dq, zlen; lia).
  assert (LGB : Z.of_nat (length (gz_bytes cpy)) = len) by (unfold gz_bytes; rewrite length_map, LCP; lia).
  assert (DCPY3 : bytes_at asegs m3 dq (gz_bytes cpy)).
  { assert (DCPY : bytes_at asegs m0 dq (gz_bytes cpy)).
    { unfold cpy, gz_bytes. rewrite <- firstn_map. apply (bytes_at_firstnA m0 dq _ (Z.to_nat len) DATA0). }
    apply (bytes_at_agree asegs m0 m3 dq _ DCPY). intros x Hx. rewrite LGB in Hx.
    apply AG; [right; right; left; exists p, n; split; [apply ICL; rewrite P1; exact IN | lia] | lia | lia]. }
  assert (HF3 : hframe m3 sp1 f j0a j1a (le8 (wz file))).
  { unfold hframe. apply (rw_cells_agree_nw asegs m0 m3 sp1 _ HF0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply AG; [left; unfold USTACK_TOP; lia | lia | lia]. }
  pose proof (hframe_j2 m3 sp1 f (wz file) j0a j1a HF3) as H803.
  pose proof VLA3 as (jv & VL3).
  (* the fill and the '%' loop, to gzprintf's entry (GzAH/HarnessCase114F) *)
  eapply (c114_fill RT AF nstep Hnobs MSET MCPY _ s _ Σ1 PMc (cfg_model cf) c3 sp1 usp f lo S dq (zlen rest) len
            (Z.of_nat k) p n cpy (wz file) j0a j1a (le8 (wz file)) jv m3 gp tp t0' t1' t2' a3' a4' a5' a6' a7' (wz 2147450880) t3' t4' t5'
            t6' F' fc FDO MST HS S2h ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite SPp, SP0; unfold STACK_WIN; lia) RB
            eq_refl ltac:(lia) VL1 ltac:(lia) CPR ltac:(lia) ltac:(lia) INL ltac:(lia) ltac:(lia) DCPY3 AR3 MI3 STK3 VL3
            HF3 H803 ACC3 HA3').
  intros m3c c7 w0 w1 w2 x2 x3 x4 e5 e6 e7 w3 w4 w5 w6 F6 FL WMf MIc ARc STc SVc BYC WRc HA7.
  assert (STP : stk asegs m1 (sp1 - 4192) (sp1 - 96)).
  { pose proof (stk_of_rw_cells asegs m1 _ _ FR1) as SF. cbn [cells_size csize Nat.add] in SF.
    replace (sp1 - 4192 + Z.of_nat 4096) with (sp1 - 96) in SF by lia. exact SF. }
  rewrite LVp, FRSp in FL.
  pose proof (vla_world_preF (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp (pre ++ rest) S
                (sp1 - 4192) m1 m2 m3 m3c Σ1 ltac:(lia) HW0 MU1 WM1 STP ltac:(lia) ltac:(lia) VSp LVp FRSp SPp RAF2 RP2
                MU3 WM3 MI3 CELL3 FL WMf MIc ARc STc SVc)
    as (EN3c & FR3c & GZF3c & HC3c & VLA3c & _ & _ & _ & AGc & _).
  (* the format: the cell with no '%', up to its first NUL *)
  assert (ECL : cpy ++ repeat 0 (Z.to_nat (S - len)) = cell).
  { rewrite ECELL. f_equal. replace (Z.to_nat (S - len)) with (Z.to_nat (S - 1 - len) + 1)%nat by lia.
    rewrite repeat_app. reflexivity. }
  rewrite ECL in BYC.
  assert (LCELL : length cell = Z.to_nat S).
  { rewrite ECELL, !length_app, repeat_length, LCP. cbn [length]. lia. }
  assert (CELLR : Forall (fun x => 0 <= x < 256) cell).
  { rewrite ECELL. apply Forall_app. split; [exact CPR | apply Forall_app; split; [apply Forall_forall; intros y Hy;
      apply repeat_spec in Hy; lia | repeat constructor; lia]]. }
  assert (LAST : nth (Z.to_nat (S - 1)) cell 0 = 0).
  { rewrite ECELL. rewrite app_nth2 by (rewrite LCP; lia). rewrite LCP, app_nth2 by (rewrite repeat_length; lia).
    rewrite repeat_length. replace (Z.to_nat (S - 1) - Z.to_nat len - Z.to_nat (S - 1 - len))%nat with 0%nat by lia.
    reflexivity. }
  rewrite (pct_uptoA_all cell (Z.to_nat (S - 1)) ltac:(lia) LAST) in BYC.
  set (fmt := upto_nul (no_percent cell)) in *.
  assert (IN0 : In 0 (no_percent cell)).
  { rewrite ECELL. unfold no_percent. rewrite !map_app. apply in_or_app. right. apply in_or_app. right. left.
    reflexivity. }
  destruct (upto_nul_prefixA (no_percent cell) IN0) as (suf & ESUF). fold fmt in ESUF.
  assert (LNP : length (no_percent cell) = Z.to_nat S) by (unfold no_percent; rewrite length_map; exact LCELL).
  assert (LFMT : 0 <= zlen fmt <= S - 1).
  { pose proof LNP as L. rewrite ESUF, length_app in L. cbn [length] in L. unfold zlen. lia. }
  assert (FMTR : Forall (fun c => 0 < c < 256 /\ c <> 37) fmt)
    by exact (upto_nul_nopctA (no_percent cell) (no_percent_rangeA cell CELLR)).
  assert (FMTR' : Forall (fun c => 0 < c < 256) fmt)
    by (eapply Forall_impl; [| exact FMTR]; intros y [Hy _]; exact Hy).
  change (sp1 - 128 - vla_R S) with A in BYC, WRc.
  change (sp1 - 160 - vla_R S) with V in HA7.
  assert (BFMT : bytes_at asegs m3c A (gz_bytes (fmt ++ [0]))).
  { pose proof BYC as B. rewrite ESUF in B.
    replace (fmt ++ 0 :: suf) with ((fmt ++ [0]) ++ suf) in B by (rewrite <- app_assoc; reflexivity).
    unfold gz_bytes in B |- *. rewrite map_app in B. apply bytes_at_app in B. exact (proj1 B). }
  destruct (PFSF cell ltac:(unfold zlen; lia) CELLR) as (out & HO & HL). fold fmt in HO.
  assert (ZO : 0 <= zlen out) by (unfold zlen; lia).
  assert (ROOMs : gz_room r GzPrintf.SN_TEXT_MAX).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. unfold GzPrintf.SN_TEXT_MAX. lia. }
  pose proof (CR_PRINTF_A r (zlen out) ltac:(lia) ROOMs MOK API) as CC.
  assert (EAu : bv_unsigned (wz A) = A) by (apply unsigned_lit; lia).
  (* gzprintf by its A statement at the VLA's sp, the format the cell *)
  rewrite GBIND.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  { exact (GZPRINTF r file A fmt [] [x2; x3; x4; e5; e6; e7] out HO (vsh_textA fmt FMTR) HL ROOMs API). }
  { exact EN3c. }
  { split; [split; [exact GZF3c | reflexivity] |].
    split; [right; rewrite EVu; split; [exact BFMT |]; split; [exact FMTR' |];
            split; [unfold GzPrintf.FMT_LO; lia |]; split; [lia |]; split; [lia |];
            exact (pass1_nopctA fmt FMTR ltac:(lia)) |].
    split; [reflexivity |]. split; [reflexivity |]. split; [exact I |].
    apply (c11_pre_default (bv_unsigned (wz V)) A fmt [x2; x3; x4; e5; e6; e7]); [unfold GzPrintf.FMT_HI; lia |].
    split; [intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN)) |].
    destruct HC3c as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ve3 & ERR3)). exact (ex_intro _ ve3 ERR3). }
  { cbn [IcptSnA.str_bufs]. apply Forall_cons; [| apply Forall_nil]. intros Hn. split.
    - apply (acc_sub asegs m3c A S A (zlen fmt + 1) (ACC3 m3c ARc)); lia.
    - right; right; left. rewrite SPp, SP0. unfold STACK_WIN, USTACK_TOP. lia. }
  { rewrite EVu. pose proof (STKV FGzprintf). unfold FUZZ_STACK_GZ in *. lia. }
  { rewrite EVu, EV, RB. clear - S2h. unfold dfact in S2h. Z.div_mod_to_equations. lia. }
  { exact FRM. }
  { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
  { exact (pin_mat_stable PMc (cfg_model cf) MST). }
  { exact ARc. }
  { unfold call_ok. rewrite EVu, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact STc |]. split; [exact LOW |]. split; [lia |]. split; [lia |].
    rewrite EV, RB. clear - S2h. unfold dfact in S2h. Z.div_mod_to_equations. lia. }
  { rewrite EVu, CE1. lia. }
  { rewrite FRSp. exact BF. }
  { rewrite CRp. lia. }
  { rewrite LVp. exact BL. }
  { rewrite PC_PRINTF. exact HA7. }
  intros x s' cf' (Σ2 & HA4 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (ASTA_unpack RT Σ2 _ _ cf' HA4) as (ms4 & (POST & RAF4) & HA4'). clear HA4.
  destruct POST as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                    & F'' & fc'' & m4 & -> & FRM4 & EN4 & FRAME4 & _ & RES4).
  cbn [ms_mem] in RAF4.
  destruct x as [r' rr]. cbv beta iota.
  cbn [fst snd] in CR2.
  pose proof RES4 as ((RF4 & RNG4 & STEP4 & API4) & SK4 & ERRM4). cbn [fst snd] in RNG4, STEP4, API4, SK4.
  pose proof (SK4 (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                     cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as SZ4.
  pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r (r', rr) a0''
                GzPrintf.SN_TEXT_MAX GZF3c RF4 STEP4) as GZF4. cbn [fst] in GZF4.
  pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r r'
                GzPrintf.SN_TEXT_MAX GZF3c GZF4 STEP4 MOK) as MOK4.
  pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r r'
                GzPrintf.SN_TEXT_MAX k GZF3c GZF4 STEP4 ltac:(unfold GzPrintf.SN_TEXT_MAX; lia) ROOM) as HR4.
  (* the credit: gzprintf's charge within the handle's potential and the table's entry (CR_PRINTF_A), its refund
     covering the potential of the handle it returns (HPOT_BACK): the amortized line *)
  destruct ERRM4 as (ve4 & ERR4).
  assert (ERR4' : exists ve, rw_cells asegs m4 D_defs.ERRNO_A [C4 ve]) by (exists ve4; exact ERR4).
  pose proof errno_below as EBe. unfold SEGTOP_A in EBe.
  pose proof (HPOT_BACK s' m4 file r' GZF4 API4) as BK.
  assert (CR2' : rt_credit RT Σ1 - (hpot r + cr_of FGzprintf) + hpot r' <= rt_credit RT Σ2) by lia.
  apply VLA_CLOSE_A. cbv beta. rewrite GRET.
  (* the unpoison: the base back from the cell, then __asan_allocas_unpoison(V, sp1 - 96) at the VLA's sp *)
  pose proof RAF4 as (AR4 & MI4 & ST4). rewrite EVu in ST4.
  assert (AB4 : forall x : word, sp1 - 96 <= bv_unsigned x -> m4 x = m3c x).
  { intros x Hx. apply (L_above _ s s' m3c m4 (wz V) _ x FRAME4); [rewrite EVu; lia | apply errno_out; first [lia | unfold SEGTOP_A, D_defs.ERRNO_A, D_defs.TP_A in *; lia]]. }
  assert (CELL3c : rw_cells asegs m3c (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw asegs m3 m3c _ _ CELL3). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply FL; [left; unfold USTACK_TOP; lia | lia]. }
  assert (CELL4 : rw_cells asegs m4 (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw asegs m3c m4 _ _ CELL3c). intros x Hx. apply AB4. cbn [cells_size csize Nat.add] in Hx.
    lia. }
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf')); [exact mat_stable_true
    | exact (asta_pin RT Σ2 _ _ cf' HA4') | |].
  { intros ms <-. rewrite (ret_pc_even C114_RA4) by (unfold C114_RA4; lia).
    eapply c114_ret_printf; [exact CELL4 | lia | lia]. }
  intros c5 HA5.
  assert (COK4 : call_ok RT Σ2 m4 (wz V) lo).
  { unfold call_ok. rewrite EVu, SP2, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact ST4 |]. split; [exact LOW |]. split; [lia |]. split; [lia |].
    rewrite EV, RB. clear - S2h. unfold dfact in S2h. Z.div_mod_to_equations. lia. }
  assert (CE2 : rt_ceil RT Σ2 = V) by (rewrite (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1; reflexivity).
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) (cfg_model cf') c5 HA5).
  2: { destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c5 HA5) as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (AUNPOIS Σ2 (pin (fun _ => True) (cfg_model cf')) (wz C114_RA5) (wz V) gp tp t0'' t1'' t2'' (wz usp)
             (wz sp1) (wz V) (wz (sp1 - 96)) a2'' a3'' a4'' a5'' a6'' a7'' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880))
             (wz (Z.of_nat k)) (wz 0) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz A) (wz file) (wz (S - 1))
             t3'' t4'' t5'' t6'' F'' fc'' m4 V (sp1 - 96) lo (pin_mat_stable _ _ mat_stable_true) eq_refl eq_refl
             ltac:(rewrite EV, RB; clear - S2h; unfold dfact in S2h; Z.div_mod_to_equations; lia)
             ltac:(clear - S2h; unfold dfact in S2h; Z.div_mod_to_equations; lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite CE2; lia) AR4
             MI4 COK4). }
  { intros c0 E. exact E. }
  intros c6 (Σ3 & VSu & LV3 & FRS3 & SP3 & CR3 & AL3 & HA6).
  eexists Σ3, _. split; [exact HA6 |].
  (* the join *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ3 (fun _ => True) (cfg_model cf') _
            (fun ms => exists (t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F5 : bvmap 5 word)
                              (m5 : mem),
                 rt_after RT Σ3 (bv_unsigned (wz V)) lo m4 m5
                 /\ rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) m4 m5
                 /\ ms = MS (mkR (wz C114_RA5) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) v a1' a2' a3' a4'
                                 a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz 0)
                                 (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz A) (wz file)
                                 (wz 2147450880) t3' t4' t5' t6') F5 (wz loopP_join) fc'' None m5 (seg_rom asegs)));
    [exact mat_stable_true | exact HA6 | |].
  { intros ms (v & m5 & RET & RAF5 & RP5).
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F5 & ->).
    rewrite (ret_pc_even C114_RA5) by (unfold C114_RA5; lia).
    assert (HF5 : hframe m5 sp1 f j0a j1a (le8 (wz file))).
    { unfold hframe. apply (rw_cells_agree_nw asegs m0 m5 sp1 _ HF0). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      rewrite (RP5 x) by (rewrite EVu; left; unfold USTACK_TOP; lia).
      rewrite AB4 by lia.
      apply AGc; [left; unfold USTACK_TOP; lia | lia | lia]. }
    eapply evt_mono; [eapply c114_ret_unpoison; [exact HF5 | lia | lia] |].
    intros ms' E. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F5, m5.
    split; [exact RAF5 |]. split; [exact RP5 | symmetry; exact E]. }
  intros c8 Hc8.
  destruct (ASTA_unpack RT Σ3 _ _ c8 Hc8) as (ms8 & (u0 & u1 & u2 & v & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3
              & u4 & u5 & u6 & F5 & m5 & RAF5 & RP5 & ->) & Hc8'). clear Hc8.
  cbn [fst snd] in EN4.
  (* the world at the join: the call's footprint none, so its frame at the VLA's data with no bytes *)
  assert (ARR4 : GzReadContracts.rd_arr asegs m4 A 0).
  { exists (@nil byte). split; [reflexivity |].
    split; (split; [lia | split; [cbn [length]; lia | intros i Hi; cbn [length] in Hi; lia]]). }
  pose proof (c1_world_postE (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp pre rest S 0 (sp1 - 4192) m3c Σ1 s' m4
                Σ2 r' m5 Σ3 FGzprintf ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HW0 VSp LVp FRSp SPp CRp FR3c HC3c VLA3c CE1 AGc
                EN4 FRAME4 ERR4' RAF4 FRS2 CR2' SP2 VS2 LV2 GZF4 MOK4 API4 SZ4 ARR4 VSu LV3 FRS3 SP3 CR3 RAF5 RP5) as HW'.
  replace (Datatypes.S (1 - k)) with (2 - k)%nat in HW' by lia.
  cbn [fst snd].
  eapply join_afterA; [exact HW' | exact FRM4 | exact HR4 | exact (asta_true RT Σ3 _ _ _ Hc8')].
Qed.

(** 11/4 from the case's target, no byte left after the selector: a cell of 8 bytes. *)
Lemma c11_4A_0 : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b e : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> e mod 5 = 4 ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp [b; e] -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (byte_case_st 0x866cc sp1 usp f dp (Z.of_nat k) b [e] (wz file) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4
                       a5 a6 a7 s9v t3 t4 t5 t6 F fc m)) cf ->
  implMA asegs node nstep obsF (run_op_p gops hops gfuel r (GPrintfFmt (vla_peek 8 []))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen [b; e]) []) cf.
Proof using PFS_A HPOT_BACK CR_PRINTF_A GZPRINTF PC_PRINTF VLA_CLOSE_A VLA_OPEN_Z MCPY MSET AUNPOIS APOIS L_wr_env ZRIK ZRDK FDROP LAWK STKV HPOT0 STKB LV24 CRED L_csub PUSH CLAWS LAWS GRET GBIND PHI0 phi K C stack_of pc_of lv_of fk_of Hnobs AF wr_ok.
  intros until cf. intros HK HM HW FRM ROOM FDO MST HA.
  assert (SEL : evt asegs (fun ms => exists a2' : word,
                    ms = c11_sel_st sp1 usp f (Z.of_nat k) dp (zlen (@nil Z)) e (wz file) ra gp tp t0 t1 t2 a2' a3 a4
                           a5 a6 a7 (wz (zlen [b; e])) s9v t3 t4 t5 t6 F fc m)
                  (byte_case_st 0x866cc sp1 usp f dp (Z.of_nat k) b [e] (wz file) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6
                     a7 s9v t3 t4 t5 t6 F fc m))
    by (eapply c11_selA; eassumption).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC0 & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & MI & STK & _). pose proof STK as (LO0 & _ & _).
  destruct HC0 as ((j0 & j1 & j2 & HF) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  change [b; e] with ([b; e] ++ []) in HW.
  eapply (c114_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] [] 8 ra t0 t1 t2 a3 a4 a5 a6
            a7 (wz (zlen [b; e])) (wz dp) s9v t3 t4 t5 t6 (bvmap_set 15 (wz D_ONE) F) fc PMc _ cf HK ltac:(lia)
            ltac:(unfold zlen; cbn [length]; lia) HW FRM ROOM FDO MST HA).
  eapply evt_cut; [exact SEL |]. intros ms (a2' & ->).
  eapply evt_cut; [exact (c114_sel sp1 usp f (Z.of_nat k) dp (zlen (@nil Z)) e (wz file) ra gp tp t0 t1 t2 a2' a3 a4 a5
                            a6 a7 (wz (zlen [b; e])) s9v t3 t4 t5 t6 F fc m HM) |].
  intros ms1 <-.
  eapply evt_cut; [eapply (c114_spill sp1 usp f (Z.of_nat k) dp (zlen (@nil Z)) (wz file) j0 j1 j2); [exact HF
    | exact MI | lia | lia] |].
  intros ms2 (m0 & -> & MU0 & WM0 & MI0 & HF0).
  eapply evt_mono; [exact (c114_dec_0 sp1 usp f (Z.of_nat k) dp (wz file) ra gp tp t0 t1 t2 a2' a3 a4 a5 a6 a7
                             (wz (zlen [b; e])) s9v t3 t4 t5 t6 F fc m0) |].
  intros ms <-. exists m0, j0, j1, (wz 4), (wz 3), a2'.
  split; [reflexivity |]. split; [exact MU0 |]. split; [exact WM0 |]. split; [exact MI0 | exact HF0].
Qed.

(** 11/4 from the case's target with the size byte [e2]: a cell of [(e2 & 15) + 1] bytes. *)
Lemma c11_4A_e : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp b e e2 : Z) (d2 : list Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (PMc : Model -> Prop) (cf : config),
  (k <= 1)%nat -> e mod 5 = 4 ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: e :: e2 :: d2) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq (byte_case_st 0x866cc sp1 usp f dp (Z.of_nat k) b (e :: e2 :: d2) (wz file) ra gp tp t0 t1 t2 a0
                       a1 a2 a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m)) cf ->
  implMA asegs node nstep obsF (run_op_p gops hops gfuel r (GPrintfFmt (vla_peek (Z.land e2 15 + 1) d2))) s
    (at_joinA k (fs ++ [FGzprintf]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen [b; e; e2]) d2) cf.
Proof using PFS_A HPOT_BACK CR_PRINTF_A GZPRINTF PC_PRINTF VLA_CLOSE_A VLA_OPEN_Z MCPY MSET AUNPOIS APOIS L_wr_env ZRIK ZRDK FDROP LAWK STKV HPOT0 STKB LV24 CRED L_csub PUSH CLAWS LAWS GRET GBIND PHI0 phi K C stack_of pc_of lv_of fk_of Hnobs AF wr_ok.
  intros until cf. intros HK HM HW FRM ROOM FDO MST HA.
  assert (SEL : evt asegs (fun ms => exists a2' : word,
                    ms = c11_sel_st sp1 usp f (Z.of_nat k) dp (zlen (e2 :: d2)) e (wz file) ra gp tp t0 t1 t2 a2' a3 a4
                           a5 a6 a7 (wz (zlen (b :: e :: e2 :: d2))) s9v t3 t4 t5 t6 F fc m)
                  (byte_case_st 0x866cc sp1 usp f dp (Z.of_nat k) b (e :: e2 :: d2) (wz file) ra gp tp t0 t1 t2 a0 a1 a2
                     a3 a4 a5 a6 a7 s9v t3 t4 t5 t6 F fc m))
    by (eapply c11_selA; eassumption).
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & HC0 & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & MI & STK & _ & _ & _ & _ & _ & LOW & _).
  destruct HC0 as ((j0 & j1 & j2 & HF) & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as ER. cbv beta in ER.
  assert (Z1 : 0 < zlen (b :: e :: e2 :: d2)) by (unfold zlen; cbn [length]; lia).
  destruct (ACC Z1 2 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
  pose proof (bytes_at_nth1 asegs m dp (gz_bytes (b :: e :: e2 :: d2)) 2 (Z_to_bv 8 e2) DATA eq_refl) as BY.
  change (Z.of_nat 2) with 2 in BY.
  assert (SR : 1 <= Z.land e2 15 + 1 <= 16).
  { assert (EL : Z.land e2 15 = e2 mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
    pose proof (Z.mod_pos_bound e2 16 ltac:(lia)). lia. }
  change (b :: e :: e2 :: d2) with ([b; e; e2] ++ d2) in HW.
  eapply (c114_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e; e2] d2 (Z.land e2 15 + 1)
            ra t0 t1 t2 a3 a4 a5 a6 a7 (wz (zlen (b :: e :: e2 :: d2))) (wz dp) s9v t3 t4 t5 t6
            (bvmap_set 15 (wz D_ONE) F) fc PMc _ cf HK SR ltac:(unfold zlen; cbn [length]; lia) HW FRM ROOM FDO MST HA).
  eapply evt_cut; [exact SEL |]. intros ms (a2' & ->).
  eapply evt_cut; [exact (c114_sel sp1 usp f (Z.of_nat k) dp (zlen (e2 :: d2)) e (wz file) ra gp tp t0 t1 t2 a2' a3 a4
                            a5 a6 a7 (wz (zlen (b :: e :: e2 :: d2))) s9v t3 t4 t5 t6 F fc m HM) |].
  intros ms1 <-.
  eapply evt_cut; [eapply (c114_spill sp1 usp f (Z.of_nat k) dp (zlen (e2 :: d2)) (wz file) j0 j1 j2); [exact HF
    | exact MI | lia | lia] |].
  intros ms2 (m0 & -> & MU0 & WM0 & MI0 & HF0).
  (* the input and its shadow, below the stack: the store left them *)
  assert (BY0 : bytes_at asegs m0 (dp + 2) [Z_to_bv 8 e2]).
  { apply (bytes_at_transport asegs _ m m0 _ _ BY MU0). cbn [disjoint_from length]. split; [| exact I]. left.
    unfold zlen in DLO. cbn [length] in DLO. lia. }
  assert (SH0 : bytes_at asegs m0 (shad (dp + 2)) [bsh]).
  { apply (bytes_at_transport asegs _ m m0 _ _ SHB0 MU0). cbn [disjoint_from length]. split; [| exact I]. left.
    unfold shad, SHB. Z.div_mod_to_equations. lia. }
  eapply evt_mono; [exact (c114_dec_e lo usp sp1 f dp (Z.of_nat k) b e e2 d2 bsh (wz file) ra gp tp t0 t1 t2 a2' a3 a4 a5
                             a6 a7 s9v t3 t4 t5 t6 F fc m0 ER DPOS DLO ltac:(lia) ltac:(lia) BY0 SH0 SHOK) |].
  intros ms (a0' & a1' & ->). exists m0, j0, j1, a0', a1', a2'.
  split; [reflexivity |]. split; [exact MU0 |]. split; [exact WM0 |]. split; [exact MI0 | exact HF0].
Qed.

End Case114.
