(* SPDX-License-Identifier: MIT *)
                                                  
(* reloc_lits: moved to the unpatched link (gzA2gzB-a2) *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac
  Arr SysStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzB Require Import GzContractsB WalkB I_alloca GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessWalkS HarnessVlaK HarnessVlaW HarnessFStoreB HarnessCase1 HarnessCase2W HarnessCase2F.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Case2.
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
Hypothesis CR_C : 0 <= C.
Hypothesis CR_K : 0 <= K.
Hypothesis CR_phi : forall d, 0 <= phi d.
Hypothesis GBIND : forall A B (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis LAWS : env_laws bsegs addr env frame client.
Hypothesis CLAWS : client_laws env frame client.
Hypothesis PUSH : cl_push_laws addr env frame client cl_live cl_frames cl_push.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis CRED : credit_budget fk_of cr_of.
Hypothesis LV24 : forall fn, (lv_of fn <= 24)%nat.
Hypothesis STKB : forall fn, 0 <= stack_of fn /\ stack_of fn + 368 <= FUZZ_STACK_GZ.
Hypothesis HPOT0 : forall (s : St) (m : mem) (file : Z) (r : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r -> api_ok r -> 0 <= hpot r.
(** A VLA case calls from below the harness's sp: room for the largest VLA (case 19's 64 KiB) under every callee. *)
Hypothesis STKV : forall fn, stack_of fn + 0x10200 <= FUZZ_STACK_GZ.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.
(** The temp file's write facts off any env (HarnessEpiP's [L_wr_env]). *)
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Hypothesis APOIS : alloca_poison_contract RT.
Hypothesis AUNPOIS : allocas_unpoison_contract RT.
Hypothesis MSET : memset_icontract RT e_asan_memset.
Hypothesis MCPY : memcpy_icontract RT e_asan_memcpy.
(** The model's cell hooks on the ASan instance (GzInst/GzSt's [g_vla_open] / [g_vla_close]): a zero-filled cell
    gives [vla_bytes v []]; its end does nothing. *)
Hypothesis VLA_OPEN_Z : forall B (v : vla) (k : list Z -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA bsegs node nstep obsF (k (vla_bytes v [])) s Q cf ->
  implMA bsegs node nstep obsF (gbind gops (h_vla_open hops (VZero v)) k) s Q cf.
Hypothesis VLA_CLOSE_A : forall B (k : unit -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA bsegs node nstep obsF (k tt) s Q cf -> implMA bsegs node nstep obsF (gbind gops (h_vla_close hops) k) s Q cf.
Hypothesis PC_FWRITE : pc_of FGzfwrite = HW_GZFWRITE.
Hypothesis GZFWRITE : gzfwrite_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of C K phi PHI0.
Hypothesis CR_FWRITE_A : forall (f : option G) (n : Z), 0 <= n <= 256 -> gz_room f n -> mode_ok f -> api_ok f ->
  cr_byteso C K phi PHI0 (cr_of FGz_init) f n + cr_of FGz_error <= hpot f + cr_of FGzfwrite.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo C K phi f.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation at_joinA :=
  (at_joinA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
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

(** The case from 0x87050, where its size paths meet, for a cell of [sz * nit] bytes ([sz] and [nit] 1 to 16); the
    memory there is still the case's own (the both image stores into the frame only after this point, in
    [c2_pre]). *)
Lemma c2_main : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (sz nit : Z)
    (ra t0 t1 t2 a3 a6 a7 s5v s6v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (ms0 : machine_state) (cf : config),
  (k <= 1)%nat -> 1 <= sz <= 16 -> 1 <= nit <= 16 -> 0 < zlen pre ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  evt bsegs (fun ms => exists a0' a1' a2' : word,
      ms = c2_mid_st sp1 usp f (Z.of_nat k) (dp + zlen pre) (zlen rest) sz nit ra gp tp t0 t1 t2 a0' a1' a2'
             a3 a6 a7 s5v s6v s9v s10v s11v t3 t4 t5 t6 F fc m)
    ms0 ->
  implMA bsegs node nstep obsF (run_op_p gops hops gfuel r (GFwrite sz nit (vla_peek (sz * nit) rest))) s
    (at_joinA k (fs ++ [FGzfwrite]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf.
Proof using AF APOIS AUNPOIS CLAWS CRED CR_FWRITE_A GBIND GRET GZFWRITE HPOT0 HPOT_BACK Hnobs LAWK LAWS LV24 L_csub L_wr_env MCPY MSET PC_FWRITE PUSH STKB STKV VLA_CLOSE_A VLA_OPEN_Z ZRDK ZRIK.
  intros until cf. intros HK HSZ HNI HPRE HW FRM ROOM FDO MST HA WALK.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (pre ++ rest) FGzfwrite ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of hpot CRED (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp
                (pre ++ rest) FGzfwrite ltac:(lia) HW) as BCr.
  pose proof HW as (E0 & A0 & _ & _ & _ & _ & _ & HC0 & _ & DRNG & _ & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _ & _ & _ & INC & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  assert (HS : 1 <= sz * nit <= 256) by (first [clear - HSZ HNI; nia | nia]).
  set (S := sz * nit) in *. assert (ES : S = sz * nit) by reflexivity.
  pose proof (vla_R_facts S ltac:(lia)) as (RB1 & RB2).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_mono & L_above & _ & _).
  destruct HC0 as ((j0 & j16 & j1 & w8 & HF & HW8) & (vb & HV & VB) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP, STACK_WIN in S4, S5, LOW, W0.
  (* the input left, and the copy *)
  set (dq := dp + zlen pre) in *. assert (Edq : dq = dp + zlen pre) by reflexivity.
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  assert (ZPR : 0 < zlen (pre ++ rest)) by (rewrite ZA; lia).
  pose proof (vz_len_range S rest ltac:(lia)) as (VL1 & VL2).
  set (len := vz_len S rest) in *. assert (Elen : len = vz_len S rest) by reflexivity.
  set (cpy := firstn (Z.to_nat len) rest) in *.
  assert (LCP : length cpy = Z.to_nat len) by (unfold cpy; rewrite length_firstn; unfold zlen in VL2; lia).
  set (cell := vla_bytes (vla_peek S rest) []) in *.
  assert (ECELL : cell = cpy ++ repeat 0 (Z.to_nat (S - 1 - len)) ++ [0]) by exact (vzero_cell S rest ltac:(lia)).
  set (V := sp1 - 160 - vla_R S) in *. assert (EV : V = sp1 - 160 - vla_R S) by reflexivity.
  set (A := sp1 - 128 - vla_R S) in *. assert (EA : A = sp1 - 128 - vla_R S) by reflexivity.
  cbn [run_op_p].
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf) _
            (fun ms => exists (m0 m1 : mem) (jp : list byte),
                 ms = entry_st (wz C2_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz S) (wz 4080) a3
                        (wz sz) (wz nit) a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz A)
                        (wz S) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz sz) (wz V) t3 t4 t5 t6 F fc e_apoison m1
                 /\ munch [(sp1 + 16, sp1 + 24)] m m0 /\ wmono bsegs m m0 /\ mem_inv bsegs m0
                 /\ hframe16 m0 sp1 f (wz file) w8 (wz nit) j0 j1
                 /\ munch [(sp1 - 4192, sp1 - 96)] m0 m1 /\ wmono bsegs m0 m1 /\ mem_inv bsegs m1
                 /\ stk bsegs m1 lo (sp1 - 4192) /\ rw_cells bsegs m1 (sp1 - 4192) [C8 (wz 0); CB 4088 jp]));
    [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
  { intros ms <-. eapply evt_cut; [exact WALK |].
    intros ms1 (a0' & a1' & a2' & ->).
    eapply evt_cut; [eapply (c2_pre sp1 usp f (Z.of_nat k) dq (zlen rest) sz nit (wz file) w8 j0 j16 j1);
                     [exact HF | exact MI | first [clear - AL EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] | first [clear - AL EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]] |].
    intros ms2 (m0 & -> & MU0 & WM0 & MI0 & HF0).
    assert (ST0 : stk bsegs m0 lo (sp1 - 96)).
    { apply (stk_transport_disjoint bsegs _ m m0 lo (sp1 - 96) STK MU0 WM0). cbn [disjoint_from]. split; [lia | exact I]. }
    eapply evt_mono; [eapply (c2_vla sp1 usp lo f (Z.of_nat k) dq (zlen rest) sz nit); [lia | first [clear - AL DLO EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] | lia | first [clear - AL EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]
      | lia | lia | exact ST0 | exact MI0] |].
    intros ms3 (m1 & jp & -> & MU1 & WM1 & MI1 & ST1 & FR1). exists m0, m1, jp.
    split; [reflexivity |]. split; [exact MU0 |]. split; [exact WM0 |]. split; [exact MI0 |]. split; [exact HF0 |].
    split; [exact MU1 |]. split; [exact WM1 |]. split; [exact MI1 |]. split; [exact ST1 | exact FR1]. }
  intros c1 HA1.
  apply VLA_OPEN_Z. fold cell. cbv beta.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m0 & m1 & jp & -> & MU0 & WM0 & MI0 & HF0 & MU1 & WM1 & MI1
              & ST1 & FRP) & HA1'). clear HA1.
  (* the world across the count's store: HarnessFStoreB's hw_fstoreA, with the frame after the store
     ([hframe16_hframe]) and the fact about the cell at sp1 + 8 from the case's own world (HW8) *)
  pose proof (hframe16_hframe m0 sp1 f (wz file) w8 (wz nit) j0 j1 HF0) as HFh.
  assert (MU0' : munch [(sp1 + 16, sp1 + 16 + 8)] m m0) by (replace (sp1 + 16 + 8) with (sp1 + 24) by lia; exact MU0).
  pose proof (hw_fstoreA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) m0 (sp1 + 16) 8
                w8 j0 (le8 (wz nit)) j1 HW ltac:(lia) MU0' WM0 MI0 HFh HW8) as HW0.
  pose proof HW0 as (_ & _ & _ & _ & _ & _ & _ & _ & DATA & _ & ACC0 & _).
  pose proof (vla_poison_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp (pre ++ rest)
                S m1 jp HW0 ltac:(lia) MU1 WM1 MI1 ST1 FRP) as (A32 & SPA & CEIL1 & CEIL2 & AR1 & COK1).
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; first [clear - A32 AL CEIL1 CEIL2 EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]).
  (* the poison, by its contract *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ PMc (cfg_model cf) c1 HA1').
  2: { destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1') as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (APOIS Σ (pin PMc (cfg_model cf)) (wz C2_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz S)
             (wz 4080) a3 (wz sz) (wz nit) a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
             (wz A) (wz S) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz sz) (wz V) t3 t4 t5 t6 F fc m1 A S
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
                       ms = entry_st (wz C2_RA2) (wz V) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz A) (wz 0) (wz S)
                              a3' a4' a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                              (wz A) (wz S) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz sz) (wz V)
                              t3' t4' t5' t6' F' fc e_asan_memset m3)
                 /\ munch [(sp1 + 128, sp1 + 136)] m2 m3 /\ wmono bsegs m2 m3 /\ mem_inv bsegs m3
                 /\ rw_cells bsegs m3 (sp1 + 128) [C8 (wz V)]
                 /\ hframe16 m3 sp1 f (wz file) w8 (wz nit) j0 j1)); [exact MST | exact HA2 | |].
  { intros ms (v & m2 & RET & RAF2 & RP2).
    destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite (ret_pc_even C2_RA1) by (unfold C2_RA1; lia).
    pose proof RAF2 as (_ & MI2 & _ & _).
    assert (AG12 : forall x : word, sp1 - 96 <= bv_unsigned x < 2 ^ 47 -> m2 x = m0 x).
    { intros x Hx. rewrite RP2 by (rewrite EVu; left; unfold USTACK_TOP; lia). apply MU1. cbn [outside].
      split; [lia | exact I]. }
    assert (HF2 : hframe16 m2 sp1 f (wz file) w8 (wz nit) j0 j1).
    { unfold hframe16 in HF0 |- *. apply (rw_cells_agree_nw bsegs m0 m2 sp1 _ HF0). intros x Hx. apply AG12.
      cbn [cells_size csize Nat.add] in Hx. first [clear - A32 AL CEIL1 CEIL2 EA ES EUS EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]. }
    assert (HV2 : rw_cells bsegs m2 (sp1 + 128) [C8 (wz vb)]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ HV). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
      rewrite AG12 by first [clear - A32 AL CEIL1 CEIL2 EA ES EUS EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]. apply MU0. cbn [outside]. split; [lia | exact I]. }
    eapply evt_mono; [eapply (c2_store_memset sp1 usp f V A vb S (wz file) w8 (wz nit) j0 j1); [exact HF2
      | exact HV2 | exact MI2 | first [clear - EA ES EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | first [clear - A32 AL CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia] | first [clear - A32 AL CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]] |].
    intros ms' (m3 & -> & MU3 & WM3 & MI3 & CELL3 & HF3). exists m2, m3.
    split; [exact RAF2 |]. split; [exact RP2 |].
    split; [exists t0', t1', t2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity |].
    split; [exact MU3 |]. split; [exact WM3 |]. split; [exact MI3 |]. split; [exact CELL3 | exact HF3]. }
  intros c3 HA3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3) as (ms3 & (m2 & m3 & RAF2 & RP2 & (t0' & t1' & t2' & a3' & a4' & a5' & a6'
              & a7' & t3' & t4' & t5' & t6' & F' & ->) & MU3 & WM3 & MI3 & CELL3 & HF3) & HA3'). clear HA3.
  pose proof (vla_world_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp (pre ++ rest) S m1 m2 m3
                jp Σ1 ltac:(lia) HW0 MU1 WM1 FRP VSp LVp FRSp SPp RAF2 RP2 MU3 WM3 MI3 CELL3)
    as (EN3 & FR3 & GZF3 & HC3 & VLA3 & AR3 & STK3 & CE1 & AG & WM03).
  (* the cell [A, A + S): addressable after the poison *)
  assert (ACC3 : forall mm, ART RT Σ1 mm -> acc bsegs mm A S).
  { intros mm ARmm. apply (apois_acc RT AF Σ1 mm A S (rt_ceil RT Σ) (rt_vsh RT Σ) ARmm VSp);
      [rewrite CE1; lia | first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | lia | first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | exact CEIL1]. }
  pose proof EN as (ENV & TP & OWN & ICL & IFR & LENO).
  pose proof PUSH as (P1 & _ & _ & _ & _ & _ & _ & _ & _).
  (* the copy's source: the input left, in a live chunk, kept since the case's start *)
  destruct (INC ltac:(lia)) as (p & n & IN & Q1 & Q2).
  assert (INL : In (p, n) (rt_live RT Σ1)) by (rewrite LVp; apply ICL; rewrite P1; exact IN).
  unfold gz_bytes in DATA. rewrite map_app in DATA. apply bytes_at_app in DATA. destruct DATA as [_ DATA].
  rewrite length_map in DATA. fold (gz_bytes rest) in DATA.
  replace (dp + Z.of_nat (length pre)) with dq in DATA by (unfold dq, zlen; lia).
  assert (LGB : Z.of_nat (length (gz_bytes cpy)) = len) by (unfold gz_bytes; rewrite length_map, LCP; lia).
  assert (DCPY3 : bytes_at bsegs m3 dq (gz_bytes cpy)).
  { assert (DCPY : bytes_at bsegs m0 dq (gz_bytes cpy)).
    { unfold cpy, gz_bytes. rewrite <- firstn_map. apply (bytes_at_firstnA m0 dq _ (Z.to_nat len) DATA). }
    apply (bytes_at_agree bsegs m0 m3 dq _ DCPY). intros x Hx. rewrite LGB in Hx.
    apply AG; [right; right; left; exists p, n; split; [apply ICL; rewrite P1; exact IN | first [clear - AL EA ES EUS EV EVu Edq HS HSZ Hx LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL2 W0 ZA ZP; lia | lia]] | first [clear - A32 AL CE1 CEIL1 CEIL2 DLO EA ES EUS EV EVu Edq HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL2 W0 ZA; lia | lia] | first [clear - A32 AL CE1 CEIL1 CEIL2 DLO EA ES EUS EV EVu Edq HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL2 W0 ZA; lia | lia]]. }
  pose proof VLA3 as (jv & VL3).
  (* the fill: memset, memcpy, the NUL, to gzfwrite's entry (GzBH/HarnessCase2F); its frame premise hframe16 is
     HF3, from c2_pre's store through c2_store_memset *)
  eapply (c2_fill RT AF nstep Hnobs MSET MCPY _ s _ Σ1 PMc (cfg_model cf) c3 sp1 usp f lo S sz nit dq (zlen rest) len
            (Z.of_nat k) p n cpy (wz file) w8 j0 j1 jv m3 gp tp t0' t1' t2' a3' a4' a5' a6' a7' t3' t4'
            t5' t6' F' fc FDO MST ltac:(lia) S2 ltac:(first [clear - DLO EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ltac:(first [clear - A32 AL CE1 CEIL1 CEIL2 DLO EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]) ltac:(first [clear - A32 AL CE1 CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia])
            ltac:(rewrite SPp, SP0; unfold STACK_WIN; lia) eq_refl ltac:(first [clear - DLEN DLO EA ES EV Edq Elen HPRE HS HSZ LO0 LOW Q2 RB1 RB2 S1 S2 S3 S4 S5 VL2 W0 ZA ZP ZPR ZR; lia | lia]) VL1 ltac:(first [clear - BF BL EA ES EV Elen HS HSZ LCP LENO LGB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 VL1 VL2 W0; lia | lia]) ltac:(first [clear - DPOS EA ES EV Edq HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0 ZP; lia | lia]) ltac:(first [clear - DLO EA ES EV Edq Elen HS HSZ LCP LGB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB VL1 VL2 W0 ZA; lia | lia]) INL
            ltac:(first [clear - EA ES EV Edq HS HSZ LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 W0 ZP; lia | lia]) ltac:(first [clear - EA ES EV Edq Elen HS HSZ LCP LGB LO0 LOW Q1 Q2 RB1 RB2 S1 S2 S3 S4 S5 VL1 VL2 W0 ZA; lia | lia]) DCPY3 AR3 MI3 STK3 VL3 HF3 ACC3 HA3').
  intros m3c c7 w0 w1 w2 e4 e5 e6 e7 w3 w4 w5 w6 F6 FL WMf MIc ARc STc SVc BYC WRc HA7.
  assert (STP : stk bsegs m1 (sp1 - 4192) (sp1 - 96)).
  { pose proof (stk_of_rw_cells bsegs m1 _ _ FRP) as SF. first [change (cells_size _) with 4096%nat in SF | cbn [cells_size csize Nat.add] in SF].
    replace (sp1 - 4192 + Z.of_nat 4096) with (sp1 - 96) in SF by lia. exact SF. }
  rewrite LVp, FRSp in FL.
  pose proof (vla_world_preF (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp (pre ++ rest) S
                (sp1 - 4192) m1 m2 m3 m3c Σ1 ltac:(lia) HW0 MU1 WM1 STP ltac:(first [clear - A32 AL CE1 CEIL1 CEIL2 DLO EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]) ltac:(lia) VSp LVp FRSp SPp RAF2
                RP2 MU3 WM3 MI3 CELL3 FL WMf MIc ARc STc SVc)
    as (EN3c & FR3c & GZF3c & HC3c & VLA3c & _ & _ & _ & AGc & _).
  (* gzfwrite's buffer: the whole cell *)
  change (sp1 - 128 - vla_R S) with A in BYC, WRc.
  change (sp1 - 160 - vla_R S) with V in HA7.
  rewrite <- ECELL in BYC.
  assert (CELLR : Forall (fun x => 0 <= x < 256) cell).
  { rewrite ECELL. apply Forall_app. split; [| apply Forall_app; split; [apply Forall_forall; intros y Hy;
      apply repeat_spec in Hy; lia | repeat constructor; lia]].
    unfold cpy. apply Forall_app in DRNG. destruct DRNG as [_ DR]. apply Forall_forall. intros y Hy.
    apply (proj1 (Forall_forall _ _) DR). rewrite <- (firstn_skipn (Z.to_nat len) rest). apply in_or_app. left.
    exact Hy. }
  assert (LCELL : zlen cell = S).
  { unfold zlen. rewrite ECELL, !length_app, repeat_length, LCP. cbn [length]. first [clear - A32 CE1 CEIL1 CEIL2 EA ES EV Elen HS HSZ LCP LGB LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SPA VL1 VL2 W0; lia | lia]. }
  assert (ROOMs : gz_room r S).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
  pose proof (CR_FWRITE_A r S ltac:(lia) ROOMs MOK API) as CC.
  (* gzfwrite by its A statement at the VLA's sp *)
  rewrite GBIND.
  eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
  { exact (GZFWRITE r file A sz nit cell ltac:(lia) ltac:(lia) ltac:(first [clear - EA ES EV HNI HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]) ltac:(first [clear - DLEN DLO EA ES EV Edq HNI HPRE HS HSZ LCELL LO0 LOW Q2 RB1 RB2 S1 S2 S3 S4 S5 VL2 W0 ZA ZP ZPR ZR; lia | lia]) ROOMs API
             (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW)). }
  { exact EN3c. }
  { split; [exact BYC |]. split; [exact CELLR |]. split; [reflexivity |]. split; [reflexivity |].
    split; [reflexivity |]. split; [split; [exact GZF3c | reflexivity] |].
    split; [intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ (proj1 EN)) |].
    split; [rewrite EVu; lia |]. split; [first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] |]. split; [first [clear - DLEN DLO EA ES EV Edq HPRE HS HSZ LCELL LO0 LOW Q2 RB1 RB2 S1 S2 S3 S4 S5 VL2 W0 ZA ZP ZPR ZR; lia | lia] |].
    destruct HC3c as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ve3 & ERR3)). exact (ex_intro _ ve3 ERR3). }
  { apply Forall_cons; [| apply Forall_nil]. intros Hn. split.
    - apply (acc_sub bsegs m3c A S A S (ACC3 m3c ARc)); lia.
    - right; right; left. rewrite SPp, SP0. unfold STACK_WIN, USTACK_TOP. first [clear - BC BCr BF BL CE1 CEIL1 CRp EA ES EV F3 HNI HS HSZ Hn LENO LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SP0 SPp W0; lia | lia]. }
  { rewrite EVu. pose proof (STKV FGzfwrite). unfold FUZZ_STACK_GZ in *. first [clear - BC BCr BF BL CC DLO EA ES EV EVu H HS HSZ LO0 LOW PC_FWRITE RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]. }
  { rewrite EVu, EV. clear - S2 RB2. Z.div_mod_to_equations. lia. }
  { exact FRM. }
  { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
  { exact (pin_mat_stable PMc (cfg_model cf) MST). }
  { exact ARc. }
  { unfold call_ok. rewrite EVu, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact STc |]. split; [exact LOW |]. split; [first [clear - DLO EA ES EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] |]. split; [first [clear - EA ES EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] |].
    rewrite EV. clear - S2 RB2. Z.div_mod_to_equations. lia. }
  { rewrite EVu, CE1. lia. }
  { rewrite FRSp. exact BF. }
  { rewrite CRp. change (sz * nit) with S. lia. }
  { rewrite LVp. exact BL. }
  { rewrite PC_FWRITE. exact HA7. }
  intros x s' cf' (Σ2 & HA4 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (ASTA_unpack RT Σ2 _ _ cf' HA4) as (ms4 & (POST & RAF4) & HA4'). clear HA4.
  destruct POST as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                    & F'' & fc'' & m4 & -> & FRM4 & EN4 & FRAME4 & _ & RES4).
  cbn [ms_mem] in RAF4.
  destruct x as [r' rr]. cbv beta iota.
  cbn [fst snd] in CR2. change (sz * nit) with S in CR2.
  pose proof RES4 as ((RF4 & RNG4 & STEP4 & API4) & SK4 & ERRM4). cbn [fst snd] in RNG4, STEP4, API4, SK4.
  destruct ERRM4 as (ve4 & ERR4).
  assert (ERR4' : exists ve, rw_cells bsegs m4 D_defs.ERRNO_A [C4 ve]) by (exists ve4; exact ERR4).
  pose proof errno_below as EBe. unfold SEGTOP_A in EBe.
  pose proof (SK4 (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                     cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as SZ4.
  pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r (r', rr) a0'' S
                GZF3c RF4 STEP4) as GZF4. cbn [fst] in GZF4.
  pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r r' S GZF3c
                GZF4 STEP4 MOK) as MOK4.
  pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3c s' m4 file r r' S k GZF3c
                GZF4 STEP4 ltac:(lia) ROOM) as HR4.
  destruct RF4 as (A04 & _).
  (* the credit: gzfwrite's charge within the handle's potential and the table's entry (CR_FWRITE_A), its refund
     covering the potential of the handle it returns (HPOT_BACK): the amortized line *)
  pose proof (HPOT_BACK s' m4 file r' GZF4 API4) as BK.
  assert (CR2' : rt_credit RT Σ1 - (hpot r + cr_of FGzfwrite) + hpot r' <= rt_credit RT Σ2) by lia.
  apply VLA_CLOSE_A. cbv beta. rewrite GRET.
  (* the unpoison: the base back from the cell, then __asan_allocas_unpoison(V, sp1 - 96) at the VLA's sp *)
  pose proof RAF4 as (AR4 & MI4 & ST4). rewrite EVu in ST4.
  assert (AB4 : forall x : word, sp1 - 96 <= bv_unsigned x -> m4 x = m3c x).
  { intros x Hx. apply (L_above _ s s' m3c m4 (wz V) _ x FRAME4); [rewrite EVu; lia | apply errno_out; first [first [clear - AL EA EBe ES EUS EV EVu HS HSZ Hx LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia] | unfold SEGTOP_A, D_defs.ERRNO_A, D_defs.TP_A in *; lia]]. }
  assert (CELL3c : rw_cells bsegs m3c (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw bsegs m3 m3c _ _ CELL3). intros x Hx. cbn [cells_size csize Nat.add] in Hx.
    apply FL; [left; unfold USTACK_TOP; first [clear - A32 AL CC CE1 CEIL1 CEIL2 CR2 EA ES EUS EV EVu Elen HS HSZ Hx LCELL LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL1 W0; lia | lia] | first [clear - A32 AL CC CE1 CEIL1 CEIL2 CR2 EA ES EUS EV EVu Elen HS HSZ Hx LCELL LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA VL1 W0; lia | lia]]. }
  assert (CELL4 : rw_cells bsegs m4 (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw bsegs m3c m4 _ _ CELL3c). intros x Hx. apply AB4. cbn [cells_size csize Nat.add] in Hx.
    lia. }
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf')); [exact mat_stable_true
    | exact (asta_pin RT Σ2 _ _ cf' HA4') | |].
  { intros ms <-. rewrite (ret_pc_even C2_RA4) by (unfold C2_RA4; first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]). eapply c2_ret_fwrite; [exact CELL4 | first [clear - A32 AL CE1 CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia] | first [clear - A32 AL CE1 CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]]. }
  intros c5 HA5.
  assert (COK4 : call_ok RT Σ2 m4 (wz V) lo).
  { unfold call_ok. rewrite EVu, SP2, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact ST4 |]. split; [exact LOW |]. split; [first [clear - DLO EA ES EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia] |]. split; [first [clear - EA ES EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] |].
    rewrite EV. clear - S2 RB2. Z.div_mod_to_equations. lia. }
  assert (CE2 : rt_ceil RT Σ2 = V) by (rewrite (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1; reflexivity).
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) (cfg_model cf') c5 HA5).
  2: { destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c5 HA5) as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (AUNPOIS Σ2 (pin (fun _ => True) (cfg_model cf')) (wz C2_RA5) (wz V) gp tp t0'' t1'' t2'' (wz usp) (wz sp1)
             (wz V) (wz (sp1 - 96)) a2'' a3'' a4'' a5'' a6'' a7'' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880))
             (wz (Z.of_nat k)) a0'' (wz S) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz sz) (wz (S - 1))
             t3'' t4'' t5'' t6'' F'' fc'' m4 V (sp1 - 96) lo (pin_mat_stable _ _ mat_stable_true) eq_refl eq_refl
             ltac:(rewrite EV; clear - S2 RB2; Z.div_mod_to_equations; lia)
             ltac:(clear - S2; Z.div_mod_to_equations; lia) ltac:(first [clear - CE2 DLO EA ES EV EVu HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB W0; lia | lia]) ltac:(lia) ltac:(first [clear - A32 AL CE1 CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]) ltac:(rewrite CE2; lia)
             AR4 MI4 COK4). }
  { intros c0 E. exact E. }
  intros c6 (Σ3 & VSu & LV3 & FRS3 & SP3 & CR3 & AL3 & HA6).
  eexists Σ3, _. split; [exact HA6 |].
  (* the join or the exit *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ3 (fun _ => True) (cfg_model cf') _
            (fun ms => exists (t0' t1' t2' v a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F5 : bvmap 5 word)
                              (m5 : mem),
                 rt_after RT Σ3 (bv_unsigned (wz V)) lo m4 m5
                 /\ rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) m4 m5
                 /\ ms = (if rr =? 0
                          then MS (mkR (wz C2_RA5) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) v a1' a2' a3' a4'
                                       a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz rr)
                                       (wz S) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz (-1)) (wz (S - 1))
                                       t3' t4' t5' t6') F5 (wz loopP_exit) fc'' None m5 (seg_rom bsegs)
                          else MS (mkR (wz C2_RA5) (wz (sp1 - 96)) gp tp t0' t1' t2' (wz usp) (wz sp1) v a1' a2' a3' a4'
                                       a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz rr)
                                       (wz S) (wz JT_P) (wz dq) (wz (sp1 - 96)) (wz sz) (wz (S - 1))
                                       t3' t4' t5' t6') F5 (wz loopP_join) fc'' None m5 (seg_rom bsegs))));
    [exact mat_stable_true | exact HA6 | |].
  { intros ms (v & m5 & RET & RAF5 & RP5).
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F5 & ->).
    rewrite (ret_pc_even C2_RA5) by (unfold C2_RA5; first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia]).
    rewrite A04, gzw_wz.
    eapply evt_mono; [eapply c2_ret_unpoison; [first [clear - A32 AL CE1 CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia] | first [clear - A32 AL CE1 CEIL1 CEIL2 EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia] | exact RNG4] |].
    intros ms' E. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F5, m5.
    split; [exact RAF5 |]. split; [exact RP5 | symmetry; exact E]. }
  intros c8 Hc8.
  destruct (ASTA_unpack RT Σ3 _ _ c8 Hc8) as (ms8 & (u0 & u1 & u2 & v & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3
              & u4 & u5 & u6 & F5 & m5 & RAF5 & RP5 & ->) & Hc8'). clear Hc8.
  cbn [fst snd] in EN4.
  (* the world at the join: the call's footprint errno (zlib 1.4), its cell back in the post: HarnessCase1's
     c1_world_postE *)
  assert (ARR4 : GzReadContracts.rd_arr bsegs m4 A 0).
  { exists (@nil byte). split; [reflexivity |].
    split; (split; [first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | split; [cbn [length]; first [clear - EA ES EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia] | intros i Hi; cbn [length] in Hi; lia]]). }
  pose proof (c1_world_postE (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m0 Σ r file dp pre rest S 0 (sp1 - 4192)
                m3c Σ1 s' m4 Σ2 r' m5 Σ3 FGzfwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(first [clear - A32 AL CE1 CEIL1 CEIL2 DLO EA ES EUS EV HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 SKB SPA W0; lia | lia]) ZPR HW0 VSp LVp FRSp SPp CRp
                FR3c HC3c VLA3c CE1 AGc EN4 FRAME4 ERR4' RAF4 FRS2 CR2' SP2 VS2 LV2 GZF4 MOK4 API4 SZ4 ARR4 VSu LV3 FRS3
                SP3 CR3 RAF5 RP5) as HW'.
  replace (Datatypes.S (1 - k)) with (2 - k)%nat in HW' by first [clear - EA ES EV HK HS HSZ LO0 LOW RB1 RB2 S1 S2 S3 S4 S5 W0; lia | lia].
  cbn [fst snd].
  revert Hc8'. destruct (rr =? 0); intros Hc8'.
  - eapply join_stopA; [exact HW' | exact FRM4 | exact HR4 | exact (asta_true RT Σ3 _ _ _ Hc8')].
  - eapply join_afterA; [exact HW' | exact FRM4 | exact HR4 | exact (asta_true RT Σ3 _ _ _ Hc8')].
Qed.

(** Case 2, gzfwrite(cell, sz, nitems, file): [sz] and [nitems] each the next operand byte's low four bits plus 1,
    or 8 with no byte left; the cell of [sz * nitems] bytes a zero-filled VLA (harness patch 03) holding the input's
    next bytes and the harness's NUL. *)
Lemma case2A : case_stmtA 2.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 2)) with (wz 0x86b5c) in HA.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & _ & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4
                    & S5 & _ & _ & _ & _ & _ & MI & STK & _ & _ & _ & _ & _ & LOW & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof STK as (LO0 & _ & _).
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  cbn [calls_of].
  destruct d' as [|e [|e2 d2]].
  - (* no byte left: 8 items of 8 *)
    cbn [dec_op_body size16_or8 byte_map fst snd].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    change (b :: []) with ([b] ++ []) in HW.
    eapply (c2_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] [] 8 8 ra t0 t1 t2
              (wz 2147450880) a6 a7 (wz (zlen [b])) s6v (wz dp) s10v s11v t3 t4 t5 t6 F fc PMc _ cf HK ltac:(lia)
              ltac:(lia) ltac:(unfold zlen; cbn [length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [exact (c2_dec_0 sp1 usp f dp (Z.of_nat k) b ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
                               t3 t4 t5 t6 F fc m) |].
    intros ms <-. exists a0, a1, a2. reflexivity.
  - (* one byte e: (e & 15) + 1 bytes, 8 items *)
    cbn [dec_op_body size16_or8 byte_map fst snd].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (SR : 1 <= Z.land e 15 + 1 <= 16).
    { assert (EL : Z.land e 15 = e mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
      pose proof (Z.mod_pos_bound e 16 ltac:(lia)). lia. }
    assert (Z1 : 0 < zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes [b; e]) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    replace (dp + zlen [b; e] - zlen (@nil Z)) with (dp + zlen [b; e]) by (change (zlen (@nil Z)) with 0; lia).
    change [b; e] with ([b; e] ++ []) in HW.
    eapply (c2_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] [] (Z.land e 15 + 1) 8 ra t0
              t1 t2 (wz 2147450880) a6 a7 (wz (zlen [b; e])) s6v (wz dp) s10v s11v t3 t4 t5 t6 F fc PMc _ cf HK SR
              ltac:(lia) ltac:(unfold zlen; cbn [length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [eapply (c2_dec_1 lo usp sp1 f dp (Z.of_nat k) b e bsh); first [eassumption | lia] |].
    intros ms (a0' & a1' & a2' & ->). exists a0', a1', a2'. reflexivity.
  - (* two bytes e, e2: (e & 15) + 1 bytes, (e2 & 15) + 1 items *)
    cbn [dec_op_body size16_or8 byte_map fst snd].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as ER2. cbv beta in ER2.
    assert (SR : 1 <= Z.land e 15 + 1 <= 16).
    { assert (EL : Z.land e 15 = e mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
      pose proof (Z.mod_pos_bound e 16 ltac:(lia)). lia. }
    assert (SR2 : 1 <= Z.land e2 15 + 1 <= 16).
    { assert (EL : Z.land e2 15 = e2 mod 16) by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
      pose proof (Z.mod_pos_bound e2 16 ltac:(lia)). lia. }
    assert (Z1 : 0 < zlen (b :: e :: e2 :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    destruct (ACC Z1 2 ltac:(unfold zlen; cbn [length]; lia)) as (bsh2 & SHB2 & SHOK2).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: e2 :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: e2 :: d2)) 2 (Z_to_bv 8 e2) DATA eq_refl) as BY2.
    change (Z.of_nat 1) with 1 in BY. change (Z.of_nat 2) with 2 in BY2.
    replace (dp + zlen (b :: e :: e2 :: d2) - zlen d2) with (dp + zlen [b; e; e2]) by (unfold zlen; cbn [length]; lia).
    change (b :: e :: e2 :: d2) with ([b; e; e2] ++ d2) in HW.
    eapply (c2_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e; e2] d2 (Z.land e 15 + 1)
              (Z.land e2 15 + 1) ra t0 t1 t2 (wz 2147450880) a6 a7 (wz (zlen (b :: e :: e2 :: d2))) s6v (wz dp) s10v s11v
              t3 t4 t5 t6 F fc PMc _ cf HK SR SR2 ltac:(unfold zlen; cbn [length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [eapply (c2_dec_2 lo usp sp1 f dp (Z.of_nat k) b e e2 d2 bsh bsh2);
                      first [eassumption | lia] |].
    intros ms (a0' & a1' & a2' & ->). exists a0', a1', a2'. reflexivity.
Qed.

End Case2.
