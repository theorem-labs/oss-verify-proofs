(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessCase19 — the switch's case 19, gzfread(cell, sz, n, file), on gzio_fuzzer's PATCHED ASan+UBSan
    harness (the both image)

    The operation is MHarnessP's [GFread sz n]: a cell of [vsz_fread sz n] bytes (harness patch 01: 1 when either is
    0, else [sz * n], up to 65025), gzfread into it, the cell's end; the result is dropped, so the call always goes
    on.  On the machine the cell is a VLA below the harness's sp, probed page by page (GzBH/HarnessCase19W's walks);
    g14a's cell is [n * sz + 1] bytes, and the model's bytes are its prefix.
    - [c19_main]: from the state where the three size paths meet (0x87164), for any [sz] and [n]: the cell's size,
      the model's cell ([VLA_OPEN_NA]), the VLA and its probe stores, the poison by its contract ([APOIS]), the base
      stored in the frame's last-VLA cell, gzfread by its A statement at the VLA's sp, the unpoison ([AUNPOIS]), the
      cell's end ([VLA_CLOSE_A]), and the join; the world at gzfread's entry and at the join by GzBH/HarnessVlaW's
      general forms, with the probes' range the whole stack [lo, sp1 - 96).  The premise [0 < zlen (pre ++ rest)]
      (the operation's own byte is in the input: HarnessVlaW's [vla_world_postG] needs it for the frame's cell at
      sp1 + 8) is discharged by [case19A] from the case's input.
    - Section hypotheses: case 3's, with gzfread's A statement and entry for gzread's. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface D_defs D_kit D_clx I_lift I_lkit Zh_kit ZA_kit R_glue_defs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB GzReadContractsB I_alloca GzKeepB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessKitB HarnessWalkS HarnessVlaK HarnessVlaW HarnessCase19W.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section Case19.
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
Variable rd_eof : St -> Z -> Prop.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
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
(** A call whose post keeps the handle's potential fields ([GzAW/GzPotA.pot_keep]) leaves no more potential
    (the instance: [GzPotA.pot_keep_le]). *)
Hypothesis HPOT_KEEP : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> hpot f1 <= hpot f0.
(** A VLA case calls from below the harness's sp: room for the largest VLA (this case's 64 KiB) under every callee. *)
Hypothesis STKV : forall fn, stack_of fn + 0x10200 <= FUZZ_STACK_GZ.
Hypothesis LAWK : law_A_keep addr env frame cl_live cl_frames RT.
Hypothesis FDROP : law_fdropA addr env frame cl_live cl_frames RT.
Hypothesis ZRDK : zrd_keep_law bsegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law bsegs addr zri iblocks.
(** A frame's own stack below its sp, down to a lower sp, is client memory there (plain L_cframe of projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzH/HarnessCaseR.v):
    the VLA a callee reads into. *)
Hypothesis L_cframeA : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
(** The temp file's fd facts off any env (HarnessEpiP's [L_rd_env]). *)
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
(** The runtime's alloca calls (GzA/I_alloca). *)
Hypothesis APOIS : alloca_poison_contract RT.
Hypothesis AUNPOIS : allocas_unpoison_contract RT.
(** The model's cell hooks on the ASan instance (GzInst/GzSt's [g_vla_open] / [g_vla_close]): a cell that is never
    initialized gives any bytes; its end does nothing. *)
Hypothesis VLA_OPEN_NA : forall B (n : Z) (k : list Z -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  (forall bs, implMA bsegs node nstep obsF (k bs) s Q cf) ->
  implMA bsegs node nstep obsF (gbind gops (h_vla_open hops (VNone n)) k) s Q cf.
Hypothesis VLA_CLOSE_A : forall B (k : unit -> @M St B) s (Q : B -> St -> config -> Prop) cf,
  implMA bsegs node nstep obsF (k tt) s Q cf -> implMA bsegs node nstep obsF (gbind gops (h_vla_close hops) k) s Q cf.
(** gzfread's entry and its A statement. *)
Hypothesis PC_FREAD : pc_of FGzfread = HW_GZFREAD.
Hypothesis GZFREAD : gzfread_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
  frame client cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.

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
Local Notation rd_buf := (GzReadContracts.rd_buf bsegs client).
Local Notation vla_poison_preG :=
  (vla_poison_preG addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot).
Local Notation vla_world_preG :=
  (vla_world_preG addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of hpot LAWS CLAWS PUSH LAWK ZRDK ZRIK).
Local Notation vla_world_postG :=
  (vla_world_postG addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 LAWK FDROP ZRDK ZRIK).
(* gzfread's footprint is the buffer and musl's errno; its
   pre's errno cell is hcellsP's own (the harness's cells at the call), its post's goes to HarnessVlaW's
   [vla_world_postGE]. *)
Local Notation vla_world_postGE :=
  (vla_world_postGE addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24 LAWK FDROP ZRDK ZRIK).

(** The case from 0x87164, where its three size paths meet, for gzfread's [sz] and [n] (each a byte, or 8), and the
    binary's cell of [n * sz + 1] bytes (g14a; the model's [vsz_fread sz n] bytes are its prefix); on the
    both image the handle stays in the frame's cell at sp1 + 72 (read at gzfread's call), s3 is the fake frame's
    shadow all through. *)
Lemma c19_main : forall (k : nat) (fs : list gz_fn) (c : Cl) (s0st : St) (m00 : mem) (Σ0 : rts RT) (lo usp : Z)
    (gp tp : word) (rsav : list word) (sp1 f : Z) (vsh : list byte) (s : St) (m : mem) (Σ : rts RT) (r : option G)
    (file dp : Z) (pre rest : list Z) (sz n : Z)
    (ra t0 t1 t2 a3 a4 a5 a6 a7 s5v s6v s9v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (PMc : Model -> Prop) (ms0 : machine_state) (cf : config),
  (k <= 1)%nat -> 0 <= sz < 256 -> 0 <= n < 256 -> 0 < zlen (pre ++ rest) ->
  hworldA (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) -> frm0 fc ->
  croomP k r -> fdfs_only PMc -> mat_stable PMc ->
  ASTA RT Σ PMc (eq ms0) cf ->
  evt bsegs (fun ms => exists a0' a1' a2' : word,
      ms = c19_mid_st sp1 usp f (Z.of_nat k) (dp + zlen pre) (zlen rest) sz n ra gp tp t0 t1 t2 a0' a1' a2'
             a3 a4 a5 a6 a7 s5v s6v s9v t3 t4 t5 t6 F fc m) ms0 ->
  implMA bsegs node nstep obsF (run_op_p gops hops gfuel r (GFread sz n)) s
    (at_joinA k (fs ++ [FGzfread]) c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh (dp + zlen pre) rest) cf.
Proof.
  intros until cf. intros HK HSZ HN ZPR HW FRM ROOM FDO MST HA WALK.
  assert (VS1R : 1 <= n * sz + 1 <= 65026) by nia.
  assert (VSZ : 0 <= sz * n <= n * sz + 1) by nia.
  assert (L65 : sz * n <= 65025) by nia.
  pose proof (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                cl_push RT fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0 (1 - k) fs c s0st m00 Σ0 lo usp tp rsav
                sp1 f vsh
                s m Σ r file dp (pre ++ rest) FGzfread ltac:(lia) HW)
    as (EN & GZF & MOK & API & SKB & AL & AR & COK & BF & BC & BL).
  pose proof HW as (E0 & A0 & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _).
  pose proof STK as (LO0 & _ & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  pose proof (vla_R_facts (n * sz + 1) ltac:(lia)) as (RB1 & RB2).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _ & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & (vb & HV & VB) & _).
  unfold FUZZ_STACK_GZ, USTACK_TOP, STACK_WIN in S4, S5, LOW, W0.
  cbn [run_op_p].
  (* the sizes, the VLA and its probes, to __asan_alloca_poison *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
  { intros ms <-. eapply evt_cut; [exact WALK |]. intros ms1 (a0' & a1' & a2' & ->).
    eapply evt_cut; [eapply c19_size; lia |]. intros ms2 <-.
    eapply c19_vla with (lo := lo) (f := f); [lia | lia | lia | lia | exact VS1R | exact STK | exact MI]. }
  intros c1 HA1.
  apply VLA_OPEN_NA. intros bs0.
  destruct (ASTA_unpack RT Σ _ _ c1 HA1) as (ms1 & (m1 & -> & MU1 & WM1 & MI1 & ST1) & HA1'). clear HA1.
  pose proof (vla_poison_preG (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest)
                (n * sz + 1) lo m1 HW VS1R MU1 WM1 MI1 ST1 ltac:(lia) ltac:(lia))
    as (A32 & SPA & CEIL1 & CEIL2 & AR1 & COK1).
  set (vS := n * sz + 1) in *. assert (EvS : vS = n * sz + 1) by reflexivity.
  set (V := sp1 - 160 - vla_R vS) in *. assert (EV : V = sp1 - 160 - vla_R vS) by reflexivity.
  set (A := sp1 - 128 - vla_R vS) in *. assert (EA : A = sp1 - 128 - vla_R vS) by reflexivity.
  assert (EVu : bv_unsigned (wz V) = V) by (apply unsigned_lit; lia).
  assert (EUS : bv_unsigned (wz (sp1 - 96)) = sp1 - 96) by (apply unsigned_lit; lia).
  (* the poison, by its contract *)
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ PMc (cfg_model cf) c1 HA1').
  2: { destruct (asta_unpin RT Σ PMc (cfg_model cf) _ c1 HA1') as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (APOIS Σ (pin PMc (cfg_model cf)) (wz C19_RA1) (wz V) gp tp t0 t1 t2 (wz usp) (wz sp1) (wz A) (wz vS)
             (wz 524272) a3 a4 a5 a6 a7 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
             (wz A) (wz V) (wz JT_P) (wz (dp + zlen pre)) (wz (sp1 - 96)) (wz n) (wz sz) t3 t4 t5 t6 F fc m1 A vS
             lo (pin_mat_stable PMc _ MST) eq_refl eq_refl A32 ltac:(lia) SPA CEIL1 CEIL2 AR1 MI1 COK1). }
  { intros c0 E. exact E. }
  intros c2 (Σ1 & VSp & LVp & FRSp & SPp & CRp & ALp & HA2).
  eexists Σ1, _. split; [exact HA2 |].
  (* the base into the last-VLA cell, then gzfread's entry *)
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ1 PMc (cfg_model cf) _
            (fun ms => exists m2 m3 : mem,
                 rt_after RT Σ1 (bv_unsigned (wz V)) lo m1 m2
                 /\ rt_pres (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned (wz V)) m1 m2
                 /\ (exists (t0' t1' t2' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word),
                       ms = entry_st (wz C19_RA2) (wz V) gp tp t0' t1' t2' (wz usp) (wz sp1) (wz A) (wz sz) (wz n)
                              (wz file) a4' a5' a6' a7' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k))
                              (wz A) (wz V) (wz JT_P) (wz (dp + zlen pre)) (wz (sp1 - 96)) (wz n) (wz sz)
                              t3' t4' t5' t6' F' fc HW_GZFREAD m3)
                 /\ munch [(sp1 + 128, sp1 + 136)] m2 m3 /\ wmono bsegs m2 m3 /\ mem_inv bsegs m3
                 /\ rw_cells bsegs m3 (sp1 + 128) [C8 (wz V)])); [exact MST | exact HA2 | |].
  { intros ms (v & m2 & RET & RAF2 & RP2).
    destruct RET as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & ->).
    rewrite (ret_pc_even C19_RA1) by (unfold C19_RA1; lia).
    pose proof RAF2 as (_ & MI2 & _ & _).
    assert (AG12 : forall x : word, sp1 - 96 <= bv_unsigned x < 2 ^ 47 -> m2 x = m x).
    { intros x Hx. rewrite RP2 by (rewrite EVu; left; unfold USTACK_TOP; lia). apply MU1. cbn [outside].
      split; [lia | exact I]. }
    assert (HF2 : hframe m2 sp1 f (wz file) w8 j0 j16 j1).
    { unfold hframe. apply (rw_cells_agree_nw bsegs m m2 sp1 _ HF). intros x Hx. apply AG12.
      cbn [cells_size csize Nat.add] in Hx. lia. }
    assert (HV2 : rw_cells bsegs m2 (sp1 + 128) [C8 (wz vb)]).
    { apply (rw_cells_agree_nw bsegs m m2 _ _ HV). intros x Hx. apply AG12. cbn [cells_size csize Nat.add] in Hx. lia. }
    eapply evt_mono; [eapply (c19_store_call sp1 usp f V A vb sz n (wz file) w8 j0 j16 j1); [exact HF2 | exact HV2 | exact MI2
      | lia | lia | lia] |].
    intros ms' (m3 & -> & MU3 & WM3 & MI3 & CELL3 & _). exists m2, m3.
    split; [exact RAF2 |]. split; [exact RP2 |].
    split; [exists t0', t1', t2', a4', a5', a6', a7', t3', t4', t5', t6', F'; reflexivity |].
    split; [exact MU3 |]. split; [exact WM3 |]. split; [exact MI3 | exact CELL3]. }
  intros c3 HA3.
  destruct (ASTA_unpack RT Σ1 _ _ c3 HA3) as (ms3 & (m2 & m3 & RAF2 & RP2 & (t0' & t1' & t2' & a4' & a5' & a6' & a7'
              & t3' & t4' & t5' & t6' & F' & ->) & MU3 & WM3 & MI3 & CELL3) & HA3'). clear HA3.
  pose proof (vla_world_preG (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (pre ++ rest) vS lo m1
                m2 m3 Σ1 VS1R HW MU1 WM1 ST1 ltac:(lia) ltac:(lia) VSp LVp FRSp SPp RAF2 RP2 MU3 WM3 MI3 CELL3)
    as (EN3 & FR3 & GZF3 & HC3 & VLA3 & AR3 & STK3 & CE1 & AG & WM03).
  (* the buffer [A, A + sz * n): an array in the VLA, client memory below the harness's sp, addressable, on the stack *)
  set (L := sz * n) in *. assert (EL : L = sz * n) by reflexivity.
  pose proof VLA3 as (jv & VL).
  pose proof (rw_cells_split_CB bsegs m3 V [] (Z.to_nat (vla_R vS + 64)) jv []
                [32%nat; Z.to_nat L; Z.to_nat (vla_R vS + 32 - L)] VL ltac:(cbn [sum_nat]; lia)) as VS3.
  cbn [app mk_CB_cells] in VS3.
  lazymatch type of VS3 with rw_cells _ _ _ (?c0 :: ?c1 :: ?c2 :: []) =>
    pose proof (proj1 (rw_cells_app m3 _ [c0] [c1; c2]) VS3) as [_ Vbc];
    pose proof (proj1 (rw_cells_app m3 _ [c1] [c2]) Vbc) as [Vb _] end.
  cbn [cells_size csize Nat.add] in Vb.
  replace (V + Z.of_nat 32) with A in Vb by lia.
  pose proof Vb as [[(LJ & _) _] _].
  pose proof (u8arr_of_rw_cells bsegs m3 A _ _ Vb) as UB.
  assert (ACCA : acc bsegs m3 A vS).
  { apply (apois_acc RT AF Σ1 m3 A vS (rt_ceil RT Σ) (rt_vsh RT Σ) AR3 VSp); [rewrite CE1; lia | lia | lia | lia
      | exact CEIL1]. }
  assert (ROOMsz : gz_room r L).
  { destruct ROOM as (RM & _). eapply gz_room_monoA; [| exact RM].
    assert (E61 : 2 ^ 61 = 2305843009213693952) by reflexivity. rewrite E61. lia. }
  rewrite GBIND.
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
  { exact (GZFREAD r file A sz n ltac:(lia) ltac:(lia) ltac:(lia) API ROOMsz). }
  { exact EN3. }
  { cbv beta.
    split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
    split; [split; [exact GZF3 | reflexivity] |].
    (* the pre's last conjunct (errno form): errno's cell is the harness's own, hcellsP's last conjunct at m3 *)
    split; [| split; [intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ (proj1 EN))
                     | split; [intros _; right; rewrite EVu; lia
                              | destruct HC3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (ve3 & ERR3));
                                exact (ex_intro _ ve3 ERR3)]]].
    split; [lia |]. split; [lia |].
    split; [apply (L_cframeA _ s m _ (wz (sp1 - 96)) (wz V) tp lo A L (proj1 EN)); rewrite ?EVu, ?EUS; lia |].
    eexists. split; [| exact UB]. rewrite LJ. lia. }
  { apply Forall_cons; [| apply Forall_nil]. cbv beta. intros Hn. split.
    - apply (acc_sub bsegs m3 A vS A L ACCA); lia.
    - right; right; left. rewrite SPp, SP0. unfold STACK_WIN, USTACK_TOP. lia. }
  { rewrite EVu. pose proof (STKV FGzfread). unfold FUZZ_STACK_GZ in *. lia. }
  { rewrite EVu. unfold vla_R in *. Z.div_mod_to_equations. lia. }
  { exact FRM. }
  { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
  { exact (pin_mat_stable PMc (cfg_model cf) MST). }
  { exact AR3. }
  { unfold call_ok. rewrite EVu, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact STK3 |]. split; [exact LOW |]. split; [lia |]. split; [lia |]. unfold vla_R in *. Z.div_mod_to_equations.
    lia. }
  { rewrite EVu, CE1. lia. }
  { rewrite FRSp. exact BF. }
  { rewrite CRp. exact BC. }
  { rewrite LVp. exact BL. }
  { rewrite PC_FREAD. exact HA3'. }
  intros x s' cf' (Σ2 & HA4 & FRS2 & CR2 & SP2 & VS2 & LV2 & LK2).
  destruct (ASTA_unpack RT Σ2 _ _ cf' HA4) as (ms4 & (POST & RAF4) & HA4'). clear HA4.
  destruct POST as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                    & F'' & fc'' & m4 & -> & FRM4 & EN4 & FRAME4 & _ & RES4).
  cbn [ms_mem] in RAF4.
  destruct x as [[r' rr] bts]. cbv beta iota.
  destruct RES4 as (RAPI4 & RDO4 & BY4 & ARR4 & PK4 & (ve4 & ERR4)). cbn [fst snd] in RAPI4, RDO4, PK4.
  (* the post's last conjunct (errno form): errno's cell back *)
  assert (ERR4' : exists ve, rw_cells bsegs m4 D_defs.ERRNO_A [C4 ve]) by (exists ve4; exact ERR4).
  pose proof errno_below as EBe. unfold SEGTOP_A in EBe.
  pose proof RAPI4 as (RF4 & RNG4 & STEP4 & API4).
  pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3 s' m4 file r (r', rr) a0'' L GZF3 RF4
                STEP4) as GZF4. cbn [fst] in GZF4.
  pose proof (pot_stepA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks hpot _ _ _ _ _ _ _ _ HPOT_KEEP GZF3
                GZF4 STEP4 PK4) as HP4.
  pose proof (pot_keep_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks _ _ _ _ _ _ _ GZF3 GZF4 PK4
                (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
                   cl_push RT cr_of hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as SZ4.
  pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3 s' m4 file r r' L GZF3 GZF4 STEP4 MOK)
    as MOK4.
  pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m3 s' m4 file r r' L k GZF3 GZF4 STEP4
                ltac:(lia) ROOM) as HR4.
  apply VLA_CLOSE_A. cbv beta. rewrite GRET.
  (* the unpoison: the base back from the cell, then __asan_allocas_unpoison(V, sp1 - 96) at the VLA's sp *)
  pose proof RAF4 as (AR4 & MI4 & ST4). rewrite EVu in ST4.
  assert (AB4 : forall x : word, sp1 - 96 <= bv_unsigned x -> m4 x = m3 x).
  { intros x Hx. apply (L_above _ s s' m3 m4 (wz V) _ x FRAME4);
      [rewrite EVu; lia
      | cbn [outside]; split;
          [lia | apply errno_out; first [lia | unfold SEGTOP_A, D_defs.ERRNO_A, D_defs.TP_A in *; lia]]]. }
  assert (CELL4 : rw_cells bsegs m4 (sp1 + 128) [C8 (wz V)]).
  { apply (rw_cells_agree_nw bsegs m3 m4 _ _ CELL3). intros x Hx. apply AB4. cbn [cells_size csize Nat.add] in Hx. lia. }
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ2 (fun _ => True) (cfg_model cf')); [exact mat_stable_true
    | exact (asta_pin RT Σ2 _ _ cf' HA4') | |].
  { intros ms <-. rewrite (ret_pc_even C19_RA2) by (unfold C19_RA2; lia). eapply c19_ret_fread; [exact CELL4 | lia | lia]. }
  intros c5 HA5.
  assert (COK4 : call_ok RT Σ2 m4 (wz V) lo).
  { unfold call_ok. rewrite EVu, SP2, SPp, SP0. unfold RT_STACK, USTACK_TOP, STACK_WIN.
    split; [exact ST4 |]. split; [exact LOW |]. split; [lia |]. split; [lia |]. unfold vla_R in *. Z.div_mod_to_equations.
    lia. }
  assert (CE2 : rt_ceil RT Σ2 = V) by (rewrite (rt_ceil_vsh RT Σ1 Σ2 VS2), CE1; reflexivity).
  eapply (implMA_rt RT nstep Hnobs _ _ _ _ (fun _ => True) (cfg_model cf') c5 HA5).
  2: { destruct (asta_unpin RT Σ2 (fun _ => True) (cfg_model cf') _ c5 HA5) as [_ Ho]. exact Ho. }
  eapply cps_conseq.
  { exact (AUNPOIS Σ2 (pin (fun _ => True) (cfg_model cf')) (wz C19_RA3) (wz V) gp tp t0'' t1'' t2'' (wz usp) (wz sp1)
             (wz V) (wz (sp1 - 96)) a2'' a3'' a4'' a5'' a6'' a7'' (wz (zlen rest)) (wz (f ≫ 3 + 2147450880))
             (wz (Z.of_nat k)) (wz A) (wz V) (wz JT_P) (wz (dp + zlen pre)) (wz (sp1 - 96)) (wz n) (wz sz)
             t3'' t4'' t5'' t6'' F'' fc'' m4 V (sp1 - 96) lo (pin_mat_stable _ _ mat_stable_true) eq_refl eq_refl
             ltac:(unfold vla_R in *; Z.div_mod_to_equations; lia) ltac:(Z.div_mod_to_equations; lia)
             ltac:(rewrite ?EVu; lia) ltac:(lia) ltac:(lia) ltac:(rewrite CE2; lia) AR4 MI4 COK4). }
  { intros c0 E. exact E. }
  intros c6 (Σ3 & VSu & LV3 & FRS3 & SP3 & CR3 & AL3 & HA6).
  eexists Σ3, _. split; [exact HA6 |].
  (* the join *)
  eapply (implMA_ret_evt RT AF nstep _ _ _ Σ3 (fun _ => True) (cfg_model cf') _
            (fun ms => exists (u0 u1 u2 v b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 : word) (F5 : bvmap 5 word) (m5 : mem),
                 rt_after RT Σ3 (bv_unsigned (wz V)) lo m4 m5
                 /\ rt_pres (rt_live RT Σ2) (rt_frames RT Σ2) (bv_unsigned (wz V)) m4 m5
                 /\ ms = MS (mkR (wz C19_RA3) (wz (sp1 - 96)) gp tp u0 u1 u2 (wz usp) (wz sp1) v b1 b2 b3 b4 b5 b6 b7
                                 (wz (zlen rest)) (wz (f ≫ 3 + 2147450880)) (wz (Z.of_nat k)) (wz A) (wz V)
                                 (wz JT_P) (wz (dp + zlen pre)) (wz (sp1 - 96)) (wz n) (wz sz)
                                 u3 u4 u5 u6)
                            F5 (wz loopP_join) fc'' None m5 (seg_rom bsegs)));
    [exact mat_stable_true | exact HA6 | |].
  { intros ms (v & m5 & RET & RAF5 & RP5).
    destruct RET as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F5 & ->).
    rewrite (ret_pc_even C19_RA3) by (unfold C19_RA3; lia).
    (* on the both image the stretch after the unpoison reads no frame cell (asan reloaded the shadow base) *)
    eapply evt_mono; [eapply c19_ret_unpoison; [lia | lia] |].
    intros ms' E. exists u0, u1, u2, v, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F5, m5.
    split; [exact RAF5 |]. split; [exact RP5 | symmetry; exact E]. }
  intros c7 Hc7.
  destruct (ASTA_unpack RT Σ3 _ _ c7 Hc7) as (ms7 & (u0 & u1 & u2 & v & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3
              & u4 & u5 & u6 & F5 & m5 & RAF5 & RP5 & ->) & Hc7'). clear Hc7.
  cbn [fst snd] in EN4.
  pose proof (vla_world_postGE (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp pre rest vS L lo m3 Σ1
                s' m4 Σ2 r' m5 Σ3 FGzfread ltac:(lia) VS1R ltac:(lia) ltac:(lia) ZPR HW VSp LVp FRSp SPp CRp FR3 HC3 VLA3
                CE1 AG EN4 FRAME4 ERR4' RAF4 FRS2 ltac:(lia) SP2 VS2 LV2 GZF4 MOK4 API4 SZ4 ARR4 VSu LV3 FRS3 SP3 CR3 RAF5 RP5) as HW'.
  replace (S (1 - k)) with (2 - k)%nat in HW' by lia.
  cbn [fst snd].
  eapply join_afterA; [exact HW' | exact FRM4 | exact HR4 | exact (asta_true RT Σ3 _ _ _ Hc7')].
Qed.

(** Case 19, gzfread(cell, sz, n, file): [sz] and [n] the operand bytes, each 8 with no byte left; the cell's
    [vsz_fread sz n] bytes are a VLA (harness patch 01). *)
Lemma case19A : case_stmtA 19.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v
    s11v t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 19)) with (wz 0x86d00) in HA.
  pose proof HW as (_ & A0 & _ & _ & _ & _ & _ & _ & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & _ & _ & _ & _ & _ & _ & STK & _ & _ & _ & _ & _ & LOW & _).
  pose proof (af_sp0_win RT AF Σ0 m00 A0) as W0.
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  cbn [calls_of].
  destruct d' as [|e [|e2 d3]].
  - (* no byte left: 8 and 8 *)
    cbn [dec_op_body byte_or byte_map fst snd].
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    change (b :: []) with ([b] ++ []) in HW.
    eapply (c19_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b] [] 8 8 ra t0 t1 t2
              (wz 2147450880) a4 a5 a6 a7 (wz (zlen [b])) s6v (wz dp) t3 t4 t5 t6 F fc PMc _ cf HK ltac:(lia) ltac:(lia)
              ltac:(unfold zlen; cbn [app length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [exact (c19_dec_0 sp1 usp f dp (Z.of_nat k) b ra gp tp t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
                               t3 t4 t5 t6 F fc m) |].
    intros ms <-. exists a0, a1, a2. reflexivity.
  - (* one byte e: e and 8 *)
    cbn [dec_op_body byte_or byte_map fst snd].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes [b; e]) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    replace (dp + zlen [b; e] - zlen (@nil Z)) with (dp + zlen [b; e]) by (change (zlen (@nil Z)) with 0; lia).
    change [b; e] with ([b; e] ++ []) in HW.
    eapply (c19_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e] [] e 8 ra t0 t1 t2
              (wz 2147450880) a4 a5 a6 a7 (wz (zlen [b; e])) s6v (wz dp) t3 t4 t5 t6 F fc PMc _ cf HK ltac:(lia)
              ltac:(lia) ltac:(unfold zlen; cbn [app length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [eapply (c19_dec_1 lo usp sp1 f dp (Z.of_nat k) b e bsh); first [eassumption | lia] |].
    intros ms (a0' & ->). exists a0', (wz 2), a2. reflexivity.
  - (* two bytes e, e2 or more: e and e2 *)
    cbn [dec_op_body byte_or byte_map fst snd].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as ER2. cbv beta in ER2.
    assert (Z1 : 0 < zlen (b :: e :: e2 :: d3)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    destruct (ACC Z1 2 ltac:(unfold zlen; cbn [length]; lia)) as (bsh2 & SHB2 & SHOK2).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: e2 :: d3)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: e2 :: d3)) 2 (Z_to_bv 8 e2) DATA eq_refl) as BY2.
    change (Z.of_nat 1) with 1 in BY. change (Z.of_nat 2) with 2 in BY2.
    replace (dp + zlen (b :: e :: e2 :: d3) - zlen d3) with (dp + zlen [b; e; e2]) by (unfold zlen; cbn [length]; lia).
    change (b :: e :: e2 :: d3) with ([b; e; e2] ++ d3) in HW.
    eapply (c19_main k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp [b; e; e2] d3 e e2 ra t0 t1 t2
              (wz 2147450880) a4 a5 a6 a7 (wz (zlen (b :: e :: e2 :: d3))) s6v (wz dp) t3 t4 t5 t6 F fc PMc _ cf HK
              ltac:(lia) ltac:(lia) ltac:(unfold zlen; cbn [app length]; lia) HW FRM ROOM FDO MST HA).
    eapply evt_mono; [eapply (c19_dec_2 lo usp sp1 f dp (Z.of_nat k) b e e2 d3 bsh bsh2);
                      first [eassumption | lia] |].
    intros ms (a0' & a1' & a2' & ->). exists a0', a1', a2'. reflexivity.
Qed.

End Case19.
