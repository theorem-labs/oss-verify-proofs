(* SPDX-License-Identifier: MIT *)
(** * GzBH.HarnessCaseP — HWALK cases 0 (gzputc) and 7 (gzungetc), and the eight one-call cases, on gzio_fuzzer's
    combined ASan+UBSan harness

    [HarnessDefsP.case_stmtA] at 0 and 7: the input's next byte (or 99), the call by its A contract, and the result's
    sign: below 0 the operation ends the call (the exit, s10 = -1), else the join.  The machine stretches are
    GzBH/HarnessWalkS'; the world around the call is the after-call kit (GzBH/HarnessKitB), in its
    order: [hw_call_preA], the walk to the entry, [implMA_callA], the handle after ([gzf_afterA] / [mode_afterA] /
    [hroom_afterA]), [hw_afterA], the return walk, [join_afterA] / [join_stopA].
    - Section hypotheses beside the kit's (LAWS, CLAWS, PUSH, L_csub, CRED, LV24, STKB): the two A contracts and their
      entries on the patched image, and the instance's [wr_ok] / [rd_eof] from the env (as plain projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzH/HarnessCaseR.v states them:
      [L_rd_env] and [L_wr_env]). *)

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require Read.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import ShapeAlg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface I_lift D_defs ZA_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import KitB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB WalkB GzReadContractsB GzLibContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzCreditA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBW Require Import GzWriteContractsB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzAW Require Import GzPotA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzBH Require Import HarnessB HarnessProP HarnessDefsP HarnessWalkS HarnessKitB
  HarnessKitEB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section CaseB.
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
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.
Variables (fk_of : gz_fn -> nat) (cr_of : gz_fn -> Z) (lv_of : gz_fn -> nat).
Variable hpot : option G -> Z.
Variables (pc_of stack_of : gz_fn -> Z).
Hypothesis GBIND : forall A B (x : M St A) (k : A -> M St B), gbind gops x k = mbind x k.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** The kit's hypotheses (GzBH/HarnessKitB's section). *)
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
(** A call whose post keeps the handle's potential fields ([GzAW/GzPotA.pot_keep]) leaves no more potential (the
    instance: [GzPotA.pot_keep_le]). *)
Hypothesis HPOT_KEEP : forall f0 f1 : option G, pot_keep f0 f1 -> (f1 = None -> f0 = None) ->
  (forall g', f1 = Some g' -> exists g, f0 = Some g) -> hpot f1 <= hpot f0.
(** The instance's fd facts from the env. *)
Variables (wr_ok rd_eof : St -> Z -> Prop).
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Variables (crC crK : Z) (crphi : DS -> Z) (crPHI0 : Z).
Hypothesis CR_PUTC_A : forall f : option G, gz_room f 1 -> api_ok f ->
  cr_flusho crC crK crphi crPHI0 (cr_of FGz_init) f + crC + 1 + cr_of FGz_error <= hpot f + cr_of FGzputc.
Hypothesis HPOT_BACK : forall (s : St) (m : mem) (file : Z) (f : option G),
  gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file f -> api_ok f ->
  hpot f <= cr_backo crC crK crphi f.

Local Notation hworldA :=
  (hworldA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation case_stmtA :=
  (case_stmtA gops hops gfuel addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames
     cl_push RT nstep cr_of hpot).
Local Notation gzf := (gzf bsegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation hw_call_pre :=
  (hw_call_preA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     fk_of cr_of lv_of hpot stack_of CRED LV24 STKB HPOT0).
Local Notation hw_after :=
  (hw_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24).
(** The same after a call at ERRNO_IV whose post gives errno's cell back (gzoffset, gzrewind). *)
Local Notation hw_afterE :=
  (hw_afterEA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24).
Local Notation join_after :=
  (join_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     cr_of hpot).
Local Notation join_stop :=
  (join_stopA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     cr_of hpot).
Local Notation hw_ceilK :=
  (hw_ceilA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot).
Local Notation hw_sz :=
  (hw_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT cr_of
     hpot _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
Local Notation pot_sz := (pot_keep_szA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks _ _ _ _ _ _ _).
(** The credit before and after a call in the refund form (gzputc): the amortized line. *)
Local Notation hw_call_preR :=
  (hw_call_preAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT
     fk_of cr_of hpot CRED).
Local Notation hw_afterR :=
  (hw_afterAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24).
Local Notation hw_afterER :=
  (hw_afterEAr addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cl_live cl_frames cl_push RT AF
     cr_of lv_of hpot LAWS CLAWS PUSH L_csub LV24).

(** The two calls' A contracts, and their entries on the patched image (gzputc's in the refund form). *)
Hypothesis GZPUTC : gzputc_stmtAr gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                      frame cl_live cl_frames wr_ok RT nstep fk_of cr_of lv_of crC crK crphi crPHI0.
Hypothesis GZUNGETC : gzungetc_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks
                        env frame cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis PC_PUTC : pc_of FGzputc = 0x98ecc.
Hypothesis PC_UNGETC : pc_of FGzungetc = 0x8b514.

(** The eight one-call cases' A contracts and entries. *)
Hypothesis GZTELL : gztell_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                      cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis GZEOF : gzeof_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
                     cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis GZOFFSET : gzoffset_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                        frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis GZREWIND : gzrewind_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                        frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis GZCLEARERR : gzclearerr_stmtA gops pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                          frame cl_live cl_frames RT nstep fk_of cr_of lv_of.
Hypothesis GZGETC : gzgetc_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                      frame cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis GZGETC_ : gzgetc__stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                       frame cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis GZDIRECT : gzdirect_stmtA gops gfuel pc_of stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
                        frame cl_live cl_frames rd_eof RT nstep fk_of cr_of lv_of.
Hypothesis PC_TELL : pc_of FGztell = 0x88f70.
Hypothesis PC_EOF : pc_of FGzeof = 0x891bc.
Hypothesis PC_OFFSET : pc_of FGzoffset = 0x89078.
Hypothesis PC_REWIND : pc_of FGzrewind = 0x884a4.
Hypothesis PC_CLEARERR : pc_of FGzclearerr = 0x893ac.
Hypothesis PC_GETC : pc_of FGzgetc = 0x8b16c.
Hypothesis PC_GETC_ : pc_of FGzgetc_ = 0x8b510.
Hypothesis PC_DIRECT : pc_of FGzdirect = 0x8cd9c.

(** A room at a case is a room for one byte, and a room below the position. *)
Lemma croom_room1 : forall (k : nat) (r : option G), croomP k r -> gz_room r 1.
Proof. intros k r (U & _ & _) g Hg. specialize (U g Hg). lia. Qed.
Lemma croom_room0 : forall (k : nat) (r : option G), croomP k r -> gz_room r 0.
Proof. intros k r (U & _ & _) g Hg. specialize (U g Hg). lia. Qed.
Lemma croom_low : forall (k : nat) (r : option G), croomP k r -> forall g, r = Some g -> - POS_MAX < x_pos (g_x g).
Proof. intros k r (_ & L & _) g Hg. specialize (L g Hg). lia. Qed.

(** After the call (gzputc / gzungetc, whose result is [(handle, value)] in res_api's shape with step [kk]): the
    world at the join or the exit, by the sign of the value. *)
Ltac after_call kk pcR putc_or_ungetc_tail :=
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (?pre ++ ?rest),
    GZF : gzf ?s ?m ?file ?r, MOK : mode_ok ?r, ROOM : croomP ?k ?r, HK : (?k <= 1)%nat |- _ =>
    let x := fresh "x" in let s' := fresh "s'" in let cf' := fresh "cf'" in
    intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK');
    destruct x as [f' r0]; cbv beta iota; rewrite GRET;
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA';
    destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                      & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES');
    cbn [fst] in RES';
    let RD := fresh "RD'" in let PK := fresh "PK" in destruct RES' as (RES' & RD & PK);
    let RF := fresh "RF" in let RNG := fresh "RNG" in let STEP := fresh "STEP" in let API' := fresh "API'" in
    destruct RES' as (RF & RNG & STEP & API');
    pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (f', r0) a0' kk GZF RF
                  STEP) as GZF'; cbn [fst] in GZF';
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk GZF GZF' STEP MOK)
      as MOK';
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk k GZF GZF'
                  STEP ltac:(lia) ROOM) as HROOM;
    let HP' := fresh "HP'" in
    pose proof (pot_stepA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks hpot _ _ _ _ _ _ _ _ HPOT_KEEP GZF GZF'
                  STEP PK) as HP';
    cbn [ms_mem] in AFT;
    assert (ZPR : 0 < zlen (pre ++ rest)) by (unfold zlen; cbn [app length]; lia);
    pose proof (hw_after (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' m' Σ' f' ltac:(lia) ZPR HW EN' FRAME' AFT
                  FRS' CR' HP' SP' VS' LV' GZF' MOK' API' (pot_sz GZF GZF' PK (hw_sz HW))) as HW2;
    replace (S (1 - k)) with (2 - k)%nat in HW2 by lia;
    destruct RF as (A0' & _); subst a0'; rewrite gzw_wz in *
  end.

(** [after_call] for a call in the refund form whose post is [res_api /\ sz_keep] (gzputc, function [fn]): the
    amortized line from the call's charge within the handle's potential and the table's entry ([CC], CR_PUTC_A) and
    its refund covering the returned handle's potential ([HPOT_BACK]). *)
Ltac after_callR kk fn :=
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (?pre ++ ?rest),
    GZF : gzf ?s ?m ?file ?r, MOK : mode_ok ?r, ROOM : croomP ?k ?r, HK : (?k <= 1)%nat |- _ =>
    let x := fresh "x" in let s' := fresh "s'" in let cf' := fresh "cf'" in
    intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK');
    destruct x as [f' r0]; cbv beta iota; rewrite GRET;
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA';
    destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                      & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES');
    cbn [fst snd] in RES', CR';
    let SK := fresh "SK" in destruct RES' as (RES' & SK);
    let RF := fresh "RF" in let RNG := fresh "RNG" in let STEP := fresh "STEP" in let API' := fresh "API'" in
    destruct RES' as (RF & RNG & STEP & API');
    pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (f', r0) a0' kk GZF RF
                  STEP) as GZF'; cbn [fst] in GZF';
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk GZF GZF' STEP MOK)
      as MOK';
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk k GZF GZF'
                  STEP ltac:(lia) ROOM) as HROOM;
    let BK := fresh "BK" in pose proof (HPOT_BACK s' m' file f' GZF' API') as BK;
    cbn [ms_mem] in AFT;
    assert (ZPR : 0 < zlen (pre ++ rest)) by (unfold zlen; cbn [app length]; lia);
    pose proof (hw_afterR (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fn s' m' Σ' f' ltac:(lia) ZPR HW EN' FRAME' AFT
                  FRS' ltac:(lia) SP' VS' LV' GZF' MOK' API' (SK (hw_sz HW))) as HW2;
    replace (S (1 - k)) with (2 - k)%nat in HW2 by lia;
    destruct RF as (A0' & _); subst a0'; rewrite gzw_wz in *
  end.

Ltac after_callER kk fn :=
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (?pre ++ ?rest),
    GZF : gzf ?s ?m ?file ?r, MOK : mode_ok ?r, ROOM : croomP ?k ?r, HK : (?k <= 1)%nat |- _ =>
    let x := fresh "x" in let s' := fresh "s'" in let cf' := fresh "cf'" in
    intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK');
    destruct x as [f' r0]; cbv beta iota; rewrite GRET;
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA';
    destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                      & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES');
    cbn [fst snd] in RES', CR';
    let SK := fresh "SK" in let HE' := fresh "HE'" in destruct RES' as (RES' & SK & HE');
    let RF := fresh "RF" in let RNG := fresh "RNG" in let STEP := fresh "STEP" in let API' := fresh "API'" in
    destruct RES' as (RF & RNG & STEP & API');
    pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (f', r0) a0' kk GZF RF
                  STEP) as GZF'; cbn [fst] in GZF';
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk GZF GZF' STEP MOK)
      as MOK';
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk k GZF GZF'
                  STEP ltac:(lia) ROOM) as HROOM;
    let BK := fresh "BK" in pose proof (HPOT_BACK s' m' file f' GZF' API') as BK;
    cbn [ms_mem] in AFT;
    assert (ZPR : 0 < zlen (pre ++ rest)) by (unfold zlen; cbn [app length]; lia);
    pose proof (hw_afterER (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fn s' m' Σ' f' ltac:(lia) ZPR HW EN' FRAME' HE' AFT
                  FRS' ltac:(lia) SP' VS' LV' GZF' MOK' API' (SK (hw_sz HW))) as HW2;
    replace (S (1 - k)) with (2 - k)%nat in HW2 by lia;
    destruct RF as (A0' & _); subst a0'; rewrite gzw_wz in *
  end.

(** [after_call] for a call at ERRNO_IV whose post is [res_api /\ errno's cell] (gzrewind). *)
Ltac after_callE kk pcR putc_or_ungetc_tail :=
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (?pre ++ ?rest),
    GZF : gzf ?s ?m ?file ?r, MOK : mode_ok ?r, ROOM : croomP ?k ?r, HK : (?k <= 1)%nat |- _ =>
    let x := fresh "x" in let s' := fresh "s'" in let cf' := fresh "cf'" in
    intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK');
    destruct x as [f' r0]; cbv beta iota; rewrite GRET;
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA';
    destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                      & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES');
    cbn [fst] in RES';
    let HE' := fresh "HE'" in let PK := fresh "PK" in destruct RES' as (RES' & HE' & PK);
    let RF := fresh "RF" in let RNG := fresh "RNG" in let STEP := fresh "STEP" in let API' := fresh "API'" in
    destruct RES' as (RF & RNG & STEP & API');
    pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (f', r0) a0' kk GZF RF
                  STEP) as GZF'; cbn [fst] in GZF';
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk GZF GZF' STEP MOK)
      as MOK';
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk k GZF GZF'
                  STEP ltac:(lia) ROOM) as HROOM;
    let HP' := fresh "HP'" in
    pose proof (pot_stepA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks hpot _ _ _ _ _ _ _ _ HPOT_KEEP GZF GZF'
                  STEP PK) as HP';
    cbn [ms_mem] in AFT;
    assert (ZPR : 0 < zlen (pre ++ rest)) by (unfold zlen; cbn [app length]; lia);
    pose proof (hw_afterE (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' m' Σ' f' ltac:(lia) ZPR HW EN' FRAME' HE'
                  AFT FRS' CR' HP' SP' VS' LV' GZF' MOK' API' (pot_sz GZF GZF' PK (hw_sz HW))) as HW2;
    replace (S (1 - k)) with (2 - k)%nat in HW2 by lia;
    destruct RF as (A0' & _); subst a0'; rewrite gzw_wz in *
  end.

(** [after_call] for a read call at ERRNO_IV whose post is
    [res_api /\ rd_ok /\ pot_keep /\ errno's cell] (gzgetc, gzgetc_, gzdirect, gzungetc): [after_call] with
    [hw_afterE] and the cell. *)
Ltac after_callRE kk pcR putc_or_ungetc_tail :=
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (?pre ++ ?rest),
    GZF : gzf ?s ?m ?file ?r, MOK : mode_ok ?r, ROOM : croomP ?k ?r, HK : (?k <= 1)%nat |- _ =>
    let x := fresh "x" in let s' := fresh "s'" in let cf' := fresh "cf'" in
    intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK');
    destruct x as [f' r0]; cbv beta iota; rewrite GRET;
    destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA';
    destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                      & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES');
    apply Read.take in RES';
    cbn [fst] in RES';
    let RD := fresh "RD'" in let PK := fresh "PK" in let HE' := fresh "HE'" in destruct RES' as (RES' & RD & PK & HE');
    let RF := fresh "RF" in let RNG := fresh "RNG" in let STEP := fresh "STEP" in let API' := fresh "API'" in
    destruct RES' as (RF & RNG & STEP & API');
    pose proof (gzf_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r (f', r0) a0' kk GZF RF
                  STEP) as GZF'; cbn [fst] in GZF';
    pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk GZF GZF' STEP MOK)
      as MOK';
    pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r f' kk k GZF GZF'
                  STEP ltac:(lia) ROOM) as HROOM;
    let HP' := fresh "HP'" in
    pose proof (pot_stepA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks hpot _ _ _ _ _ _ _ _ HPOT_KEEP GZF GZF'
                  STEP PK) as HP';
    cbn [ms_mem] in AFT;
    assert (ZPR : 0 < zlen (pre ++ rest)) by (unfold zlen; cbn [app length]; lia);
    pose proof (hw_afterE (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' m' Σ' f' ltac:(lia) ZPR HW EN' FRAME' HE'
                  AFT FRS' CR' HP' SP' VS' LV' GZF' MOK' API' (pot_sz GZF GZF' PK (hw_sz HW))) as HW2;
    replace (S (1 - k)) with (2 - k)%nat in HW2 by lia;
    destruct RF as (A0' & _); subst a0'; rewrite gzw_wz in *
  end.

(** The tail's machine state at the join or the exit, as join_afterA / join_stopA read it. *)
Ltac finish_join :=
  let c'' := fresh "c''" in let Hc := fresh "Hc" in
  intros c'' Hc; unfold stop_or_join in Hc; cbn [fst snd] in *;
  lazymatch goal with
  | RNG : - 2 ^ 63 <= ?r0 < 2 ^ 63 |- _ =>
      destruct (Z.ltb_spec r0 0) as [LT|GE];
      [ eapply join_stop; [eassumption | eassumption | eassumption |];
        eapply asta_mono; [exact (asta_true RT _ _ _ c'' Hc) |];
        intros ms E; cbv beta iota in E; subst ms; unfold case_st; reflexivity
      | eapply join_after; [eassumption | eassumption | eassumption |];
        eapply asta_mono; [exact (asta_true RT _ _ _ c'' Hc) |];
        intros ms E; cbv beta iota in E; subst ms; unfold case_st; reflexivity ]
  end.

(** Case 0, gzputc(file, c): c the next byte, or 99 with none left; below 0 the call ends. *)
Lemma case0A : case_stmtA 0.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 0)) with (wz 0x868dc) in HA.
  pose proof (hw_call_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') FGzputc
                ltac:(lia) HW) as (EN & GZF & MOK & API & SKB & S16 & AR & COK & FKB & CRB & LVB).
  pose proof (hw_ceilK (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp _ HW) as CEIL.
  (* the credit: gzputc's charge within the handle's potential and the table's entry *)
  pose proof (hw_call_preR (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') FGzputc
                ltac:(lia) HW) as BCr.
  pose proof (CR_PUTC_A r (croom_room1 k r ROOM) API) as CC.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _).
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in HF.
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  pose proof STK as (LO0 & _ & _).
  assert (LOS0 : 0x7fff7f800000 <= lo) by lia.
  assert (SPH0 : sp1 + 136 <= USTACK_TOP) by (unfold USTACK_TOP; lia).
  pose proof EN as (ENV & _).
  assert (WOK : wr_okf wr_ok s r) by (intros g _ _; exact (L_wr_env _ _ _ _ _ _ _ _ ENV)).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC0 & _). destruct HC0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERRC0).
  destruct d' as [|e d2].
  - (* no byte left: 99 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of]. rewrite GBIND.
    change (b :: []) with ([b] ++ []) in HW.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
    { intros ms <-. first [eapply putc_pre_0 with (lo := lo) (hd := wz file) (f := f) | eapply putc_pre_0 with (hd := wz file) (f := f)];
        first [eassumption | unfold USTACK_TOP; lia]. }
    intros c1 HA1.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    { exact (GZPUTC r file 99 ltac:(unfold in_int; lia) (croom_room1 k r ROOM) API (hw_sz HW)). }
    { exact EN. }
    { split; [split; [exact GZF | reflexivity] | split; [rewrite gzw_wz; reflexivity | split; [exact WOK | exact ERRC0]]]. }
    { constructor. }
    { exact SKB. }
    { exact S16. }
    { exact FRM. }
    { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
    { exact (pin_mat_stable PMc (cfg_model cf) MST). }
    { exact AR. }
    { exact COK. }
    { exact CEIL. }
    { exact FKB. }
    { lia. }
    { exact LVB. }
    { rewrite PC_PUTC. exact HA1. }
    after_callER 1 FGzputc.
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
      [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
    { intros ms <-. rewrite (ret_pc_even 0x86e30) by lia. apply putc_tail. exact RNG. }
    change (zlen [b]) with 1 in *. change (zlen (@nil Z)) with 0 in *.
    finish_join.
  - (* the byte e *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of]. rewrite GBIND.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen (b :: e :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    change (b :: e :: d2) with ([b; e] ++ d2) in HW.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
    { intros ms <-. eapply putc_pre_e with (lo := lo) (hd := wz file) (bsh := bsh) (f := f);
        first [eassumption | unfold USTACK_TOP; lia]. }
    intros c1 HA1.
    eapply (implMA_callAr RT nstep Hnobs env frame addr cl_live cl_frames).
    { exact (GZPUTC r file e ltac:(unfold in_int; lia) (croom_room1 k r ROOM) API (hw_sz HW)). }
    { exact EN. }
    { split; [split; [exact GZF | reflexivity] | split; [rewrite gzw_wz; reflexivity | split; [exact WOK | exact ERRC0]]]. }
    { constructor. }
    { exact SKB. }
    { exact S16. }
    { exact FRM. }
    { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
    { exact (pin_mat_stable PMc (cfg_model cf) MST). }
    { exact AR. }
    { exact COK. }
    { exact CEIL. }
    { exact FKB. }
    { lia. }
    { exact LVB. }
    { rewrite PC_PUTC. exact HA1. }
    after_callER 1 FGzputc.
    replace (dp + zlen (b :: e :: d2) - zlen d2) with (dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
      [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
    { intros ms <-. rewrite (ret_pc_even 0x86e30) by lia. apply putc_tail. exact RNG. }
    change (zlen [b; e]) with 2 in *.
    finish_join.
Qed.

(** Case 7, gzungetc(c, file): c the next byte, or 99 with none left; below 0 the call ends. *)
Lemma case7A : case_stmtA 7.
Proof.
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA.
  change (wz (jtP 7)) with (wz 0x86bd4) in HA.
  pose proof (hw_call_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') FGzungetc
                ltac:(lia) HW) as (EN & GZF & MOK & API & SKB & S16 & AR & COK & FKB & CRB & LVB).
  pose proof (hw_ceilK (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp _ HW) as CEIL.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & DATA & DRNG & ACC & _ & DPOS & DLO & DLEN & S1 & S2 & S3 & S4 & S5
                    & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _).
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _).
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in HF.
  pose proof (af_sp0_win RT AF Σ m AR) as W0. rewrite SP0 in W0.
  unfold STACK_WIN in LOW. unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5.
  pose proof STK as (LO0 & _ & _).
  assert (LOS0 : 0x7fff7f800000 <= lo) by lia.
  assert (SPH0 : sp1 + 136 <= USTACK_TOP) by (unfold USTACK_TOP; lia).
  pose proof EN as (ENV & _).
  assert (ROK : GzReadContracts.rd_ok rd_eof r s) by (intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ ENV)).
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC0 & _). destruct HC0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERRC0).
  destruct d' as [|e d2].
  - (* no byte left: 99 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of]. rewrite GBIND.
    change (b :: []) with ([b] ++ []) in HW.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
    { intros ms <-. first [eapply ungetc_pre_0 with (lo := lo) (hd := wz file) (f := f) | eapply ungetc_pre_0 with (hd := wz file) (f := f)];
        first [eassumption | unfold USTACK_TOP; lia]. }
    intros c1 HA1.
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    { exact (GZUNGETC r file 99 ltac:(unfold in_int; lia) API (croom_room0 k r ROOM) (croom_low k r ROOM)). }
    { exact EN. }
    { split; [rewrite gzw_wz; reflexivity
             | split; [split; [exact GZF | reflexivity] | split; [exact ROK | exact ERRC0]]]. }
    { constructor. }
    { exact SKB. }
    { exact S16. }
    { exact FRM. }
    { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
    { exact (pin_mat_stable PMc (cfg_model cf) MST). }
    { exact AR. }
    { exact COK. }
    { exact CEIL. }
    { exact FKB. }
    { exact CRB. }
    { exact LVB. }
    { rewrite PC_UNGETC. exact HA1. }
    after_callRE 0 0x86e1c ungetc_tail.
    replace (dp + zlen [b] - zlen (@nil Z)) with (dp + zlen [b]) by (change (zlen (@nil Z)) with 0; lia).
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
      [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
    { intros ms <-. rewrite (ret_pc_even 0x86e1c) by lia. apply ungetc_tail. exact RNG. }
    change (zlen [b]) with 1 in *. change (zlen (@nil Z)) with 0 in *.
    finish_join.
  - (* the byte e *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op calls_of]. rewrite GBIND.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (Z1 : 0 < zlen (b :: e :: d2)) by (unfold zlen; cbn [length]; lia).
    destruct (ACC Z1 1 ltac:(unfold zlen; cbn [length]; lia)) as (bsh & SHB0 & SHOK).
    pose proof (bytes_at_nth1 bsegs m dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) DATA eq_refl) as BY.
    change (Z.of_nat 1) with 1 in BY.
    change (b :: e :: d2) with ([b; e] ++ d2) in HW.
    eapply (implMA_evt RT AF nstep Hnobs _ _ _ Σ PMc (cfg_model cf)); [exact MST | exact (asta_pin RT Σ PMc _ cf HA) | |].
    { intros ms <-. eapply ungetc_pre_e with (lo := lo) (hd := wz file) (bsh := bsh) (f := f);
        first [eassumption | unfold USTACK_TOP; lia]. }
    intros c1 HA1.
    eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames).
    { exact (GZUNGETC r file e ltac:(unfold in_int; lia) API (croom_room0 k r ROOM) (croom_low k r ROOM)). }
    { exact EN. }
    { split; [rewrite gzw_wz; reflexivity
             | split; [split; [exact GZF | reflexivity] | split; [exact ROK | exact ERRC0]]]. }
    { constructor. }
    { exact SKB. }
    { exact S16. }
    { exact FRM. }
    { exact (pin_fdfs_only PMc (cfg_model cf) FDO). }
    { exact (pin_mat_stable PMc (cfg_model cf) MST). }
    { exact AR. }
    { exact COK. }
    { exact CEIL. }
    { exact FKB. }
    { exact CRB. }
    { exact LVB. }
    { rewrite PC_UNGETC. exact HA1. }
    after_callRE 0 0x86e1c ungetc_tail.
    replace (dp + zlen (b :: e :: d2) - zlen d2) with (dp + zlen [b; e]) by (unfold zlen; cbn [length]; lia).
    eapply (implMA_ret_evt RT AF nstep _ _ _ Σ' (fun _ => True) (cfg_model cf'));
      [exact mat_stable_true | exact (asta_pin RT Σ' _ _ cf' HA'') | |].
    { intros ms <-. rewrite (ret_pc_even 0x86e1c) by lia. apply ungetc_tail. exact RNG. }
    change (zlen [b; e]) with 2 in *.
    finish_join.
Qed.

(** ** The eight one-call cases: `ld a0,72(s1); jal F; j 0x874a8` (the handle in the frame's cell at sp1 + 72) *)

(** A room at a case is a room at the join, for a call that moves no handle. *)
Lemma croom_hroom : forall (k : nat) (r : option G), croomP k r -> hroomP k r.
Proof.
  intros k r (U & L & _). split.
  - intros g Hg. specialize (U g Hg). assert (0 <= 2 ^ 32) by lia. lia.
  - intros g Hg. specialize (L g Hg). lia.
Qed.

(** A pure model operation whose machine still calls: the call's own [ret], then the operation's. *)
Lemma implMA_pure_l : forall {A B : Type} (y : A) (x : B) (s : St) Q c,
  implMA bsegs node nstep obsF (mbind (mret y) (fun _ => mret x)) s Q c -> implMA bsegs node nstep obsF (mret x) s Q c.
Proof. intros A B y x s Q c H. unfold implMA in *. rewrite <- (mbind_mret y (fun _ => mret x) s). exact H. Qed.

(** The case's opening: its facts, the call's premises at the case ([hw_call_preA]), the model unfolded. *)
Ltac simple_intro cs pcC fn :=
  intros k fs c s0st m00 Σ0 lo usp gp tp rsav sp1 f vsh s m Σ r file dp b d' ra t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 s6v s10v s11v
    t3 t4 t5 t6 F fc PMc cf HK HB HW FRM ROOM FDO MST HA;
  change (wz (jtP cs)) with (wz pcC) in HA;
  pose proof (hw_call_pre (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp (b :: d') fn
                ltac:(lia) HW) as (EN & GZF & MOK & API & SKB & S16 & AR & COK & FKB & CRB & LVB);
  pose proof (hw_ceilK (1 - k) fs c s0st m00 Σ0 lo usp tp rsav sp1 f vsh s m Σ r file dp _ HW) as CEIL;
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & HC & _ & _ & _ & _ & _ & _ & _ & S1 & S2 & S3 & S4 & S5
                    & F1 & F2 & F3 & F4 & _ & MI & STK & FRS & SP0 & _ & _ & _ & LOW & _);
  destruct HC as ((j0 & j16 & j1 & w8 & HF & _) & _);
  change (hframe m sp1 f (wz file) w8 j0 j16 j1) in HF;
  pose proof (af_sp0_win RT AF Σ m AR) as W0; rewrite SP0 in W0;
  unfold STACK_WIN in LOW; unfold FUZZ_STACK_GZ, USTACK_TOP in S4, S5;
  pose proof STK as (LO0 & _ & _);
  assert (LOS0 : 0x7fff7f800000 <= lo) by lia;
  assert (SPH0 : sp1 + 136 <= USTACK_TOP) by (unfold USTACK_TOP; lia);
  pose proof EN as (ENV & _);
  cbn [dec_op_body fst snd run_op_p run_op calls_of];
  change (b :: d') with ([b] ++ d') in HW;
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).

(** The walk to the callee's entry and the call by its A contract [ctr]; [pre] proves the contract's pre. *)
Ltac simple_call prew ctr pre pceq :=
  eapply (implMA_evt RT AF nstep Hnobs _ _ _ _ _ (cfg_model _));
    [ eassumption | eapply asta_pin; eassumption | intros ms <-; eapply prew with (hd := wz _);
      first [eassumption | unfold USTACK_TOP; lia] | ];
  let c1 := fresh "c1" in let HA1 := fresh "HA1" in intros c1 HA1;
  eapply (implMA_callA RT nstep Hnobs env frame addr cl_live cl_frames);
  [ exact ctr | eassumption | pre | constructor | eassumption | eassumption | eassumption
  | eapply pin_fdfs_only; eassumption | eapply pin_mat_stable; eassumption | eassumption | eassumption
  | eassumption | eassumption | eassumption | eassumption | rewrite pceq; exact HA1 | ].

(** The return walk `j 0x874a8` and the join, from the world after the call [HW2] and the room [HR]. *)
Ltac simple_finish pcR tailN :=
  eapply (implMA_ret_evt RT AF nstep _ _ _ _ (fun _ => True) (cfg_model _));
    [ exact mat_stable_true | eapply asta_pin; eassumption
    | intros ms <-; rewrite (ret_pc_even pcR) by lia; apply tailN | ];
  let c'' := fresh "c''" in let Hc := fresh "Hc" in intros c'' Hc;
  eapply join_after; [eassumption | eassumption | eassumption |];
  eapply asta_mono; [exact (asta_true RT _ _ _ c'' Hc) |];
  intros ms E; subst ms; unfold join_st, case_st; reflexivity.

(** A query's post ([res_same]: the value, the handle as it was): the world after the call at one more operation done. *)
Ltac same_after :=
  let x := fresh "x" in let s' := fresh "s'" in let cf' := fresh "cf'" in
  intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK');
  cbv beta; try rewrite GRET;
  destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA';
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES');
  destruct RES' as (A0' & RNG & GZF');
  cbn [ms_mem] in AFT;
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (?pre ++ ?rest), MOK : mode_ok ?r, API : api_ok ?r,
    ROOM : croomP ?k ?r |- _ =>
    assert (ZPR : 0 < zlen (pre ++ rest)) by (unfold zlen; cbn [app length]; lia);
    pose proof (hw_after (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' m' Σ' r ltac:(lia) ZPR HW EN' FRAME' AFT
                  FRS' CR' (Z.le_refl _) SP' VS' LV' GZF' MOK API (hw_sz HW)) as HW2;
    replace (S (1 - k)) with (2 - k)%nat in HW2 by lia;
    pose proof (croom_hroom k r ROOM) as HROOM
  end.

(** [same_after] for a query at ERRNO_IV whose post is [res_same /\ errno's cell] (gzoffset). *)
Ltac same_afterE :=
  let x := fresh "x" in let s' := fresh "s'" in let cf' := fresh "cf'" in
  intros x s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK');
  cbv beta; try rewrite GRET;
  destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA';
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & KEEP' & RES');
  let HE' := fresh "HE'" in destruct RES' as ((A0' & RNG & GZF') & HE');
  cbn [ms_mem] in AFT;
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (?pre ++ ?rest), MOK : mode_ok ?r, API : api_ok ?r,
    ROOM : croomP ?k ?r |- _ =>
    assert (ZPR : 0 < zlen (pre ++ rest)) by (unfold zlen; cbn [app length]; lia);
    pose proof (hw_afterE (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' m' Σ' r ltac:(lia) ZPR HW EN' FRAME' HE' AFT
                  FRS' CR' (Z.le_refl _) SP' VS' LV' GZF' MOK API (hw_sz HW)) as HW2;
    replace (S (1 - k)) with (2 - k)%nat in HW2 by lia;
    pose proof (croom_hroom k r ROOM) as HROOM
  end.

(** musl's errno cell at a case's world (hcellsP's last cell), for a call at ERRNO_IV. *)
Ltac hw_errno :=
  lazymatch goal with
  | HW : hworldA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ =>
      let HERR := fresh "HERR" in
      pose proof HW as (_ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HERR) & _)
  end.

(** Case 5, gztell(file) (pure in the model). *)
Lemma case5A : case_stmtA 5.
Proof.
  simple_intro 5 0x86c60 FGztell. rewrite GRET.
  apply (implMA_pure_l (gztell r)). rewrite <- (GRET _ (gztell r)).
  simple_call pre_5 (GZTELL r file (croom_room0 k r ROOM) API)
    ltac:(split; [exact GZF | reflexivity]) PC_TELL.
  same_after. change (zlen [b]) with 1 in *. simple_finish (0x86c60 + 8) tail_5.
Qed.

(** Case 14, gzeof(file) (pure in the model). *)
Lemma case14A : case_stmtA 14.
Proof.
  simple_intro 14 0x86938 FGzeof. rewrite GRET.
  apply (implMA_pure_l (gzeof r)). rewrite <- (GRET _ (gzeof r)).
  simple_call pre_14 (GZEOF r file API) ltac:(split; [exact GZF | reflexivity]) PC_EOF.
  same_after. change (zlen [b]) with 1 in *. simple_finish (0x86938 + 8) tail_14.
Qed.

(** Case 12, gzoffset(file). *)
Lemma case12A : case_stmtA 12.
Proof.
  simple_intro 12 0x86ae8 FGzoffset. rewrite GBIND. hw_errno.
  simple_call pre_12 (GZOFFSET r file API) ltac:(split; [split; [exact GZF | reflexivity] | exact HERR]) PC_OFFSET.
  same_afterE. change (zlen [b]) with 1 in *. simple_finish (0x86ae8 + 8) tail_12.
Qed.

(** Case 13, gzrewind(file). *)
Lemma case13A : case_stmtA 13.
Proof.
  simple_intro 13 0x86c7c FGzrewind. rewrite GBIND. hw_errno.
  simple_call pre_13 (GZREWIND r file (croom_room0 k r ROOM) API)
    ltac:(split; [split; [exact GZF | reflexivity] | exact HERR]) PC_REWIND.
  after_callE 0 0 tail_13. change (zlen [b]) with 1 in *. simple_finish (0x86c7c + 8) tail_13.
Qed.

(** Case 6, gzgetc(file). *)
Lemma case6A : case_stmtA 6.
Proof.
  simple_intro 6 0x86c88 FGzgetc. rewrite GBIND. hw_errno.
  assert (ROK : GzReadContracts.rd_ok rd_eof r s) by (intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ ENV)).
  simple_call pre_6 (GZGETC r file API (croom_room1 k r ROOM))
    ltac:(split; [split; [exact GZF | reflexivity] | split; [exact ROK | exact HERR]]) PC_GETC.
  after_callRE 1 0 tail_6. change (zlen [b]) with 1 in *. simple_finish (0x86c88 + 8) tail_6.
Qed.

(** Case 20, gzgetc_(file). *)
Lemma case20A : case_stmtA 20.
Proof.
  simple_intro 20 0x86c54 FGzgetc_. rewrite GBIND. hw_errno.
  assert (ROK : GzReadContracts.rd_ok rd_eof r s) by (intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ ENV)).
  simple_call pre_20 (GZGETC_ r file API (croom_room1 k r ROOM))
    ltac:(split; [split; [exact GZF | reflexivity] | split; [exact ROK | exact HERR]]) PC_GETC_.
  after_callRE 1 0 tail_20. change (zlen [b]) with 1 in *. simple_finish (0x86c54 + 8) tail_20.
Qed.

(** Case 15, gzdirect(file). *)
Lemma case15A : case_stmtA 15.
Proof.
  simple_intro 15 0x86b9c FGzdirect. rewrite GBIND. hw_errno.
  assert (ROK : GzReadContracts.rd_ok rd_eof r s) by (intros g _ _; exact (L_rd_env _ _ _ _ _ _ _ _ ENV)).
  simple_call pre_15 (GZDIRECT r file API)
    ltac:(split; [split; [exact GZF | reflexivity] | split; [exact ROK | exact HERR]]) PC_DIRECT.
  after_callRE 0 0 tail_15. change (zlen [b]) with 1 in *. simple_finish (0x86b9c + 8) tail_15.
Qed.

(** Case 18, gzclearerr(file): its result is the handle. *)
Lemma case18A : case_stmtA 18.
Proof.
  simple_intro 18 0x86c94 FGzclearerr. rewrite GBIND.
  simple_call pre_18 (GZCLEARERR r file API) ltac:(split; [exact GZF | reflexivity]) PC_CLEARERR.
  intros r' s' cf' (Σ' & HA' & FRS' & CR' & SP' & VS' & LV' & LK').
  cbv beta. rewrite GRET.
  destruct (ASTA_unpack RT Σ' _ _ cf' HA') as (ms' & (POST & AFT) & HA''); clear HA'.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & -> & FRM' & EN' & FRAME' & KEEP' & (GZF' & STEP & API' & PK)).
  cbn [ms_mem] in AFT.
  pose proof (mode_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r r' 0 GZF GZF' STEP MOK)
    as MOK'.
  pose proof (hroom_afterA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m s' m' file r r' 0 k GZF GZF'
                STEP ltac:(lia) ROOM) as HROOM.
  pose proof (pot_stepA addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks hpot _ _ _ _ _ _ _ _ HPOT_KEEP GZF GZF'
                STEP PK) as HP'.
  assert (ZPR : 0 < zlen ([b] ++ d')) by (unfold zlen; cbn [app length]; lia).
  pose proof (hw_after (1 - k) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s' m' Σ' r' ltac:(lia) ZPR HW EN' FRAME' AFT
                FRS' CR' HP' SP' VS' LV' GZF' MOK' API' (pot_sz GZF GZF' PK (hw_sz HW))) as HW2.
  replace (S (1 - k)) with (2 - k)%nat in HW2 by lia.
  change (zlen [b]) with 1 in *. simple_finish (0x86c94 + 8) tail_18.
Qed.

End CaseB.
