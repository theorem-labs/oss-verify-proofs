(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Case.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable stack_of : gz_fn -> Z.
Variable GZ_STACK : Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

(** The kit, at this section's variables. *)
Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let pure_call := @UHarnessKit.pure_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @UHarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_k := @UHarnessKit.room_k St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_0 := @UHarnessKit.room_0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @UHarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @UHarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_after := @UHarnessKit.join_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @UHarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @UHarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @UHarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @UHarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_same := @UHarnessKit.join_same St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The temp file's fd facts, read off any env (GzH/HarnessCase's text). *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

Lemma env_rd_ok : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo ->
  forall g, f = Some g -> g_mode g = GZ_READ -> rd_eof s (g_fd g).
Proof. intros c s m O sp tp lo f E g _ _. exact (L_rd_env _ _ _ _ _ _ _ _ E). Qed.

(** The input lies below 2^47: UBSan's pointer checks on it ([p + 1 = 0]) never fire. *)
Lemma hw_dp_bound : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> 0 < dp /\ dp + zlen rest <= 2 ^ 47.
Proof.
  intros until rest. intros (_ & _ & ENV & _ & _ & _ & _ & _ & _ & _ & DPOS & DLO & _ & LO & _ & SPB).
  pose proof LAWS as (_ & L_stk & _).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  lia.
Qed.

(** Case 5, gztell(file): the model is pure ([GTell] is [ret]). *)
Lemma case5 :
  gztell_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 5.
Proof.
  intros GZTELL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGztell HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 5)) with (wz 94024).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZTELL r file (room_0 _ _ ROOM) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                                                | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 94032)) with (wz 94032) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 14, gzeof(file): pure as well. *)
Lemma case14 :
  gzeof_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 14.
Proof.
  intros GZEOF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzeof HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 14)) with (wz 93460).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZEOF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                            | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 93468)) with (wz 93468) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 12, gzoffset(file): lseek(fd, 0, SEEK_CUR) in the model, its result dropped. *)
Lemma case12 :
  gzoffset_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 12.
Proof.
  intros GZOFF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzoffset HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 12)) with (wz 93760).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZOFF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity] | exact STKB | exact AL | exact FRM] |].
  intros x s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 93768)) with (wz 93768) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 18, gzclearerr(file): the handle after it. *)
Lemma case18 :
  gzclearerr_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 18.
Proof.
  intros GZCLR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclearerr HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 18)) with (wz 94076).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZCLR r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity]
                                      | exact STKB | exact AL | exact FRM] |].
  intros r' s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (GZF' & STEP' & API')).
  subst ms'.
  replace (ret_pc (wz 94084)) with (wz 94084) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                     | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                     | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                             ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Cases 22-24: zlibVersion(), zlibCompileFlags(), get_crc_table(), leaf functions the case runs through. *)
Lemma case22 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 22.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 22)) with (wz 94144).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case23 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 23.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 23)) with (wz 94192).
  rewrite GRET. apply implM_ret.
  do 4 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case24 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 24.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 24)) with (wz 93836).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 13, gzrewind(file), its result dropped. *)
Lemma case13 :
  gzrewind_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 13.
Proof.
  intros GZRW.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzrewind HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 13)) with (wz 94052).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZRW r file (room_0 _ _ ROOM) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity]
                                                      | exact STKB | exact AL | exact FRM] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 94060)) with (wz 94060) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                     | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                     | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                             ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 21, gzclose(file); file = NULL. *)
Lemma case21 :
  gzclose_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok rd_eof ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 21.
Proof.
  intros GZCL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclose HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 21)) with (wz 94036).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZCL r file (room_0 _ _ ROOM) (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)
                     (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [exact (env_rd_ok _ _ _ _ _ _ _ _ ENV) | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & NONE')).
  subst ms'. cbn [fst snd] in ENV', NONE'. subst r'.
  replace (ret_pc (wz 94044)) with (wz 94044) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  do 2 step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] d' s' m' None 0);
    [exact HW | exact FRAME' | exact ENV' | split; [reflexivity | intros g HH; discriminate HH]
    | intros g HH; discriminate HH | intros g HH; discriminate HH | exact FRM' | split; intros g HH; discriminate HH].
Qed.

(** Case 10 from 0x1701c: gzflush(file, flush), its result dropped. *)
Lemma c10_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) fl
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzflush_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= fl < 256 ->
  implM usegs (gbind gops (gzflush gops gfuel r fl) (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz fl) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17124) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZFL HW FRM ROOM HFL.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzflush HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZFL r file fl ltac:(unfold in_int; lia) (room_0 _ _ ROOM)
                       (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', STEP'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 94508)) with (wz 94508) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                           ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 10, gzflush(file, flush): the flush byte, or 0 with no input left. *)
Lemma case10 :
  gzflush_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 10.
Proof.
  intros GZFL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 10)) with (wz 94088).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    step. br_lit. step. apply evt_done.
    replace (dp + zlen [b] - zlen []) with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
    eapply (c10_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 0); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: d1)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    assert (ZL1 : zlen (b :: b1 :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    do 4 step. apply evt_done.
    rewrite (zxb_wz b1) by lia.
    replace (zlen (b :: b1 :: d1) + -2) with (zlen d1) by lia.
    replace (dp + zlen (b :: b1 :: d1) - zlen d1) with (dp + zlen [b; b1]) by (rewrite ZL1; unfold zlen; cbn; lia).
    eapply (c10_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 b1); try assumption; lia.
Qed.

(** Case 0 from 0x16f8c: gzputc(file, c); a negative result ends the call. *)
Lemma c0_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) cc
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzputc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= cc < 256 ->
  implM usegs (gbind gops (gzputc gops gfuel r cc) (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz cc) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17094) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZPC HW FRM ROOM HCC.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzputc HW) as (ENV & GZF & STKB & AL).
  assert (ROOM1 : gz_room r 1).
  { eapply gz_room_mono; [| exact (proj1 ROOM)].
    assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
    assert (2 ^ 32 = 4294967296) by reflexivity. lia. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZPC r file cc ltac:(unfold in_int; lia) ROOM1 (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  destruct RES' as [A0 _]. subst a0'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; apply Z.leb_le; vm_compute; reflexivity) ROOM)
    as HR'.
  pose proof (gzw_sign rr RNG') as SG.
  replace (ret_pc (wz 94364)) with (wz 94364) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K; cbn [snd] in K.
  - (* r >= 0: the join *)
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K).
    apply evt_done.
    eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                     | exact HR'].
  - (* r < 0: goto exit *)
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K).
    do 2 step. apply evt_done.
    eapply join_stop; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                      | exact HR'].
Qed.

(** Case 0, gzputc(file, c): the byte, or 99 with no input left. *)
Lemma case0 :
  gzputc_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 0.
Proof.
  intros GZPC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 0)) with (wz 93400).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    step. br_lit. step. apply evt_done.
    replace (dp + zlen [b] - zlen []) with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
    eapply (c0_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 99); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: d1)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    assert (ZL1 : zlen (b :: b1 :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    do 4 step. apply evt_done.
    rewrite (zxb_wz b1) by lia.
    replace (zlen (b :: b1 :: d1) + -2) with (zlen d1) by lia.
    replace (dp + zlen (b :: b1 :: d1) - zlen d1) with (dp + zlen [b; b1]) by (rewrite ZL1; unfold zlen; cbn; lia).
    eapply (c0_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 b1); try assumption; lia.
Qed.

(** Case 9 from 0x170ac: gzsetparams(file, level, strategy); a negative result ends the call. *)
Lemma c9_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) lv st
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
    frame wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= lv < 256 -> 0 <= st < 256 ->
  implM usegs (gbind gops (gzsetparams gops gfuel r lv st)
                 (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz lv) (wz st) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x171b4) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZSP HW FRM ROOM HLV HST.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzsetparams HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZSP r file lv st ltac:(unfold in_int; lia) ltac:(unfold in_int; lia) (room_0 _ _ ROOM)
                         (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV
               | split; [split; [exact GZF | reflexivity] |];
                 split; [rewrite gzw_small by lia; reflexivity |];
                 split; [rewrite gzw_small by lia; reflexivity | exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  destruct RES' as [A0 _]. subst a0'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; apply Z.leb_le; vm_compute; reflexivity) ROOM)
    as HR'.
  pose proof (gzw_sign rr RNG') as SG.
  replace (ret_pc (wz 94652)) with (wz 94652) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K; cbn [snd] in K.
  - (* r < 0: goto exit *)
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K).
    step. apply evt_done.
    eapply join_stop; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                      | exact HR'].
  - (* r >= 0: the join *)
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K).
    step. apply evt_done.
    eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM'
                     | exact HR'].
Qed.

(** Case 9, gzsetparams(file, level, strategy): two operand bytes, 1 and 2 by default. *)
Lemma case9 :
  gzsetparams_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env
    frame wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 9.
Proof.
  intros GZSP.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 9)) with (wz 93772).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 [|b2 d2]].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    step. br_lit. do 3 step. apply evt_done.
    replace (dp + zlen [b] - zlen []) with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
    eapply (c9_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 1 2); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read usegs _ dp (gz_bytes [b; b1]) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl) as RD1.
    assert (ZLb : zlen [b; b1] = 2) by reflexivity.
    step. br_lit. step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    do 4 step. br_lit. do 2 step. apply evt_done.
    rewrite (zxb_wz b1) by lia.
    replace (dp + zlen [b; b1] - zlen []) with (dp + zlen [b; b1]) by (unfold zlen; cbn [length]; lia).
    eapply (c9_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] b1 2); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as BR2. cbv beta in BR2.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD1.
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 2 (Z_to_bv 8 b2) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD2.
    assert (ZL1 : zlen (b :: b1 :: b2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite !zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    do 4 step. if_cases K3; zify_cond K3;
      try (exfalso; rewrite ?ZL1 in K3; rewrite ?Z.mod_small in K3 by lia; lia).
    step. step. if_cases K4; zify_cond K4;
      try (exfalso; rewrite ?Z.mod_small in K4 by lia; lia).
    do 3 step. apply evt_done.
    rewrite (zxb_wz b1) by lia. rewrite (zxb_wz b2) by lia.
    replace (zlen (b :: b1 :: b2 :: d2) + -3) with (zlen d2) by lia.
    replace (dp + zlen (b :: b1 :: b2 :: d2) - zlen d2) with (dp + zlen [b; b1; b2])
      by (rewrite ZL1; unfold zlen; cbn; lia).
    eapply (c9_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1; b2] d2 b1 b2); try assumption; lia.
Qed.

End Case.
