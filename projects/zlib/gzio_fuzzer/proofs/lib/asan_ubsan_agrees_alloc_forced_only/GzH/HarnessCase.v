(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzWrite.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSeal HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import HarnessKit.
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
Hypothesis LAWS : env_laws psegs addr env frame client.
(** HarnessPro's L_fclient and L_csub. *)
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
(** A stack cell's bytes come in through [h_vla_open] (HarnessPro's VLA_OPEN and VLA_CLOSE). *)
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at psegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM psegs (k bs) s Q ms ->
  implM psegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

(** The kit, at this section's variables. *)
Let igb := @HarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let pure_call := @HarnessKit.pure_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @HarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_k := @HarnessKit.room_k St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_0 := @HarnessKit.room_0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let frame_carry0 := @HarnessKit.frame_carry0 St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call := @HarnessKit.hw_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @HarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @HarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_after := @HarnessKit.join_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @HarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_local := @HarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let live_after := @HarnessKit.live_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @HarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @HarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @HarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_after := @HarnessKit.room_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @HarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @HarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_same := @HarnessKit.join_same St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The temp file's fd facts, read off any env (the instance's env carries them for every fd): the write calls
    take [wr_okf], gzclose also the read side. *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

Lemma env_wr_okf : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo -> wr_okf wr_ok s f.
Proof. intros c s m O sp tp lo f E g _ _. exact (L_wr_env _ _ _ _ _ _ _ _ E). Qed.

Lemma env_rd_ok : forall c s m O sp tp lo (f : option G), env c s m O sp tp lo ->
  forall g, f = Some g -> g_mode g = GZ_READ -> rd_eof s (g_fd g).
Proof. intros c s m O sp tp lo f E g _ _. exact (L_rd_env _ _ _ _ _ _ _ _ E). Qed.

(** Case 5, gztell(file): the model is pure ([GTell] is [ret]). *)
Lemma case5 :
  gztell_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 5.
Proof.
  intros GZTELL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGztell HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 5)) with (wz 93204).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZTELL r file (room_0 _ _ ROOM) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                                                | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 93212)) with (wz 93212) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 14, gzeof(file): pure as well. *)
Lemma case14 :
  gzeof_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 14.
Proof.
  intros GZEOF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzeof HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 14)) with (wz 92736).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply pure_call; [eapply (GZEOF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
                     [exact ENV | split; [exact GZF | reflexivity]
                                            | exact STKB | exact AL | exact FRM] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 92744)) with (wz 92744) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 12, gzoffset(file): lseek(fd, 0, SEEK_CUR) in the model, its result dropped. *)
Lemma case12 :
  gzoffset_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 12.
Proof.
  intros GZOFF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzoffset HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 12)) with (wz 92988).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZOFF r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW)); [exact ENV | split; [exact GZF | reflexivity]
                                      | exact STKB | exact AL | exact FRM] |].
  intros x s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (A0 & RNG & GZF')).
  subst ms'.
  replace (ret_pc (wz 92996)) with (wz 92996) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + 1) by (rewrite zlen_cons1; lia).
  eapply join_after; [exact HW | exact FRAME' | exact ENV' | exact GZF' | eapply hw_mode; exact HW
                     | eapply hw_api; exact HW | exact FRM'
                     | exact (room_k _ _ ROOM)].
Qed.

(** Case 18, gzclearerr(file): the handle after it. *)
Lemma case18 :
  gzclearerr_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 18.
Proof.
  intros GZCLR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclearerr HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 18)) with (wz 93256).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZCLR r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [exact ENV | split; [exact GZF | reflexivity]
                                      | exact STKB | exact AL | exact FRM] |].
  intros r' s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (GZF' & STEP' & API')).
  subst ms'.
  replace (ret_pc (wz 93264)) with (wz 93264) by (apply bv_eq; vm_compute; reflexivity).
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
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 22)) with (wz 93308).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case23 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 23.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 23)) with (wz 93348).
  rewrite GRET. apply implM_ret.
  do 4 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

Lemma case24 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 24.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  change (wz (jt 24)) with (wz 93048).
  rewrite GRET. apply implM_ret.
  do 5 step. apply evt_done.
  eapply join_same; [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 13, gzrewind(file), its result dropped. *)
Lemma case13 :
  gzrewind_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 13.
Proof.
  intros GZRW.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzrewind HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 13)) with (wz 93232).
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
  replace (ret_pc (wz 93240)) with (wz 93240) by (apply bv_eq; vm_compute; reflexivity).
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
  gzclose_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok rd_eof ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 21.
Proof.
  intros GZCL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzclose HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 21)) with (wz 93216).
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
  replace (ret_pc (wz 93224)) with (wz 93224) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  do 2 step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] d' s' m' None 0);
    [exact HW | exact FRAME' | exact ENV' | split; [reflexivity | intros g HH; discriminate HH]
    | intros g HH; discriminate HH | intros g HH; discriminate HH | exact FRM' | split; intros g HH; discriminate HH].
Qed.

(** Case 10 from 0x16d04: gzflush(file, flush), its result dropped. *)
Lemma c10_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) fl
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzflush_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= fl < 256 ->
  implM psegs (gbind gops (gzflush gops gfuel r fl) (fun x => match x with (f, _) => gret gops (f, false) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz fl) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16dd4) fc None m (seg_rom psegs)).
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
  replace (ret_pc (wz 93660)) with (wz 93660) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM' | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                           ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 10, gzflush(file, flush): the flush byte, or 0 with no input left. *)
Lemma case10 :
  gzflush_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 10.
Proof.
  intros GZFL.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 10)) with (wz 93268).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    step. br_lit. step. apply evt_done.
    replace (dp + zlen [b] - zlen []) with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
    eapply (c10_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 0); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: d1)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    assert (ZL1 : zlen (b :: b1 :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    do 4 step. apply evt_done.
    rewrite (zxb_wz b1) by lia.
    replace (zlen (b :: b1 :: d1) + -2) with (zlen d1) by lia.
    replace (dp + zlen (b :: b1 :: d1) - zlen d1) with (dp + zlen [b; b1]) by (rewrite ZL1; unfold zlen; cbn; lia).
    eapply (c10_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 b1); try assumption; lia.
Qed.

(** Case 0 from 0x16c94: gzputc(file, c); a negative result ends the call. *)
Lemma c0_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) cc
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzputc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= cc < 256 ->
  implM psegs (gbind gops (gzputc gops gfuel r cc) (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz cc) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d4c) fc None m (seg_rom psegs)).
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
  replace (ret_pc (wz 93524)) with (wz 93524) by (apply bv_eq; vm_compute; reflexivity).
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
  gzputc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 0.
Proof.
  intros GZPC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 0)) with (wz 92692).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    step. br_lit. step. apply evt_done.
    replace (dp + zlen [b] - zlen []) with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
    eapply (c0_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 99); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: d1)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    assert (ZL1 : zlen (b :: b1 :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    do 4 step. apply evt_done.
    rewrite (zxb_wz b1) by lia.
    replace (zlen (b :: b1 :: d1) + -2) with (zlen d1) by lia.
    replace (dp + zlen (b :: b1 :: d1) - zlen d1) with (dp + zlen [b; b1]) by (rewrite ZL1; unfold zlen; cbn; lia).
    eapply (c0_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 b1); try assumption; lia.
Qed.

(** Case 9 from 0x16d84: gzsetparams(file, level, strategy); a negative result ends the call. *)
Lemma c9_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) lv st
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzsetparams_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= lv < 256 -> 0 <= st < 256 ->
  implM psegs (gbind gops (gzsetparams gops gfuel r lv st)
                 (fun x => match x with (f, r0) => gret gops (f, r0 <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz lv) (wz st) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e54) fc None m (seg_rom psegs)).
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
  replace (ret_pc (wz 93788)) with (wz 93788) by (apply bv_eq; vm_compute; reflexivity).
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
  gzsetparams_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 9.
Proof.
  intros GZSP.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 9)) with (wz 93000).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 [|b2 d2]].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    step. br_lit. do 3 step. apply evt_done.
    replace (dp + zlen [b] - zlen []) with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
    eapply (c9_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 1 2); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read psegs _ dp (gz_bytes [b; b1]) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl) as RD1.
    step. br_lit. do 3 step. br_lit. do 3 step. apply evt_done.
    rewrite (zxb_wz b1) by lia.
    replace (dp + zlen [b; b1] - zlen []) with (dp + zlen [b; b1]) by (unfold zlen; cbn [length]; lia).
    eapply (c9_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] b1 2); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as BR2. cbv beta in BR2.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD1.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 2 (Z_to_bv 8 b2) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD2.
    assert (ZL1 : zlen (b :: b1 :: b2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite !zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    do 3 step. if_cases K2; zify_cond K2;
      try (exfalso; rewrite ?ZL1 in K2; rewrite ?Z.mod_small in K2 by lia; lia).
    do 3 step. apply evt_done.
    rewrite (zxb_wz b1) by lia. rewrite (zxb_wz b2) by lia.
    replace (zlen (b :: b1 :: b2 :: d2) + -3) with (zlen d2) by lia.
    replace (dp + zlen (b :: b1 :: b2 :: d2) - zlen d2) with (dp + zlen [b; b1; b2])
      by (rewrite ZL1; unfold zlen; cbn; lia).
    eapply (c9_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1; b2] d2 b1 b2); try assumption; lia.
Qed.

(** The bytes after a cell string's NUL, to the cell's end, reach the aligned word holding the NUL (musl's strlen
    reads it whole): the cell is 16 bytes, 16-aligned. *)
Lemma cell_str_slack : forall m A (cb : list byte) (str suf : list Z) (k : nat),
  bytes_at psegs m A cb -> length cb = 16%nat -> A mod 16 = 0 -> firstn k cb = gz_bytes (str ++ 0 :: suf) ->
  exists sl, bytes_at psegs m (A + zlen str + 1) sl /\ (- (A + zlen str + 1)) mod 8 <= Z.of_nat (length sl).
Proof.
  intros m A cb str suf k H L AL E.
  assert (LS : (S (length str) <= 16)%nat).
  { pose proof (f_equal (@length byte) E) as LE. unfold gz_bytes in LE.
    rewrite length_map, length_app, length_firstn in LE. cbn [length] in LE. lia. }
  rewrite <- (firstn_skipn (S (length str)) cb) in H. apply bytes_at_app in H as [_ H].
  rewrite length_firstn in H.
  exists (skipn (S (length str)) cb). split.
  - replace (A + zlen str + 1) with (A + Z.of_nat (Nat.min (S (length str)) (length cb))) by (unfold zlen; lia).
    exact H.
  - rewrite length_skipn. unfold zlen. Z.div_mod_to_equations. lia.
Qed.

(** Case 1 from 0x16cec (sz in s3): the cell of [sz] bytes (16 on the stack), zeroed (harness patch 03), the copy
    of the input at [S], the NUL, gzputs, the cell's end; a negative result ends the call. *)
Lemma c1_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d1 : list Z) dp'
    (sz S : Z) (ra t0 t1 t2 a0v a1 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d1) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> Z.land (sz + 15) 48 = 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek sz d1)))
       (fun s => gbind gops (gzputs gops gfuel r (upto_nul s))
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r <? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d1)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0v a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz sz) s4v (wz 26) s11v (wz (zlen d1)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d60) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZPUTS HW FRM ROOM HK SZ A16 HS HD.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzputs) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d1) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d1) = zlen pre + zlen d1) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD1 : Z.of_nat (length (gz_bytes d1)) = zlen d1) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d1 <= lo) by lia.
  clear DATA.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 6 step.
  rewrite (unsigned_lit (sz + 15)) by lia. rewrite A16.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  rewrite (unsigned_lit 16) by lia.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  replace (bv_unsigned sp0 + -160 - 16) with (bv_unsigned sp0 + -176) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, sz - 1) *)
  set (nz := if zlen d1 <? sz then zlen d1 else sz - 1).
  assert (NZ : 0 <= nz <= zlen d1 /\ nz <= sz - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d1) sz); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  (* the probe piece, the cell's [sz] bytes (zeroed by memset: harness patch 03) and the rest of the 16 *)
  set (szn := Z.to_nat sz).
  assert (SZN : (nn <= szn - 1 /\ 1 <= szn <= 16)%nat) by (subst szn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [4072%nat; szn; (16 - szn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2. nat_lits MZ. nat_lits R2.
  replace (bv_unsigned sp0 + -4256 + 4080) with (bv_unsigned sp0 + -176) in MZ, R2 by lia.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d1)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -176) szn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; subst szn; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] szn zs [] [nn; (szn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1. nat_lits DST. nat_lits Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -176) S nn (gz_bytes (firstn nn d1)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d1) sz); lia).
  (* the cell as one byte array, then the harness's NUL at [sz - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the 16 bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (16 - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (sz + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (sz + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 3 step.
  all: apply evt_done.
  (* the model learns the cell, then gzputs(file, cell) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (sz + -1)) with (Z.to_nat (sz - 1)) in U' by lia;
         destruct (cell_vla_bytes d1 sz nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat sz) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (sz - 1) - nn) jr)) in *
       end.
  all: assert (D1R : Forall (fun x => 0 <= x < 256) (firstn nn d1))
         by (apply Forall_app in DRNG as [_ D1]; rewrite <- (firstn_skipn nn d1) in D1;
             apply Forall_app in D1 as [F1 _]; exact F1).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -176));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst szn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek sz d1) J) in *.
  all: assert (BV : exists suf, bs = upto_nul bs ++ 0 :: suf)
         by (apply upto_nul_prefix; rewrite VB2; apply in_or_app; right; apply in_or_app; right; left; reflexivity).
  all: destruct BV as [suf BV].
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D1R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: lazymatch type of UB2 with bytes_at _ ?mm ?A _ =>
         assert (CSTR : bytes_at psegs mm A (gz_bytes (upto_nul bs ++ [0])));
         [ rewrite BV in UB2; change (upto_nul bs ++ 0 :: suf) with (upto_nul bs ++ [0] ++ suf) in UB2;
           rewrite app_assoc, gz_bytes_app in UB2; apply bytes_at_app in UB2 as [UB3 _]; exact UB3 | ]
       end.
  all: assert (LBS : (length bs <= 16)%nat) by (rewrite VB2, !length_app, length_firstn; cbn [length]; subst J;
                                                rewrite length_map, length_firstn; lia).
  all: assert (LUB : 0 <= zlen (upto_nul bs) <= 16) by (unfold zlen; pose proof (upto_nul_length bs); lia).
  (* the string's slack to the aligned word, in the cell *)
  all: pose proof (cell_str_slack _ _ _ (upto_nul bs) suf (Z.to_nat sz) UB
                     ltac:(rewrite upd_length, length_app, LSRC, LREST; lia) ltac:(Z.div_mod_to_equations; lia)
                     (eq_trans VB1 (f_equal gz_bytes BV))) as SLK.
  (* the handle is untouched by the cell's writes *)
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (zlen (upto_nul bs))).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)];
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZPUTS r file (bv_unsigned sp0 + -176) (upto_nul bs) ltac:(lia) ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [split; [exact GZF1 | reflexivity] |];
                  split; [split; [exact CSTR | apply upto_nul_range; exact BSR] |];
                  split; [reflexivity |];
                  split; [rewrite unsigned_lit by lia; lia | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV) |]];
                  split; [exact SLK | split; lia]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzputs's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_sign rr RNG') as SG.
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (16 - nn))%nat with 16%nat in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize Nat.add] in K1; nat_lits K1;
          replace (bv_unsigned sp0 + -176 + 16) with (bv_unsigned sp0 + -160) in K1 by lia; exact K1 | idtac ].
  (* the cell's end, then the join or (r < 0) the exit *)
  all: replace (ret_pc (wz 93636)) with (wz 93636) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; apply (proj2 SG); exact K);
           step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; apply (proj1 SG); exact K);
           do 3 step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** Case 1, gzputs(file, input): a 16-byte cell with a copied prefix of the input and a NUL at [sz - 1]. *)
Lemma case1 :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzputs_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 1.
Proof.
  intros ZRDK ZRIK GZPUTS.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 1)) with (wz 93148).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 d1].
  - cbn [dec_op_body size16_or8 byte_map fst snd run_op_p run_op].
    step. br_lit. step. apply evt_done.
    eapply (c1_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] _ 8 (dp + 1)); try assumption; try lia;
      try reflexivity.
    unfold zlen; cbn [length]; lia.
  - cbn [dec_op_body size16_or8 byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: d1)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    assert (ZL1 : zlen (b :: b1 :: d1) = zlen d1 + 2) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d1) by (unfold zlen; lia).
    step. if_cases K; zify_cond K.
    { exfalso. rewrite zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    do 6 step. apply evt_done.
    rewrite (zxb_byte b1) by lia.
    replace (zlen (b :: b1 :: d1) + -2) with (zlen d1) by lia.
    destruct (sz_facts b1 BR1) as (SZ & A16).
    eapply (c1_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] d1 _ (Z.land b1 15 + 1) (dp + 2));
      try assumption; try lia; try reflexivity.
    rewrite ZL1; unfold zlen; cbn [length]; lia.
Qed.

(** Case 2 from 0x16e00, after s10's spill to the frame's probe word (the patched harness): a cell of [sz * ni]
    bytes (rounded up to 16 on the stack), zeroed (harness patch 03), the copy of the input at [S], the NUL,
    gzfwrite(cell, sz, ni, file), the cell's end, s10's reload; a zero result ends the call.  s9 saves the stack
    pointer and is reset to 79 after it. *)
Lemma c2_body : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d2 : list Z) dp'
    (sz ni S : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32)
    (z : word) (j1 : list byte),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d2) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> 1 <= ni <= 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  rw_cells psegs m (bv_unsigned sp0 + -144) [C8 z; CB 16 j1] -> z = wz (bv_unsigned sp0 + -144) ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek (sz * ni) d2)))
       (fun s => gbind gops (gzfwrite gops gfuel s sz ni r)
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r =? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz dp) (wz ni) (wz sz) s11v (wz (zlen d2)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e7c) fc None m (seg_rom psegs)).
Proof.
  intros until j1. intros ZRDK ZRIK GZFW HW FRM ROOM HK HSZ HNI HS HD FRS ->.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzfwrite) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  rewrite unsigned_lit in ST by lia.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen d2) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ d2) = zlen pre + zlen d2) by (unfold zlen; rewrite length_app; lia).
  pose proof DATA as SRC0. rewrite gz_bytes_app in SRC0. apply bytes_at_app in SRC0 as [_ SRC0].
  unfold gz_bytes at 1 in SRC0. rewrite length_map in SRC0. change (Z.of_nat (length pre)) with (zlen pre) in SRC0.
  rewrite <- HS in SRC0.
  assert (LD2 : Z.of_nat (length (gz_bytes d2)) = zlen d2) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  assert (SB : 0 < S /\ S + zlen d2 <= lo) by lia.
  clear DATA.
  set (n := sz * ni).
  assert (HN : 1 <= n <= 256) by (subst n; nia).
  destruct (al_facts n HN) as (HAL & AL16).
  set (al := Z.land (n + 15) 2032) in *.
  eapply implM_evt; [| intros ms' HP; exact HP].
  carve_frame 4096%nat ST.
  do 7 step.
  rewrite (unsigned_lit ni) by lia. rewrite (unsigned_lit sz) by lia.
  replace (ni * sz) with n by (unfold n; lia).
  rewrite (unsigned_lit (n + 15)) by lia.
  fold al. rewrite (unsigned_lit al) by lia.
  repeat match goal with |- context [bv_unsigned (Z_to_bv 64 (bv_unsigned ?x + ?k))] =>
    rewrite (unsigned_lit (bv_unsigned x + k)) by lia end.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the copy length: min(dataLen, n - 1) *)
  set (nz := if zlen d2 <? n then zlen d2 else n - 1).
  assert (NZ : 0 <= nz <= zlen d2 /\ nz <= n - 1).
  { subst nz. destruct (Z.ltb_spec (zlen d2) n); lia. }
  set (nn := Z.to_nat nz).
  assert (NN : Z.of_nat nn = nz) by (subst nn; lia).
  set (aln := Z.to_nat al).
  assert (ALN : Z.of_nat aln = al) by (subst aln; lia).
  (* the probe piece, the cell's [n] bytes (zeroed by memset: harness patch 03) and the rest of the [al] *)
  set (nnn := Z.to_nat n).
  assert (NNN : Z.of_nat nnn = n /\ (nn <= nnn - 1)%nat /\ (nnn <= aln)%nat) by (subst nnn; lia).
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j [] [(4088 - aln)%nat; nnn; (aln - nnn)%nat] FR
                  ltac:(cbn [sum_nat]; lia)) as FRS4
  end.
  clear FR. cbn [app mk_CB_cells] in FRS4.
  lazymatch type of FRS4 with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS4) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [MZ R2];
    clear FRS4 FRC
  end.
  cbn [cells_size csize Nat.add] in MZ, R2.
  lazymatch type of MZ with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -160 - al) in MZ by lia end.
  lazymatch type of R2 with rw_cells _ _ ?A _ =>
    replace A with (bv_unsigned sp0 + -160 - al + Z.of_nat (nnn + 0)) in R2 by lia end.
  pose proof (bytes_at_firstn _ _ _ nn SRC0) as SRC.
  assert (LSRC : length (gz_bytes (firstn nn d2)) = nn).
  { unfold gz_bytes. rewrite length_map, length_firstn. unfold zlen in NZ. lia. }
  do 5 step.
  lazymatch type of MZ with rw_cells _ _ _ [CB _ ?j0] => call (memset_z (bv_unsigned sp0 + -160 - al) nnn j0) end.
  all: try exact MZ.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try reflexivity.
  all: try (rewrite unsigned_lit by lia; lia).
  all: try assumption.
  lazymatch goal with H : rw_cells _ _ _ [CB _ (repeat _ _)] |- _ => rename H into MZ0 end.
  lazymatch type of MZ0 with rw_cells _ ?mm ?A [CB _ ?zs] =>
    pose proof (rw_cells_split_CB psegs mm A [] nnn zs [] [nn; (nnn - nn)%nat] MZ0 ltac:(cbn [sum_nat]; lia))
      as MZS
  end.
  clear MZ0. cbn [app mk_CB_cells] in MZS.
  lazymatch type of MZS with rw_cells _ ?mm _ (?c0 :: ?c1 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0] [c1] MZS) as [DST Z1]; clear MZS
  end.
  cbn [cells_size csize Nat.add] in DST, Z1.
  step. step. step. if_cases K3; zify_cond K3; [| step].
  all: do 3 step.
  all: lazymatch type of DST with rw_cells _ _ _ [CB _ ?jk] =>
         call (memcpy_z (bv_unsigned sp0 + -160 - al) S nn (gz_bytes (firstn nn d2)) jk) end.
  all: try exact DST.
  all: try exact SRC.
  all: try exact LSRC.
  all: try (rewrite unsigned_lit by lia; reflexivity).
  all: try (left; unfold zlen in *; lia).
  all: try assumption.
  all: try (rewrite ?Z.mod_small in K3 by lia; rewrite NN; rewrite unsigned_lit by lia; subst nz;
            destruct (Z.ltb_spec (zlen d2) n); lia).
  (* the cell as one byte array, then the harness's NUL at [n - 1] *)
  all: lazymatch goal with H : rw_cells _ _ _ [CB _ (gz_bytes (firstn _ _))] |- _ => rename H into CPY end.
  (* the zeroed rest of the cell and the [al] bytes' tail, as one cell *)
  all: lazymatch type of Z1 with rw_cells _ ?mm ?A1 [?z1c] => lazymatch type of R2 with rw_cells _ _ ?A2 [?r2c] =>
         replace A2 with (A1 + Z.of_nat (cells_size [z1c])) in R2 by (cbn [cells_size csize Nat.add]; lia);
         pose proof (rw_cells_merge psegs mm A1 [] [z1c; r2c] []
                       (rw_cells_app_intro psegs mm A1 [z1c] [r2c] Z1 R2)) as REST
       end end.
  all: cbn [cells_bytes cbytes app cells_size csize Nat.add] in REST.
  all: clear Z1 R2.
  all: lazymatch type of REST with rw_cells _ _ _ [CB ?kk _] => replace kk with (aln - nn)%nat in REST by lia end.
  all: pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  all: lazymatch type of CPY with rw_cells _ ?mm ?A [?c1] => lazymatch type of REST with rw_cells _ _ _ [?c2] =>
         pose proof (u8arr_of_rw_cells psegs mm A _ _
                       (rw_cells_merge psegs mm A [] [c1; c2] [] (rw_cells_app_intro psegs mm A [c1] [c2] CPY REST))) as U
       end end.
  all: cbn [cells_bytes cbytes app] in U. all: rewrite app_nil_r in U.
  all: clear CPY REST.
  all: step.
  all: lazymatch type of U with u8arr _ ?mm ?A ?bs =>
         pose proof (u8arr_store_ok psegs mm A bs (n + -1) _ U
                       ltac:(rewrite length_app, LSRC, LREST; lia) eq_refl) as SOK end.
  all: step.
  all: lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?mm (Z_to_bv 64 ?E) (le1 ?v)) _) =>
         change (write_to_mem mm (Z_to_bv 64 E) (le1 v)) with (write_to_mem mm (wa E) [Z_to_bv 8 (bv_unsigned v)]);
         lazymatch type of U with u8arr _ _ ?A ?bs =>
           pose proof (u8arr_write psegs mm A bs (n + -1) (Z_to_bv 8 (bv_unsigned v)) U
                         ltac:(rewrite length_app, LSRC, LREST; lia)) as U'
         end
       end.
  all: clear U.
  all: store_done.
  all: do 5 step.
  all: apply evt_done.
  (* the model learns the cell, then gzfwrite(cell, sz, ni, file) *)
  all: lazymatch goal with U' : u8arr _ ?mm ?A (upd (gz_bytes (firstn _ _) ++ ?jr) _ ?x) |- _ =>
         replace x with (Z_to_bv 8 0) in U' by (f_equal; apply unsigned_lit; lia);
         replace (Z.to_nat (n + -1)) with (Z.to_nat (n - 1)) in U' by lia;
         destruct (cell_vla_bytes_gen d2 n al nn jr ltac:(lia) ltac:(rewrite NN; reflexivity) LREST) as [VB1 VB2];
         destruct U' as [UB UW];
         pose proof (bytes_at_firstn_b _ _ _ (Z.to_nat n) UB) as UB2;
         rewrite VB1 in UB2;
         set (J := map bv_unsigned (firstn (Z.to_nat (n - 1) - nn) jr)) in *
       end.
  all: assert (D2R : Forall (fun x => 0 <= x < 256) (firstn nn d2))
         by (apply Forall_app in DRNG as [_ D2]; rewrite <- (firstn_skipn nn d2) in D2;
             apply Forall_app in D2 as [F2 _]; exact F2).
  all: eapply (VLA_OPEN _ _ _ _ _ _ (bv_unsigned sp0 + -160 - al));
         [ exact UB2
         | split; [cbv beta iota; subst J; rewrite zero_junk by (subst nnn; lia); apply vla_bytes_zeros|];
           rewrite VB2;
           apply Forall_app; split;
           [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]
         | ].
  all: cbv beta.
  all: set (bs := vla_bytes (vla_peek n d2) J) in *.
  all: assert (BSR : Forall (fun c => 0 <= c < 256) bs)
         by (rewrite VB2; apply Forall_app; split;
             [ exact D2R | apply Forall_app; split; [subst J; apply unsigned_bytes_range | repeat constructor; lia] ]).
  all: assert (ZBS : zlen bs = sz * ni)
         by (rewrite VB2; unfold zlen; rewrite !length_app, length_firstn; cbn [length]; subst J;
             rewrite length_map, length_firstn; unfold zlen in NZ; fold n; lia).
  all: lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
         pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1 end.
  all: assert (ROOMS : gz_room r (sz * ni)).
  all: [> eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac
       | eapply gz_room_mono; [| exact (proj1 ROOM)]; fold n;
          assert (0 <= Z.of_nat k * 2 ^ 61) by (apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]);
          assert (2 ^ 32 = 4294967296) by reflexivity; lia | idtac ].
  all: eapply igb; [eapply (GZFW r file (bv_unsigned sp0 + -160 - al) sz ni bs ltac:(lia) ltac:(lia)
                              ltac:(fold n; lia) ZBS ROOMS API) | ].
  all: try solve [eapply L_push; [exact ENV | rewrite !unsigned_lit by lia; lia
                  | rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
                    [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]
                  | assumption | assumption]].
  all: try solve [split; [exact UB2 | split; [exact BSR | split; [reflexivity | split; [reflexivity
                         | split; [reflexivity | split; [split; [exact GZF1 | reflexivity]
                                                         | split; [exact (env_wr_okf _ _ _ _ _ _ _ _ ENV)
                                                                  | split; [rewrite unsigned_lit by lia; lia
                                                                           | split; lia]]]]]]]]].
  all: try solve [rewrite unsigned_lit by lia; lia].
  all: try solve [rewrite unsigned_lit by lia; Z.div_mod_to_equations; lia].
  all: try solve [assumption].
  (* gzfwrite's return: the handle after it, the cell intact, the frame and env since the case's start *)
  all: intros [r' rr] s' ms' POST.
  all: destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F'
                         & fc' & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  all: subst ms'. all: cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  all: pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. all: cbn [fst] in GZF'.
  all: destruct RES' as [A0 _]. all: subst a0'.
  all: pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  all: pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP'
                     ltac:(fold n; split; [lia | assert (2 ^ 32 = 4294967296) by reflexivity; lia]) ROOM) as HR'.
  all: pose proof (gzw_zero rr RNG') as ZG.
  all: pose proof (rw_cells_of_u8arr psegs _ _ _ (conj UB UW)) as CELL.
  all: rewrite upd_length, length_app, LSRC, LREST in CELL.
  all: replace (nn + (aln - nn))%nat with aln in CELL by lia.
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in CELL; [| rewrite unsigned_lit by lia; lia].
  (* s10's spilled copy, for its reload *)
  all: apply (frame_carry0 _ _ _ _ _ _ _ _ FRAME') in FRS; [| rewrite unsigned_lit by lia; lia].
  all: lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
         pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
           as FA end.
  all: pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                     ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))) as FRAMEC.
  all: assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  all: [> eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -160 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -160) in K1 by lia;
          exact K1 | idtac
       | eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |];
          rewrite !unsigned_lit by lia; pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1;
          cbn [cells_size csize] in K1;
          replace (bv_unsigned sp0 + -160 - al + Z.of_nat (aln + 0)) with (bv_unsigned sp0 + -160) in K1 by lia;
          exact K1 | idtac ].
  (* the cell's end, then the join or (no item written) the exit *)
  all: replace (ret_pc (wz 93932)) with (wz 93932) by (apply bv_eq; vm_compute; reflexivity).
  all: cbv beta iota. all: apply VLA_CLOSE. all: cbv beta. all: rewrite GRET. all: apply implM_ret.
  all: subst S dp'.
  all: step. all: step. all: if_cases K; zify_cond K; cbn [snd] in K.
  all: first
         [ replace (rr =? 0) with true by (symmetry; apply Z.eqb_eq; apply (proj1 ZG); exact K);
           do 3 step; apply evt_done;
           eapply join_stop; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                             | exact HR']
         | replace (rr =? 0) with false by (symmetry; apply Z.eqb_neq; intros E0; apply K; apply (proj2 ZG); exact E0);
           do 4 step; apply evt_done;
           eapply join_gen; [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM'
                            | exact HR'] ].
Qed.

(** Case 2 from 0x16dfc: s10 (the mode cell's stack pointer) spilled to the frame's probe word, then
    [c2_body]. *)
Lemma c2_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre d2 : list Z) dp'
    (sz ni S : Z) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ d2) -> frm0 fc ->
  croom k r -> (k <= 1)%nat ->
  1 <= sz <= 16 -> 1 <= ni <= 16 -> S = dp + zlen pre -> dp' = dp + zlen pre ->
  implM psegs
    (gbind gops (h_vla_open hops (VZero (vla_peek (sz * ni) d2)))
       (fun s => gbind gops (gzfwrite gops gfuel s sz ni r)
                   (fun x => let (f, r) := x in gbind gops (h_vla_close hops) (fun _ => gret gops (f, r =? 0)))))
    s (at_join k c s0st m00 lo sp0 gp tp rsav dp' d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 (wz S)
             (wz dp) (wz ni) (wz sz) s11v (wz (zlen d2)) (wz (Z.of_nat k)) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 67464) t3 t4 t5 t6)
        F (wz 0x16e78) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFW HW FRM ROOM HK HSZ HNI HS HD.
  pose proof HW as (_ & _ & ENVa & _ & _ & _ & CELLSa & _).
  destruct CELLSa as ((z0 & j1 & FR0) & _).
  pose proof LAWS as (L_mia & _).
  pose proof (L_mia _ _ _ _ _ _ _ ENVa) as MI.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LO & _).
  pose proof (stk_lo_nonneg _ _ _ _ (proj1 (proj2 LAWS) _ _ _ _ _ _ _ ENVa)) as LO0.
  pose proof (STK FGzfwrite) as STK0.
  pose proof (munch_refl [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -120)] m) as MUS.
  pose proof (wmono_refl psegs m) as WMS.
  clear ENVa.
  eapply implM_evt; [| intros ms' HP; exact HP].
  lstep.
  apply evt_done.
  lazymatch goal with FR' : rw_cells psegs ?m1 (bv_unsigned sp0 + -144) [C8 ?zz; CB 16 j1] |- _ =>
    eapply (c2_body k c s0st m00 s m1 lo sp0 gp tp rsav r file dp pre d2 dp' sz ni S)
  end.
  all: first [ exact ZRDK | exact ZRIK | exact GZFW | exact FRM | exact ROOM | exact HK | exact HSZ | exact HNI
             | exact HS | exact HD
             | solve [eapply hw_spill; eassumption]
             | eassumption | reflexivity ].
Qed.

(** Case 2, gzfwrite(input, sz, nitems, file): two size bytes ((b & 15) + 1, 8 by default), a cell of
    sz * nitems bytes. *)
Lemma case2 :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfwrite_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 2.
Proof.
  intros ZRDK ZRIK GZFW.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 2)) with (wz 93056).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|b1 [|b2 d2]].
  - cbn [dec_op_body size16_or8 byte_map fst snd run_op_p run_op].
    step. step. br_lit. do 2 step. apply evt_done.
    eapply (c2_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] _ 8 8 (dp + 1)); try assumption; try lia;
      try reflexivity.
    unfold zlen; cbn [length]; lia.
  - cbn [dec_op_body size16_or8 byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (u8ro_read psegs _ dp (gz_bytes [b; b1]) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia) eq_refl) as RD1.
    step. step. br_lit. do 5 step. br_lit. do 3 step. apply evt_done.
    rewrite (zxb_byte b1) by lia.
    destruct (sz_facts b1 BR1) as (SZ & _).
    eapply (c2_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1] [] _ (Z.land b1 15 + 1) 8 (dp + 2));
      try assumption; try lia; try reflexivity.
    unfold zlen; cbn [length]; lia.
  - cbn [dec_op_body size16_or8 byte_map fst snd run_op_p run_op].
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as BR1. cbv beta in BR1.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as BR2. cbv beta in BR2.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 1 (Z_to_bv 8 b1) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD1.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: b1 :: b2 :: d2)) 2 (Z_to_bv 8 b2) _ DATA eq_refl ltac:(lia)
                  eq_refl) as RD2.
    assert (ZL1 : zlen (b :: b1 :: b2 :: d2) = zlen d2 + 3) by (unfold zlen; cbn [length]; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    step. step. if_cases K; zify_cond K.
    { exfalso. rewrite !zlen_cons1 in K. rewrite Z.mod_small in K by lia. lia. }
    do 5 step. if_cases K2; zify_cond K2;
      try (exfalso; rewrite ?ZL1 in K2; rewrite ?Z.mod_small in K2 by lia; lia).
    do 5 step. apply evt_done.
    rewrite (zxb_byte b1) by lia. rewrite (zxb_byte b2) by lia.
    replace (zlen (b :: b1 :: b2 :: d2) + -3) with (zlen d2) by lia.
    destruct (sz_facts b1 BR1) as (SZ1 & _). destruct (sz_facts b2 BR2) as (SZ2 & _).
    eapply (c2_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; b1; b2] d2 _ (Z.land b1 15 + 1)
              (Z.land b2 15 + 1) (dp + 3)); try assumption; try lia; try reflexivity.
    rewrite ZL1; unfold zlen; cbn [length]; lia.
Qed.

End Case.
