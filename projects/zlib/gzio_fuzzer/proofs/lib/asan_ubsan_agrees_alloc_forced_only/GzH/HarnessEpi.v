(* SPDX-License-Identifier: MIT *)
                                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness MuslSys HarnessPro HarnessDefs.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section Epi.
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
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM psegs (k tt) s Q ms -> implM psegs (gbind gops (h_vla_close hops) k) s Q ms.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).

(** The temp file's fd facts (forced-only), read off any env (the instance's env carries them for every fd): a
    read handle's file reads as empty, a write handle's fd is open for writing. *)
Variable wr_ok : St -> Z -> Prop.
Variable rd_eof : St -> Z -> Prop.
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.
Hypothesis L_wr_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> wr_ok s fd.

(** gzclose; the handle is gone afterwards. *)
Hypothesis GZCLOSE :
  gzclose_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    wr_ok rd_eof.

(** remove("gzio.aef000"), its result ignored. *)
Hypothesis REMOVE : forall (O : list (ptr * Z)) (P : Z),
  call_contract psegs env frame remove_entry 32 O (remove_path gops hops GZIO_NAME) [] [] (fun _ => O)
    (fun _ _ m _ a0 _ _ _ _ _ _ _ => a0 = wz P /\ bytes_at psegs m P (gz_bytes (GZIO_NAME ++ [0])))
    (fun _ _ _ _ => True).

Lemma igb : forall A B (m : M St A) (f : A -> M St B) s Q1 Q ms,
  implM psegs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM psegs (f a) s' Q ms') ->
  implM psegs (gbind gops m f) s Q ms.
Proof. intros. rewrite GBIND. eapply implM_bind; eauto. Qed.

Lemma frame_carry : forall c s s' m m' sp X A cs,
  frame c s s' m m' sp X -> rw_cells psegs m A cs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside X x) ->
  rw_cells psegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs FRM H HA HX.
  destruct LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree psegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM| lia| apply HX; lia].
Qed.

Ltac carry H FRM :=
  apply (frame_carry _ _ _ _ _ _ _ _ _ FRM) in H;
  [ | rewrite ?unsigned_lit by lia; lia
    | let x := fresh "x" in let Hx := fresh "Hx" in
      intros x Hx; cbn [cells_size csize Nat.add outside] in Hx |- *; nat_lits Hx; lia ].

Lemma epi : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (f : option G) (file : Z) (stop : bool)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (z0 : word) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned f) (wz (bv_unsigned sp0 + -160)) tp lo ->
  gzf s m file f -> mode_ok f -> api_ok f -> gz_room f 0 -> frm0 fc ->
  rw_cells psegs m (bv_unsigned sp0 + -144) [C8 z0; CB 16 j1] ->
  rw_cells psegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells psegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells psegs m (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells psegs m (bv_unsigned sp0 + -160) [CB 16 cb] ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  implM psegs (epik gops hops gfuel (f, stop)) s
    (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v
             (wz (if stop then -1 else 0)) s5v s11v s6v s7v s9v (wz (bv_unsigned sp0 + -144)) s10v t3 t4 t5 t6)
        F (wz loop_exit) fc None m (seg_rom psegs)).
Proof.
  intros until cb. intros ENV0 FACC ENV GZF MOK API ROOM FRM FR0 RTPL FRJ FR3 CELL LO AL SPB.
  pose proof (STK FGzclose) as STK0.
  destruct LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                    & L_above & L_csep & L_cw).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  unfold loop_exit.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step.
  apply evt_done. unfold epik.
  (* gzclose(file) *)
  eapply igb; [eapply (GZCLOSE f file ROOM MOK API) | ].
  { exact ENV. }
  { split; [split; [exact GZF | reflexivity] |].
    split; intros g _ _; [exact (L_rd_env _ _ _ _ _ _ _ _ ENV) | exact (L_wr_env _ _ _ _ _ _ _ _ ENV)]. }
  { rewrite unsigned_lit by lia. lia. }
  { rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia. }
  { exact FRM. }
  intros r s1 ms1 POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m1 & E & FRM1 & ENV1 & FRAME1 & KEEP1 & RES1 & RNG1 & NONE1).
  subst ms1. rewrite NONE1 in ENV1.
  carry FR0 FRAME1. carry RTPL FRAME1. carry FRJ FRAME1. carry FR3 FRAME1. carry CELL FRAME1.
  replace (ret_pc (wz 94464)) with (wz 94464) by (apply bv_eq; vm_compute; reflexivity).
  (* remove("gzio.aef000") *)
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (REMOVE [] (bv_unsigned sp0 + -120)) | ].
  { exact ENV1. }
  { split; [reflexivity|]. pose proof (rw_cells_bytes_at _ _ _ _ RTPL) as TB. cbn [cells_bytes cbytes] in TB.
    rewrite app_nil_r in TB. exact TB. }
  { rewrite unsigned_lit by lia. lia. }
  { rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia. }
  { exact FRM1. }
  intros rr s2 ms2 POST.
  destruct POST as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5''
                    & t6'' & F'' & fc'' & m2 & E & FRM2 & ENV2 & FRAME2 & KEEP2 & _).
  subst ms2.
  carry FR0 FRAME2. carry RTPL FRAME2. carry FRJ FRAME2. carry FR3 FRAME2. carry CELL FRAME2.
  (* the mode cell's scope ends; the frame is popped and the registers restored *)
  apply VLA_CLOSE. cbv beta.
  replace (ret_pc (wz 94472)) with (wz 94472) by (apply bv_eq; vm_compute; reflexivity).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 18 step.
  apply evt_done. rewrite GRET. apply implM_ret. apply evt_done.
  unfold hpost, gz_post.
  do 18 eexists. split; [reflexivity|].
  split; [exact FRM2|].
  split.
  { (* the stack from the mode cell up is free stack again: [env] at the entry's sp *)
    eapply L_pop; [exact ENV2 | exact ENV0 | rewrite unsigned_lit by lia; lia |].
    rewrite unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1. pose proof (stk_of_rw_cells _ _ _ _ FR0) as K2.
    pose proof (stk_of_rw_cells _ _ _ _ RTPL) as K3. pose proof (stk_of_rw_cells _ _ _ _ FRJ) as K4.
    pose proof (stk_of_rw_cells _ _ _ _ FR3) as K5.
    cbn [cells_size csize Nat.add] in K1, K2, K3, K4, K5. nat_lits K1. nat_lits K2. nat_lits K3. nat_lits K4. nat_lits K5.
    replace (bv_unsigned sp0 + -160 + 16) with (bv_unsigned sp0 + -144) in K1 by lia.
    replace (bv_unsigned sp0 + -144 + 24) with (bv_unsigned sp0 + -120) in K2 by lia.
    replace (bv_unsigned sp0 + -120 + 12 + 4) with (bv_unsigned sp0 + -104) in K4 by lia.
    replace (bv_unsigned sp0 + -104 + 104) with (bv_unsigned sp0) in K5 by lia.
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -144) _ K1); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -120) _ K2); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -120 + 12) _ K3); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -104) _ K4 K5). lia. }
  split.
  { (* the frame since the harness's entry *)
    eapply L_ftr; [eapply L_ftr; [exact FACC |] |].
    - eapply L_fmono; [exact FRAME1 | rewrite unsigned_lit by lia; lia | intros ? Hxx; exact Hxx].
    - eapply L_fmono; [exact FRAME2 | rewrite unsigned_lit by lia; lia | intros ? Hxx; exact Hxx]. }
  split; [apply keeps_nil|].
  destruct stop; apply bv_eq; vm_compute; reflexivity.
Qed.

Lemma epi_holds : epi_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client.
Proof.
  intros until fc.
  intros (ENV0 & FACC & ENV & GZF & MOK & API & ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & _) & _ & _ & _
          & _ & _ & _ & LO & AL & SPB) ROOM FRM.
  eapply epi; [exact ENV0 | exact FACC | exact ENV | exact GZF | exact MOK | exact API | exact ROOM | exact FRM
              | exact FR0 | exact RTPL | exact FRJ | exact FR3 | exact CELL | exact LO | exact AL | exact SPB].
Qed.

End Epi.
