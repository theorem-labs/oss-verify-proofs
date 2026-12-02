(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Byte lists equal by their values (vm_compute does not identify the [bv] proofs of two literal lists). *)
Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map bv_unsigned l1 = map bv_unsigned l2 -> l1 = l2.
Proof.
  induction l1 as [|x l1 IH]; intros [|y l2] H; cbn [map] in H; try discriminate H; [reflexivity|].
  injection H as H1 H2. f_equal; [apply bv_eq; exact H1 | apply IH; exact H2].
Qed.

Lemma rw_cells_reshape : forall m A cs cs',
  cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells usegs m A cs -> rw_cells usegs m A cs'.
Proof. intros m A cs cs' W B S [[_ H1] H2]. split; [split; [exact W | rewrite B; exact H1] | rewrite S; exact H2]. Qed.

(** The frame's cell (UHarnessDefs.hcells: the probe word, ~(sp0 - 144), the saved stack pointer, 32 local bytes)
    around [errnum]'s word at its offset 32 (sp0 - 144). *)
Lemma fr_split_e : forall m A z w v j1,
  rw_cells usegs m A [C8 z; C8 w; C8 v; CB 32 j1] ->
  rw_cells usegs m A [C8 z; C8 w; C8 v; CB 8 (firstn 8 j1)]
  /\ rw_cells usegs m (A + 32) [C4 (le_bytes_to_word (firstn 4 (skipn 8 j1)))]
  /\ rw_cells usegs m (A + 36) [CB 20 (skipn 12 j1)]
  /\ length j1 = 32%nat.
Proof.
  intros m A z w v j1 H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & _ & LJ & _).
  assert (H' : rw_cells usegs m A ([C8 z; C8 w; C8 v; CB 8 (firstn 8 j1)]
                                   ++ [CB 4 (firstn 4 (skipn 8 j1))] ++ [CB 20 (skipn 12 j1)])).
  { eapply rw_cells_reshape; [| | | exact H].
    - cbn [cells_wf cell_wf app]. rewrite !length_firstn, !length_skipn, LJ. repeat split.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. f_equal. f_equal. f_equal.
      rewrite <- (firstn_skipn 8 j1) at 4. f_equal.
      rewrite <- (firstn_skipn 4 (skipn 8 j1)) at 2. f_equal. rewrite skipn_skipn. reflexivity.
    - reflexivity. }
  apply rw_cells_app_elim in H' as [H1 H2]. apply rw_cells_app_elim in H2 as [H2 H3].
  cbn [cells_size csize] in H2, H3. nat_lits H2. nat_lits H3.
  split; [exact H1|]. split; [|split; [replace (A + 36) with (A + 32 + 4) by lia; exact H3 | exact LJ]].
  eapply rw_cells_reshape; [| | | exact H2].
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply le4_le_bytes_to_word.
    rewrite length_firstn, length_skipn. lia.
  - reflexivity.
Qed.

Lemma fr_join_e : forall m A z w v ja u jb,
  length ja = 8%nat -> length jb = 20%nat ->
  rw_cells usegs m A [C8 z; C8 w; C8 v; CB 8 ja] -> rw_cells usegs m (A + 32) [C4 u] ->
  rw_cells usegs m (A + 36) [CB 20 jb] ->
  rw_cells usegs m A [C8 z; C8 w; C8 v; CB 32 (ja ++ le4 u ++ jb)].
Proof.
  intros m A z w v ja u jb La Lb H1 H2 H3.
  pose proof (rw_cells_app_intro usegs m (A + 32) [C4 u] [CB 20 jb] H2
                ltac:(cbn [cells_size csize Nat.add]; replace (A + 32 + Z.of_nat 4) with (A + 36) by lia; exact H3)) as H23.
  pose proof (rw_cells_app_intro usegs m A [C8 z; C8 w; C8 v; CB 8 ja] ([C4 u] ++ [CB 20 jb]) H1
                ltac:(cbn [cells_size csize Nat.add]; exact H23)) as H.
  eapply rw_cells_reshape; [| | | exact H].
  - cbn [cells_wf cell_wf]. rewrite !length_app, length_le4, La, Lb. repeat split.
  - cbn [cells_bytes cbytes app]. rewrite ?app_nil_r. reflexivity.
  - reflexivity.
Qed.

Lemma cells_size_map_C8 : forall l, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity|]. rewrite IH. lia. Qed.

(** A function of a byte checked on all 256 bytes (GzH/HarnessCaseR's text). *)
Lemma byte_all_eq : forall (f g : Z -> Z),
  forallb (fun x => f x =? g x) (map Z.of_nat (seq 0 256)) = true -> forall x, 0 <= x < 256 -> f x = g x.
Proof.
  intros f g H x Hx. rewrite forallb_forall in H.
  assert (Hk : In x (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat x). split; [lia|]. apply in_seq. lia. }
  apply Z.eqb_eq. exact (H x Hk).
Qed.

Set Default Proof Using "All".

Section CaseFr.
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
(** HarnessPro's L_cframe and L_fdrop, for case 17's [*errnum] in the harness's frame. *)
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

Let pure_call := @UHarnessKit.pure_call St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_k := @UHarnessKit.room_k St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_api := @UHarnessKit.hw_api St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @UHarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

Lemma frame_carryX : forall c s s' m m' sp X A cs,
  frame c s s' m m' sp X -> rw_cells usegs m A cs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside X x) -> rw_cells usegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs FRM H HA HX.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree usegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM | lia | apply HX; lia].
Qed.

(** The harness's frame, from the mode cell (sp0 - 192) up to sp0, is stack. *)
Lemma hw_frame_stk : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp rest,
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest -> stk usegs m (bv_unsigned sp0 + -192) (bv_unsigned sp0).
Proof.
  intros until rest. intros HW.
  pose proof HW as (_ & _ & _ & _ & _ & _ & CELLS & _).
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1. pose proof (stk_of_rw_cells _ _ _ _ FR0) as K2.
  pose proof (stk_of_rw_cells _ _ _ _ RTPL) as K3. pose proof (stk_of_rw_cells _ _ _ _ FRJ) as K4.
  pose proof (stk_of_rw_cells _ _ _ _ FR3) as K5. rewrite cells_size_map_C8, LRS in K5.
  cbn [cells_size csize Nat.add] in K1, K2, K3, K4. nat_lits K1. nat_lits K2. nat_lits K3. nat_lits K4.
  nat_lits K5.
  replace (bv_unsigned sp0 + -192 + 16) with (bv_unsigned sp0 + -176) in K1 by lia.
  replace (bv_unsigned sp0 + -176 + 56) with (bv_unsigned sp0 + -120) in K2 by lia.
  replace (bv_unsigned sp0 + -120 + 12 + 4) with (bv_unsigned sp0 + -104) in K4 by lia.
  replace (bv_unsigned sp0 + -104 + 104) with (bv_unsigned sp0) in K5 by lia.
  apply (stk_merge usegs _ _ (bv_unsigned sp0 + -176) _ K1); [| lia].
  apply (stk_merge usegs _ _ (bv_unsigned sp0 + -120) _ K2); [| lia].
  apply (stk_merge usegs _ _ (bv_unsigned sp0 + -120 + 12) _ K3); [| lia].
  apply (stk_merge usegs _ _ (bv_unsigned sp0 + -104) _ K4 K5). lia.
Qed.

(** The harness's world across gzerror(file, &errnum): the call's client write is [*errnum]'s word, inside the
    frame's local bytes, which stay junk. *)
Lemma hw_errnum : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp pre rest m',
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s m m' (wz (bv_unsigned sp0 + -192)) [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -144 + 4)] ->
  env c s m' (owned r) (wz (bv_unsigned sp0 + -192)) tp lo -> gzf s m' file r ->
  (exists v, rw_cells usegs m' (bv_unsigned sp0 + -144) [C4 v]) ->
  hworld c s0st m00 lo sp0 tp rsav s m' r file (dp + zlen pre) rest.
Proof.
  intros until m'. intros HW FRM ENV' GZF' (v & EW).
  destruct HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                  & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzerror) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -192)) = bv_unsigned sp0 + -192) by (apply unsigned_lit; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (OUTX : forall x, x < bv_unsigned sp0 + -144 \/ bv_unsigned sp0 + -140 <= x ->
                   outside [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -144 + 4)] x)
    by (intros x Hx; cbn [outside]; split; [lia | exact I]).
  destruct (L_fclient _ _ _ _ _ _ _ _ _ FRM CLI ltac:(intros ? ?; apply OUTX; lia)) as [AG CLI'].
  pose proof (bytes_at_agree usegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG)) as DATA'.
  rewrite gz_bytes_app in DATA'. apply bytes_at_app in DATA' as [_ DATA'].
  unfold gz_bytes at 1 in DATA'. rewrite length_map in DATA'.
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  destruct (fr_split_e _ _ _ _ _ _ FR0) as (FRa & _ & FRb & LJ1).
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FRa;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize Nat.add] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FRb;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  replace (bv_unsigned sp0 + -144) with (bv_unsigned sp0 + -176 + 32) in EW by lia.
  pose proof (fr_join_e _ _ _ _ _ (firstn 8 j1) v (skipn 12 j1) ltac:(rewrite length_firstn; lia)
                ltac:(rewrite length_skipn; lia) FRa EW FRb) as FR0'.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in RTPL;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FRJ;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FR3;
    [| rewrite SPU; lia | intros x Hx; rewrite cells_size_map_C8, LRS in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in CELL;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply Forall_app in DRNG as [_ DRNG].
  unfold UHarnessDefs.hworld, hcells.
  split; [exact ENV0|]. split.
  { eapply L_ftr; [exact FACC|].
    apply (L_fdrop _ _ _ _ _ _ [(bv_unsigned sp0 + -144, bv_unsigned sp0 + -144 + 4)]).
    - eapply L_fmono; [exact FRM | rewrite SPU; lia | intros ? Hxx; exact Hxx].
    - exists s0st, m00, [], sp0, tp, lo. split; [exact ENV0 | apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]]. }
  split; [exact ENV'|]. split; [exact GZF'|]. split; [exact MOK|]. split; [exact API|].
  split; [split; [do 2 eexists; exact FR0' | split; [exact RTPL | split; [exists j2; exact FRJ | split;
           [exact FR3 | split; [exists cb; exact CELL | exact LRS]]]]]|].
  split; [unfold zlen; exact DATA'|].
  split; [exact DRNG|].
  split; [eapply L_csub; [exact CLI' | lia | lia | lia]|].
  repeat split; try lia; assumption.
Qed.

(** [errnum]'s slot is 4-aligned, since sp0 is 16-aligned. *)
Lemma errnum_aligned : forall sp0 : Z, sp0 mod 16 = 0 -> (sp0 + -144) mod 4 = 0.
Proof.
  intros sp0 H. apply Z.mod_divide in H; [|lia]. destruct H as [q Hq].
  apply Z.mod_divide; [lia|]. exists (4 * q - 36). lia.
Qed.

(** Case 17, gzerror(file, &errnum): [errnum] in the harness's frame (sp0 - 144); the model is pure.  The frame
    up to sp0 is stack, so [env] holds at sp0 and [*errnum] is the caller's own. *)
Lemma case17 :
  gzerror_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    (UGzLeaf.aclient client) ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 17.
Proof.
  intros GZERR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzerror HW) as (ENV & GZF & STKB & AL).
  pose proof (hw_frame_stk _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as STKF.
  pose proof HW as (ENV0 & FACC & _ & _ & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG & SPB).
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzerror) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -192)) = bv_unsigned sp0 + -192) by (apply unsigned_lit; lia).
  pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV ENV0 ltac:(rewrite SPU; lia) ltac:(rewrite SPU; exact STKF)) as ENVT.
  pose proof (L_cframe _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ (bv_unsigned sp0 + -144) 4 ENVT
                ltac:(rewrite SPU; lia) ltac:(rewrite SPU; lia) ltac:(lia)) as CLE.
  destruct (fr_split_e _ _ _ _ _ _ FR0) as (_ & FRE & _).
  replace (bv_unsigned sp0 + -176 + 32) with (bv_unsigned sp0 + -144) in FRE by lia.
  change (wz (jt 17)) with (wz 93996).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 3 step. apply evt_done.
  eapply pure_call;
    [eapply (GZERR r file (bv_unsigned sp0 + -144) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
       [ exact ENV | split; [split; [exact GZF | reflexivity] | split; [reflexivity | intros _; split;
                       [split; [exact CLE | exact (errnum_aligned _ ALG)] | eexists; exact FRE]]]
       | exact STKB | exact AL | exact FRM ] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & EMS & FRM' & ENV' & FRAME' & KEEP' & (GZF' & ERRW & A0')).
  subst ms'.
  replace (bv_unsigned sp0 + -144 =? 0) with false in FRAME' by (symmetry; apply Z.eqb_neq; lia).
  assert (EW : exists v, rw_cells usegs m' (bv_unsigned sp0 + -144) [C4 v]).
  { destruct (snd (gzerror r)) as [e|]; [exists (gzw e); apply ERRW; lia | apply ERRW; lia]. }
  replace (ret_pc (wz 94008)) with (wz 94008) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  pose proof (hw_errnum c s0st m00 lo sp0 tp rsav s m r file dp [b] d' m' HW FRAME' ENV' GZF' EW) as HW'.
  unfold UHarnessDefs.at_join.
  exists file, (wz 94008), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', (wz (dp + zlen [b])), (wz dp), s4v,
    s5v, (wz (zlen (b :: d'))), (wz TABLE), (wz (Z.of_nat k)), (wz (zlen d')), s10v, s11v, t3', t4', t5', t6',
    F', fc', m'.
  cbn [fst snd].
  split; [exact HW'|]. split; [exact FRM'|]. split; [exact (room_k _ _ ROOM)|]. reflexivity.
Qed.

Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gz_room_mono := @UHarnessKit.gz_room_mono St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_gen := @UHarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @UHarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @UHarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_keep := @UHarnessKit.gzf_keep St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_mode := @UHarnessKit.hw_mode St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** Writes into the frame's local bytes [sp0 - 152, sp0 - 120) keep the world (case 4's [whences] table at
    sp0 - 144): env and the frame since the harness's entry go up to sp0 (the frame is stack) and back, the
    handle and the input lie outside the frame (GzH/HarnessKit's hw_spill at the UBSan frame). *)
Lemma hw_spill : forall c s0st m00 lo sp0 tp rsav s m m1 (r : option G) file dp rest z w v j1,
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp rest ->
  munch [(bv_unsigned sp0 + -152, bv_unsigned sp0 + -120)] m m1 -> wmono usegs m m1 -> mem_inv usegs m1 ->
  rw_cells usegs m1 (bv_unsigned sp0 + -176) [C8 z; C8 w; C8 v; CB 32 j1] ->
  w = wz (Z.lnot (bv_unsigned sp0 + -144)) -> v = wz (bv_unsigned sp0 + -176) ->
  hworld c s0st m00 lo sp0 tp rsav s m1 r file dp rest.
Proof.
  intros until j1. intros ZRDK ZRIK HW MU WM MI1 FR0' -> ->.
  pose proof (hw_frame_stk _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as STF.
  destruct HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                  & SPB).
  destruct CELLS as ((z0 & j10 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGztell) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -192)) = bv_unsigned sp0 + -192) by (apply unsigned_lit; lia).
  (* env at sp0, then back down to sp0 - 192 over the write *)
  assert (ENVT : env c s m (owned r) sp0 tp lo).
  { eapply L_pop; [exact ENV | exact ENV0 | rewrite SPU; lia | rewrite SPU; exact STF]. }
  assert (MU0 : munch [(lo, bv_unsigned sp0)] m m1)
    by (eapply munch_weaken; [| exact MU]; intros x [Hx _]; cbn [fst snd] in *; split; [lia | exact I]).
  assert (ENV1 : env c s m1 (owned r) (wz (bv_unsigned sp0 + -192)) tp lo).
  { eapply L_push; [exact ENVT | rewrite SPU; lia | | exact WM | exact MI1].
    eapply munch_weaken; [| exact MU]; intros x [Hx _]; cbn [fst snd] in *; split; [lia | exact I]. }
  (* the handle and the input lie below the frame *)
  pose proof (L_sep _ _ _ _ _ _ _ ENVT) as SEP.
  assert (GZF1 : gzf s m1 file r).
  { eapply gzf_keep; [exact ZRDK | exact ZRIK | exact GZF | exact API |].
    apply (munch_keeps usegs _ _ _ _ MU WM). apply outside_one_of.
    eapply Forall_impl; [| exact SEP]. intros iv Hiv. cbv beta in Hiv |- *. lia. }
  assert (DATA1 : bytes_at usegs m1 dp (gz_bytes rest)).
  { eapply bytes_at_transport; [exact DATA | exact MU |]. unfold gz_bytes. rewrite length_map.
    cbn [disjoint_from]; split; [unfold zlen in *; lia | exact I]. }
  assert (TR : forall A cs, rw_cells usegs m A cs ->
            (A + Z.of_nat (cells_size cs) <= bv_unsigned sp0 + -152 \/ bv_unsigned sp0 + -120 <= A) ->
            rw_cells usegs m1 A cs).
  { intros A cs H HA. eapply rw_cells_transport; [exact H | exact MU | exact WM |].
    cbn [disjoint_from]; split; [lia | exact I]. }
  unfold UHarnessDefs.hworld, hcells.
  split; [exact ENV0|]. split.
  { eapply L_ftr; [exact FACC|]. eapply L_fl; [exact MU0 | exact WM | exists (owned r), tp, lo; split; [exact ENVT | lia]]. }
  split; [exact ENV1|]. split; [exact GZF1|]. split; [exact MOK|]. split; [exact API|].
  split; [split; [exists z, j1; exact FR0' | split; [apply TR; [exact RTPL | lia] | split;
           [exists j2; apply TR; [exact FRJ | cbn [cells_size csize Nat.add]; lia] | split;
           [apply TR; [exact FR3 | lia] | split; [exists cb; apply TR; [exact CELL | cbn [cells_size csize Nat.add]; lia]
           | exact LRS]]]]]|].
  split; [exact DATA1|].
  repeat split; try lia; assumption.
Qed.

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

(** Step (refuting branches on literals) until the pc is the literal [pc]. *)
Ltac run_until pc :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => br_lit
  | _ => step
  end.

(** Case 4 from 0x16eec: gzseek(file, offset, whence); a negative result ends the call. *)
Lemma c4_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) off w
    (ra t0 t1 t2 a0 a1v a2v a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  gzseek_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 1 <= off <= 256 -> 0 <= w <= 18 -> a1v = gzw off -> a2v = gzw w ->
  implM usegs (gbind gops (gzseek gops r off w) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1v a2v a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x16ffc) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZSEEK HW FRM ROOM HOFF HW5 A1 A2.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzseek HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZSEEK r file off w ltac:(unfold POS_MAX; lia) ltac:(unfold in_int; lia)
                         (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) (Z.max off 0)
                            ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM))
                         (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW) (croom_low _ _ ROOM));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | split; [exact A1 | exact A2]]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  replace (ret_pc (wz 94212)) with (wz 94212) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 95376. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 95336. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 4 from 0x16d14, with the operand byte decoded and [whence] loaded: the offset is the next byte plus 1 when
    8 bytes are left after the operand, else 1. *)
Lemma c4_mid : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b e d2 w
    (ra t0 t1 t2 a0 a1 a2v a3 a4 a5 a6 a7 s4v s5v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzseek_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: e :: d2) -> frm0 fc ->
  croom k r -> 0 <= w <= 18 -> a2v = gzw w ->
  implM usegs (gbind gops (gzseek gops r (if 8 <=? zlen d2 then nth 0 d2 0 + 1 else 1) w)
                 (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; e]) d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2v a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v s5v (wz (zlen (b :: e :: d2))) (wz TABLE) (wz (Z.of_nat k))
             (wz (zlen (e :: d2))) s10v s11v t3 t4 t5 t6)
        F (wz 0x16e24) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZSEEK HW FRM ROOM HW5 A2.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 4 step.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (8 <=? zlen d2) with false by (symmetry; apply Z.leb_gt; lia).
    run_until 0x16ffc. apply evt_done.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    eapply (c4_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 1 w); try assumption; try lia.
    rewrite gzw_small by lia. reflexivity.
  - destruct d2 as [|f d3]; [exfalso; change (zlen (@nil Z)) with 0 in *; lia|].
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: e :: f :: d3)) 2 (Z_to_bv 8 f) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as FR. cbv beta in FR.
    replace (8 <=? zlen (f :: d3)) with true by (symmetry; apply Z.leb_le; lia).
    cbn [nth].
    run_until 0x16ffc. apply evt_done.
    rewrite (zxb_byte f) by lia.
    replace (zlen (b :: e :: f :: d3) + -2) with (zlen (f :: d3)) by lia.
    eapply (c4_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] (f :: d3) (f + 1) w); try assumption;
      try lia.
    rewrite gzw_small by lia. reflexivity.
Qed.

(** Case 4, gzseek(file, offset, whence): the harness stores [whences] = {SEEK_CUR, SEEK_SET, SEEK_END, 18, 0}
    in its frame (sp0 - 144) and picks [whence] by the operand byte mod 5 (SEEK_CUR with no operand), behind a
    UBSan check of the index against ~(sp0 - 144); [offset] the next byte plus 1 when 8 bytes are left, else 1. *)
Lemma case4 :
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzseek_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 4.
Proof.
  intros ZRDK ZRIK GZSEEK.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & ENV & _ & _ & _ & CELLS & _ & DRNG & _ & DPOS & DLO & DLEN & LO & _ & SPB).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzseek) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  destruct CELLS as ((z0 & j1 & FR0) & _).
  pose proof (munch_refl [(bv_unsigned sp0 + -152, bv_unsigned sp0 + -120)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  change (wz (jt 4)) with (wz 93636).
  eapply implM_evt; [| intros ms' HP; exact HP].
  (* the table's three stores *)
  do 4 step. lstep. lstep. lstep.
  lazymatch goal with H : rw_cells usegs ?m1 (bv_unsigned sp0 + -176) (?c0 :: ?c1 :: ?c2 :: ?c3 :: ?rest) |- _ =>
    pose proof (rw_cells_merge usegs m1 _ [c0; c1; c2] (c3 :: rest) [] H) as FRM1;
    pose proof (rw_cells_app_elim m1 _ [c0; c1; c2; c3] rest H) as [FRA WCS];
    clear H
  end.
  cbn [app cells_size csize Nat.add] in FRM1, WCS.
  pose proof (hw_spill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ZRDK ZRIK HW MU WM MI FRM1 eq_refl eq_refl) as HW1.
  clear FRM1.
  lazymatch type of WCS with rw_cells _ ?m1 ?A (?w1 :: ?w2 :: ?w3 :: ?rest2) =>
    pose proof (rw_cells_app_elim m1 A [w1; w2; w3] rest2 WCS) as [WC _]; clear WCS;
    assert (WC5 : rw_cells usegs m1 (bv_unsigned sp0 + -144)
                    [C4 (wz 1); C4 (wz 0); C4 (wz 2); C4 (wz 18); C4 (wz 0)]);
    [ replace (bv_unsigned sp0 + -144) with A by lia;
      eapply rw_cells_reshape; [| | | exact WC];
      [ cbn [cells_wf cell_wf]; repeat split | apply bytes_eq_unsigned; vm_compute; reflexivity | reflexivity ] | ];
    clear WC
  end.
  pose proof HW1 as (_ & _ & _ & _ & _ & _ & _ & DATA1 & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW1) as DB.
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16ffc. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c4_tail k c s0st m00 s _ lo sp0 gp tp rsav r file dp [b] [] 1 SEEK_CUR); try exact HW1; try assumption;
      unfold SEEK_CUR; try lia; rewrite gzw_small by lia; reflexivity.
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) _ DATA1 eq_refl ltac:(lia) eq_refl)
      as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    do 11 step.
    rewrite (zxb_byte e) by lia.
    match goal with |- context [Z.land ?t 255] =>
      assert (IDX : Z.land t 255 = e mod 5);
      [ clear - ER; revert ER; generalize e;
        refine (byte_all_eq (fun x => _) (fun x => x mod 5) _); vm_compute; reflexivity | rewrite IDX ]
    end.
    pose proof (Z.mod_pos_bound e 5 ltac:(lia)) as EM5.
    assert (NOTV : Z.lnot (bv_unsigned sp0 + -144) mod 18446744073709551616
                   = 18446744073709551615 - (bv_unsigned sp0 + -144))
      by (unfold Z.lnot; symmetry; apply Z.mod_unique with (-1); lia).
    if_cases K3; zify_cond K3.
    { exfalso. rewrite ?NOTV in K3. rewrite ?Z.shiftl_mul_pow2 in K3 by lia. rewrite ?Z.mod_small in K3 by lia.
      lia. }
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    assert (Hm : e mod 5 = 0 \/ e mod 5 = 1 \/ e mod 5 = 2 \/ e mod 5 = 3 \/ e mod 5 = 4) by lia.
    (* the table's entry [e mod 5], then the rest from 0x16d14 *)
    destruct Hm as [Hm|[Hm|[Hm|[Hm|Hm]]]]; rewrite Hm;
      do 3 step; apply evt_done;
      (eapply (c4_mid k c s0st m00 s _ lo sp0 gp tp rsav r file dp b e d2); try exact HW1; try assumption;
       [ vm_compute; split; intro HH; discriminate HH | apply bv_eq; vm_compute; reflexivity ]).
Qed.

End CaseFr.
