(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit UHarnessCaseR2.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** Step (refuting branches on literals) until the pc is the literal [pc]. *)
Ltac run_until pc :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => br_lit
  | _ => step
  end.

(** seqz (sltiu with 1) of a small value: 1 exactly at 0. *)
Lemma sltiu1 : forall v, 0 <= v < 2 ^ 64 -> bv_unsigned (v_sltiu (wz v) 1) = if v =? 0 then 1 else 0.
Proof.
  intros v Hv. unfold v_sltiu. rewrite unsigned_lit by lia.
  replace (bv_wrap 64 1) with 1 by (vm_compute; reflexivity).
  destruct (Z.ltb_spec v 1); destruct (Z.eqb_spec v 0); try lia; vm_compute; reflexivity.
Qed.

(** The cell sizes of cases 3 and 8: [(n + 15) & 496] for a byte [n]. *)
Lemma al496 : forall n, 0 <= n < 256 -> n <= Z.land (n + 15) 496 <= 256 /\ Z.land (n + 15) 496 mod 16 = 0.
Proof.
  intros n Hn.
  assert (Hall : forallb (fun k => (k <=? Z.land (k + 15) 496) && (Z.land (k + 15) 496 <=? 256)
                                   && (Z.land (k + 15) 496 mod 16 =? 0))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In n (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat n). split; [lia|]. apply in_seq. lia. }
  specialize (Hall n Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

(** The cell sizes of cases 3 and 8 on this build: [(n + 16) & 496] for a byte [n]. *)
Lemma al496n : forall n, 0 <= n < 256 -> n + 1 <= Z.land (n + 16) 496 <= 256 /\ Z.land (n + 16) 496 mod 16 = 0.
Proof.
  intros n Hn.
  assert (Hall : forallb (fun k => (k + 1 <=? Z.land (k + 16) 496) && (Z.land (k + 16) 496 <=? 256)
                                   && (Z.land (k + 16) 496 mod 16 =? 0))
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In n (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat n). split; [lia|]. apply in_seq. lia. }
  specialize (Hall n Hk). repeat (apply andb_prop in Hall as [Hall ?]).
  rewrite Z.leb_le in *. rewrite Z.eqb_eq in *. lia.
Qed.

(** Harness patch 01's cells: never empty, so the model's cell may reach past the bytes the call is given into
    the slack after them (GzH/HarnessPro's text at [usegs]). *)
Lemma vla_none_bytes : forall m A (cel jr : list byte) n,
  bytes_at usegs m A cel -> bytes_at usegs m (A + Z.of_nat (length cel)) jr ->
  bytes_at usegs m A (gz_bytes (map bv_unsigned (firstn n (cel ++ jr)))).
Proof.
  intros m A cel jr n H1 H2. rewrite gz_bytes_unsigned. apply bytes_at_firstn_b.
  apply bytes_at_app. split; assumption.
Qed.

Set Default Proof Using "All".

Section CaseR.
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
(** HarnessPro's L_cframe and L_fdrop. *)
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
Let gzf_local := @UHarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let mode_after := @UHarnessKit.mode_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hroom_after := @UHarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

Variable rd_eof : St -> Z -> Prop.
Local Notation case_stmt_rd := (case_stmt_rd gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout
                                  dblocks iblocks env frame client rd_eof).

Lemma frame_carryX : forall c s s' m m' sp X A cs,
  frame c s s' m m' sp X -> rw_cells usegs m A cs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside X x) -> rw_cells usegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs FRM H HA HX.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree usegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM | lia | apply HX; lia].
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

(** Case 3 from 0x16f34: a cell of [sz] bytes (rounded up to 16 on the stack, never initialized), gzread into it,
    the cell's end; a negative result ends the call. *)
Lemma c3_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM usegs (gbind gops (h_vla_open hops (VNone (vsz1 sz)))
                 (fun _ => gbind gops (gzread gops gfuel r sz)
                             (fun x => match x with (f, rr, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, rr <? 0)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 (wz sz) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17044) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZREAD RDOK HW FRM ROOM HSZ.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzread) as STK0.
  rewrite unsigned_lit in ST by lia.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -192)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  (* the VLA's size: sz + (sz == 0) (harness patch 01) *)
  set (sz1 := sz + (if sz =? 0 then 1 else 0)).
  assert (SZ1 : sz <= sz1 /\ 1 <= sz1 < 256) by (subst sz1; destruct (Z.eqb_spec sz 0); lia).
  assert (SZ1b : sz1 <= sz + 1) by (subst sz1; destruct (Z.eqb_spec sz 0); lia).
  destruct (al496n sz ltac:(lia)) as (AL1 & AL2).
  clear DATA CELLS.
  carve_frame 4096%nat ST.
  eapply implM_evt; [| intros ms' HP; exact HP].
  (* this build's cell: mv s3, sp; addi a0, a2, 16; andi a0, a0, 496; sub a1, sp, a0; lui a0, 1 *)
  do 5 step.
  try rewrite (unsigned_lit (bv_unsigned sp0 + -192)) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (sz + 16)) by lia.
  try rewrite (unsigned_lit 496) by lia.
  set (al := Z.land (sz + 16) 496) in *.
  try rewrite (unsigned_lit al) by lia.
  lstep.
  rewrite (unsigned_lit (bv_unsigned sp0 + -192)) by lia.
  replace (bv_unsigned sp0 + -192 - 4096) with (bv_unsigned sp0 + -4288) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the probe piece, the rest of the probed page, the cell and its slack up to the mode cell *)
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB usegs mm A [C8 z] 4088 j []
                  [Z.to_nat (4088 - al); Z.to_nat sz; Z.to_nat (al - sz)] FR ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [DST REST];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  match type of DST with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp0 + -192 - al) in DST, REST by lia end.
  replace (bv_unsigned sp0 + -192 - al + Z.of_nat (Z.to_nat sz + 0)) with (bv_unsigned sp0 + -192 - al + sz)
    in REST by lia.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -192 - al) in *.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells usegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  assert (SZV : vsz1 sz = sz1) by (unfold vsz1; subst sz1; destruct (Z.eqb_spec sz 0); lia).
  pose proof (rw_cells_bytes_at _ _ _ _ REST) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
  pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  lazymatch type of RB with bytes_at _ _ _ ?jr =>
    eapply (VLA_OPEN _ _ _ _ _ _ A (map bv_unsigned (firstn (Z.to_nat sz1) (cel ++ jr))));
      [ apply vla_none_bytes; [exact (proj1 UC) | rewrite LDST, Z2Nat.id by lia; exact RB]
      | split; [cbv beta iota; unfold zlen; rewrite length_map, length_firstn, length_app, LDST, LREST, SZV; lia
               | apply unsigned_bytes_range] | ]
  end.
  clear RB LREST.
  cbv beta.
  lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1;
    assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -192))) :: fp_of addr (owned r)) m mc)
      by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -192)]);
          [intros ? [Hx _]; split; [exact Hx | exact I] | assumption])
  end.
  pose proof (L_push _ _ _ _ _ _ (wz A) _ _ ENV ltac:(rewrite !unsigned_lit by lia; lia) MU1 WM MI) as ENVA.
  pose proof (proj1 (L_own _ _ _ _ _ _ _ _ ENV MU1 WM MI)) as ENV1.
  pose proof (L_cframe _ _ _ _ _ (wz A) _ _ A sz ENV1 ltac:(rewrite unsigned_lit by lia; lia)
                ltac:(rewrite unsigned_lit by lia; lia) ltac:(rewrite unsigned_lit by lia; lia)) as CLA.
  pose proof (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) sz
                ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM)) as ROOMS.
  eapply igb.
  { eapply (GZREAD r file A sz ltac:(lia) API ROOMS).
    - exact ENVA.
    - split; [split; [exact GZF1 | reflexivity] |].
      split; [reflexivity |]. split; [reflexivity |]. split; [| exact RDOK].
      split; [lia |]. split; [lia |]. split; [exact CLA |]. exists cel. split; [lia | exact UC].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [[r' rr] byts] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD' & BYT & (bs' & LBS'
                    & UBS'))).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
    pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -192)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM
                  ltac:(do 3 eexists; split; [eassumption| lia]))
      as FA end.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + sz)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr usegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + sz) in KS1 by lia.
    replace (A + sz + Z.of_nat (Z.to_nat (al - sz))) with (bv_unsigned sp0 + -192) in KS2 by (subst A; lia).
    apply (stk_merge usegs _ _ (A + sz) _ KS1 KS2). lia. }
  (* the cell's end, then the join or (r < 0) the exit *)
  replace (ret_pc (wz 94320)) with (wz 94320) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  step. step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 95376. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 95336. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 3, gzread(file, cell, sz): [sz] the operand byte, or 8; the cell is never initialized. *)
Lemma case3_rd :
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzread_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 3.
Proof.
  intros ZRDK ZRIK GZREAD.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 3)) with (wz 93904).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x17044. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c3_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    run_until 0x17044. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c3_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

(** Case 8 from 0x1702c: a cell of [sz] bytes (rounded up to 16 on the stack, never initialized), gzgets into it,
    the cell's end; the result is dropped. *)
Lemma c8_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzgets_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM usegs (gbind gops (h_vla_open hops (VNone (vsz1 sz)))
                 (fun _ => gbind gops (gzgets gops gfuel r sz)
                             (fun x => match x with (f, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 (wz sz) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17134) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZGETS RDOK HW FRM ROOM HSZ.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzgets) as STK0.
  rewrite unsigned_lit in ST by lia.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -192)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  set (sz1 := sz + (if sz =? 0 then 1 else 0)).
  assert (SZ1 : sz <= sz1 /\ 1 <= sz1 < 256) by (subst sz1; destruct (Z.eqb_spec sz 0); lia).
  assert (SZ1b : sz1 <= sz + 1) by (subst sz1; destruct (Z.eqb_spec sz 0); lia).
  destruct (al496n sz ltac:(lia)) as (AL1 & AL2).
  clear DATA CELLS.
  carve_frame 4096%nat ST.
  eapply implM_evt; [| intros ms' HP; exact HP].
  (* this build's cell: mv s3, sp; addi a0, a2, 16; andi a0, a0, 496; sub a1, sp, a0; lui a0, 1 *)
  do 5 step.
  try rewrite (unsigned_lit (bv_unsigned sp0 + -192)) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (sz + 16)) by lia.
  try rewrite (unsigned_lit 496) by lia.
  set (al := Z.land (sz + 16) 496) in *.
  try rewrite (unsigned_lit al) by lia.
  lstep.
  rewrite (unsigned_lit (bv_unsigned sp0 + -192)) by lia.
  replace (bv_unsigned sp0 + -192 - 4096) with (bv_unsigned sp0 + -4288) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB usegs mm A [C8 z] 4088 j []
                  [Z.to_nat (4088 - al); Z.to_nat sz; Z.to_nat (al - sz)] FR ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [DST REST];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  match type of DST with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp0 + -192 - al) in DST, REST by lia end.
  replace (bv_unsigned sp0 + -192 - al + Z.of_nat (Z.to_nat sz + 0)) with (bv_unsigned sp0 + -192 - al + sz)
    in REST by lia.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -192 - al) in *.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells usegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  assert (SZV : vsz1 sz = sz1) by (unfold vsz1; subst sz1; destruct (Z.eqb_spec sz 0); lia).
  pose proof (rw_cells_bytes_at _ _ _ _ REST) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
  pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  lazymatch type of RB with bytes_at _ _ _ ?jr =>
    eapply (VLA_OPEN _ _ _ _ _ _ A (map bv_unsigned (firstn (Z.to_nat sz1) (cel ++ jr))));
      [ apply vla_none_bytes; [exact (proj1 UC) | rewrite LDST, Z2Nat.id by lia; exact RB]
      | split; [cbv beta iota; unfold zlen; rewrite length_map, length_firstn, length_app, LDST, LREST, SZV; lia
               | apply unsigned_bytes_range] | ]
  end.
  clear RB LREST.
  cbv beta.
  lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1;
    assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -192))) :: fp_of addr (owned r)) m mc)
      by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -192)]);
          [intros ? [Hx _]; split; [exact Hx | exact I] | assumption])
  end.
  pose proof (L_push _ _ _ _ _ _ (wz A) _ _ ENV ltac:(rewrite !unsigned_lit by lia; lia) MU1 WM MI) as ENVA.
  pose proof (proj1 (L_own _ _ _ _ _ _ _ _ ENV MU1 WM MI)) as ENV1.
  pose proof (L_cframe _ _ _ _ _ (wz A) _ _ A sz ENV1 ltac:(rewrite unsigned_lit by lia; lia)
                ltac:(rewrite unsigned_lit by lia; lia) ltac:(rewrite unsigned_lit by lia; lia)) as CLA.
  replace (Z.max sz 0) with sz in * by lia.
  pose proof (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) (Z.max sz 0)
                ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM)) as ROOMS.
  eapply igb.
  { eapply (GZGETS r file A sz ltac:(unfold in_int; lia) API ROOMS).
    - exact ENVA.
    - replace (Z.max sz 0) with sz by lia.
      split; [split; [exact GZF1 | reflexivity] |].
      split; [reflexivity |]. split; [rewrite gzw_small by lia; reflexivity |]. split; [| exact RDOK].
      split; [lia |]. split; [lia |]. split; [exact CLA |]. exists cel. split; [lia | exact UC].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [r' str] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (LIVE' & STEP' & API' & RD' & RES0 & (bs' & LBS'
                    & UBS'))).
  subst ms'. cbn [fst snd] in ENV', LIVE', STEP', API', RD'.
  replace (Z.max sz 0) with sz in FRAME', STEP', LBS' by lia.
  pose proof (gzf_after _ _ _ _ _ _ (r', 0) (gzw 0) _ GZF1 (conj eq_refl LIVE') STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
    pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -192)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM
                  ltac:(do 3 eexists; split; [eassumption| lia]))
      as FA end.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + sz)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -192)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -192)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr usegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + sz) in KS1 by lia.
    replace (A + sz + Z.of_nat (Z.to_nat (al - sz))) with (bv_unsigned sp0 + -192) in KS2 by (subst A; lia).
    apply (stk_merge usegs _ _ (A + sz) _ KS1 KS2). lia. }
  (* the cell's end, then the join *)
  replace (ret_pc (wz 94560)) with (wz 94560) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  run_until 95336. apply evt_done.
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
    [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 8, gzgets(file, cell, sz): [sz] the operand byte, or 8; the cell is never initialized. *)
Lemma case8_rd :
  zrd_keep_law usegs addr zrd dblocks -> zri_keep_law usegs addr zri iblocks ->
  gzgets_stmt usegs gops gfuel gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 8.
Proof.
  intros ZRDK ZRIK GZGETS.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 8)) with (wz 94116).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x17134. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c8_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (u8ro_read usegs _ dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    run_until 0x17134. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c8_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

End CaseR.
