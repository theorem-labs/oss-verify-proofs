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
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUH Require Import UHarnessDefs UHarnessKit.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A load inside the image's segments succeeds whatever the memory holds there (GzH/HarnessCaseR's text). *)
Fixpoint rom_all (segs : list Segment) (a : word) (n : nat) : bool :=
  match n with
  | O => true
  | S n' => match seg_rom segs a with Some _ => rom_all segs (a + 1)%bv n' | None => false end
  end.

Lemma rom_all_read : forall segs m n a, rom_all segs a n = true -> exists bs, ov_read_bytes segs m a n = Some bs.
Proof.
  intros segs m n. induction n as [|n IH]; intros a H.
  - exists []. rewrite ov_rdn. reflexivity.
  - cbn [rom_all] in H. destruct (seg_rom segs a) as [b0|] eqn:E; [|discriminate].
    destruct (IH (a + 1)%bv H) as [bs Hb]. rewrite ov_rdn in Hb |- *. cbn [rdn]. rewrite Hb.
    destruct (m a) as [b|]; [exists (b :: bs); reflexivity|]. rewrite E. exists (b0 :: bs). reflexivity.
Qed.

(** Step (refuting branches on literals) until the pc is the literal [pc]. *)
Ltac run_until pc :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (Z_to_bv 64 pc) _ _ _ _) => fail
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => br_lit
  | _ => step
  end.

(** gzbuffer's operand: a byte with its low bit set. *)
Lemma lor1_byte : forall e, 0 <= e < 256 -> 0 <= Z.lor e 1 < 256.
Proof.
  intros e He.
  assert (Hall : forallb (fun k => (0 <=? Z.lor k 1) && (Z.lor k 1 <? 256)) (map Z.of_nat (seq 0 256)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In e (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat e). split; [lia|]. apply in_seq. lia. }
  specialize (Hall e Hk). apply andb_prop in Hall as [H1 H2]. rewrite Z.leb_le in H1. rewrite Z.ltb_lt in H2. lia.
Qed.

(** The operand byte after the operation's, for the cases with one. *)
Lemma rd_op1 : forall m dp b e d2,
  bytes_at usegs m dp (gz_bytes (b :: e :: d2)) ->
  ov_read_bytes usegs m (wz (dp + 1)) 1 = Some [Z_to_bv 8 e].
Proof.
  intros m dp b e d2 DATA.
  exact (u8ro_read usegs _ dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl).
Qed.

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
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).

(** The kit, at this section's variables. *)
Let igb := @UHarnessKit.igb St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let room_k := @UHarnessKit.room_k St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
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

(** The join with the world unchanged (a case with no call, or a leaf call that touches no memory), after the
    bytes [pre] of the input were decoded. *)
Lemma r_join_same : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r, false) s
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz loop_join) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FC ROOM.
  pose proof HW as (_ & _ & ENV & GZF & MOK & API & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & L_frefl & _).
  exact (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s m r file ra t0 t1 t2 a0 a1 a2 a3 a4 a5
           a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 F fc HW (L_frefl _ _ _ _ _) ENV GZF MOK API FC
           (room_k _ _ ROOM)).
Qed.

(** Case 25, zError(err): a leaf call reading [z_errmsg] (index [2 - err], or 9 out of range); no model effect. *)
Lemma case25 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 25.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 25)) with (wz 93808).
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    rewrite GRET. apply implM_ret.
    change (zlen (@nil Z)) with 0.
    destruct (rom_all_read usegs m 8 (wz 199712) ltac:(vm_compute; reflexivity)) as [bs HR].
    run_until 95336. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b] []); [exact HW | exact FRM | exact ROOM].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    rewrite GRET. apply implM_ret.
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    assert (EC : e = 0 \/ e = 1 \/ e = 2 \/ 3 <= e) by lia.
    (* z_errmsg[2 - err] for err in 0..2, z_errmsg[9] otherwise *)
    destruct EC as [->|[->|[->|E3]]].
    + destruct (rom_all_read usegs m 8 (wz 199712) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 95336. apply evt_done.
      replace (zlen (b :: 0 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 0] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read usegs m 8 (wz 199704) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 95336. apply evt_done.
      replace (zlen (b :: 1 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 1] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read usegs m 8 (wz 199696) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 95336. apply evt_done.
      replace (zlen (b :: 2 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 2] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read usegs m 8 (wz 199768) ltac:(vm_compute; reflexivity)) as [bs HR].
      do 8 step.
      rewrite (zxb_byte e) by lia. rewrite (swrap32_small (e + -3)) by lia.
      if_cases K3; zify_cond K3; [exfalso; lia|].
      run_until 95336. apply evt_done.
      replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; e] d2); [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 16 from 0x16f00: gzbuffer(file, size); a negative result ends the call. *)
Lemma c16_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s3v s4v s5v s6v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM usegs (gbind gops (gzbuffer gops r sz) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz sz) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v s5v s6v (wz TABLE) (wz (Z.of_nat k)) (wz (zlen rest)) s10v s11v
             t3 t4 t5 t6)
        F (wz 0x17010) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros GZBUF HW FRM ROOM HSZ.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzbuffer HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZBUF r file sz ltac:(lia) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | reflexivity]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & (RES' & RNG' & STEP' & API')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)
    as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  replace (ret_pc (wz 94232)) with (wz 94232) by (apply bv_eq; vm_compute; reflexivity).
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

(** Case 16, gzbuffer(file, size): [size] the operand byte with its low bit set, or 128. *)
Lemma case16 :
  gzbuffer_stmt usegs gops gzio_pc_u stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 16.
Proof.
  intros GZBUF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v s5v s10v s11v
    t3 t4 t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof (hw_dp_bound _ _ _ _ _ _ _ _ _ _ _ _ _ HW) as DB.
  change (wz (jt 16)) with (wz 93428).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x17010. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c16_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 128); try assumption; lia.
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    step. step. if_cases K2; zify_cond K2.
    { exfalso. rewrite ?Z.mod_small in K2 by lia. lia. }
    run_until 0x17010. apply evt_done.
    rewrite (zxb_byte e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c16_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 (Z.lor e 1)); try assumption.
    exact (lor1_byte e ER).
Qed.

End CaseR.
