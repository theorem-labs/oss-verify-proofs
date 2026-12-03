(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzRead.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall GzOpenKit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzR Require Import GzReadContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import HarnessKit.
Import ITree.Exc.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

(** A load inside the image's segments succeeds whatever the memory holds there (bytes written since, or the
    segment's own): zError's table [z_errmsg] lives in the writable segment at 0x2c000. *)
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
  bytes_at psegs m dp (gz_bytes (b :: e :: d2)) ->
  ov_read_bytes psegs m (wz (dp + 1)) 1 = Some [Z_to_bv 8 e].
Proof.
  intros m dp b e d2 DATA.
  exact (u8ro_read psegs _ dp (gz_bytes (b :: e :: d2)) 1 (Z_to_bv 8 e) _ DATA eq_refl ltac:(lia) eq_refl).
Qed.

(** A function of a byte checked on all 256 bytes. *)
Lemma byte_all_eq : forall (f g : Z -> Z),
  forallb (fun x => f x =? g x) (map Z.of_nat (seq 0 256)) = true -> forall x, 0 <= x < 256 -> f x = g x.
Proof.
  intros f g H x Hx. rewrite forallb_forall in H.
  assert (Hk : In x (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat x). split; [lia|]. apply in_seq. lia. }
  apply Z.eqb_eq. exact (H x Hk).
Qed.

(** gzio_fuzzer's [whences] = {SEEK_CUR, SEEK_SET, SEEK_END, 18, 0}, the int table at 0x107c8 in rodata. *)
Definition WHENCES : list byte := map (Z_to_bv 8) [1; 0; 0; 0; 0; 0; 0; 0; 2; 0; 0; 0; 18; 0; 0; 0; 0; 0; 0; 0].

Lemma whences_ro : ro_bytes psegs 67568 WHENCES.
Proof. cbn [WHENCES map ro_bytes]. unfold ro_byte. repeat split; vm_compute; reflexivity. Qed.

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
Let gzf_local := @HarnessKit.gzf_local St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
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
Let join_gen := @HarnessKit.join_gen St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let join_stop := @HarnessKit.join_stop St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let gzf_after := @HarnessKit.gzf_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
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
Let hroom_after := @HarnessKit.hroom_after St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.
Let hw_call_pre := @HarnessKit.hw_call_pre St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

(** The join with the world unchanged (a case with no call, or a leaf call that touches no memory), after the
    bytes [pre] of the input were decoded. *)
Lemma r_join_same : forall (k : nat) c s0st m00 lo sp0 gp tp rsav s m (r : option G) file dp pre rest
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r ->
  at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest (r, false) s
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_join) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HW FC ROOM.
  pose proof HW as (_ & _ & ENV & GZF & MOK & API & _).
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & L_frefl & _).
  exact (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s m r file ra t0 t1 t2 a0 a1 a2 a3 a4 a5
           a6 a7 s3v s4v s11v t3 t4 t5 t6 F fc HW (L_frefl _ _ _ _ _) ENV GZF MOK API FC (room_k _ _ ROOM)).
Qed.

(** Case 25, zError(err): a leaf call reading [z_errmsg] (index [2 - err], or 9 out of range); no model effect. *)
Lemma case25 :
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 25.
Proof.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 25)) with (wz 93028).
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    rewrite GRET. apply implM_ret.
    change (zlen (@nil Z)) with 0.
    destruct (rom_all_read psegs m 8 (wz 185888) ltac:(vm_compute; reflexivity)) as [bs HR].
    run_until 94020. apply evt_done.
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
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    assert (EC : e = 0 \/ e = 1 \/ e = 2 \/ 3 <= e) by lia.
    (* z_errmsg[2 - err] for err in 0..2, z_errmsg[9] otherwise *)
    destruct EC as [->|[->|[->|E3]]].
    + destruct (rom_all_read psegs m 8 (wz 185888) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 94020. apply evt_done.
      replace (zlen (b :: 0 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 0] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read psegs m 8 (wz 185880) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 94020. apply evt_done.
      replace (zlen (b :: 1 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 1] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read psegs m 8 (wz 185872) ltac:(vm_compute; reflexivity)) as [bs HR].
      run_until 94020. apply evt_done.
      replace (zlen (b :: 2 :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; 2] d2); [exact HW | exact FRM | exact ROOM].
    + destruct (rom_all_read psegs m 8 (wz 185944) ltac:(vm_compute; reflexivity)) as [bs HR].
      do 8 step.
      rewrite (zxb_byte e) by lia. rewrite (swrap32_small (e + -3)) by lia.
      if_cases K3; zify_cond K3; [exfalso; lia|].
      run_until 94020. apply evt_done.
      replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
      eapply (r_join_same k c s0st m00 lo sp0 gp tp rsav s m r file dp [b; e] d2); [exact HW | exact FRM | exact ROOM].
Qed.

(** Case 16 from 0x16bf8: gzbuffer(file, size); a negative result ends the call. *)
Lemma c16_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzbuffer_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM psegs (gbind gops (gzbuffer gops r sz) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz sz) a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16cb0) fc None m (seg_rom psegs)).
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
  replace (ret_pc (wz 93368)) with (wz 93368) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 16, gzbuffer(file, size): [size] the operand byte with its low bit set, or 128. *)
Lemma case16 :
  gzbuffer_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 16.
Proof.
  intros GZBUF.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 16)) with (wz 92712).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16cb0. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c16_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 128); try assumption; lia.
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16cb0. apply evt_done.
    rewrite (zxb_byte e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c16_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 (Z.lor e 1)); try assumption.
    exact (lor1_byte e ER).
Qed.

(** Case 4 from 0x16c10: gzseek(file, offset, whence); a negative result ends the call. *)
Lemma c4_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) off w
    (ra t0 t1 t2 a0 a1v a2v a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzseek_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 1 <= off <= 256 -> 0 <= w <= 18 -> a1v = gzw off -> a2v = gzw w ->
  implM psegs (gbind gops (gzseek gops r off w) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1v a2v a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16cc8) fc None m (seg_rom psegs)).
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
  replace (ret_pc (wz 93392)) with (wz 93392) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 4 from 0x16a68, with the operand byte decoded and [whence] loaded: the offset is the next byte plus 1 when
    8 bytes are left after the operand, else 1. *)
Lemma c4_mid : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp b e d2 w
    (ra t0 t1 t2 a0 a1 a2v a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzseek_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: e :: d2) -> frm0 fc ->
  croom k r -> 0 <= w <= 18 -> a2v = gzw w ->
  implM psegs (gbind gops (gzseek gops r (if 8 <=? zlen d2 then nth 0 d2 0 + 1 else 1) w)
                 (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen [b; e]) d2)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2v a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v (wz 26) (wz (zlen (b :: e :: d2))) (wz (zlen (e :: d2))) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16b20) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZSEEK HW FRM ROOM HW5 A2.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
  assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 4 step.
  if_cases K; zify_cond K; rewrite ?unsigned_lit in K by lia.
  - replace (8 <=? zlen d2) with false by (symmetry; apply Z.leb_gt; lia).
    run_until 0x16cc8. apply evt_done.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    eapply (c4_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 1 w); try assumption; try lia.
    rewrite gzw_small by lia. reflexivity.
  - destruct d2 as [|f d3]; [exfalso; change (zlen (@nil Z)) with 0 in *; lia|].
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: e :: f :: d3)) 2 (Z_to_bv 8 f) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD2.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as FR. cbv beta in FR.
    replace (8 <=? zlen (f :: d3)) with true by (symmetry; apply Z.leb_le; lia).
    cbn [nth].
    run_until 0x16cc8. apply evt_done.
    rewrite (zxb_byte f) by lia.
    replace (zlen (b :: e :: f :: d3) + -2) with (zlen (f :: d3)) by lia.
    eapply (c4_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] (f :: d3) (f + 1) w); try assumption;
      try lia.
    rewrite gzw_small by lia. reflexivity.
Qed.

(** Case 4, gzseek(file, offset, whence): [whence] from the table at 0x107c8 by the operand byte mod 5 (SEEK_CUR
    with no operand), [offset] the next byte plus 1 when 8 bytes are left, else 1. *)
Lemma case4 :
  gzseek_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 4.
Proof.
  intros GZSEEK.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & ENV & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  pose proof LAWS as (L_mi & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  change (wz (jt 4)) with (wz 92904).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16cc8. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c4_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 1 SEEK_CUR); try assumption;
      unfold SEEK_CUR; try lia; rewrite gzw_small by lia; reflexivity.
  - cbn [dec_op_body byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    pose proof (ro_bytes_at psegs m 67568 WHENCES MI ltac:(lia)
                  ltac:(unfold WHENCES; rewrite length_map; cbn [length]; lia) whences_ro) as WB.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    do 12 step.
    rewrite (zxb_byte e) by lia.
    match goal with |- context [Z.land ?t 255] =>
      assert (IDX : Z.land t 255 = e mod 5);
      [ clear - ER; revert ER; generalize e;
        refine (byte_all_eq (fun x => _) (fun x => x mod 5) _); vm_compute; reflexivity | rewrite IDX ]
    end.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    assert (Hm : e mod 5 = 0 \/ e mod 5 = 1 \/ e mod 5 = 2 \/ e mod 5 = 3 \/ e mod 5 = 4)
      by (pose proof (Z.mod_pos_bound e 5 ltac:(lia)); lia).
    (* the table's entry [e mod 5], then the rest from 0x16a68 *)
    destruct Hm as [Hm|[Hm|[Hm|[Hm|Hm]]]]; rewrite Hm;
      [ pose proof (bytes_at_read psegs m 67568 WHENCES 0 4 WB ltac:(lia) ltac:(vm_compute; lia)) as HR
      | pose proof (bytes_at_read psegs m 67568 WHENCES 4 4 WB ltac:(lia) ltac:(vm_compute; lia)) as HR
      | pose proof (bytes_at_read psegs m 67568 WHENCES 8 4 WB ltac:(lia) ltac:(vm_compute; lia)) as HR
      | pose proof (bytes_at_read psegs m 67568 WHENCES 12 4 WB ltac:(lia) ltac:(vm_compute; lia)) as HR
      | pose proof (bytes_at_read psegs m 67568 WHENCES 16 4 WB ltac:(lia) ltac:(vm_compute; lia)) as HR ];
      step; apply evt_done;
      (eapply (c4_mid k c s0st m00 s m lo sp0 gp tp rsav r file dp b e d2); try assumption;
       [ vm_compute; split; intro HH; discriminate HH | apply bv_eq; vm_compute; reflexivity ]).
Qed.

(** HarnessPro's L_cframe and L_fdrop, for case 17's [*errnum] in the harness's frame. *)
Hypothesis L_cframe : forall c s m O sp sp' tp lo a n,
  env c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= a -> a + n <= bv_unsigned sp ->
  client c s sp' a n.
Hypothesis L_fdrop : forall c s s' m m' sp X, frame c s s' m m' sp X ->
  (exists s0 m0 O sp0 tp lo, env c s0 m0 O sp0 tp lo /\ Forall (fun iv => lo <= fst iv /\ snd iv <= bv_unsigned sp) X) ->
  frame c s s' m m' sp [].

Lemma rw_cells_reshape : forall m A cs cs',
  cells_wf cs' -> cells_bytes cs' = cells_bytes cs -> cells_size cs' = cells_size cs ->
  rw_cells psegs m A cs -> rw_cells psegs m A cs'.
Proof. intros m A cs cs' W B S [[_ H1] H2]. split; [split; [exact W | rewrite B; exact H1] | rewrite S; exact H2]. Qed.

Lemma frame_carryX : forall c s s' m m' sp X A cs,
  frame c s s' m m' sp X -> rw_cells psegs m A cs -> bv_unsigned sp <= A ->
  (forall x, A <= x < A + Z.of_nat (cells_size cs) -> outside X x) -> rw_cells psegs m' A cs.
Proof.
  intros c s s' m m' sp X A cs FRM H HA HX.
  pose proof LAWS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & L_above & _).
  apply (rw_cells_agree psegs m m' A cs H). intros x Hx. eapply L_above; [exact FRM | lia | apply HX; lia].
Qed.

(** The harness's 16 junk bytes at sp0 - 136 end with [*errnum]'s word (sp0 - 124). *)
Lemma j1_split : forall m A x j1,
  rw_cells psegs m A [C8 x; CB 16 j1] ->
  rw_cells psegs m A [C8 x; CB 12 (firstn 12 j1)] /\ rw_cells psegs m (A + 20) [C4 (le_bytes_to_word (skipn 12 j1))]
  /\ length j1 = 16%nat.
Proof.
  intros m A x j1 H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & LJ & _).
  assert (H' : rw_cells psegs m A ([C8 x; CB 12 (firstn 12 j1)] ++ [CB 4 (skipn 12 j1)])).
  { eapply rw_cells_reshape; [| | | exact H].
    - cbn [cells_wf cell_wf app]. rewrite length_firstn, length_skipn, LJ. repeat split.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. f_equal. apply firstn_skipn.
    - reflexivity. }
  apply rw_cells_app_elim in H' as [H1 H2]. cbn [cells_size csize] in H2. nat_lits H2.
  split; [exact H1|]. split; [|exact LJ].
  eapply rw_cells_reshape; [| | | exact H2].
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. apply le4_le_bytes_to_word. rewrite length_skipn. lia.
  - reflexivity.
Qed.

Lemma j1_join : forall m A x j1a v,
  length j1a = 12%nat -> rw_cells psegs m A [C8 x; CB 12 j1a] -> rw_cells psegs m (A + 20) [C4 v] ->
  rw_cells psegs m A [C8 x; CB 16 (j1a ++ le4 v)].
Proof.
  intros m A x j1a v L H1 H2.
  pose proof (rw_cells_app_intro psegs m A [C8 x; CB 12 j1a] [C4 v] H1 ltac:(cbn [cells_size csize]; exact H2)) as H.
  eapply rw_cells_reshape; [| | | exact H].
  - cbn [cells_wf cell_wf]. rewrite length_app, length_le4, L. repeat split.
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - reflexivity.
Qed.

(** The harness's world across gzerror(file, &errnum): the call's client write is [*errnum]'s word, inside the
    harness's junk bytes, which stay junk. *)
Lemma hw_errnum : forall c s0st m00 lo sp0 tp rsav s m (r : option G) file dp pre rest m',
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) ->
  frame c s s m m' (wz (bv_unsigned sp0 + -160)) [(bv_unsigned sp0 + -124, bv_unsigned sp0 + -124 + 4)] ->
  env c s m' (owned r) (wz (bv_unsigned sp0 + -160)) tp lo -> gzf s m' file r ->
  (exists v, rw_cells psegs m' (bv_unsigned sp0 + -124) [C4 v]) ->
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
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -160)) = bv_unsigned sp0 + -160) by (apply unsigned_lit; lia).
  assert (ZP : 0 <= zlen pre) by (unfold zlen; lia).
  assert (ZR : 0 <= zlen rest) by (unfold zlen; lia).
  assert (ZA : zlen (pre ++ rest) = zlen pre + zlen rest) by (unfold zlen; rewrite length_app; lia).
  assert (OUTX : forall x, x < bv_unsigned sp0 + -124 \/ bv_unsigned sp0 + -120 <= x ->
                   outside [(bv_unsigned sp0 + -124, bv_unsigned sp0 + -124 + 4)] x)
    by (intros x Hx; cbn [outside]; split; [lia | exact I]).
  destruct (L_fclient _ _ _ _ _ _ _ _ _ FRM CLI ltac:(intros ? ?; apply OUTX; lia)) as [AG CLI'].
  pose proof (bytes_at_agree psegs _ _ _ _ DATA ltac:(unfold gz_bytes; rewrite length_map; exact AG)) as DATA'.
  rewrite gz_bytes_app in DATA'. apply bytes_at_app in DATA' as [_ DATA'].
  unfold gz_bytes at 1 in DATA'. rewrite length_map in DATA'.
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  destruct (j1_split _ _ _ _ FR0) as (FRa & _ & LJ1).
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FRa;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  replace (bv_unsigned sp0 + -124) with (bv_unsigned sp0 + -144 + 20) in EW by lia.
  pose proof (j1_join _ _ _ (firstn 12 j1) _ ltac:(rewrite length_firstn; lia) FRa EW) as FR0'.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in RTPL;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FRJ;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in FR3;
    [| rewrite SPU; lia | intros x Hx; cbn [map cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRM) in CELL;
    [| rewrite SPU; lia | intros x Hx; cbn [cells_size csize] in Hx; nat_lits Hx; apply OUTX; lia].
  apply Forall_app in DRNG as [_ DRNG].
  unfold HarnessDefs.hworld, hcells.
  split; [exact ENV0|]. split.
  { eapply L_ftr; [exact FACC|].
    apply (L_fdrop _ _ _ _ _ _ [(bv_unsigned sp0 + -124, bv_unsigned sp0 + -124 + 4)]).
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

Lemma cells_size_map_C8 : forall l, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity|]. rewrite IH. lia. Qed.

(** Case 17, gzerror(file, &errnum): [errnum] in the harness's frame (s0 - 124); the model is pure.  The frame up
    to sp0 is stack (the 13 saved registers), so [env] holds at sp0 and [*errnum] is the caller's own. *)
Lemma case17 :
  gzerror_stmt psegs gops gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client 17.
Proof.
  intros GZERR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzerror HW) as (ENV & GZF & STKB & AL).
  pose proof HW as (ENV0 & FACC & _ & _ & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG & SPB).
  destruct CELLS as ((z0 & j1 & FR0) & RTPL & (j2 & FRJ) & FR3 & (cb & CELL) & LRS).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (STK FGzerror) as STK0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -160)) = bv_unsigned sp0 + -160) by (apply unsigned_lit; lia).
  (* the frame [sp0 - 160, sp0) is stack, so [env] holds at sp0 and the word at sp0 - 124 is the caller's *)
  assert (STKF : stk psegs m (bv_unsigned sp0 + -160) (bv_unsigned sp0)).
  { pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1. pose proof (stk_of_rw_cells _ _ _ _ FR0) as K2.
    pose proof (stk_of_rw_cells _ _ _ _ RTPL) as K3. pose proof (stk_of_rw_cells _ _ _ _ FRJ) as K4.
    pose proof (stk_of_rw_cells _ _ _ _ FR3) as K5. rewrite cells_size_map_C8, LRS in K5.
    cbn [cells_size csize Nat.add] in K1, K2, K3, K4. nat_lits K1. nat_lits K2. nat_lits K3. nat_lits K4.
    nat_lits K5.
    replace (bv_unsigned sp0 + -160 + 16) with (bv_unsigned sp0 + -144) in K1 by lia.
    replace (bv_unsigned sp0 + -144 + 24) with (bv_unsigned sp0 + -120) in K2 by lia.
    replace (bv_unsigned sp0 + -120 + 12 + 4) with (bv_unsigned sp0 + -104) in K4 by lia.
    replace (bv_unsigned sp0 + -104 + 104) with (bv_unsigned sp0) in K5 by lia.
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -144) _ K1); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -120) _ K2); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -120 + 12) _ K3); [| lia].
    apply (stk_merge psegs _ _ (bv_unsigned sp0 + -104) _ K4 K5). lia. }
  pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV ENV0 ltac:(rewrite SPU; lia) ltac:(rewrite SPU; exact STKF)) as ENVT.
  pose proof (L_cframe _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ (bv_unsigned sp0 + -124) 4 ENVT
                ltac:(rewrite SPU; lia) ltac:(rewrite SPU; lia) ltac:(lia)) as CLE.
  destruct (j1_split _ _ _ _ FR0) as (_ & FRE & _).
  replace (bv_unsigned sp0 + -144 + 20) with (bv_unsigned sp0 + -124) in FRE by lia.
  change (wz (jt 17)) with (wz 93176).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 3 step. apply evt_done.
  eapply pure_call;
    [eapply (GZERR r file (bv_unsigned sp0 + -124) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
       [ exact ENV | split; [split; [exact GZF | reflexivity] | split; [reflexivity | intros _; split;
                       [exact CLE | eexists; exact FRE]]]
       | exact STKB | exact AL | exact FRM ] |].
  intros ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & EMS & FRM' & ENV' & FRAME' & KEEP' & (GZF' & ERRW & A0')).
  subst ms'.
  replace (bv_unsigned sp0 + -124 =? 0) with false in FRAME' by (symmetry; apply Z.eqb_neq; lia).
  assert (EW : exists v, rw_cells psegs m' (bv_unsigned sp0 + -124) [C4 v]).
  { destruct (snd (gzerror r)) as [e|]; [exists (gzw e); apply ERRW; lia | apply ERRW; lia]. }
  replace (ret_pc (wz 93188)) with (wz 93188) by (apply bv_eq; vm_compute; reflexivity).
  rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  pose proof (hw_errnum c s0st m00 lo sp0 tp rsav s m r file dp [b] d' m' HW FRAME' ENV' GZF' EW) as HW'.
  unfold HarnessDefs.at_join.
  exists file, (wz 93188), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', (wz (dp + zlen [b])), (wz dp), s4v,
    (wz 26), (wz (zlen d')), (wz (Z.of_nat k)), (wz 79), (wz 0x10788), (wz (zlen (b :: d'))), t3', t4', t5', t6',
    F', fc', m'.
  cbn [fst snd].
  split; [exact HW'|]. split; [exact FRM'|]. split; [exact (room_k _ _ ROOM)|]. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The read side                                                             *)
(* ------------------------------------------------------------------------- *)

(** The read handle's file reads as empty (GzR/GzReadContracts' section variable). *)
Variable rd_eof : St -> Z -> Prop.

(** [case_stmt] given also that the read handle's file is empty ([rd_ok]), which the read API calls take
; the read cases are proved in this form, and
    [case_of_rd] below gives [case_stmt] from it. *)
Definition case_stmt_rd (cs : Z) : Prop :=
  forall (k : nat) (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z) (sp0 gp tp : word)
    (rsav : list word) (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  rd_ok rd_eof r s ->
  (k <= 1)%nat -> b mod 26 = cs ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (b :: d') -> frm0 fc ->
  croom k r ->
  implM psegs (run_op_p gops hops gfuel r (fst (dec_op_body cs d'))) s
    (at_join k c s0st m00 lo sp0 gp tp rsav
       (dp + zlen (b :: d') - zlen (snd (dec_op_body cs d'))) (snd (dec_op_body cs d')))
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             (wz (dp + 1)) (wz dp) s4v (wz 26) (wz (zlen (b :: d'))) (wz (zlen d')) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 0x10788) t3 t4 t5 t6)
        F (wz (jt cs)) fc None m (seg_rom psegs)).

(** The read handle's file is empty wherever [env] holds (the instance's env carries the ghost's fd facts for
    every fd). *)
Hypothesis L_rd_env : forall c s m O sp tp lo fd, env c s m O sp tp lo -> rd_eof s fd.

(** So [case_stmt_rd] gives [case_stmt]: the case's env gives [rd_ok]. *)
Lemma case_of_rd : forall cs, case_stmt_rd cs ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
Proof.
  intros cs H. intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4
    t5 t6 F fc HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & ENV & _).
  exact (H k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
           (fun g _ _ => L_rd_env _ _ _ _ _ _ _ _ ENV) HK HB HW FRM ROOM).
Qed.

Lemma room_1 : forall (f : option G) (k : nat), croom k f -> gz_room f 1.
Proof.
  intros f k [H _]. eapply gz_room_mono; [| exact H].
  assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia). nia.
Qed.

(** Case 6, gzgetc(file), its result dropped. *)
Lemma case6_rd :
  gzgetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 6.
Proof.
  intros GZGETC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzgetc HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 6)) with (wz 93244).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZGETC r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW) (room_1 _ _ ROOM));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | exact RDOK]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93252)) with (wz 93252) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM'
                   | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(lia) ROOM)].
Qed.

(** Case 20, gzgetc_(file): gzgetc's code at a second address. *)
Lemma case20_rd :
  gzgetc__stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 20.
Proof.
  intros GZGETC.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzgetc_ HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 20)) with (wz 93192).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZGETC r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW) (room_1 _ _ ROOM));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | exact RDOK]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93200)) with (wz 93200) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM'
                   | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(lia) ROOM)].
Qed.

(** Case 15, gzdirect(file), its result dropped. *)
Lemma case15_rd :
  gzdirect_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 15.
Proof.
  intros GZDIR.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  cbn [dec_op_body fst snd run_op_p run_op].
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzdirect HW) as (ENV & GZF & STKB & AL).
  change (wz (jt 15)) with (wz 93096).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZDIR r file (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW));
               [ exact ENV | split; [split; [exact GZF | reflexivity] | exact RDOK]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  replace (ret_pc (wz 93104)) with (wz 93104) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. apply evt_done.
  replace (dp + zlen (b :: d') - zlen d') with (dp + zlen [b]) by (unfold zlen; cbn [length]; lia).
  eapply join_gen; [exact HW | exact FRAME' | exact ENV' | exact GZF'
                   | exact (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW))
                   | exact API' | exact FRM'
                   | exact (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP'
                                       ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)].
Qed.

(** Case 7 from 0x16c80: gzungetc(c, file); a negative result ends the call. *)
Lemma c7_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) ch
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  gzungetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= ch < 256 ->
  implM psegs (gbind gops (gzungetc gops gfuel ch r) (fun x => match x with (f, rr) => gret gops (f, rr <? 0) end))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) (wz ch) a1 a2 a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) (wz dp) s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16d38) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros GZUNG RDOK HW FRM ROOM HCH.
  destruct (hw_call_pre _ _ _ _ _ _ _ _ _ _ _ _ _ FGzungetc HW) as (ENV & GZF & STKB & AL).
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 2 step. apply evt_done.
  eapply igb; [eapply (GZUNG r file ch ltac:(unfold in_int; lia) (hw_api _ _ _ _ _ _ _ _ _ _ _ _ _ HW)
                         (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) 0
                            ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM))
                         (croom_low _ _ ROOM));
               [ exact ENV | split; [rewrite gzw_small by lia; reflexivity |
                                     split; [split; [exact GZF | reflexivity] | exact RDOK]]
               | exact STKB | exact AL | exact FRM ] |].
  intros [r' rr] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD')).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF GZF' STEP' (hw_mode _ _ _ _ _ _ _ _ _ _ _ _ _ HW)) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF GZF' STEP' ltac:(split; [lia | apply Z.pow_nonneg; lia]) ROOM)
    as ROOM'.
  destruct RES' as [A0 _]. cbn [snd] in A0. subst a0'.
  replace (ret_pc (wz 93504)) with (wz 93504) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. rewrite GRET. apply implM_ret.
  step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAME' | exact ENV' | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 7, gzungetc(c, file): [c] the operand byte, or 99. *)
Lemma case7_rd :
  gzungetc_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    rd_eof ->
  case_stmt_rd 7.
Proof.
  intros GZUNG.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 7)) with (wz 93128).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16d38. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c7_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 99); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16d38. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c7_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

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

(** Case 3 from 0x16c44: a cell of [sz] bytes (rounded up to 16 on the stack, never initialized), gzread into it,
    the cell's end; a negative result ends the call.  gzread's post keeps the cell an array ([rd_arr]), so it pops
    back to free stack. *)
Lemma c3_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz1 sz)))
                 (fun _ => gbind gops (gzread gops gfuel r sz)
                             (fun x => match x with (f, rr, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, rr <? 0)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 (wz sz) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16cfc) fc None m (seg_rom psegs)).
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
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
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
  try rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (sz + 16)) by lia.
  try rewrite (unsigned_lit 496) by lia.
  set (al := Z.land (sz + 16) 496) in *.
  try rewrite (unsigned_lit al) by lia.
  lstep.
  rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  (* the probe piece, the rest of the probed page, the cell and its slack up to the harness's frame *)
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j []
                  [Z.to_nat (4088 - al); Z.to_nat sz; Z.to_nat (al - sz)] FR ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [DST REST];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  match type of DST with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp0 + -160 - al) in DST, REST by lia end.
  replace (bv_unsigned sp0 + -160 - al + Z.of_nat (Z.to_nat sz + 0)) with (bv_unsigned sp0 + -160 - al + sz)
    in REST by lia.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -160 - al) in *.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells psegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  (* the model learns the cell's bytes (whatever the stack held): [vsz1 sz] of them (harness patch 01), the
     call's [sz] and, for sz = 0, the slack's first *)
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
  (* env at the cell's stack pointer, the harness's frame still env's, and the handle untouched by the probe *)
  lazymatch goal with |- implM _ _ _ _ (MS _ _ _ _ _ ?mc _) =>
    pose proof (gzf_local c s m mc file r sp0 tp lo ZRDK ZRIK ENV GZF API MU WM ltac:(lia)) as GZF1;
    assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -160))) :: fp_of addr (owned r)) m mc)
      by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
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
  (* the frame since the case's start; env back at the harness's stack pointer once the cell is popped *)
  lazymatch type of FRAME' with frame _ _ _ ?mc _ _ _ =>
    pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
      as FA end.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + sz)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr psegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + sz) in KS1 by lia.
    replace (A + sz + Z.of_nat (Z.to_nat (al - sz))) with (bv_unsigned sp0 + -160) in KS2 by (subst A; lia).
    apply (stk_merge psegs _ _ (A + sz) _ KS1 KS2). lia. }
  (* the cell's end, then the join or (r < 0) the exit *)
  replace (ret_pc (wz 93480)) with (wz 93480) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  step. step. if_cases K; zify_cond K.
  - apply (proj2 (gzw_sign rr RNG')) in K.
    replace (rr <? 0) with true by (symmetry; apply Z.ltb_lt; exact K).
    run_until 94456. apply evt_done.
    eapply (join_stop k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
  - pose proof (proj1 (gzw_sign rr RNG') K) as K'.
    replace (rr <? 0) with false by (symmetry; apply Z.ltb_ge; exact K').
    run_until 94020. apply evt_done.
    eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
      [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 3, gzread(file, cell, sz): [sz] the operand byte, or 8; the cell is never initialized. *)
Lemma case3_rd :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 3.
Proof.
  intros ZRDK ZRIK GZREAD.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 3)) with (wz 93108).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16cfc. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c3_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16cfc. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c3_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

(** Case 8 from 0x16d14: a cell of [sz] bytes (rounded up to 16 on the stack, never initialized), gzgets into it,
    the cell's end; the result is dropped. *)
Lemma c8_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz
    (ra t0 t1 t2 a0 a1 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzgets_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz1 sz)))
                 (fun _ => gbind gops (gzgets gops gfuel r sz)
                             (fun x => match x with (f, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 (wz sz) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16de4) fc None m (seg_rom psegs)).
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
  pose proof (munch_refl [(lo, bv_unsigned sp0 + -160)] m) as MU. pose proof (wmono_refl psegs m) as WM.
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
  try rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (sz + 16)) by lia.
  try rewrite (unsigned_lit 496) by lia.
  set (al := Z.land (sz + 16) 496) in *.
  try rewrite (unsigned_lit al) by lia.
  lstep.
  rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  replace (bv_unsigned sp0 + -160 - 4096) with (bv_unsigned sp0 + -4256) by lia.
  lstep.
  step. if_cases K2; zify_cond K2.
  { exfalso. rewrite !zb_signed, !unsigned_lit in K2 by lia.
    rewrite !(proj2 (Z.ltb_lt _ _)) in K2 by lia. lia. }
  lazymatch type of FR with rw_cells _ ?mm ?A [C8 ?z; CB 4088 ?j] =>
    pose proof (rw_cells_split_CB psegs mm A [C8 z] 4088 j []
                  [Z.to_nat (4088 - al); Z.to_nat sz; Z.to_nat (al - sz)] FR ltac:(cbn [sum_nat]; lia)) as FRS
  end.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c0 :: ?c1 :: ?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c0; c1] [c2; c3] FRS) as [FRP FRC];
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRC) as [DST REST];
    clear FRS FRC
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  match type of DST with rw_cells _ _ ?A _ => replace A with (bv_unsigned sp0 + -160 - al) in DST, REST by lia end.
  replace (bv_unsigned sp0 + -160 - al + Z.of_nat (Z.to_nat sz + 0)) with (bv_unsigned sp0 + -160 - al + sz)
    in REST by lia.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -160 - al) in *.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells psegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  (* the model learns the cell's bytes (whatever the stack held): [vsz1 sz] of them (harness patch 01), the
     call's [sz] and, for sz = 0, the slack's first *)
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
    assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -160))) :: fp_of addr (owned r)) m mc)
      by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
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
    pose proof (L_fl c s m mc (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU) WM ltac:(do 3 eexists; split; [eassumption| lia]))
      as FA end.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + sz)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr psegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + sz) in KS1 by lia.
    replace (A + sz + Z.of_nat (Z.to_nat (al - sz))) with (bv_unsigned sp0 + -160) in KS2 by (subst A; lia).
    apply (stk_merge psegs _ _ (A + sz) _ KS1 KS2). lia. }
  (* the cell's end, then the join *)
  replace (ret_pc (wz 93712)) with (wz 93712) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  run_until 94020. apply evt_done.
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m' r' file);
    [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** Case 8, gzgets(file, cell, sz): [sz] the operand byte, or 8; the cell is never initialized. *)
Lemma case8_rd :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzgets_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 8.
Proof.
  intros ZRDK ZRIK GZGETS.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 8)) with (wz 93288).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e d2].
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16de4. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c8_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8); try assumption; lia.
  - cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    assert (ZL : zlen (b :: e :: d2) = zlen d2 + 2) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: d2) = zlen d2 + 1) by apply zlen_cons1.
    step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_until 0x16de4. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (zlen (b :: e :: d2) + -2) with (zlen d2) by lia.
    assert (DP2 : dp + zlen (b :: e :: d2) - zlen d2 = dp + zlen [b; e])
      by (rewrite ZL; change (zlen [b; e]) with 2; lia).
    rewrite DP2.
    eapply (c8_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] d2 e); try assumption; lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Case 19's stack probe: up to 16 pages                                      *)
(* ------------------------------------------------------------------------- *)

(** Free stack takes a store. *)
Lemma stk_store_ok : forall m lo hi A, stk psegs m lo hi -> lo <= A -> A + 8 <= hi ->
  store_ok psegs m (wa A) 8 = true.
Proof.
  intros m lo hi A (H1 & H2 & H) HA HB.
  replace A with (lo + (A - lo)) by lia.
  apply (wr_at_store_ok psegs m lo (hi - lo) (A - lo) 8); [| lia | cbn; lia].
  split; [lia|]. split; [lia|]. intros i Hi. destruct (H (lo + i) ltac:(lia)) as [Hw _]. exact Hw.
Qed.

(** The loop at 0x16e40 (sp -= 4096; sd zero, 0(sp); while a0 < sp): from the [i]-th page, it leaves at 0x16e4c
    within [S n] more pages once the target [T] (a0) is at most that deep, each page's store in the free stack. *)
Lemma probe_loop : forall (n i : nat) (P : machine_state -> Prop) (m0 m : mem) (lo S0 T : Z)
    (ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> S0 < 2 ^ 63 -> lo <= S0 - 4096 * Z.of_nat (i + S n) -> S0 - 4096 * Z.of_nat (i + S n) <= T ->
  T <= S0 - 4096 * Z.of_nat i ->
  stk psegs m lo S0 -> mem_inv psegs m -> munch [(lo, S0)] m0 m -> wmono psegs m0 m ->
  (forall (i' : nat) (m' : mem), (i < i')%nat -> S0 - 4096 * Z.of_nat i' <= T -> lo <= S0 - 4096 * Z.of_nat i' ->
     stk psegs m' lo S0 -> mem_inv psegs m' -> munch [(lo, S0)] m0 m' -> wmono psegs m0 m' ->
     evt psegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i')) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                          s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                     F (wz 0x16f34) fc None m' (seg_rom psegs))) ->
  evt psegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i)) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                       s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                  F (wz 0x16f28) fc None m (seg_rom psegs)).
Proof.
  induction n as [|n IH]; intros i P m0 m lo S0 T ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v
    s7v s8v s9v s10v s11v t3 t4 t5 t6 F fc HLO HS0 HROOM HEXIT HT ST MI MU WM K;
    (* one page: sp -= 4096, the probe's store, the test *)
    (step;
     rewrite (unsigned_lit (S0 - 4096 * Z.of_nat i)) by lia;
     replace (S0 - 4096 * Z.of_nat i - 4096) with (S0 - 4096 * Z.of_nat (S i)) by lia;
     assert (HA1 : lo <= S0 - 4096 * Z.of_nat (S i)) by lia;
     assert (HA2 : S0 - 4096 * Z.of_nat (S i) + 8 <= S0) by lia;
     assert (HA0 : S0 - 4096 * Z.of_nat (S i) < S0 - 4096 * Z.of_nat i) by lia;
     remember (S0 - 4096 * Z.of_nat (S i)) as A eqn:EA;
     pose proof (stk_store_ok m lo S0 A ST HA1 HA2) as SOK;
     step;
     lazymatch goal with |- context [Z_to_le_bytes 8 ?z] =>
       change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z)) end;
     store_done;
     step;
     assert (TS : bv_signed (wz T) = T) by (rewrite <- (gzw_small T) by lia; apply gzw_signed; lia);
     assert (AS : bv_signed (wz A) = A) by (rewrite <- (gzw_small A) by lia; apply gzw_signed; lia);
     if_cases K2; zify_cond K2; rewrite ?TS, ?AS in K2).
  - (* the last page: the loop cannot go on *)
    exfalso. lia.
  - subst A. apply K; try assumption; lia.
  - (* another page *)
    subst A.
    apply (IH (S i) P m0 _ lo S0 T); try assumption; try lia.
    intros i' m' Hi' HT' HL' ST' MI' MU' WM'. apply K; try assumption; lia.
  - subst A. apply K; try assumption; lia.
Qed.

(** The loop from the stack pointer it starts at. *)
Lemma probe_loop0 : forall (n : nat) (P : machine_state -> Prop) (m : mem) (lo S0 T : Z)
    (ra gp tp t0 t1 t2 s0v s1v a1 a2 a4 a5 a6 a7 s2v s3v s4v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= lo -> S0 < 2 ^ 63 -> lo <= S0 - 4096 * Z.of_nat (S n) -> S0 - 4096 * Z.of_nat (S n) <= T -> T <= S0 ->
  stk psegs m lo S0 -> mem_inv psegs m ->
  (forall (i' : nat) (m' : mem), (0 < i')%nat -> S0 - 4096 * Z.of_nat i' <= T -> lo <= S0 - 4096 * Z.of_nat i' ->
     stk psegs m' lo S0 -> mem_inv psegs m' -> munch [(lo, S0)] m m' -> wmono psegs m m' ->
     evt psegs P (MS (mkR ra (wz (S0 - 4096 * Z.of_nat i')) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                          s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                     F (wz 0x16f34) fc None m' (seg_rom psegs))) ->
  evt psegs P (MS (mkR ra (wz S0) gp tp t0 t1 t2 s0v s1v (wz T) a1 a2 (wz 4096) a4 a5 a6 a7
                       s2v s3v s4v s5v s11v s6v s7v s9v s8v s10v t3 t4 t5 t6)
                  F (wz 0x16f28) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HLO HS0 HROOM HEXIT HT ST MI K.
  replace (wz S0) with (wz (S0 - 4096 * Z.of_nat 0)) by (f_equal; lia).
  apply (probe_loop n 0 P m m lo S0 T); try assumption; try lia.
  - apply munch_refl.
  - apply wmono_refl.
Qed.

(** Case 19's cell size: [(len + 15) & -16], [len] rounded up to 16. *)
Lemma land16 : forall len, 0 <= len < 2 ^ 63 ->
  len <= Z.land (len + 15) 18446744073709551600 <= len + 15
  /\ Z.land (len + 15) 18446744073709551600 mod 16 = 0.
Proof.
  intros len H.
  assert (E : Z.land (len + 15) 18446744073709551600 = (len + 15) / 16 * 16).
  { change 18446744073709551600 with (Z.land (Z.lnot (Z.ones 4)) (Z.ones 64)).
    rewrite (Z.land_comm (Z.lnot (Z.ones 4)) (Z.ones 64)), Z.land_assoc, Z.land_ones by lia.
    rewrite Z.mod_small by lia.
    rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
    rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity. }
  rewrite E. split; [Z.div_mod_to_equations; lia | apply Z.mod_mul; lia].
Qed.

(** Step to the next branch. *)
Ltac run_to_br :=
  repeat lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) => fail
  | _ => step
  end.

(** snez (sltu from x0) of a small value: 0 exactly at 0; case 19's test of its two factors. *)
Lemma sltu0 : forall v, 0 <= v < 2 ^ 64 -> bv_unsigned (v_sltu (wz 0) (wz v)) = if v =? 0 then 0 else 1.
Proof.
  intros v Hv. unfold v_sltu, c_ltu, bv_ltu. rewrite (unsigned_lit v) by lia.
  replace (bv_unsigned (wz 0)) with 0 by reflexivity.
  destruct (Z.ltb_spec 0 v); destruct (Z.eqb_spec v 0); try lia; vm_compute; reflexivity.
Qed.

Lemma snez2 : forall a b, 0 <= a < 2 ^ 64 -> 0 <= b < 2 ^ 64 ->
  negb (bv_eqb (wz (Z.land (bv_unsigned (v_sltu (wz 0) (wz a))) (bv_unsigned (v_sltu (wz 0) (wz b))))) (wz 0))
  = negb ((a =? 0) || (b =? 0)).
Proof.
  intros a b Ha Hb. rewrite (sltu0 a Ha), (sltu0 b Hb).
  destruct (a =? 0), (b =? 0); vm_compute; reflexivity.
Qed.

(** Case 19 from 0x16f10 on this build (mv s3, sp; mul a0, a2, a1; addi a0, a0, 16; andi a0, a0, -16): the
    model's VLA size [len1 = vsz_fread sz n] ([sz * n], or 1 for a zero factor, harness patch 01); the build's cell
    of [(sz * n + 16) & -16] bytes (at least [sz * n + 1], so it holds the model's [len1]; its first [sz * n] never
    initialized), the stack probe over up to 16 pages (hworld's margin of 2^17 covers it), gzfread into the cell,
    the cell's end; the result is dropped. *)
Lemma c19_tail : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz n
    (ra t0 t1 t2 a0 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 -> 0 <= n < 256 ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz_fread sz n)))
                 (fun _ => gbind gops (gzfread gops gfuel sz n r)
                             (fun x => match x with (f, _, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 (wz sz) (wz n) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16f10) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & ALG
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as ST.
  pose proof (stk_lo_nonneg _ _ _ _ ST) as LO0.
  pose proof (STK FGzfread) as STK0.
  rewrite unsigned_lit in ST by lia.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  remember (sz * n) as len eqn:ELEN.
  assert (LEN : 0 <= len <= 65025) by (subst len; nia).
  pose (len1 := vsz_fread sz n).
  assert (LEN1 : len <= len1 <= len + 1 /\ 1 <= len1 <= 65025)
    by (unfold len1, vsz_fread; destruct (Z.eqb_spec sz 0), (Z.eqb_spec n 0); cbn [orb]; subst len; nia).
  destruct (land16 (len + 1) ltac:(lia)) as (AL1 & AL2).
  replace (len + 1 + 15) with (len + 16) in AL1, AL2 by lia.
  clear DATA CELLS.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 6 step.
  try rewrite (unsigned_lit n) by lia.
  try rewrite (unsigned_lit sz) by lia.
  try rewrite (unsigned_lit (n * sz)) by nia.
  try rewrite (Z.mod_small (n * sz)) by nia.
  try rewrite (Z.mul_comm n sz).
  try rewrite <- ELEN.
  try rewrite (unsigned_lit (len + 16)) by lia.
  set (al := Z.land (len + 16) 18446744073709551600) in *.
  try rewrite (unsigned_lit al) by lia.
  try rewrite (unsigned_lit (bv_unsigned sp0 + -160)) by lia.
  (* the probe: up to 16 pages below the harness's frame *)
  apply (probe_loop0 15 _ m lo (bv_unsigned sp0 + -160) (bv_unsigned sp0 + -160 - al)); try assumption; try lia.
  intros i' m' Hi' HT' HL' ST' MI' MU' WM'.
  do 3 step. apply evt_done.
  set (A := bv_unsigned sp0 + -160 - al) in *.
  (* the cell and its slack up to the harness's frame, carved from the free stack the probe leaves *)
  destruct (stk_carve psegs m' lo (bv_unsigned sp0 + -160) (Z.to_nat al) ST' ltac:(lia)) as (STL & junk & FR).
  replace (bv_unsigned sp0 + -160 - Z.of_nat (Z.to_nat al)) with A in STL, FR by (subst A; lia).
  pose proof (rw_cells_split_CB psegs m' A [] (Z.to_nat al) junk [] [Z.to_nat len; Z.to_nat (al - len)] FR
                ltac:(cbn [sum_nat]; lia)) as FRS.
  clear FR. cbn [app mk_CB_cells] in FRS.
  lazymatch type of FRS with rw_cells _ ?mm _ (?c2 :: ?c3 :: []) =>
    pose proof (rw_cells_app_elim mm _ [c2] [c3] FRS) as [DST REST]; clear FRS
  end.
  cbn [cells_size csize Nat.add] in DST, REST.
  replace (A + Z.of_nat (Z.to_nat len + 0)) with (A + len) in REST by lia.
  pose proof (rw_cells_CB_len _ _ _ _ DST) as LDST.
  lazymatch type of DST with rw_cells _ ?mm _ [CB _ ?jc] =>
    pose proof (u8arr_of_rw_cells psegs mm A _ _ DST) as UC; set (cel := jc) in *
  end.
  (* the model learns the cell's bytes (whatever the stack held): [vsz_fread sz n] of them (harness patch 01),
     the call's [sz * n] and, for a zero factor, the slack's first *)
  assert (VL : vsz_fread sz n = len1) by reflexivity.
  pose proof (rw_cells_bytes_at _ _ _ _ REST) as RB. cbn [cells_bytes cbytes] in RB. rewrite app_nil_r in RB.
  pose proof (rw_cells_CB_len _ _ _ _ REST) as LREST.
  lazymatch type of RB with bytes_at _ _ _ ?jr =>
    eapply (VLA_OPEN _ _ _ _ _ _ A (map bv_unsigned (firstn (Z.to_nat len1) (cel ++ jr))));
      [ apply vla_none_bytes; [exact (proj1 UC) | rewrite LDST, Z2Nat.id by lia; exact RB]
      | split; [cbv beta iota; unfold zlen; rewrite length_map, length_firstn, length_app, LDST, LREST, VL; lia
               | apply unsigned_bytes_range] | ]
  end.
  clear RB LREST.
  cbv beta.
  (* env at the cell's stack pointer, the harness's frame still env's, and the handle untouched by the probe *)
  pose proof (gzf_local c s m m' file r sp0 tp lo ZRDK ZRIK ENV GZF API MU' WM' ltac:(lia)) as GZF1.
  assert (MU1 : munch ((lo, bv_unsigned (wz (bv_unsigned sp0 + -160))) :: fp_of addr (owned r)) m m')
    by (rewrite unsigned_lit by lia; apply (munch_weaken [(lo, bv_unsigned sp0 + -160)]);
        [intros ? [Hx _]; split; [exact Hx | exact I] | assumption]).
  pose proof (L_push _ _ _ _ _ _ (wz A) _ _ ENV ltac:(rewrite !unsigned_lit by lia; lia) MU1 WM' MI') as ENVA.
  pose proof (proj1 (L_own _ _ _ _ _ _ _ _ ENV MU1 WM' MI')) as ENV1.
  pose proof (L_cframe _ _ _ _ _ (wz A) _ _ A len ENV1 ltac:(rewrite unsigned_lit by lia; lia)
                ltac:(rewrite unsigned_lit by lia; lia) ltac:(rewrite unsigned_lit by lia; lia)) as CLA.
  pose proof (gz_room_mono r (Z.of_nat k * 2 ^ 61 + 2 ^ 32) len
                ltac:(assert (0 <= 2 ^ 61) by (apply Z.pow_nonneg; lia); nia) (proj1 ROOM)) as ROOMS.
  pose proof (GZFREAD r file A sz n ltac:(lia) ltac:(lia) ltac:(nia) API ltac:(rewrite <- ELEN; exact ROOMS))
    as GC.
  rewrite <- ELEN in GC.
  eapply igb.
  { eapply GC.
    - exact ENVA.
    - split; [reflexivity |]. split; [reflexivity |]. split; [reflexivity |].
      split; [split; [exact GZF1 | reflexivity] |]. split; [| exact RDOK].
      split; [lia |]. split; [lia |]. split; [exact CLA |]. exists cel. split; [lia | exact UC].
    - rewrite unsigned_lit by lia. lia.
    - rewrite unsigned_lit by lia. Z.div_mod_to_equations. lia.
    - exact FRM. }
  intros [[r' rr] byts] s' ms' POST.
  destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc'
                    & m'' & E & FRM' & ENV' & FRAME' & KEEP' & ((RES' & RNG' & STEP' & API') & RD' & BYT & (bs' & LBS'
                    & UBS'))).
  subst ms'. cbn [fst snd] in ENV', RES', RNG', STEP', API', RD'.
  pose proof (gzf_after _ _ _ _ _ _ (r', rr) _ _ GZF1 RES' STEP') as GZF'. cbn [fst] in GZF'.
  pose proof (mode_after _ _ _ _ _ _ _ _ GZF1 GZF' STEP' MOK) as MOK'.
  pose proof (hroom_after _ _ _ _ _ _ _ _ _ GZF1 GZF' STEP' ltac:(lia) ROOM) as ROOM'.
  (* the frame since the case's start; env back at the harness's stack pointer once the cell is popped *)
  pose proof (L_fl c s m m' (wz (bv_unsigned sp0 + -160)) [] lo ltac:(rewrite unsigned_lit by lia; exact MU') WM' ltac:(do 3 eexists; split; [eassumption| lia]))
    as FA.
  pose proof (L_ftr _ _ _ _ _ _ _ _ _ FA
                (L_fdrop _ _ _ _ _ _ [(A, A + len)]
                   (L_fmono _ _ _ _ _ (wz (bv_unsigned sp0 + -160)) _ _ _ FRAME'
                      ltac:(rewrite !unsigned_lit by lia; lia) ltac:(intros ? Hxx; exact Hxx))
                   ltac:(exists s0st, m00, [], sp0, tp, lo; split; [exact ENV0 | apply Forall_cons;
                           [cbn [fst snd]; rewrite unsigned_lit by lia; lia | apply Forall_nil]])))
    as FRAMEC.
  apply (frame_carryX _ _ _ _ _ _ _ _ _ FRAME') in REST;
    [| rewrite unsigned_lit by lia; lia | intros x Hx; cbn [outside]; split; [lia | exact I]].
  assert (ENV2 : env c s' m'' (owned r') (wz (bv_unsigned sp0 + -160)) tp lo).
  { eapply L_pop; [exact ENV' | exact ENV | rewrite !unsigned_lit by lia; lia |].
    rewrite !unsigned_lit by lia.
    pose proof (stk_of_rw_cells _ _ _ _ (rw_cells_of_u8arr psegs _ _ _ UBS')) as KS1.
    pose proof (stk_of_rw_cells _ _ _ _ REST) as KS2.
    cbn [cells_size csize Nat.add] in KS1, KS2. rewrite Nat.add_0_r in KS1, KS2.
    replace (A + Z.of_nat (length bs')) with (A + len) in KS1 by lia.
    replace (A + len + Z.of_nat (Z.to_nat (al - len))) with (bv_unsigned sp0 + -160) in KS2 by (subst A; lia).
    apply (stk_merge psegs _ _ (A + len) _ KS1 KS2). lia. }
  (* the cell's end, then the join *)
  replace (ret_pc (wz 94016)) with (wz 94016) by (apply bv_eq; vm_compute; reflexivity).
  cbv beta iota. apply VLA_CLOSE. cbv beta. rewrite GRET. apply implM_ret.
  run_until 94020. apply evt_done.
  eapply (join_gen k c s0st m00 lo sp0 gp tp rsav s m r file dp pre rest s' m'' r' file);
    [exact HW | exact FRAMEC | exact ENV2 | exact GZF' | exact MOK' | exact API' | exact FRM' | exact ROOM'].
Qed.

(** [c19_tail] with the old build's a0 (the VLA's size [len1]) named: on this build a0 is overwritten at once
    (mul a0, a2, a1), so this is [c19_tail] at a0 = [len1]. *)
Lemma c19_body : forall (k : nat) c s0st m00 s m lo sp0 gp tp rsav (r : option G) file dp (pre rest : list Z) sz n
    len1 (ra t0 t1 t2 a3 a4 a5 a6 a7 s3v s4v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  rd_ok rd_eof r s ->
  hworld c s0st m00 lo sp0 tp rsav s m r file dp (pre ++ rest) -> frm0 fc ->
  croom k r -> 0 <= sz < 256 -> 0 <= n < 256 -> len1 = (if (sz =? 0) || (n =? 0) then 1 else sz * n) ->
  implM psegs (gbind gops (h_vla_open hops (VNone (vsz_fread sz n)))
                 (fun _ => gbind gops (gzfread gops gfuel sz n r)
                             (fun x => match x with (f, _, _) =>
                                         gbind gops (h_vla_close hops) (fun _ => gret gops (f, false)) end)))
    s (at_join k c s0st m00 lo sp0 gp tp rsav (dp + zlen pre) rest)
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) (wz len1) (wz sz) (wz n) a3 a4 a5 a6 a7
             (wz (dp + zlen pre)) s3v s4v (wz 26) s11v (wz (zlen rest)) (wz (Z.of_nat k))
             (wz 79) (wz (bv_unsigned sp0 + -144)) (wz 67464) t3 t4 t5 t6)
        F (wz 0x16f10) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN HL1.
  exact (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp pre rest sz n ra t0 t1 t2 (wz len1) a3 a4 a5 a6 a7
           s3v s4v s11v t3 t4 t5 t6 F fc ZRDK ZRIK GZFREAD RDOK HW FRM ROOM HSZ HN).
Qed.

(** Case 19, gzfread(cell, sz, n, file): [sz] and [n] the operand bytes, each 8 when missing; the cell of
    [sz * n] bytes is never initialized. *)
Lemma case19_rd :
  zrd_keep_law psegs addr zrd dblocks -> zri_keep_law psegs addr zri iblocks ->
  gzfread_stmt psegs gops gfuel gzio_pc stack_of addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame
    client rd_eof ->
  case_stmt_rd 19.
Proof.
  intros ZRDK ZRIK GZFREAD.
  intros k c s0st m00 s m lo sp0 gp tp rsav r file dp b d' ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4v t3 t4 t5 t6 F fc
    RDOK HK HB HW FRM ROOM.
  pose proof HW as (_ & _ & _ & _ & _ & _ & _ & DATA & DRNG & _ & DPOS & DLO & DLEN & _).
  change (wz (jt 19)) with (wz 93316).
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct d' as [|e [|f d3]].
  - (* no operand: 8 * 8 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    change (zlen (@nil Z)) with 0.
    run_until 0x16f10. apply evt_done.
    replace (dp + zlen [b] - 0) with (dp + zlen [b]) by lia.
    eapply (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b] [] 8 8); try assumption; lia.
  - (* one operand: e * 8 *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    change (zlen [e]) with 1. change (zlen [b; e]) with 2. change (zlen (@nil Z)) with 0.
    run_until 0x16f10. apply evt_done.
    rewrite (zxb_wz e) by lia.
    replace (dp + 2 - 0) with (dp + zlen [b; e]) by (change (zlen [b; e]) with 2; lia).
    eapply (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e] [] e 8); try assumption; lia.
  - (* two operands: e * f *)
    cbn [dec_op_body byte_or byte_map fst snd run_op_p run_op].
    pose proof (rd_op1 _ _ _ _ _ DATA) as RD1.
    pose proof (u8ro_read psegs _ dp (gz_bytes (b :: e :: f :: d3)) 2 (Z_to_bv 8 f) _ DATA eq_refl ltac:(lia) eq_refl)
      as RD2.
    pose proof (Forall_inv (Forall_inv_tail DRNG)) as ER. cbv beta in ER.
    pose proof (Forall_inv (Forall_inv_tail (Forall_inv_tail DRNG))) as FR. cbv beta in FR.
    assert (ZL : zlen (b :: e :: f :: d3) = zlen d3 + 3) by (rewrite !zlen_cons1; lia).
    assert (ZL0 : 0 <= zlen d3) by (unfold zlen; lia).
    assert (ZL1 : zlen (e :: f :: d3) = zlen d3 + 2) by (rewrite !zlen_cons1; lia).
    run_to_br. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    run_to_br. if_cases K2; zify_cond K2; try (exfalso; rewrite ?unsigned_lit in K2 by lia; lia).
    run_until 0x16f10. apply evt_done.
    rewrite (zxb_wz e), (zxb_wz f) by lia.
    replace (zlen (b :: e :: f :: d3) + -3) with (zlen d3) by lia.
    assert (DP3 : dp + zlen (b :: e :: f :: d3) - zlen d3 = dp + zlen [b; e; f])
      by (rewrite ZL; change (zlen [b; e; f]) with 3; lia).
    rewrite DP3.
    eapply (c19_tail k c s0st m00 s m lo sp0 gp tp rsav r file dp [b; e; f] d3 e f); try assumption; lia.
Qed.

End CaseR.
