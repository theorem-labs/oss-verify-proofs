(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP ZBridge StoreFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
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

(** The switch's index: [op % 26] by multiply and shift, for every byte. *)
Lemma disp_mod : forall b, 0 <= b < 256 ->
  Z.land (bv_unsigned (wz (bv_swrap 32 (b - bv_unsigned (wz (bv_unsigned (wz (Z.shiftr (bv_unsigned (wz (b * 79))) 11)) * 26))))))
    255 = b mod 26.
Proof.
  intros b Hb.
  assert (Hall : forallb (fun k => Z.land (bv_unsigned (wz (bv_swrap 32 (k - bv_unsigned (wz (bv_unsigned
                                     (wz (Z.shiftr (bv_unsigned (wz (k * 79))) 11)) * 26)))))) 255 =? k mod 26)
                   (map Z.of_nat (seq 0 256)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall.
  assert (Hk : In b (map Z.of_nat (seq 0 256))).
  { apply in_map_iff. exists (Z.to_nat b). split; [lia|]. apply in_seq. lia. }
  apply Z.eqb_eq. exact (Hall b Hk).
Qed.

Lemma cases26 : forall cs, 0 <= cs < 26 ->
  cs = 0 \/ cs = 1 \/ cs = 2 \/ cs = 3 \/ cs = 4 \/ cs = 5 \/ cs = 6 \/ cs = 7 \/ cs = 8 \/ cs = 9 \/ cs = 10 \/
  cs = 11 \/ cs = 12 \/ cs = 13 \/ cs = 14 \/ cs = 15 \/ cs = 16 \/ cs = 17 \/ cs = 18 \/ cs = 19 \/ cs = 20 \/
  cs = 21 \/ cs = 22 \/ cs = 23 \/ cs = 24 \/ cs = 25.
Proof. intros cs H. lia. Qed.

Lemma zlen_cons : forall {A} (x : A) l, zlen (x :: l) = zlen l + 1.
Proof. intros. unfold zlen. cbn [length]. lia. Qed.

(** A case of the dispatch, [cs] concrete: the table's load, the target, the input left without the byte (s9),
    and the case's registers. *)
Ltac disp_case K :=
  do 6 step; apply evt_done;
  lazymatch goal with
  | |- context [zlen (?b :: ?d) + -1] => replace (zlen (b :: d) + -1) with (zlen d) by (rewrite zlen_cons; lia)
  end;
  apply K.

Section Loop.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (M St) ptr DS IS.
Variable hops : h_ops (M St).
Variable gfuel : nat.
Variable addr : ptr -> Z.
Variable GZ_STACK : Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis GBIND : forall A B (m : M St A) (f : A -> M St B), gbind gops m f = mbind m f.
Hypothesis GRET : forall A (a : A), gret gops a = mret a.
Local Notation G := (gzst ptr DS IS).
Local Notation gzf := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation owned := (owned dblocks iblocks).
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation epik := (epik gops hops gfuel).

Hypothesis LAWS : env_laws usegs addr env frame client.
Hypothesis GZS : 0 <= GZ_STACK.
Hypothesis EPI : epi_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client.
(** The epilogue from its parts, with any word at sp0 - 168 (GzUH/UHarnessEpi's [epi]): the exit before the first
    operation. *)
Hypothesis EPI0 : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (f : option G) (file : Z) (stop : bool)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (z0 w0 : word) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned f) (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s m file f -> mode_ok f -> api_ok f -> gz_room f 0 -> frm0 fc ->
  rw_cells usegs m (bv_unsigned sp0 + -176) [C8 z0; C8 w0; C8 (wz (bv_unsigned sp0 + -176)); CB 32 j1] ->
  rw_cells usegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells usegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells usegs m (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells usegs m (bv_unsigned sp0 + -192) [CB 16 cb] ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  implM usegs (epik (f, stop)) s
    (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v
             (wz (if stop then -1 else 0)) s5v s6v s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_exit) fc None m (seg_rom usegs)).
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.
(** The handle survives writes that keep its blocks (the store at sp0 - 168). *)
Hypothesis ZRDK : zrd_keep_law usegs addr zrd dblocks.
Hypothesis ZRIK : zri_keep_law usegs addr zri iblocks.
(** The kit's section variables, for its [gzf_keep]. *)
Variable stack_of : gz_fn -> Z.
Hypothesis STK : forall f, 0 <= stack_of f <= GZ_STACK.
Hypothesis L_fclient : forall c s s' m m' sp X a n,
  frame c s s' m m' sp X -> client c s sp a n -> (forall x, a <= x < a + n -> outside X x) ->
  agree_on m m' a n /\ client c s' sp a n.
Hypothesis L_csub : forall c s sp a n a' n',
  client c s sp a n -> a <= a' -> 0 <= n' -> a' + n' <= a + n -> client c s sp a' n'.
Hypothesis VLA_OPEN : forall B i (k : list Z -> M St B) s Q ms A bs,
  bytes_at usegs (ms_mem ms) A (gz_bytes bs) -> vla_ok i bs -> implM usegs (k bs) s Q ms ->
  implM usegs (gbind gops (h_vla_open hops i) k) s Q ms.
Hypothesis VLA_CLOSE : forall B (k : unit -> M St B) s Q ms,
  implM usegs (k tt) s Q ms -> implM usegs (gbind gops (h_vla_close hops) k) s Q ms.
Let gzf_keep := @UHarnessKit.gzf_keep St ptr DS IS Cl gops hops gfuel addr stack_of GZ_STACK STK
  zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client LAWS L_fclient L_csub
  GBIND GRET VLA_OPEN VLA_CLOSE.

Lemma igb : forall A B (m : M St A) (f : A -> M St B) s Q1 Q ms,
  implM usegs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM usegs (f a) s' Q ms') ->
  implM usegs (gbind gops m f) s Q ms.
Proof. intros. rewrite GBIND. eapply implM_bind; eauto. Qed.

Lemma igb_k : forall A B (m : M St A) (f : A -> M St B) s Q ms,
  implM usegs m s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops m f) s Q ms.
Proof. intros. eapply igb; [exact H | intros a s' ms' Ha; exact Ha]. Qed.

Lemma gz_room_mono : forall (f : option G) a b, b <= a -> gz_room f a -> gz_room f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

Ltac cst := apply Z.leb_le; vm_compute; reflexivity.

(** The loop head's dispatch: from 0x16b7c (UBSan's check of dp + 1) to the switch's target [jt (b mod 26)], with
    s2 past the byte and s9 the input left without it (a0, a1 and a2 clobbered). *)
Lemma lh_disp : forall A (P : M St A) (s : St) Q (m : mem) (dp b cs : Z) (d' : list Z)
    (ra sp gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s8v s9v s10v s11v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  mem_inv usegs m -> bytes_at usegs m dp (gz_bytes (b :: d')) -> 0 <= b < 256 -> b mod 26 = cs ->
  0 < dp -> dp + zlen (b :: d') <= 2 ^ 48 ->
  (forall a0' a1' a2' : word,
     implM usegs P s Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v a0' a1' a2' a3 a4 a5 a6 a7 (wz (dp + 1)) (wz dp) s4v s5v
                (wz (zlen (b :: d'))) (wz TABLE) s8v (wz (zlen d')) s10v s11v t3 t4 t5 t6)
           F (wz (jt cs)) fc None m (seg_rom usegs))) ->
  implM usegs P s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v (wz dp) s4v s5v (wz (zlen (b :: d')))
             (wz TABLE) s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros MI DATA BR Hcs DPOS DLEN K.
  pose proof (u8ro_read usegs _ dp (gz_bytes (b :: d')) 0 (Z_to_bv 8 b) _ DATA eq_refl ltac:(lia) eq_refl) as RD0.
  assert (ZL0 : 0 <= zlen d') by (unfold zlen; lia). pose proof (zlen_cons b d') as ZLc.
  unfold loop_head, TABLE.
  eapply implM_evt; [| intros ms' HP; exact HP].
  do 3 step. if_cases K0; zify_cond K0.
  { exfalso. rewrite ?Z.mod_small in K0 by lia. lia. }
  do 8 step.
  rewrite (zxb_byte b) by lia.
  rewrite (disp_mod b) by lia.
  rewrite Hcs.
  assert (Hc := cases26 cs ltac:(lia)). clear Hcs.
  repeat (destruct Hc as [Hc|Hc]; [subst cs; disp_case K|]).
  subst cs. disp_case K.
Qed.

(** The loop head of the last iteration (s8 = 0): its operation, then the exit. *)
Lemma lh0 : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m r file dp (b :: d') ->
  frm0 fc -> croom 0 r ->
  implM usegs (run_ops_p gops hops gfuel r (ops_k 0 (b :: d'))) s
    (fun y s' ms' => implM usegs (epik y) s'
       (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo) ms')
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             s2v (wz dp) s4v s5v (wz (zlen (b :: d'))) (wz TABLE) (wz 0) s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (Forall_inv DRNG) as BR. cbv beta in BR.
  eapply lh_disp; [exact MI | exact DATA | exact BR | reflexivity | exact DPOS | lia | ].
  intros a0' a1' a2'.
  rewrite ops_k0_cons. cbn [run_ops_p].
  eapply igb; [eapply (CASES (b mod 26) ltac:(lia) 0%nat); [lia | reflexivity | exact HW | exact FRM | exact ROOM] |].
  intros [f' stop] s' ms' J. cbv beta iota.
  destruct J as (file' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4'
                 & s5' & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM'
                 & MSJ).
  cbn [fst snd] in HW', ROOM', MSJ.
  destruct stop; cbv iota in MSJ; subst ms'; cbn [run_ops_p]; rewrite GRET; apply implM_ret; apply evt_done; cbv beta.
  - eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ true);
      [exact HW' | exact (proj1 ROOM') | exact FRM'].
  - eapply implM_evt; [| intros ms'' HP; exact HP].
    unfold loop_join. change (Z.of_nat 0) with 0.
    do 2 step. apply evt_done.
    eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ false);
      [exact HW' | exact (proj1 ROOM') | exact FRM'].
Qed.

(** The loop head of the first iteration (s8 = 1): its operation, then the join, the second iteration's loop head
    or the exit. *)
Lemma lh1 : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file dp b : Z) (d' : list Z)
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s5v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m r file dp (b :: d') ->
  frm0 fc -> hroom 2 r ->
  implM usegs (run_ops_p gops hops gfuel r (ops_k 1 (b :: d'))) s
    (fun y s' ms' => implM usegs (epik y) s'
       (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo) ms')
    (MS (mkR ra (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             s2v (wz dp) s4v s5v (wz (zlen (b :: d'))) (wz TABLE) (wz 1) s9v s10v s11v t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom usegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (Forall_inv DRNG) as BR. cbv beta in BR.
  eapply lh_disp; [exact MI | exact DATA | exact BR | reflexivity | exact DPOS | lia | ].
  intros a0' a1' a2'.
  change (ops_k 1 (b :: d')) with (ops_of (b :: d')). rewrite ops_of_cons. cbn [run_ops_p].
  eapply igb; [eapply (CASES (b mod 26) ltac:(lia) 1%nat);
                 [lia | reflexivity | exact HW | exact FRM | exact (croom_of_hroom _ _ ROOM ltac:(lia))] |].
  intros [f' stop] s' ms' J. cbv beta iota.
  destruct J as (file' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2'' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4'
                 & s5' & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM'
                 & MSJ).
  cbn [fst snd] in HW', ROOM', MSJ.
  assert (ROOM0 : gz_room f' 0) by (eapply gz_room_mono; [| exact (proj1 ROOM')]; cst).
  destruct stop; cbv iota in MSJ; subst ms'.
  - rewrite GRET. apply implM_ret. apply evt_done. cbv beta.
    eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ true);
      [exact HW' | exact ROOM0 | exact FRM'].
  - set (rest' := snd (dec_op_body (b mod 26) d')) in *. clearbody rest'.
    pose proof HW' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & DPOS' & DLO' & DLEN' & _).
    eapply implM_evt; [| intros ms'' HP; exact HP].
    unfold loop_join. change (Z.of_nat 1) with 1.
    destruct rest' as [|b2 d2].
    + change (zlen (@nil Z)) with 0.
      do 2 step. br_lit. do 4 step. br_lit. step. apply evt_done.
      cbn [ops_k dec_op run_ops_p]. rewrite GRET. apply implM_ret. apply evt_done. cbv beta.
      eapply (EPI c s0st m00 s' m' lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o f' file' _ _ false);
        [exact HW' | exact ROOM0 | exact FRM'].
    + assert (ZL : zlen (b2 :: d2) = zlen d2 + 1) by apply zlen_cons.
      assert (ZL0 : 0 <= zlen d2) by (unfold zlen; lia).
      do 2 step. br_lit. do 4 step.
      if_cases K2; zify_cond K2; try (exfalso; rewrite ?unsigned_lit in K2 by lia; lia).
      apply evt_done.
      eapply lh0; [exact HW' | exact FRM' | exact (croom_of_hroom _ _ ROOM' ltac:(lia))].
Qed.

Lemma cells_size_map_C8 : forall l, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize length]; [reflexivity|]. rewrite IH. lia. Qed.

(** The world at the loop's first head, from its parts after gzopen and the store of ~(sp0 - 144) at sp0 - 168:
    env and the frame since the harness's entry go up to sp0 (the frame is stack) and back over the store, the
    handle and the input lie outside the frame (GzUH/UHarnessCaseFr's hw_spill, for this one word). *)
Lemma hw_init : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m m1 : mem) (lo : Z)
    (ra0 sp0 tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file dp : Z) (rest : list Z) (z0 w0 : word) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s m file r -> mode_ok r -> api_ok r ->
  stk usegs m (bv_unsigned sp0 + -192) (bv_unsigned sp0) ->
  bytes_at usegs m dp (gz_bytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  client c s (wz (bv_unsigned sp0 + -192)) dp (zlen rest) -> 0 < dp -> dp + zlen rest <= lo -> zlen rest < 2 ^ 31 ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  munch [(bv_unsigned sp0 + -168, bv_unsigned sp0 + -160)] m m1 -> wmono usegs m m1 -> mem_inv usegs m1 ->
  rw_cells usegs m1 (bv_unsigned sp0 + -176)
    [C8 z0; C8 (wz (Z.lnot (bv_unsigned sp0 + -144))); C8 (wz (bv_unsigned sp0 + -176)); CB 32 j1] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells usegs m1 (bv_unsigned sp0 + -192) [CB 16 cb] ->
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m1 r file dp rest.
Proof.
  intros until cb. intros ENV0 FACC ENV GZF MOK API STF DATA DRNG CLI DPOS DLO DLEN LO AL SPB
    MU WM MI1 FR0' RTPL FRJ FR3 CELL.
  pose proof LAWS as (L_mi & L_stk & L_sep & L_perm & L_own & L_push & L_pop & L_fl & L_frefl & L_ftr & L_fmono
                      & L_above & L_csep & L_cw).
  pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  assert (SPU : bv_unsigned (wz (bv_unsigned sp0 + -192)) = bv_unsigned sp0 + -192) by (apply unsigned_lit; lia).
  assert (ENVT : env c s m (owned r) sp0 tp lo).
  { eapply L_pop; [exact ENV | exact ENV0 | rewrite SPU; lia | rewrite SPU; exact STF]. }
  assert (MU0 : munch [(lo, bv_unsigned sp0)] m m1)
    by (eapply munch_weaken; [| exact MU]; intros x [Hx _]; cbn [fst snd] in *; split; [lia | exact I]).
  assert (ENV1 : env c s m1 (owned r) (wz (bv_unsigned sp0 + -192)) tp lo).
  { eapply L_push; [exact ENVT | rewrite SPU; lia | | exact WM | exact MI1].
    eapply munch_weaken; [| exact MU]; intros x [Hx _]; cbn [fst snd] in *; split; [lia | exact I]. }
  pose proof (L_sep _ _ _ _ _ _ _ ENVT) as SEP.
  assert (GZF1 : gzf s m1 file r).
  { eapply gzf_keep; [exact ZRDK | exact ZRIK | exact GZF | exact API |].
    apply (munch_keeps usegs _ _ _ _ MU WM). apply outside_one_of.
    eapply Forall_impl; [| exact SEP]. intros iv Hiv. cbv beta in Hiv |- *. lia. }
  assert (DATA1 : bytes_at usegs m1 dp (gz_bytes rest)).
  { eapply bytes_at_transport; [exact DATA | exact MU |]. unfold gz_bytes. rewrite length_map.
    cbn [disjoint_from]; split; [unfold zlen in *; lia | exact I]. }
  unfold UHarnessDefs.hworld, hcells, rsav_of.
  split; [exact ENV0|]. split.
  { eapply L_ftr; [exact FACC|]. eapply L_fl; [exact MU0 | exact WM | exists (owned r), tp, lo; split; [exact ENVT | lia]]. }
  split; [exact ENV1|]. split; [exact GZF1|]. split; [exact MOK|]. split; [exact API|].
  split; [split; [exists z0, j1; exact FR0' | split; [exact RTPL | split;
           [exists j2; exact FRJ | split; [exact FR3 | split; [exists cb; exact CELL | reflexivity]]]]]|].
  split; [exact DATA1|].
  repeat split; try lia; assumption.
Qed.

(** gzopen's return: the handle in s1, then the loop's first iteration (after the store at sp0 - 168), or the
    exit for an input with no operation byte. *)
Lemma after_proof : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file : Z) (dp : Z) (rest : list Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s2v s4v s5v s7v s8v s9v s10v s11v t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (w0 : word) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned r) (wz (bv_unsigned sp0 + -192)) tp lo ->
  gzf s m file r ->
  frm0 fc ->
  rw_cells usegs m (bv_unsigned sp0 + -176) [C8 (wz 0); C8 w0; C8 (wz (bv_unsigned sp0 + -176)); CB 32 j1] ->
  rw_cells usegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells usegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells usegs m (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells usegs m (bv_unsigned sp0 + -192) [CB 16 cb] ->
  bytes_at usegs m dp (gz_bytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  client c s (wz (bv_unsigned sp0 + -192)) dp (zlen rest) -> 0 < dp -> dp + zlen rest <= lo -> zlen rest < 2 ^ 31 ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  open_ok r -> api_ok r ->
  implM usegs (gbind gops (run_ops_p gops hops gfuel r (ops_of rest)) epik)
    s (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR (wz 93300) (wz (bv_unsigned sp0 + -192)) gp tp t0 t1 t2 sp0 s1v (wz file)
             a1 a2 a3 a4 a5 a6 a7 s2v (wz dp) s4v s5v (wz (zlen rest)) s7v s8v s9v s10v s11v t3 t4 t5 t6)
        F (wz 93300) fc None m (seg_rom usegs)).
Proof.
  intros until cb. intros ENV0 FACC ENV GZF FRM FR0 RTPL FRJ FR3 CELL DATA DRNG CLI DPOS DLO DLEN LO AL SPB OPEN API.
  pose proof OPEN as [MOK USED].
  pose proof LAWS as (L_mi & L_stk & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI. pose proof (stk_lo_nonneg _ _ _ _ (L_stk _ _ _ _ _ _ _ ENV)) as LO0.
  pose proof (bv_unsigned_in_range 64 sp0) as SPR. unfold bv_modulus in SPR.
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroom 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0.
    do 2 step. br_lit. do 2 step. apply evt_done.
    apply igb_k. cbn [ops_of dec_op run_ops_p]. rewrite GRET. apply implM_ret. apply evt_done. cbv beta.
    eapply (EPI0 c s0st m00 s m lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o r file false);
      try eassumption.
    eapply gz_room_mono; [| exact (proj1 ROOM)]. cst.
  - assert (ZL : zlen (b :: d') = zlen d' + 1) by apply zlen_cons.
    assert (ZL0 : 0 <= zlen d') by (unfold zlen; lia).
    pose proof (munch_refl [(bv_unsigned sp0 + -168, bv_unsigned sp0 + -160)] m) as MU.
    pose proof (wmono_refl usegs m) as WM.
    (* the frame [sp0 - 192, sp0) is stack; it and the input, hidden from the store's bookkeeping *)
    assert (STF : stk usegs m (bv_unsigned sp0 + -192) (bv_unsigned sp0)).
    { pose proof (stk_of_rw_cells _ _ _ _ CELL) as K1. pose proof (stk_of_rw_cells _ _ _ _ FR0) as K2.
      pose proof (stk_of_rw_cells _ _ _ _ RTPL) as K3. pose proof (stk_of_rw_cells _ _ _ _ FRJ) as K4.
      pose proof (stk_of_rw_cells _ _ _ _ FR3) as K5.
      cbn [cells_size csize Nat.add] in K1, K2, K3, K4, K5. nat_lits K1. nat_lits K2. nat_lits K3. nat_lits K4.
      nat_lits K5.
      replace (bv_unsigned sp0 + -192 + 16) with (bv_unsigned sp0 + -176) in K1 by lia.
      replace (bv_unsigned sp0 + -176 + 56) with (bv_unsigned sp0 + -120) in K2 by lia.
      replace (bv_unsigned sp0 + -120 + 12 + 4) with (bv_unsigned sp0 + -104) in K4 by lia.
      replace (bv_unsigned sp0 + -104 + 104) with (bv_unsigned sp0) in K5 by lia.
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -176) _ K1); [| lia].
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -120) _ K2); [| lia].
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -120 + 12) _ K3); [| lia].
      apply (stk_merge usegs _ _ (bv_unsigned sp0 + -104) _ K4 K5). lia. }
    assert (PRE : sf_hide (stk usegs m (bv_unsigned sp0 + -192) (bv_unsigned sp0)
                           /\ bytes_at usegs m dp (gz_bytes (b :: d')))) by (split; assumption).
    clear STF DATA.
    do 2 step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    do 4 step. lstep. step. apply evt_done.
    unfold sf_hide in PRE. destruct PRE as [STF DATA].
    (* the stored word is ~(sp0 - 144) *)
    lazymatch goal with H : rw_cells usegs ?m1 (bv_unsigned sp0 + -176) [_; C8 ?v; _; _] |- _ =>
      assert (EV : v = wz (Z.lnot (bv_unsigned sp0 + -144)))
        by (rewrite (unsigned_lit (bv_unsigned sp0 + -144)) by lia; rewrite zb_lxor_ones by lia;
            apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (Z.of_N 64) with 64;
            unfold Z.lnot;
            rewrite (Z.mod_small (18446744073709551615 - (bv_unsigned sp0 + -144))) by lia;
            apply Z.mod_unique with (-1); lia);
      rewrite EV in H
    end.
    lazymatch goal with H : rw_cells usegs ?m1 (bv_unsigned sp0 + -176) _ |- _ =>
      assert (HW : hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)
                     s m1 r file dp (b :: d'))
        by (eapply hw_init; try eassumption)
    end.
    apply igb_k. change (ops_of (b :: d')) with (ops_k 1 (b :: d')).
    eapply lh1; [exact HW | exact FRM | exact ROOM].
Qed.

End Loop.
