(* SPDX-License-Identifier: MIT *)
                                                  

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.Contracts.Command Require Reader.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Bytes ITree Nodes SysStep FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzLib GzClose.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioDecode GzioHarness HarnessPro HarnessDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MHarnessP.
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

(** A case of the dispatch, [cs] concrete: the table's load, the target, and the case's registers. *)
Ltac disp_case K :=
  do 5 step; apply evt_done;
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
Local Notation hworld := (hworld addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation at_join := (at_join addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client).
Local Notation epik := (epik gops hops gfuel).

Hypothesis LAWS : env_laws psegs addr env frame client.
Hypothesis GZS : 0 <= GZ_STACK.
Hypothesis EPI : epi_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client.
Hypothesis CASES : forall cs, 0 <= cs < 26 ->
  case_stmt gops hops gfuel addr GZ_STACK zrd zri d_tin d_tout i_tin i_tout dblocks iblocks env frame client cs.

Lemma igb : forall A B (m : M St A) (f : A -> M St B) s Q1 Q ms,
  implM psegs m s Q1 ms -> (forall a s' ms', Q1 a s' ms' -> implM psegs (f a) s' Q ms') ->
  implM psegs (gbind gops m f) s Q ms.
Proof. intros. rewrite GBIND. eapply implM_bind; eauto. Qed.

Lemma igb_k : forall A B (m : M St A) (f : A -> M St B) s Q ms,
  implM psegs m s (fun a s' ms' => implM psegs (f a) s' Q ms') ms -> implM psegs (gbind gops m f) s Q ms.
Proof. intros. eapply igb; [exact H | intros a s' ms' Ha; exact Ha]. Qed.

Lemma gz_room_mono : forall (f : option G) a b, b <= a -> gz_room f a -> gz_room f b.
Proof. intros f a b Hab H g Hg. specialize (H g Hg). lia. Qed.

Ltac cst := apply Z.leb_le; vm_compute; reflexivity.

(** A branch on literal registers: the arm not taken is refuted by computation. *)
Ltac br_lit :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if _ then _ else _) _ _ _ _) =>
      let K := fresh "K" in if_cases K; try (exfalso; vm_compute in K; discriminate K)
  | _ => idtac
  end.

(** The loop head's dispatch: from 0x16964 to the switch's target [jt (b mod 26)], with s2 past the byte and s7
    the input left without it (a0 and a1 clobbered). *)
Lemma lh_disp : forall A (P : M St A) (s : St) Q (m : mem) (dp b cs : Z) (d' : list Z)
    (ra sp gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v s7v s8v t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  mem_inv psegs m -> bytes_at psegs m dp [Z_to_bv 8 b] -> 0 <= b < 256 -> b mod 26 = cs ->
  0 < dp -> dp + zlen (b :: d') <= 2 ^ 48 ->
  (forall a0' a1' : word,
     implM psegs P s Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v a0' a1' a2 a3 a4 a5 a6 a7 (wz (dp + 1)) (wz dp) s4v (wz 26)
                (wz (zlen (b :: d'))) (wz (zlen d')) s7v (wz 79) s8v (wz 0x10788) t3 t4 t5 t6)
           F (wz (jt cs)) fc None m (seg_rom psegs))) ->
  implM psegs P s Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v (wz dp) s4v (wz 26) (wz (zlen (b :: d'))) s6v s7v (wz 79)
             s8v (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros MI DATA BR Hcs DPOS DLEN K.
  pose proof (u8ro_read psegs _ dp [Z_to_bv 8 b] 0 (Z_to_bv 8 b) _ DATA eq_refl ltac:(lia) eq_refl) as RD0.
  unfold loop_head.
  eapply implM_evt; [| intros ms' HP; exact HP].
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
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m r file dp (b :: d') ->
  frm0 fc -> croom 0 r ->
  implM psegs (run_ops_p gops hops gfuel r (ops_k 0 (b :: d'))) s
    (fun y s' ms' => implM psegs (epik y) s'
       (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo) ms')
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             s2v (wz dp) s4v (wz 26) (wz (zlen (b :: d'))) s6v (wz 0) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  destruct (Command.Reader.plain CASES (seg_rom psegs) m dp b d' DATA DRNG)
    as (Selected & BR & BY).
  eapply (lh_disp _ _ _ _ _ dp b _ d'); [exact MI | exact BY | exact BR | reflexivity | exact DPOS | lia | ].
  intros a0' a1'.
  rewrite ops_k0_cons. cbn [run_ops_p].
  eapply igb; [eapply (Selected 0%nat); [lia | reflexivity | exact HW | exact FRM | exact ROOM] |].
  intros [f' stop] s' ms' J. cbv beta iota.
  destruct J as (file' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5'
                 & s6' & s7' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM' & MSJ).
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
    (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2v s4v s6v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
  hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o) s m r file dp (b :: d') ->
  frm0 fc -> hroom 2 r ->
  implM psegs (run_ops_p gops hops gfuel r (ops_k 1 (b :: d'))) s
    (fun y s' ms' => implM psegs (epik y) s'
       (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo) ms')
    (MS (mkR ra (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 (wz file) a0 a1 a2 a3 a4 a5 a6 a7
             s2v (wz dp) s4v (wz 26) (wz (zlen (b :: d'))) s6v (wz 1) (wz 79) (wz (bv_unsigned sp0 + -144))
             (wz 0x10788) t3 t4 t5 t6)
        F (wz loop_head) fc None m (seg_rom psegs)).
Proof.
  intros until fc. intros HW FRM ROOM.
  pose proof HW as (ENV0 & FACC & ENV & GZF & MOK & API & CELLS & DATA & DRNG & CLI & DPOS & DLO & DLEN & LO & AL
                    & SPB).
  pose proof LAWS as (L_mi & _).
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  destruct (Command.Reader.plain CASES (seg_rom psegs) m dp b d' DATA DRNG)
    as (Selected & BR & BY).
  eapply (lh_disp _ _ _ _ _ dp b _ d'); [exact MI | exact BY | exact BR | reflexivity | exact DPOS | lia | ].
  intros a0' a1'.
  change (ops_k 1 (b :: d')) with (ops_of (b :: d')). rewrite ops_of_cons. cbn [run_ops_p].
  eapply igb; [eapply (Selected 1%nat);
                 [lia | reflexivity | exact HW | exact FRM | exact (croom_of_hroom _ _ ROOM ltac:(lia))] |].
  intros [f' stop] s' ms' J. cbv beta iota.
  destruct J as (file' & ra' & t0' & t1' & t2' & a0'' & a1'' & a2' & a3' & a4' & a5' & a6' & a7' & s2' & s3' & s4' & s5'
                 & s6' & s7' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m' & HW' & FRM' & ROOM' & MSJ).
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

(** gzopen's return (HarnessPro's AFTER): the handle in s1, then the loop's first iteration, or the exit for an
    input with no operation byte. *)
Lemma after_proof : forall (c : Cl) (s0st : St) (m00 : mem) (s : St) (m : mem) (lo : Z)
    (ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o : word)
    (r : option G) (file : Z) (dp : Z) (rest : list Z)
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s1v s4v t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (j1 j2 cb : list byte),
  env c s0st m00 [] sp0 tp lo ->
  frame c s0st s m00 m sp0 [] ->
  env c s m (owned dblocks iblocks r) (wz (bv_unsigned sp0 + -160)) tp lo ->
  gzf psegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks s m file r ->
  frm0 fc ->
  rw_cells psegs m (bv_unsigned sp0 + -144) [C8 (wz 0); CB 16 j1] ->
  rw_cells psegs m (bv_unsigned sp0 + -120) [CB 12 (gz_bytes (GZIO_NAME ++ [0]))] ->
  rw_cells psegs m (bv_unsigned sp0 + -120 + 12) [CB 4 j2] ->
  rw_cells psegs m (bv_unsigned sp0 + -104)
    [C8 s11o; C8 s10o; C8 s9o; C8 s8o; C8 s7o; C8 s6o; C8 s5o; C8 s4o; C8 s3o; C8 s2o; C8 s1o; C8 s0o; C8 ra0] ->
  rw_cells psegs m (bv_unsigned sp0 + -160) [CB 16 cb] ->
  bytes_at psegs m dp (gz_bytes rest) -> Forall (fun x => 0 <= x < 256) rest ->
  client c s (wz (bv_unsigned sp0 + -160)) dp (zlen rest) -> 0 < dp -> dp + zlen rest <= lo -> zlen rest < 2 ^ 31 ->
  lo + GZ_STACK + 131072 <= bv_unsigned sp0 -> bv_unsigned sp0 mod 16 = 0 -> bv_unsigned sp0 <= 2 ^ 47 ->
  open_ok r -> api_ok r ->
  implM psegs (gbind gops (run_ops_p gops hops gfuel r (ops_of rest)) epik)
    s (hpost env frame ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o c s0st m00 lo)
    (MS (mkR (wz 92612) (wz (bv_unsigned sp0 + -160)) gp tp t0 t1 t2 sp0 s1v (wz file)
             a1 a2 a3 a4 a5 a6 a7 (wz (bv_unsigned sp0 + -160)) (wz dp) s4v s5o (wz (zlen rest)) s7o s8o s9o
             (wz (bv_unsigned sp0 + -144)) s11o t3 t4 t5 t6)
        F (wz 92612) fc None m (seg_rom psegs)).
Proof.
  intros until cb. intros ENV0 FACC ENV GZF FRM FR0 RTPL FRJ FR3 CELL DATA DRNG CLI DPOS DLO DLEN LO AL SPB OPEN API.
  pose proof OPEN as [MOK USED].
  (* gzopen's handle: position 0, no seek pending, so both rooms are whole *)
  assert (ROOM : hroom 2 r).
  { assert (E : Z.of_nat 2 * 2 ^ 61 = POS_MAX) by reflexivity.
    split; intros g Hg; specialize (USED g Hg); unfold gz_used in USED; rewrite E; lia. }
  assert (HW : hworld c s0st m00 lo sp0 tp (rsav_of ra0 s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o)
                 s m r file dp rest).
  { unfold hworld, hcells, rsav_of. cbn [map].
    repeat match goal with |- _ /\ _ => split | |- exists _, _ => eexists end; first [eassumption | reflexivity]. }
  eapply implM_evt; [| intros ms' HP; exact HP].
  destruct rest as [|b d'].
  - change (zlen (@nil Z)) with 0.
    do 2 step. br_lit. do 2 step. apply evt_done.
    apply igb_k. cbn [ops_of dec_op run_ops_p]. rewrite GRET. apply implM_ret. apply evt_done. cbv beta.
    eapply (EPI c s0st m00 s m lo ra0 sp0 gp tp s0o s1o s2o s3o s4o s5o s6o s7o s8o s9o s10o s11o r file _ _ false);
      [exact HW | | exact FRM].
    eapply gz_room_mono; [| exact (proj1 ROOM)]. cst.
  - assert (ZL : zlen (b :: d') = zlen d' + 1) by apply zlen_cons.
    assert (ZL0 : 0 <= zlen d') by (unfold zlen; lia).
    do 2 step. if_cases K; zify_cond K; try (exfalso; rewrite ?unsigned_lit in K by lia; lia).
    do 5 step. apply evt_done.
    apply igb_k. change (ops_of (b :: d')) with (ops_k 1 (b :: d')).
    eapply lh1; [exact HW | exact FRM | exact ROOM].
Qed.

End Loop.
