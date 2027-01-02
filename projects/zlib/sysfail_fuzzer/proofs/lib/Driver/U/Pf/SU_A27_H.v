(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model U_u8 U_u32 H_u16 H_fill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A27_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma mf_sd_h27U : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma mf_plus0_27U : forall k (d d1 d2 : DS), mf k d d1 -> mf 0 d1 d2 -> 0 <= k -> mf k d d2.
Proof. intros k d d1 d2 M1 M2 K0. replace k with (k + 0) by lia. eapply mf_trans; [exact M1| exact M2| exact K0| lia]. Qed.
Lemma upd_pr_upd27U : forall (d : DS) p1 r1 p2 r2, PA_model.upd_pr (PA_model.upd_pr d p1 r1) p2 r2 = PA_model.upd_pr d p2 r2.
Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_pc27U : forall (d : DS) p r, d_pc (PA_model.upd_pr d p r) = p.   Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_rng27U : forall (d : DS) p r, d_rng (PA_model.upd_pr d p r) = r. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_fe27U : forall (d : DS) p r, d_fe (PA_model.upd_pr d p r) = d_fe d. Proof. intros; destruct d; reflexivity. Qed.
Lemma upd_pr_steps27U : forall (d : DS) p r, d_steps (PA_model.upd_pr d p r) = d_steps d. Proof. intros; destruct d; reflexivity. Qed.
Lemma prstep_trans27U : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p1 & r1 & -> & B1 & R1) (p2 & r2 & -> & B2 & R2). rewrite upd_pr_upd27U.
  rewrite upd_pr_pc27U, upd_pr_fe27U in B2. rewrite upd_pr_rng27U in R2.
  exists p2, r2. split; [reflexivity|]. split; [lia| tauto].
Qed.
Lemma prstep_steps27U : forall d1 d2, PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _ & _). apply upd_pr_steps27U. Qed.
Lemma set_pc2_27U : forall v a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros v a b. destruct v; reflexivity. Qed.

 
Lemma u16_sim27U : forall (hp : option DslZlibS.zobj -> Z -> Prop) PAY CFG (d : DS) c,
  vm_rel hp PAY CFG d c -> vm_wf d ->
  fst (A26D.u16D d) = H_u16.u16_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (A26D.u16D d)) (set_pc c (H_u16.u16_pc c (to_bytes (d_prog d))))
  /\ vm_wf (snd (A26D.u16D d)) /\ PA_model.dkeep d (snd (A26D.u16D d)) /\ PA_model.prstep d (snd (A26D.u16D d)).
Proof.
  intros hp PAY CFG d c R WF.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as (U1 & R1 & W1 & K1).
  pose proof (PA_model.u8D_prstep d) as S1.
  unfold A26D.u16D. destruct (A26D.u8D d) as [a d1] eqn:E1. cbn [fst snd] in U1, R1, W1, K1, S1.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as (U2 & R2 & W2 & K2).
  pose proof (PA_model.u8D_prstep d1) as S2.
  destruct (A26D.u8D d1) as [b d2] eqn:E2. cbn [fst snd] in U2, R2, W2, K2, S2 |- *.
  pose proof K1 as (P1 & _). rewrite P1 in U2.
  set (P := to_bytes (d_prog d)) in *.
  assert (OB : forall (c0 : vmc), U_u32.obyte (mv_frame_end c0) P (mv_pc c0) = (U_u8.u8_val c0 P, U_u8.u8_pc c0)).
  { intros c0. rewrite (U_u32.u8_val_obyte c0 P), (U_u32.u8_pc_obyte c0 P).
    destruct (U_u32.obyte _ _ _); reflexivity. }
  assert (FE : forall (c0 : vmc) p, mv_frame_end (set_pc c0 p) = mv_frame_end c0) by (intros [] p; reflexivity).
  assert (PC : forall (c0 : vmc) p, mv_pc (set_pc c0 p) = p) by (intros [] p; reflexivity).
  pose proof (OB c) as O1. rewrite <- U1 in O1.
  pose proof (OB (set_pc c (U_u8.u8_pc c))) as O2. rewrite <- U2, FE, PC in O2.
  rewrite set_pc2_27U in R2.
  unfold H_u16.u16_val, H_u16.u16_pc, H_u16.u16_fun.
  rewrite O1. cbn beta iota. rewrite O2. cbn [fst snd].
  split; [reflexivity|]. split; [exact R2|]. split; [exact W2|]. split.
  - eapply PA_model.dkeep_trans; [exact K1| exact K2].
  - eapply prstep_trans27U; [exact S1| exact S2].
Qed.

 
 
 
 
Lemma choice_u8_27U : forall (n : N) (d : DS), n <> 0%N ->
  A26D.choiceD n d = ((Z.to_N (fst (A26D.u8D d)) mod n)%N, snd (A26D.u8D d)).
Proof.
  intros n d NZ. unfold A26D.choiceD. destruct (A26D.u8D d) as [b d1]. cbn [fst snd].
  destruct (n =? 0)%N eqn:E; [apply N.eqb_eq in E; contradiction| reflexivity].
Qed.

Lemma mode_eq27U : forall b, 0 <= b -> Z.of_N ((Z.to_N b mod 3)%N) = b mod 3.
Proof. intros b B. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

Lemma mask_eq27U : forall b, 0 <= b -> 1 + Z.of_N ((Z.to_N b mod 255)%N) = b mod 255 + 1.
Proof. intros b B. rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 255) with 255. lia. Qed.

Lemma mode_eqb27U : forall b k, 0 <= b -> ((Z.to_N b mod 3 =? k)%N) = (b mod 3 =? Z.of_N k).
Proof.
  intros b k B. rewrite <- (mode_eq27U b B). destruct (N.eqb_spec (Z.to_N b mod 3) k) as [E|E].
  - subst k. symmetry. apply Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. lia.
Qed.

Lemma kind_eq27U : forall kf : bool, (if kf then K_ZBUF else K_RAW) = Z.b2z kf + 1.
Proof. intros [|]; reflexivity. Qed.

Lemma newn_eq27U : forall b off sn, 0 <= b ->
  (if (Z.to_N b mod 3 =? 1)%N then (if off =? 0 then 1 else off) else sn) = su27_newn (b mod 3) off sn.
Proof. intros b off sn B. unfold su27_newn. rewrite (mode_eqb27U b 1 B). reflexivity. Qed.

Lemma newn_range27U : forall mode off sn, 0 <= off < sn -> 1 <= su27_newn mode off sn <= sn.
Proof. intros mode off sn R. unfold su27_newn. destruct (mode =? 1); [destruct (off =? 0) eqn:E; [| apply Z.eqb_neq in E]|]; lia. Qed.

 
Lemma lenc_eq27U : forall l16m off sn,
  (if sn - off <? 1 + l16m then sn - off else 1 + l16m) = su27_lenc l16m off sn.
Proof.
  intros l16m off sn. unfold su27_lenc.
  destruct (Z.ltb_spec (sn - off) (1 + l16m)); destruct (Z.ltb_spec l16m (sn - off)); lia.
Qed.

Lemma lenc_range27U : forall l16m off sn, 0 <= off < sn -> 0 <= l16m -> 1 <= su27_lenc l16m off sn <= sn - off.
Proof. intros l16m off sn R L. unfold su27_lenc. destruct (Z.ltb_spec l16m (sn - off)); lia. Qed.

 
 
 
 
Definition mut_line27U (kf : bool) (mode : N) (sn off lenr mask : Z) : list Z :=
  s"mutate kind=" ++ (if kf then s"zbuf" else s"raw") ++ s" mode=" ++ udecN mode
    ++ s" src=" ++ udecZ sn ++ s" off=" ++ udecZ off ++ s" len=" ++ udecZ (if (mode =? 2)%N then lenr else 0)
    ++ s" mask=" ++ DslZlib.hex2 mask ++ DslZlib.nl.

Definition mut_args27U (kf : bool) (mode sn off lenS mask : Z) : list parg :=
  [PA_s (if kf then s"zbuf" else s"raw"); PA_u mode; PA_lu sn; PA_lu off; PA_lu (su27_m5 mode lenS); PA_u mask].

Lemma hexdigits_aux_length27U : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [lia|]. destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn. lia. Qed.
Lemma bytes_ok_hexdigits_aux27U : forall f v acc, bytes_ok acc -> bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma hex2_length27U : forall v, (2 <= length (DslZlib.hex2 v) <= 22)%nat.
Proof.
  intros v. unfold DslZlib.hex2, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length27U 20 v []) as L. cbn [length Nat.add] in L. lia.
Qed.
Lemma bytes_ok_hex2_27U : forall v, bytes_ok (DslZlib.hex2 v).
Proof.
  intros v. unfold DslZlib.hex2, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux27U; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. lia.
Qed.

Lemma mut_renders27U : forall (kf : bool) (mode sn off lenS mask : Z),
  0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
  renders ZF_mutate_kind (mut_args27U kf mode sn off lenS mask) (mut_line27U kf (Z.to_N mode) sn off lenS mask).
Proof.
  intros kf mode sn off lenS mask M SN OF LS MK.
  assert (M012 : mode = 0 \/ mode = 1 \/ mode = 2) by lia.
  unfold mut_args27U, mut_line27U, su27_m5, udecN, DslZlib.nl.
  destruct M012 as [ -> | [ -> | -> ] ]; cbn [Z.to_N Z.of_N N.eqb Z.eqb Pos.eqb].
  all: apply zline_mutate; [destruct kf; unfold zlength; cbn [Datatypes.length DslBytes.s]; lia| lia| lia| lia| lia| lia].
Qed.

Lemma mut_fp_calls27U : forall (kf : bool) (mode sn off lenS mask : Z),
  fp_calls (Datatypes.length ZF_mutate_kind) ZF_mutate_kind (mut_args27U kf mode sn off lenS mask) = [].
Proof. intros. vm_compute. reflexivity. Qed.

Lemma mut_line_len27U : forall kf mode sn off lenr mask, 1 <= zlength (mut_line27U kf mode sn off lenr mask) <= 239.
Proof.
  intros kf mode sn off lenr mask. unfold mut_line27U, zlength, DslZlib.nl. cbv delta [DslBytes.byte].
  pose proof (hex2_length27U mask) as L0. cbv delta [DslBytes.byte] in L0. generalize dependent (DslZlib.hex2 mask). intros.
  unfold udecN.
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (PA_model.udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  end.
  destruct kf; repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; lia.
Qed.

Lemma mut_line_bytes27U : forall kf mode sn off lenr mask, Forall (fun ch => 0 <= ch < 256) (mut_line27U kf mode sn off lenr mask).
Proof.
  intros kf mode sn off lenr mask. unfold mut_line27U, DslZlib.nl, udecN.
  repeat first [apply bytes_ok_hex2_27U| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]| (destruct kf; apply bytes_ok_s)].
Qed.

 
Lemma m5_eq27U : forall b lenr, 0 <= b ->
  (if (Z.to_N (b mod 3) =? 2)%N then lenr else 0) = su27_m5 (b mod 3) lenr.
Proof.
  intros b lenr B. unfold su27_m5. pose proof (Z.mod_pos_bound b 3 ltac:(lia)) as R.
  destruct (Z.eqb_spec (b mod 3) 2) as [E|E].
  - rewrite E. reflexivity.
  - destruct (N.eqb_spec (Z.to_N (b mod 3)) 2); [lia| reflexivity].
Qed.

 
 
 
 
Lemma dup_eq27U : forall (newn : Z) (src : list Z), Forall (fun b => 0 <= b < 256) src ->
  map byte_of (zfirstn newn src) ++ repeatN 0%N 0 = firstn (Z.to_nat newn) src.
Proof.
  intros newn src FB. rewrite repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r.
  unfold zfirstn. apply map_byte_of_id. apply bytes_ok_firstn. exact FB.
Qed.

Lemma dup_len27U : forall (newn : Z) (src : list Z), 0 <= newn <= zlength src ->
  lengthN (zfirstn newn src) = Z.to_N newn.
Proof. intros newn src R. rewrite lengthN_length. unfold zfirstn, zlength in *. rewrite length_firstn. lia. Qed.

Lemma firstn_len27U : forall (newn : Z) (src : list Z), 0 <= newn <= zlength src -> length (firstn (Z.to_nat newn) src) = Z.to_nat newn.
Proof. intros newn src R. unfold zlength in R. rewrite length_firstn. lia. Qed.


 
Lemma upd_map27U : forall {A B} (f : A -> B) (l : list A) i x, upd (map f l) i (f x) = map f (upd l i x).
Proof. intros A B f l. induction l as [|a l IH]; intros [|i] x; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma upd_set_nth27U : forall {A} (l : list A) i x, upd l i x = set_nth i l x.
Proof. intros A l. induction l as [|a l IH]; intros [|i] x; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma nth_to_bytes27U : forall (l : list Z) i, Forall (fun b => 0 <= b < 256) l -> (i < length l)%nat ->
  bv_unsigned (nth i (to_bytes l) (Z_to_bv 8 0)) = nth i l 0.
Proof.
  intros l i FB L. unfold to_bytes.
  rewrite (map_nth (Z_to_bv 8) l 0 i). rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256.
  apply Z.mod_small. rewrite Forall_forall in FB. apply FB. apply nth_In. exact L.
Qed.

Lemma flip_bytes27U : forall (copy : list Z) (off mask : Z), Forall (fun b => 0 <= b < 256) copy -> 0 <= off < zlength copy ->
  to_bytes (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask))
  = upd (to_bytes copy) (Z.to_nat off) (Z_to_bv 8 (Z.lxor (bv_unsigned (nth (Z.to_nat off) (to_bytes copy) (Z_to_bv 8 0))) mask)).
Proof.
  intros copy off mask FB OR. unfold zlength in OR.
  rewrite nth_to_bytes27U by (exact FB || lia).
  rewrite set_nthN_set_nth, nthN_nth. rewrite !Z_N_nat.
  unfold to_bytes. rewrite upd_map27U, upd_set_nth27U. reflexivity.
Qed.

 
Lemma fill_bytes27U : forall (copy fb : list Z) (off len : Z), 0 <= off -> 0 <= len -> off + len <= zlength copy ->
  to_bytes (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len)) copy)
  = firstn (Z.to_nat off) (to_bytes copy) ++ map (Z_to_bv 8) fb ++ skipn (Z.to_nat (off + len)) (to_bytes copy).
Proof.
  intros copy fb off len O L R. unfold to_bytes. rewrite !map_app, firstn_map, skipn_map. reflexivity.
Qed.

Lemma fill_len27U : forall (copy fb : list Z) (off len : Z), 0 <= off -> 0 <= len -> off + len <= zlength copy ->
  length fb = Z.to_nat len -> length (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len)) copy) = length copy.
Proof.
  intros copy fb off len O L R LF. unfold zlength in R. rewrite !length_app, length_firstn, length_skipn, LF. lia.
Qed.

Lemma fill_ok27U : forall (copy fb : list Z) (off len : Z), Forall (fun b => 0 <= b < 256) copy -> Forall (fun b => 0 <= b < 256) fb ->
  Forall (fun b => 0 <= b < 256) (firstn (Z.to_nat off) copy ++ fb ++ skipn (Z.to_nat (off + len)) copy).
Proof.
  intros copy fb off len FC FF. apply Forall_app. split; [apply bytes_ok_firstn; exact FC|].
  apply Forall_app. split; [exact FF|]. rewrite Forall_forall in FC |- *. intros x Hx. apply FC. rewrite <- (firstn_skipn (Z.to_nat (off + len)) copy). apply in_or_app. right. exact Hx.
Qed.

Lemma Forall_set_nth27U : forall {A} (P : A -> Prop) (l : list A) i x, Forall P l -> P x -> Forall P (set_nth i l x).
Proof.
  intros A P l. induction l as [|a l IH]; intros [|i] x FA Px; cbn; try exact FA.
  - inversion FA; subst. constructor; assumption.
  - inversion FA; subst. constructor; [assumption| apply IH; assumption].
Qed.

Lemma flip_ok27U : forall (copy : list Z) (off mask : Z), Forall (fun b => 0 <= b < 256) copy -> 0 <= mask < 256 ->
  Forall (fun b => 0 <= b < 256) (set_nthN (Z.to_N off) copy (Z.lxor (nthN (Z.to_N off) copy 0) mask)).
Proof.
  intros copy off mask FC MR. rewrite set_nthN_set_nth. apply Forall_set_nth27U; [exact FC|].
  rewrite nthN_nth. assert (B : 0 <= nth (N.to_nat (Z.to_N off)) copy 0 < 256).
  { destruct (Nat.lt_ge_cases (N.to_nat (Z.to_N off)) (length copy)) as [L|L].
    - rewrite Forall_forall in FC. apply FC. apply nth_In. exact L.
    - rewrite nth_overflow by exact L. lia. }
  set (a := nth (N.to_nat (Z.to_N off)) copy 0) in *.
  assert (NN : 0 <= Z.lxor a mask) by (apply Z.lxor_nonneg; split; intros; lia).
  split; [exact NN|].
  destruct (Z.eq_dec (Z.lxor a mask) 0) as [E|E]; [lia|].
  change 256 with (2^8).
  apply (proj2 (Z.log2_lt_pow2 (Z.lxor a mask) 8 ltac:(lia))).
  eapply Z.le_lt_trans; [apply Z.log2_lxor; lia|]. apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [E0|NZ]; [rewrite E0; cbn; lia| apply (proj1 (Z.log2_lt_pow2 a 8 ltac:(lia))); lia].
  - destruct (Z.eq_dec mask 0) as [E0|NZ]; [rewrite E0; cbn; lia| apply (proj1 (Z.log2_lt_pow2 mask 8 ltac:(lia))); lia].
Qed.

 
 
 
Lemma rw_cells_nil27U : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.
Lemma cs_mapC8_27U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma cb8_word27U : forall m A (bs : list byte), rw_cells psegsUS m A [CB 8 bs] -> exists z, rw_cells psegsUS m A [C8 (Z_to_bv 64 z)].
Proof.
  intros m A bs H.
  assert (R : rw_cells psegsUS m A ([] ++ CB (8 * 1) bs :: [])) by exact H.
  apply rw_cells_cb_wordsSU in R. cbn [app] in R.
  pose proof (zjunks_length 1 bs) as LZ.
  destruct (zjunks 1 bs) as [|z0 [|z1 l]]; cbn in LZ; try lia.
  exists z0. exact R.
Qed.

 
Lemma loc_split27U : forall m A (loc : list byte), rw_cells psegsUS m A [CB 248 loc] ->
  exists (a c f : list byte) (w72 w128 : word),
    rw_cells psegsUS m A [CB 72 a] /\ rw_cells psegsUS m (A + 72) [C8 w72] /\ rw_cells psegsUS m (A + 80) [CB 48 c]
    /\ rw_cells psegsUS m (A + 128) [C8 w128] /\ rw_cells psegsUS m (A + 136) [CB 112 f].
Proof.
  intros m A loc H.
  assert (L : length loc = 248%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsUS m A [CB 72 (firstn 72 loc); CB 8 (firstn 8 (skipn 72 loc)); CB 48 (firstn 48 (skipn 80 loc));
                                     CB 8 (firstn 8 (skipn 128 loc)); CB 112 (skipn 136 loc)]).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      replace (skipn 136 loc) with (skipn 8 (skipn 128 loc)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn.
      replace (skipn 128 loc) with (skipn 48 (skipn 80 loc)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn.
      replace (skipn 80 loc) with (skipn 8 (skipn 72 loc)) by (rewrite skipn_skipn; reflexivity).
      rewrite firstn_skipn. rewrite firstn_skipn. reflexivity. }
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in R. destruct R as [R1 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in R. destruct R as [R2 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in R. destruct R as [R3 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegsUS _ _ [_] _)) in R. destruct R as [R4 R5]. cbn [cells_size csize Nat.add] in R5.
  destruct (cb8_word27U _ _ _ R2) as [z72 W72]. destruct (cb8_word27U _ _ _ R4) as [z128 W128].
  exists (firstn 72 loc), (firstn 48 (skipn 80 loc)), (skipn 136 loc), (Z_to_bv 64 z72), (Z_to_bv 64 z128).
  replace (A + 72) with (A + Z.of_nat 72) by lia. replace (A + 80) with (A + Z.of_nat 72 + Z.of_nat 8) by lia.
  replace (A + 128) with (A + Z.of_nat 72 + Z.of_nat 8 + Z.of_nat 48) by lia.
  replace (A + 136) with (A + Z.of_nat 72 + Z.of_nat 8 + Z.of_nat 48 + Z.of_nat 8) by lia.
  split; [exact R1|]. split; [exact W72|]. split; [exact R3|]. split; [exact W128| exact R5].
Qed.

Lemma loc_merge27U : forall m A (a c f : list byte) (w72 w128 : word),
  rw_cells psegsUS m A [CB 72 a] -> rw_cells psegsUS m (A + 72) [C8 w72] -> rw_cells psegsUS m (A + 80) [CB 48 c] ->
  rw_cells psegsUS m (A + 128) [C8 w128] -> rw_cells psegsUS m (A + 136) [CB 112 f] ->
  exists loc, rw_cells psegsUS m A [CB 248 loc].
Proof.
  intros m A a c f w72 w128 R1 R2 R3 R4 R5.
  assert (La : length a = 72%nat) by (destruct R1 as [[W _] _]; cbn in W; tauto).
  assert (Lc : length c = 48%nat) by (destruct R3 as [[W _] _]; cbn in W; tauto).
  assert (Lf : length f = 112%nat) by (destruct R5 as [[W _] _]; cbn in W; tauto).
  assert (H : rw_cells psegsUS m A ([CB 72 a] ++ [C8 w72] ++ [CB 48 c] ++ [C8 w128] ++ [CB 112 f])).
  { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact R1|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [replace (A + Z.of_nat 72) with (A + 72) by lia; exact R2|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [replace (A + Z.of_nat 72 + Z.of_nat 8) with (A + 80) by lia; exact R3|]. cbn [cells_size csize Nat.add].
    apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [replace (A + Z.of_nat 72 + Z.of_nat 8 + Z.of_nat 48) with (A + 128) by lia; exact R4|].
    cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 72 + Z.of_nat 8 + Z.of_nat 48 + Z.of_nat 8) with (A + 136) by lia. exact R5. }
  exists (a ++ le8 w72 ++ c ++ le8 w128 ++ f). eapply rw_cells_recast; [exact H| | | reflexivity].
  - cbn [cells_wf cell_wf]. rewrite !length_app, !length_le8, La, Lc, Lf. split; [reflexivity| exact I].
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
Qed.

 
Lemma mut_args_static27U : forall (kf : bool) (mode sn off lenS mask : Z),
  0 <= mode < 3 -> 0 < sn < 2^64 -> 0 <= off < sn -> 0 <= lenS < 2^64 -> 1 <= mask <= 255 ->
  Pf_iface.args_static
    ([Z_to_bv 64 (su27_kstr (Z.b2z kf)); Z_to_bv 64 mode; Z_to_bv 64 sn; Z_to_bv 64 off; Z_to_bv 64 (su27_m5 mode lenS);
      Z_to_bv 64 mask] ++ [])
    (mut_args27U kf mode sn off lenS mask).
Proof.
  intros kf mode sn off lenS mask M SN OF LS MK.
  unfold mut_args27U, su27_m5. cbn [app Pf_iface.args_static Pf_iface.arg_static].
  split; [destruct kf; vm_compute; reflexivity|].
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  destruct (mode =? 2).
  all: split; [split; [lia| rewrite (Z.mod_small mode) by lia; apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| apply Z.mod_small; lia]|].
  all: split; [split; [lia| rewrite (Z.mod_small mask) by lia; apply Z.mod_small; lia]| exact I].
Qed.

 
Lemma mut_line_lenr27U : forall kf mode sn off lenr lenS mask, 0 <= mode -> (mode = 2 -> lenr = lenS) ->
  mut_line27U kf (Z.to_N mode) sn off lenr mask = mut_line27U kf (Z.to_N mode) sn off lenS mask.
Proof.
  intros kf mode sn off lenr lenS mask M0 E. unfold mut_line27U.
  destruct (Z.eq_dec mode 2) as [->|NE]; [rewrite (E eq_refl); reflexivity|].
  replace (Z.to_N mode =? 2)%N with false by (symmetry; apply N.eqb_neq; lia). reflexivity.
Qed.

 
Lemma modeN_eq27U : forall b, 0 <= b -> (Z.to_N b mod 3)%N = Z.to_N (b mod 3).
Proof. intros b B. apply N2Z.inj. rewrite N2Z.inj_mod, !Z2N.id; [reflexivity| | lia]. pose proof (Z.mod_pos_bound b 3); lia. Qed.

Lemma ifb_true27U : forall {A} (a b : A), (if true then a else b) = a. Proof. reflexivity. Qed.
Lemma ifb_false27U : forall {A} (a b : A), (if false then a else b) = b. Proof. reflexivity. Qed.

 
Lemma cb3_split27U : forall m A (n a b : nat) (bs : list byte), rw_cells psegsUS m A [CB n bs] -> (a + b <= n)%nat ->
  rw_cells psegsUS m A [CB a (firstn a bs)] /\ rw_cells psegsUS m (A + Z.of_nat a) [CB b (firstn b (skipn a bs))]
  /\ rw_cells psegsUS m (A + Z.of_nat a + Z.of_nat b) [CB (n - a - b) (skipn (a + b) bs)].
Proof.
  intros m A n a b bs H L.
  assert (Lb : length bs = n) by (destruct H as [[W _] _]; cbn in W; tauto).
  assert (R : rw_cells psegsUS m A ([CB a (firstn a bs)] ++ [CB b (firstn b (skipn a bs))] ++ [CB (n - a - b) (skipn (a + b) bs)])).
  { eapply rw_cells_recast; [exact H| | |].
    - cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      replace (skipn (a + b) bs) with (skipn b (skipn a bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite firstn_skipn, firstn_skipn. reflexivity.
    - cbn [cells_size csize app]. lia. }
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in R. destruct R as [R1 R]. cbn [cells_size csize Nat.add] in R.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in R. destruct R as [R2 R3]. cbn [cells_size csize Nat.add] in R3.
  rewrite ?Nat.add_0_r in R2. rewrite ?Nat.add_0_r in R3. split; [exact R1|]. split; [exact R2| exact R3].
Qed.

Lemma rw_cells_CB_bytes27U : forall m A n (bs : list byte), rw_cells psegsUS m A [CB n bs] -> bytes_at psegsUS m A bs.
Proof.
  intros m A n bs H. pose proof (rw_cells_bytes_at _ _ _ _ H) as X. cbn [cells_bytes cbytes] in X. rewrite app_nil_r in X. exact X.
Qed.
