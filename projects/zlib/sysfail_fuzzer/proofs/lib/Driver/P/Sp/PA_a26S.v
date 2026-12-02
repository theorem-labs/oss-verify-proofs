(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface ZChecksum ZApiMisc DeflateState InflateState.
Import -(notations) ZIface ZChecksum ZApiMisc DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib CkZAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs Printf_zlines26.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import P_fr_lib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_aflag P_u16_u64 PA_fr_lib PA_lib PA_minv PA_model PA_mut.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PA_stageS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
Implicit Types (d : DS).

Lemma vnote_d_pcfe : forall fold l d, d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_out_bytes (vnote_d fold l d) = d_out_bytes d + zlength l.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

 
 
 
Section Path.
  Variable d0 : DS.
  Definition st26 : list Z * DS := stageDf 8192%N 1 d0.
  Definition inb26 : list Z := fst st26.
  Definition d26a : DS := snd st26.
  Definition bd26 : N * DS := boundedD (lengthN inb26) d26a.
  Definition d26b : DS := snd bd26.
  Lemma path26_b : prstep d0 d26b.
  Proof. unfold d26b, bd26, d26a, st26. eapply prstep_trans; [apply stageDf_prstep| apply boundedD_prstep]. Qed.

  

  Lemma path26_mf_lines : forall (l1 l2 l3 : list Z), zlength l1 <= 239 -> zlength l2 <= 239 -> zlength l3 <= 239 -> d_pc d0 <= d_fe d0 ->
    mf 3 d0 (vnote_d true l3 (vnote_d true l2 (vnote_d true l1 d26b))).
  Proof.
    intros l1 l2 l3 L1 L2 L3 LE.
    pose proof path26_b as PB. pose proof (prstep_mf _ _ PB LE) as M0.
    destruct PB as (p & r & EB & B & R).
    assert (LEb : d_pc d26b <= d_fe d26b) by (rewrite EB, upd_pr_pc, upd_pr_fe; lia).
    pose proof (vnote_d_mf true l1 d26b L1 LEb) as M1. pose proof (vnote_d_pcfe true l1 d26b) as (P1 & F1 & _).
    assert (LEc : d_pc (vnote_d true l1 d26b) <= d_fe (vnote_d true l1 d26b)) by (rewrite P1, F1; exact LEb).
    pose proof (vnote_d_mf true l2 _ L2 LEc) as M2. pose proof (vnote_d_pcfe true l2 (vnote_d true l1 d26b)) as (P2 & F2 & _).
    assert (LEd : d_pc (vnote_d true l2 (vnote_d true l1 d26b)) <= d_fe (vnote_d true l2 (vnote_d true l1 d26b))) by (rewrite P2, F2; exact LEc).
    pose proof (vnote_d_mf true l3 _ L3 LEd) as M3.
    replace 3 with (((0 + 1) + 1) + 1) by reflexivity.
    eapply mf_trans; [| exact M3| lia| lia]. eapply mf_trans; [| exact M2| lia| lia]. eapply mf_trans; [exact M0| exact M1| lia| lia].
  Qed.
  Lemma path26_arm_frame_lines : forall (l1 l2 l3 : list Z), zlength l1 <= 239 -> zlength l2 <= 239 -> zlength l3 <= 239 -> d_pc d0 <= d_fe d0 ->
    arm_frame d0 (vnote_d true l3 (vnote_d true l2 (vnote_d true l1 d26b))).
  Proof. intros l1 l2 l3 L1 L2 L3 LE. eapply mf_arm_frame; [apply path26_mf_lines; assumption| cbv; discriminate]. Qed.
  Lemma path26_dinv_lines : forall (l1 l2 l3 : list Z), zlength l1 <= 239 -> zlength l2 <= 239 -> zlength l3 <= 239 ->
    dinv d0 -> arm_room d0 -> dinv (vnote_d true l3 (vnote_d true l2 (vnote_d true l1 d26b))).
  Proof.
    intros l1 l2 l3 L1 L2 L3 DI (LE & _ & OB). unfold ARM_OUT_MAX, ARM_NOTES_MAX in OB.
    pose proof path26_b as PB. pose proof (prstep_dinv _ _ PB LE DI) as D0. pose proof (prstep_mf _ _ PB LE) as M0.
    assert (OB0 : d_out_bytes d26b = d_out_bytes d0) by (destruct M0; lia).
    pose proof (vnote_d_pcfe true l1 d26b) as (_ & _ & O1). pose proof (vnote_d_pcfe true l2 (vnote_d true l1 d26b)) as (_ & _ & O2).
    assert (Z1 : 0 <= zlength l1) by (unfold zlength; lia). assert (Z2 : 0 <= zlength l2) by (unfold zlength; lia).
    apply vnote_d_dinv; [exact L3| rewrite O2, O1, OB0; lia|].
    apply vnote_d_dinv; [exact L2| rewrite O1, OB0; lia|].
    apply vnote_d_dinv; [exact L1| rewrite OB0; lia| exact D0].
  Qed.
End Path.

 

 
Definition agree3 (a c ac cc cg : Z) : bool := ((a =? ac) && (c =? cc) && (c =? cg))%bool.

 

Section Calls.
  Variables (sp lo pin vA n : Z) (staged junk : list byte) (cut : Z).
  #[local] Notation inb := (map bv_unsigned staged).
  Hypothesis NB : n <= 8192.
  Hypothesis CUT : 0 <= cut <= n.

   
  Lemma bytes_map_unsigned : forall (l : list byte), bytes (map bv_unsigned l).
  Proof. intros l. unfold bytes. apply Forall_map. apply Forall_forall. intros b _. pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. cbn in R. lia. Qed.

   
  Definition vA26_a  : Z := adler32_z_model 1 inb.
  Definition vA26_c  : Z := crc32_z_model pin 0 inb.
  Definition vA26_a1 : Z := adler32_z_model 1 (map bv_unsigned (firstn (Z.to_nat cut) staged)).
  Definition vA26_a2 : Z := adler32_z_model 1 (map bv_unsigned (skipn (Z.to_nat cut) staged)).
  Definition vA26_c1 : Z := crc32_z_model pin 0 (map bv_unsigned (firstn (Z.to_nat cut) staged)).
  Definition vA26_c2 : Z := crc32_z_model (pin + cut) 0 (map bv_unsigned (skipn (Z.to_nat cut) staged)).
  Definition vA26_ac : Z := adler32_combine_model vA26_a1 vA26_a2 (n - cut).
  


  Lemma vA26_ranges : 0 <= vA26_a < 2^32 /\ 0 <= vA26_c < 2^32 /\ 0 <= vA26_a1 < 2^32 /\ 0 <= vA26_a2 < 2^32
    /\ 0 <= vA26_c1 < 2^32 /\ 0 <= vA26_c2 < 2^32 /\ 0 <= crc32_combine_gen (n - cut) < 2^32 /\ crc32_combine_gen (n - cut) mod 2^32 <> 0.
  Proof using pin n staged cut NB CUT.
    unfold vA26_a, vA26_c, vA26_a1, vA26_a2, vA26_c1, vA26_c2, crc32_combine_gen, crc32_combine_gen64.
     
    try replace (n - cut <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    pose proof (bytes_map_unsigned staged) as B.
    pose proof (bytes_map_unsigned (firstn (Z.to_nat cut) staged)) as B1. pose proof (bytes_map_unsigned (skipn (Z.to_nat cut) staged)) as B2.
    repeat split; try (apply adler32_z_model_range; assumption); try (apply crc32_z_model_range; assumption); try apply x2nmodp_range_any.
    apply x2nmodp_nz_mod; [lia|]. change (2 ^ (32 - 3)) with 536870912. lia.
  Qed.
End Calls.

 
Open Scope dmd_scope.

 
 
 
Section Split.
  Context {St ptr : Type}.
  Variables (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  #[local] Abbreviation note := (znote (ptr:=ptr) get_so set_so).

  Definition tail26 (nz cut a az c cz a1 a2 c1 c2 ac cc gen cg : Z) : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD St ptr DslZlibS.zt DslZlibS.zobj Z :=
    let agree := ((a =? az) && (c =? cz) && (a =? ac) && (c =? cc) && (c =? cg))%bool in
    (note (s"checksum n=" ++ udecZ nz ++ s" cut=" ++ udecZ cut ++ s" adler=" ++ DslZlib.hex8 a ++ s" crc=" ++ DslZlib.hex8 c
           ++ s" agree=" ++ sdecZ (if agree then 1 else 0) ++ nl) ;;;
     note (s"  adler_z=" ++ DslZlib.hex8 az ++ s" a1=" ++ DslZlib.hex8 a1 ++ s" a2=" ++ DslZlib.hex8 a2 ++ s" comb=" ++ DslZlib.hex8 ac ++ nl) ;;;
     note (s"  crc_z=" ++ DslZlib.hex8 cz ++ s" c1=" ++ DslZlib.hex8 c1 ++ s" c2=" ++ DslZlib.hex8 c2 ++ s" comb=" ++ DslZlib.hex8 cc
           ++ s" gen=" ++ DslZlib.hex8 gen ++ s" op=" ++ DslZlib.hex8 cg ++ nl) ;;;
     retD DSL_OK).

  Lemma opD_checksum_split :
    opD_checksum (ptr:=ptr) get_so set_so
    = (t <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget ;;
       if negb (zt_in_ok t) then retD DSL_SKIP
       else
         inb <- stageD SC_IN K_RAW ;;
         ct <- DslPrimD.dsl_bounded Lz (lengthN inb) ;;
         tail26 (Z.of_N (lengthN inb)) (Z.of_N ct)
                (adler32_m (adler32_m 0 None) (Some inb)) (adler32_m (adler32_m 0 None) (Some inb))
                (crc32_m (crc32_m 0 None) (Some inb)) (crc32_m (crc32_m 0 None) (Some inb))
                (adler32_m (adler32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (adler32_m (adler32_m 0 None) (Some (zskipn (Z.of_N ct) inb)))
                (crc32_m (crc32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (crc32_m (crc32_m 0 None) (Some (zskipn (Z.of_N ct) inb)))
                (adler32_combine_m (adler32_m (adler32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (adler32_m (adler32_m 0 None) (Some (zskipn (Z.of_N ct) inb))) (Z.of_N (lengthN inb) - Z.of_N ct))
                (crc32_combine_m (crc32_m (crc32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (crc32_m (crc32_m 0 None) (Some (zskipn (Z.of_N ct) inb))) (Z.of_N (lengthN inb) - Z.of_N ct))
                (crc32_combine_gen_m (Z.of_N (lengthN inb) - Z.of_N ct))
                (crc32_combine_op_m (crc32_m (crc32_m 0 None) (Some (zfirstn (Z.of_N ct) inb))) (crc32_m (crc32_m 0 None) (Some (zskipn (Z.of_N ct) inb)))
                                    (crc32_combine_gen_m (Z.of_N (lengthN inb) - Z.of_N ct)))).
  Proof using get_so set_so. reflexivity. Qed.
End Split.

 
 
 
Lemma to_bytes_unsigned : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.
Lemma bytes_of_ok : forall l, Forall (fun b => 0 <= b < 256) l -> bytes l.
Proof. intros l FB. exact FB. Qed.

Lemma adler26_agree : forall l, Forall (fun b => 0 <= b < 256) l -> adler32_z_model 1 l = adler32_m (adler32_m 0 None) (Some l).
Proof. intros l FB. cbn [adler32_m]. apply adler32_z_agree; [apply adler_ok_1| exact FB]. Qed.
Lemma crc26_agree : forall adr l, Forall (fun b => 0 <= b < 256) l -> crc32_z_model adr 0 l = crc32_m (crc32_m 0 None) (Some l).
Proof. intros adr l FB. cbn [crc32_m]. rewrite (crc32_m_agree adr 0 l FB). reflexivity. Qed.

 
 
 
Lemma hexdigits_aux_length : forall f v acc, (length (DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof. induction f as [|f IH]; intros v acc; cbn [DslZlib.hexdigits_aux]; [Lia.lia|]. destruct (v =? 0); [Lia.lia|]. etransitivity; [apply IH|]. cbn. Lia.lia. Qed.
Lemma hex8_length : forall v, (1 <= length (DslZlib.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. rewrite length_app, repeatN_repeat, repeat_length, Nnat.Nat2N.id.
  pose proof (hexdigits_aux_length 20 v []) as L. cbn [length Nat.add] in L. Lia.lia.
Qed.
Lemma bytes_ok_hexdigits_aux : forall f v acc, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok acc -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [DslZlib.hexdigits_aux]; [exact H|]. destruct (v =? 0); [exact H|].
  apply IH. constructor; [apply hexdigit_range; apply land15_range| exact H].
Qed.
Lemma bytes_ok_hex8 : forall v, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.KitFacts.bytes_ok (DslZlib.hex8 v).
Proof.
  intros v. unfold DslZlib.hex8, DslZlib.hexw. cbv zeta. apply bytes_ok_app; [| apply bytes_ok_hexdigits_aux; apply bytes_ok_nil].
  rewrite repeatN_repeat. apply ByteFacts.bytes_ok_repeat. Lia.lia.
Qed.
#[local] Hint Resolve bytes_ok_hex8 : bytes.
Ltac line_bytes := unfold nl; repeat first [apply bytes_ok_hex8| apply bytes_ok_udecZ| apply bytes_ok_sdecZ| apply bytes_ok_s| apply bytes_ok_nil
                                            | apply bytes_ok_app| apply bytes_ok_cons; [Lia.lia|]].
Ltac line_len :=
  unfold zlength, nl; cbv delta [DslBytes.byte];
  repeat match goal with
  | |- context [udecZ ?v] =>
      let X := fresh "L" in pose proof (udecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (udecZ v); intros
  | |- context [sdecZ ?v] =>
      let X := fresh "L" in pose proof (sdecZ_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (sdecZ v); intros
  | |- context [DslZlib.hex8 ?v] =>
      let X := fresh "L" in pose proof (hex8_length v) as X; cbv delta [DslBytes.byte] in X; generalize dependent (DslZlib.hex8 v); intros
  end;
  repeat rewrite length_app; cbn [DslBytes.s Datatypes.length Nat.add]; Lia.lia.
