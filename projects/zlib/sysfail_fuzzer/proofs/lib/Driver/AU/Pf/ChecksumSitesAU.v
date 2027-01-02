(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkXt CkMathCrc CkMathAdler CkMultmodp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require Import CkAImg CkATables CkAShadow CkAIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import ck_call_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import CkBridgeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_a26SU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Module PAU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_a26SU.

 
Tactic Notation "showcl" string(tag) := idtac tag; match goal with |- ?G => idtac G end; fail 1.

 
 
 


Definition K26 (RNG : footprint) (lo S1 D : Z) (bs : list Z) : Prop :=
  KHIGH <= lo /\ AddrAUS.img_hi <= lo /\ lo + 176 <= S1 /\ 0 <= S1 /\ S1 + 224 <= 2^47 /\ S1 mod 16 = 0
  /\ rng RNG lo (S1 - lo) /\ rng_aimg RNG /\ rng_aimg_sh RNG /\ rng RNG (S1 + 16) 80
  /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
  /\ 1 <= D /\ D + Z.of_nat (length bs) <= lo /\ Z.of_nat (length bs) <= 8192
  /\ Forall (fun b => 0 <= b < 256) bs.

 
Record cs26 (RNG : footprint) (lo S1 D : Z) (bs : list Z) (m0 m : mem) (spill : list word) : Prop := mkCS26 {
  cs_mi : mem_inv psegsAUS m;
  cs_stk : stk psegsAUS m lo S1;
  cs_env : ck_envA RNG m D bs;
  cs_sc : rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)];
  cs_spill : rw_cells psegsAUS m (S1 + 16) (map C8 spill);
  cs_len : length spill = 10%nat;
  cs_mu : munch [(S1 - 176, S1); (S1 + 16, S1 + 96)] m0 m;
  cs_wm : wmono psegsAUS m0 m }.

Lemma K26_parts : forall RNG lo S1 D bs, K26 RNG lo S1 D bs ->
  KHIGH <= lo /\ AddrAUS.img_hi <= lo /\ lo + 176 <= S1 /\ 0 <= S1 /\ S1 + 224 <= 2^47 /\ S1 mod 16 = 0.
Proof. intros RNG lo S1 D bs (A & B & C & E & F & G & _). tauto. Qed.

 
Lemma cs26_call : forall RNG lo S1 D bs m0 m m' spill FRAME,
  K26 RNG lo S1 D bs -> cs26 RNG lo S1 D bs m0 m spill -> 0 <= FRAME <= 176 ->
  munch [(S1 - FRAME, S1)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo S1 ->
  cs26 RNG lo S1 D bs m0 m' spill.
Proof.
  intros RNG lo S1 D bs m0 m m' spill FRAME K C FRM MU WM MI ST.
  pose proof K as (KH & IH & LS & S0 & SH & S16 & RS & RI & RIS & RSP & RIM & D1 & DL & BL & FB).
  destruct C as [MI0 ST0 E SC SP LEN MU0 WM0].
  constructor.
  - exact MI.
  - exact ST.
  - eapply (ck_envA_call RNG m m' S1 FRAME D bs E MU); lia.
  - eapply (ShadowKitA.rw_cells_munch psegsAUS); [exact SC| exact MU|].
    intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
    repeat split; try exact I; first [lia | showcl "CALLSC"].
  - eapply (ShadowKitA.rw_cells_munch psegsAUS); [exact SP| exact MU|].
    intros x Hx. cbn [outside]. repeat split; try exact I.
    first [ (assert (Z.of_nat (cells_size (map C8 spill)) = 80) by
               (do 10 (destruct spill as [|? spill]; [discriminate LEN|]); destruct spill; [reflexivity| discriminate LEN]);
             lia)
          | showcl "CALLSP" ].
  - exact LEN.
  - eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU].
    unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia.
  - eapply wmono_trans; [exact WM0| exact WM].
Qed.

 
Lemma cs26_store : forall RNG lo S1 D bs m0 m m' spill spill',
  K26 RNG lo S1 D bs -> cs26 RNG lo S1 D bs m0 m spill ->
  munch [(S1 + 16, S1 + 96)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  rw_cells psegsAUS m' (S1 + 16) (map C8 spill') -> length spill' = 10%nat ->
  cs26 RNG lo S1 D bs m0 m' spill'.
Proof.
  intros RNG lo S1 D bs m0 m m' spill spill' K C MU WM MI SP' LEN'.
  pose proof K as (KH & IH & LS & S0 & SH & S16 & RS & RI & RIS & RSP & RIM & D1 & DL & BL & FB).
  destruct C as [MI0 ST0 E SC SP LEN MU0 WM0].
  constructor.
  - exact MI.
  - eapply stk_transport_disjoint; [exact ST0| exact MU| exact WM|]. cbn. first [lia | showcl "STOSTK"].
  - eapply (ck_envA_mu RNG m m' [(S1 + 16, S1 + 96)] (S1 + 16) D bs E MU); [cbn; split; [lia| exact I]| lia| lia| lia| lia].
  - eapply (ShadowKitA.rw_cells_munch psegsAUS); [exact SC| exact MU|].
    intros x Hx. cbn [cells_size csize Nat.add] in Hx. cbn [outside].
    repeat split; try exact I; first [lia | showcl "STOSC"].
  - exact SP'.
  - exact LEN'.
  - eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU].
    unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia.
  - eapply wmono_trans; [exact WM0| exact WM].
Qed.

 
Lemma cs26_mi {RNG lo S1 D bs m0 m spill} : cs26 RNG lo S1 D bs m0 m spill -> mem_inv psegsAUS m.
Proof. intros C. destruct C as [MI _ _ _ _ _ _ _]. exact MI. Qed.
Lemma cs26_sc {RNG lo S1 D bs m0 m spill} : cs26 RNG lo S1 D bs m0 m spill -> rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz D)].
Proof. intros C. destruct C as [_ _ _ SC _ _ _ _]. exact SC. Qed.
Lemma cs26_spill {RNG lo S1 D bs m0 m spill} : cs26 RNG lo S1 D bs m0 m spill -> rw_cells psegsAUS m (S1 + 16) (map C8 spill).
Proof. intros C. destruct C as [_ _ _ _ SP _ _ _]. exact SP. Qed.
Lemma cs26_buf {RNG lo S1 D bs m0 m spill} : cs26 RNG lo S1 D bs m0 m spill -> ck_buf RNG m D bs.
Proof. intros C. destruct C as [_ _ [_ [_ [_ B]]] _ _ _ _ _]. exact B. Qed.

 
 
 
Lemma Forall_firstn26 {A : Type} (P : A -> Prop) : forall (k : nat) (l : list A), Forall P l -> Forall P (firstn k l).
Proof.
  induction k as [|k IH]; intros l H; [constructor|].
  destruct l as [|x l]; [constructor|]. cbn.
  constructor; [exact (Forall_inv H)| exact (IH l (Forall_inv_tail H))].
Qed.

Lemma Forall_skipn26 {A : Type} (P : A -> Prop) : forall (k : nat) (l : list A), Forall P l -> Forall P (skipn k l).
Proof.
  induction k as [|k IH]; intros l H; [exact H|].
  destruct l as [|x l]; [constructor|]. cbn. exact (IH l (Forall_inv_tail H)).
Qed.

Lemma len_firstn26 {A : Type} : forall (k : nat) (l : list A), (k <= length l)%nat -> length (firstn k l) = k.
Proof.
  induction k as [|k IH]; intros l H; [reflexivity|].
  destruct l as [|x l]; cbn in *; [lia|]. f_equal. apply IH. lia.
Qed.

Lemma len_skipn26 {A : Type} : forall (k : nat) (l : list A), length (skipn k l) = (length l - k)%nat.
Proof.
  induction k as [|k IH]; intros l; destruct l as [|x l]; cbn; try reflexivity. apply IH.
Qed.

Lemma firstn_all26 {A : Type} : forall (k : nat) (l : list A), (length l <= k)%nat -> firstn k l = l.
Proof.
  induction k as [|k IH]; intros l H; destruct l as [|x l]; cbn in *; try reflexivity; try lia.
  f_equal. apply IH. lia.
Qed.

Lemma len_lo26 : forall (bs : list Z) (cut : Z), 0 <= cut <= Z.of_nat (length bs) ->
  Z.of_nat (length (firstn (Z.to_nat cut) bs)) = cut.
Proof. intros bs cut C. rewrite len_firstn26 by lia. lia. Qed.

Lemma len_hi26 : forall (bs : list Z) (cut : Z), 0 <= cut <= Z.of_nat (length bs) ->
  Z.of_nat (length (skipn (Z.to_nat cut) bs)) = Z.of_nat (length bs) - cut.
Proof. intros bs cut C. rewrite len_skipn26. lia. Qed.

Lemma ck_buf_lo26 : forall RNG m D bs cut, ck_buf RNG m D bs -> 0 <= cut <= Z.of_nat (length bs) ->
  ck_buf RNG m D (firstn (Z.to_nat cut) bs).
Proof.
  intros RNG m D bs cut B C.
  pose proof (ck_buf_sub RNG m D bs O (Z.to_nat cut) B ltac:(lia)) as B1.
  cbn [skipn] in B1.
  first [ (replace (D + Z.of_nat O) with D in B1 by lia; exact B1) | exact B1 | showcl "BUFLO" ].
Qed.

Lemma ck_buf_hi26 : forall RNG m D bs cut, ck_buf RNG m D bs -> 0 <= cut <= Z.of_nat (length bs) ->
  ck_buf RNG m (D + cut) (skipn (Z.to_nat cut) bs).
Proof.
  intros RNG m D bs cut B C.
  pose proof (ck_buf_sub RNG m D bs (Z.to_nat cut) (length bs - Z.to_nat cut)%nat B ltac:(lia)) as B1.
  rewrite firstn_all26 in B1 by (rewrite len_skipn26; lia).
  rewrite Z2Nat.id in B1 by lia. exact B1.
Qed.

 
 
 
Definition a26 (bs : list Z) : Z := adler32_z_model 1 bs.
Definition c26 (D : Z) (bs : list Z) : Z := crc32_z_model D 0 bs.
Definition a1_26 (cut : Z) (bs : list Z) : Z := adler32_z_model 1 (firstn (Z.to_nat cut) bs).
Definition a2_26 (cut : Z) (bs : list Z) : Z := adler32_z_model 1 (skipn (Z.to_nat cut) bs).
Definition c1_26 (D cut : Z) (bs : list Z) : Z := crc32_z_model D 0 (firstn (Z.to_nat cut) bs).
Definition c2_26 (D cut : Z) (bs : list Z) : Z := crc32_z_model (D + cut) 0 (skipn (Z.to_nat cut) bs).
Definition ac26 (n cut : Z) (bs : list Z) : Z := adler32_combine_model (a1_26 cut bs) (a2_26 cut bs) (n - cut).
Definition cc26 (D n cut : Z) (bs : list Z) : Z := crc32_combine (c1_26 D cut bs) (c2_26 D cut bs) (n - cut).
Definition gen26 (n cut : Z) : Z := crc32_combine_gen (n - cut).
Definition cg26 (D n cut : Z) (bs : list Z) : Z := crc32_combine_op (c1_26 D cut bs) (c2_26 D cut bs) (gen26 n cut).

 
Definition spill26 (D n cut : Z) (bs : list Z) : list word :=
  [wz (c1_26 D cut bs); wz cut; wz n; wz (a2_26 cut bs); wz (a26 bs); wz (c26 D bs); wz (c26 D bs); wz (a26 bs);
   wz (a1_26 cut bs)].

 
Lemma cc_range26 : forall x1 x2 len, 0 <= x1 < 2^32 -> 0 <= x2 < 2^32 -> 0 <= crc32_combine x1 x2 len < 2^32.
Proof.
  intros x1 x2 len X1 X2. unfold crc32_combine, crc32_combine64, crc32_combine_op.
  match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
  apply lxor_bound32;
    [ apply multmodp_range; first [ exact X1 | (rewrite land_M32; apply Z.mod_pos_bound; lia) | apply x2nmodp_range_any
                                  | showcl "CCR1" ]
    | first [ (rewrite land_M32; apply Z.mod_pos_bound; lia) | exact X2 | showcl "CCR2" ] ].
Qed.

Lemma cg_range26 : forall x1 x2 op, 0 <= x1 < 2^32 -> 0 <= x2 < 2^32 -> 0 <= crc32_combine_op x1 x2 op < 2^32.
Proof.
  intros x1 x2 op X1 X2. unfold crc32_combine_op.
  match goal with |- context [if ?cnd then 0 else _] => destruct cnd end; [lia|].
  apply lxor_bound32;
    [ apply multmodp_range; first [ exact X1 | (rewrite land_M32; apply Z.mod_pos_bound; lia) | apply x2nmodp_range_any
                                  | showcl "CGR1" ]
    | first [ (rewrite land_M32; apply Z.mod_pos_bound; lia) | exact X2 | showcl "CGR2" ] ].
Qed.

Lemma ranges26 : forall (D n cut : Z) (bs : list Z), Forall (fun b => 0 <= b < 256) bs -> Z.of_nat (length bs) = n ->
  n <= 8192 -> 0 <= cut <= n ->
  0 <= a26 bs < 2^32 /\ 0 <= c26 D bs < 2^32 /\ 0 <= a1_26 cut bs < 2^32 /\ 0 <= a2_26 cut bs < 2^32
  /\ 0 <= c1_26 D cut bs < 2^32 /\ 0 <= c2_26 D cut bs < 2^32 /\ 0 <= gen26 n cut < 2^32 /\ gen26 n cut mod 2^32 <> 0
  /\ 0 <= ac26 n cut bs < 2^32 /\ 0 <= cc26 D n cut bs < 2^32 /\ 0 <= cg26 D n cut bs < 2^32.
Proof.
  intros D n cut bs FB LN NB CUT.
  pose proof (PAU.vA26_ranges 0 n [] cut NB CUT) as (_ & _ & _ & _ & _ & _ & Rg & Gnz).
  assert (Ra : 0 <= a26 bs < 2^32)
    by (unfold a26; apply adler32_z_model_range; apply PAU.bytes_of_ok; exact FB).
  assert (Rc : 0 <= c26 D bs < 2^32)
    by (unfold c26; apply crc32_z_model_range; apply PAU.bytes_of_ok; exact FB).
  assert (Ra1 : 0 <= a1_26 cut bs < 2^32)
    by (unfold a1_26; apply adler32_z_model_range; apply PAU.bytes_of_ok; apply Forall_firstn26; exact FB).
  assert (Ra2 : 0 <= a2_26 cut bs < 2^32)
    by (unfold a2_26; apply adler32_z_model_range; apply PAU.bytes_of_ok; apply Forall_skipn26; exact FB).
  assert (Rc1 : 0 <= c1_26 D cut bs < 2^32)
    by (unfold c1_26; apply crc32_z_model_range; apply PAU.bytes_of_ok; apply Forall_firstn26; exact FB).
  assert (Rc2 : 0 <= c2_26 D cut bs < 2^32)
    by (unfold c2_26; apply crc32_z_model_range; apply PAU.bytes_of_ok; apply Forall_skipn26; exact FB).
  assert (Rac : 0 <= ac26 n cut bs < 2^32).
  { unfold ac26, a1_26, a2_26. apply adler32_combine_model_range;
      (apply adler32_z_model_ok;
       [ exact adler_ok_1
       | apply PAU.bytes_of_ok; first [apply Forall_firstn26 | apply Forall_skipn26]; exact FB ]). }
  assert (Rcc : 0 <= cc26 D n cut bs < 2^32)
    by (unfold cc26; first [ (apply cc_range26; assumption) | showcl "RCC26" ]).
  assert (Rcg : 0 <= cg26 D n cut bs < 2^32)
    by (unfold cg26; first [ (apply cg_range26; assumption) | showcl "RCG26" ]).
  unfold gen26. repeat split; first [ assumption | lia | showcl "RNG26" ].
Qed.

 
 
 
Section CallSteps.
  Context {rc : runConstT}.

   
  Lemma ck_step26 : forall (Q : machine_state -> Prop) RNG lo S1 D bs m0 m spill (FRAME res RET : Z)
      (gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32) (ms : machine_state),
    K26 RNG lo S1 D bs -> cs26 RNG lo S1 D bs m0 m spill -> 0 <= FRAME <= 176 ->
    0 <= RET < 2^64 -> RET mod 2 = 0 ->
    evtF asegs RNG (ck_postA FRAME (wz RET) (wz S1) gp tp s0 (wz S1) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res lo m) ms ->
    (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word), cs26 RNG lo S1 D bs m0 m' spill ->
       evtF psegsAUS RNG Q (MS (mkR (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz res) a1 a2 a3 a4 a5 a6 a7
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz RET) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q ms.
  Proof.
    intros until ms. intros K C FRM R0 R2 H KK.
    pose proof K as (KH & IH & LS & S0 & SH & _).
    eapply evtF_cut; [exact H|].
    intros ms' HP. unfold ck_postA in HP.
    destruct HP as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI & ST).
    rewrite unsigned_lit in MU, ST by lia.
    replace (ret_pc (wz RET)) with (wz RET) by (symmetry; apply ret_pc_even; [lia| exact R2]).
    apply KK. eapply cs26_call; eauto.
  Qed.

   
  Lemma ck_leaf26 : forall (Q : machine_state -> Prop) RNG (S1 res RET : Z) (m : mem)
      (gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32) (ms : machine_state),
    0 <= RET < 2^64 -> RET mod 2 = 0 ->
    evtF asegs RNG (ck_leaf_postA (wz RET) (wz S1) gp tp s0 (wz S1) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc res m) ms ->
    (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       evtF psegsAUS RNG Q (MS (mkR (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz res) a1 a2 a3 a4 a5 a6 a7
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz RET) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q ms.
  Proof.
    intros until ms. intros R0 R2 H KK.
    eapply evtF_cut; [exact H|].
    intros ms' HP. unfold ck_leaf_postA in HP.
    destruct HP as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & ->).
    replace (ret_pc (wz RET)) with (wz RET) by (symmetry; apply ret_pc_even; [lia| exact R2]).
    apply KK.
  Qed.

   
  Local Ltac ckd :=
    first [ reflexivity
          | assumption
          | (rewrite ?ckb_segs; assumption)
          | (rewrite unsigned_lit by lia; rewrite ?ckb_segs; assumption)
          | (rewrite unsigned_lit by lia; unfold CK_CRC32Z_STACK, CK_ADLER32Z_STACK, CK_COMBINE_STACK, CK_GEN_STACK; lia)
          | (unfold CK_CRC32Z_STACK, CK_ADLER32Z_STACK, CK_COMBINE_STACK, CK_GEN_STACK; lia)
          | (left; lia)
          | lia
          | showcl "CKD" ].

   
  Local Ltac cs_open K C :=
    pose proof K as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?);
    pose proof C as [? ? [? [? [? ?]]] ? ? ? ? ?].

   
   
   
  Section Sites.
    Variable CK : ck_call_siteSA_stmt.
    Variables (Q : machine_state -> Prop) (RNG : footprint) (lo S1 D : Z) (bs : list Z) (m0 m : mem) (spill : list word).
    Variables (RET : Z) (gp tp t0 t1 t2 s0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word).
    Variables (FR : bvmap 5 word) (fc : bv 32).
    Hypothesis K : K26 RNG lo S1 D bs.
    Hypothesis C : cs26 RNG lo S1 D bs m0 m spill.
    Hypothesis R0 : 0 <= RET < 2^64.
    Hypothesis R2 : RET mod 2 = 0.

    Local Notation BACK res :=
      (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word), cs26 RNG lo S1 D bs m0 m' spill ->
         evtF psegsAUS RNG Q (MS (mkR (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz res) a1 a2 a3 a4 a5 a6 a7
                                   s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz RET) fc None m' (seg_rom psegsAUS))).
    Local Notation AT pc a0 a1 a2 :=
      (MS (mkR (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) a0 a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz pc) fc None m (seg_rom psegsAUS)).

     
    Lemma cs_adler32_null : forall a0, BACK 1 -> evtF psegsAUS RNG Q (AT AddrAUS.f_adler32 a0 (wz 0) (wz 0)).
    Proof using CK K C R0 R2.
      intros a0 KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_ADLER32Z_STACK 1 RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_ADLER32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_adler32_null CK) as HCK. unfold adler32_null_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) a0 (wz 0) (wz 0) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo); ckd.
    Qed.

     
    Lemma cs_adler32 : forall (adler P v : Z) (sub : list Z),
      ck_buf RNG m P sub -> 1 <= P -> P + Z.of_nat (length sub) <= lo -> 0 <= adler < 2^64 ->
      0 <= v < 2^64 -> v mod 2^32 = Z.of_nat (length sub) ->
      BACK (adler32_z_model adler sub) -> evtF psegsAUS RNG Q (AT AddrAUS.f_adler32 (wz adler) (wz P) (wz v)).
    Proof using CK K C R0 R2.
      intros adler P v sub BUF P1 PL AR VR VM KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_ADLER32Z_STACK _ RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_ADLER32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_adler32 CK) as HCK. unfold adler32_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz adler) (wz P) (wz v) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo adler P v sub); ckd.
    Qed.

     
    Lemma cs_adler32_z_null : forall a0, BACK 1 -> evtF psegsAUS RNG Q (AT AddrAUS.f_adler32_z a0 (wz 0) (wz 0)).
    Proof using CK K C R0 R2.
      intros a0 KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_ADLER32Z_STACK 1 RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_ADLER32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_adler32_z_null CK) as HCK. unfold adler32_z_null_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) a0 (wz 0) (wz 0) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo); ckd.
    Qed.

     
    Lemma cs_adler32_z : forall (adler P v : Z) (sub : list Z),
      ck_buf RNG m P sub -> 1 <= P -> P + Z.of_nat (length sub) <= lo -> 0 <= adler < 2^64 ->
      v = Z.of_nat (length sub) ->
      BACK (adler32_z_model adler sub) -> evtF psegsAUS RNG Q (AT AddrAUS.f_adler32_z (wz adler) (wz P) (wz v)).
    Proof using CK K C R0 R2.
      intros adler P v sub BUF P1 PL AR VL KK. subst v. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_ADLER32Z_STACK _ RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_ADLER32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_adler32_z CK) as HCK. unfold adler32_z_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz adler) (wz P) (wz (Z.of_nat (length sub)))
                a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo adler P sub); ckd.
    Qed.

     
    Lemma cs_crc32_null : forall a0 a2, BACK 0 -> evtF psegsAUS RNG Q (AT AddrAUS.f_crc32 a0 (wz 0) a2).
    Proof using CK K C R0 R2.
      intros a0 a2 KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_CRC32Z_STACK 0 RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_CRC32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_crc32_null CK) as HCK. unfold crc32_null_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) a0 (wz 0) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo); ckd.
    Qed.

     
    Lemma cs_crc32 : forall (c P v : Z) (sub : list Z),
      ck_buf RNG m P sub -> 1 <= P -> P + Z.of_nat (length sub) <= lo -> 0 <= c < 2^64 ->
      0 <= v < 2^64 -> v mod 2^32 = Z.of_nat (length sub) ->
      BACK (crc32_z_model P c sub) -> evtF psegsAUS RNG Q (AT AddrAUS.f_crc32 (wz c) (wz P) (wz v)).
    Proof using CK K C R0 R2.
      intros c P v sub BUF P1 PL CR VR VM KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_CRC32Z_STACK _ RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_CRC32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_crc32 CK) as HCK. unfold crc32_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz c) (wz P) (wz v) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo c P v sub); ckd.
    Qed.

     
    Lemma cs_crc32_z_null : forall a0 a2, BACK 0 -> evtF psegsAUS RNG Q (AT AddrAUS.f_crc32_z a0 (wz 0) a2).
    Proof using CK K C R0 R2.
      intros a0 a2 KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_CRC32Z_STACK 0 RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_CRC32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_crc32_z_null CK) as HCK. unfold crc32_z_null_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) a0 (wz 0) a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo); ckd.
    Qed.

     
    Lemma cs_crc32_z : forall (c P v : Z) (sub : list Z),
      ck_buf RNG m P sub -> 1 <= P -> P + Z.of_nat (length sub) <= lo -> 0 <= c < 2^64 ->
      v = Z.of_nat (length sub) ->
      BACK (crc32_z_model P c sub) -> evtF psegsAUS RNG Q (AT AddrAUS.f_crc32_z (wz c) (wz P) (wz v)).
    Proof using CK K C R0 R2.
      intros c P v sub BUF P1 PL CR VL KK. subst v. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_CRC32Z_STACK _ RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_CRC32Z_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_crc32_z CK) as HCK. unfold crc32_z_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz c) (wz P) (wz (Z.of_nat (length sub)))
                a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo c P sub); ckd.
    Qed.

     
    Lemma cs_crc32_combine : forall (crc1 crc2 len2 : Z),
      0 <= crc1 < 2^32 -> 0 <= crc2 < 2^64 -> 0 <= len2 < 2^63 ->
      BACK (crc32_combine crc1 crc2 len2) ->
      evtF psegsAUS RNG Q (AT AddrAUS.f_crc32_combine (wz crc1) (wz crc2) (wz len2)).
    Proof using CK K C R0 R2.
      intros crc1 crc2 len2 C1 C2 L2 KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_COMBINE_STACK _ RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_COMBINE_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_crc32_combine CK) as HCK. unfold crc32_combine_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz crc1) (wz crc2) (wz len2) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo crc1 crc2 len2); ckd.
    Qed.

     
    Lemma cs_crc32_combine_gen : forall (len2 : Z) a1 a2,
      0 <= len2 < 2^63 ->
      BACK (crc32_combine_gen len2) ->
      evtF psegsAUS RNG Q (AT AddrAUS.f_crc32_combine_gen (wz len2) a1 a2).
    Proof using CK K C R0 R2.
      intros len2 a1 a2 L2 KK. cs_open K C.
      eapply (ck_step26 Q RNG lo S1 D bs m0 m spill CK_GEN_STACK _ RET gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc);
        [exact K| exact C| unfold CK_GEN_STACK; lia| exact R0| exact R2| | exact KK].
      pose proof (ckc_crc32_combine_gen CK) as HCK. unfold crc32_combine_gen_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz len2) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m lo len2); ckd.
    Qed.

     
    Lemma cs_crc32_combine_op : forall (crc1 crc2 op : Z),
      0 <= crc1 < 2^32 -> 0 <= crc2 < 2^64 -> 0 <= op < 2^64 -> op mod 2^32 <> 0 ->
      (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
         evtF psegsAUS RNG Q (MS (mkR (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz (crc32_combine_op crc1 crc2 op))
                                   a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              FR (wz RET) fc None m (seg_rom psegsAUS))) ->
      evtF psegsAUS RNG Q (AT AddrAUS.f_crc32_combine_op (wz crc1) (wz crc2) (wz op)).
    Proof using CK R0 R2.
      intros crc1 crc2 op C1 C2 O1 O2 KK.
      eapply (ck_leaf26 Q RNG S1 _ RET m gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc); [exact R0| exact R2| | exact KK].
      pose proof (ckc_crc32_combine_op CK) as HCK. unfold crc32_combine_op_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz crc1) (wz crc2) (wz op) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m crc1 crc2 op); ckd.
    Qed.

     
    Lemma cs_adler32_combine : forall (ad1 ad2 len2 : Z),
      0 <= ad1 < 2^64 -> 0 <= ad2 < 2^64 -> 0 <= len2 < 2^63 ->
      (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
         evtF psegsAUS RNG Q (MS (mkR (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz (adler32_combine_model ad1 ad2 len2))
                                   a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              FR (wz RET) fc None m (seg_rom psegsAUS))) ->
      evtF psegsAUS RNG Q (AT AddrAUS.f_adler32_combine (wz ad1) (wz ad2) (wz len2)).
    Proof using CK K C R0 R2.
      intros ad1 ad2 len2 A1 A2 L2 KK. cs_open K C.
      eapply (ck_leaf26 Q RNG S1 _ RET m gp tp s0 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc); [exact R0| exact R2| | exact KK].
      pose proof (ckc_adler32_combine CK) as HCK. unfold adler32_combine_stmtA in HCK.
      eapply (HCK RNG (wz RET) (wz S1) gp tp t0 t1 t2 s0 (wz S1) (wz ad1) (wz ad2) (wz len2) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m ad1 ad2 len2); ckd.
    Qed.
  End Sites.
End CallSteps.
