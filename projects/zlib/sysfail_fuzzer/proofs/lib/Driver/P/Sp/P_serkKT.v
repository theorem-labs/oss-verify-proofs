(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate P_serkKT to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/Lib/Frame.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZtRepP ZtHrepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres P_zmisc P_seru32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_zmsgstr.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).



Local Lemma fnv_fold_app1L : forall h l b, fnv_fold h (l ++ [b]) = fnv_step (fnv_fold h l) b.
Proof. intros h l b. unfold fnv_fold. rewrite fold_left_app. reflexivity. Qed.
Local Lemma fnv64_snocL : forall l b, fnv64 (l ++ [b]) = fnv_step (fnv64 l) b.
Proof. intros l b. unfold fnv64. apply fnv_fold_app1L. Qed.
Local Lemma byte_mod32L : forall a j, 0 <= j -> j + 8 <= 32 -> (a / 2^j) mod 2^8 = ((a mod 2^32) / 2^j) mod 2^8.
Proof.
  intros a j Hj Hj8. apply Z.bits_inj'. intros n Hn. destruct (Z_lt_dec n 8) as [L|G].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Local Lemma ser_u32_modL : forall a b, a mod 2^32 = b mod 2^32 -> DslState.ser_u32 a = DslState.ser_u32 b.
Proof.
  intros a b H. unfold DslState.ser_u32. cbn [le_bytes]. rewrite !Z.div_div by lia.
  f_equal; [| f_equal; [| f_equal; [| f_equal]]].
  - rewrite (Znumtheory.Zmod_div_mod 256 (2^32) a), (Znumtheory.Zmod_div_mod 256 (2^32) b), H by (try lia; exists 16777216; reflexivity).
    reflexivity.
  - change (a / 256 mod 256) with (a / 2^8 mod 2^8). change (b / 256 mod 256) with (b / 2^8 mod 2^8).
    rewrite (byte_mod32L a 8), (byte_mod32L b 8), H by lia. reflexivity.
  - change (a / (256 * 256) mod 256) with (a / 2^16 mod 2^8). change (b / (256 * 256) mod 256) with (b / 2^16 mod 2^8).
    rewrite (byte_mod32L a 16), (byte_mod32L b 16), H by lia. reflexivity.
  - change (a / (256 * 256 * 256) mod 256) with (a / 2^24 mod 2^8). change (b / (256 * 256 * 256) mod 256) with (b / 2^24 mod 2^8).
    rewrite (byte_mod32L a 24), (byte_mod32L b 24), H by lia. reflexivity.
Qed.
Local Lemma ser_u32_swrapL : forall x, DslState.ser_u32 (bv_swrap 32 x) = DslState.ser_u32 x.
Proof.
  intros x. apply ser_u32_modL. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32 `div` 2) with 2147483648. change (2 ^ Z.of_N 32) with 4294967296. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.
Local Lemma le_bytes_appL : forall a b v, le_bytes (a + b) v = le_bytes a v ++ le_bytes b (v / 2^(8 * Z.of_nat a)).
Proof.
  induction a as [|a IH]; intros b v.
  - cbn [le_bytes Nat.add app]. change (8 * Z.of_nat 0) with 0. rewrite Z.pow_0_r, Z.div_1_r. reflexivity.
  - cbn [le_bytes Nat.add app]. f_equal. rewrite IH. f_equal. f_equal.
    assert (P : 0 < 2 ^ (8 * Z.of_nat a)) by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.div_div by lia. f_equal.
    rewrite Nat2Z.inj_succ, Z.mul_succ_r, Z.pow_add_r by lia. change (2^8) with 256. lia.
Qed.
Local Lemma ser_u64_splitL : forall x, DslState.ser_u64 x = DslState.ser_u32 x ++ DslState.ser_u32 (x / 2^32).
Proof. intros x. unfold DslState.ser_u64, DslState.ser_u32. change 8%nat with (4 + 4)%nat. rewrite le_bytes_appL. reflexivity. Qed.
Local Lemma ser_i64_splitL : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_i64 t = DslState.ser_u32 t ++ DslState.ser_u32 (if t <? 0 then -1 else 0).
Proof.
  intros t Ht. unfold DslState.ser_i64. change (le_bytes 8 (m64 t)) with (DslState.ser_u64 (m64 t)). rewrite ser_u64_splitL.
  unfold m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  f_equal; apply ser_u32_modL.
  - apply Z.mod_mod_divide. exists (2^32). reflexivity.
  - destruct (Z.ltb_spec t 0); Z.div_mod_to_equations; lia.
Qed.
Local Lemma lw_loL : forall v, DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 v))) = DslState.ser_u32 v.
Proof.
  intros v. rewrite ser_u32_swrapL. apply ser_u32_modL. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.
Local Lemma lw_hiL : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 t))) 31) = DslState.ser_u32 (if t <? 0 then -1 else 0).
Proof.
  intros t Ht. rewrite sx32_small by exact Ht. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (Z.div 18446744073709551616 2) with 9223372036854775808.
  rewrite Z.shiftr_div_pow2 by lia. change (2^31) with 2147483648 in *.
  destruct (Z.ltb_spec t 0); Z.div_mod_to_equations; lia.
Qed.
Local Lemma ld_loL : forall x, DslState.ser_u32 (bv_swrap 32 (x mod 18446744073709551616 + 0)) = DslState.ser_u32 x.
Proof.
  intros x. rewrite Z.add_0_r, ser_u32_swrapL. apply ser_u32_modL. change 18446744073709551616 with (2^64).
  apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.
Local Lemma ld_hiL : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32) = DslState.ser_u32 (x / 2^32).
Proof.
  intros x Hx. apply ser_u32_modL. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (Z.div 18446744073709551616 2) with 9223372036854775808.
  rewrite Z.shiftr_div_pow2 by lia. change (2^32) with 4294967296. change (2^64) with 18446744073709551616 in Hx.
  Z.div_mod_to_equations. nia.
Qed.
Local Lemma i64_wordsL : forall t, -2^31 <= t < 2^31 ->
  DslState.ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 t))) ++ DslState.ser_u32 (Z.shiftr (bv_signed (sx32 (Z_to_bv 64 t))) 31)
  = DslState.ser_i64 t.
Proof. intros t Ht. rewrite lw_loL, (lw_hiL t Ht), (ser_i64_splitL t Ht). reflexivity. Qed.
Local Lemma u64_wordsL : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (bv_swrap 32 (x mod 18446744073709551616 + 0)) ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32)
  = DslState.ser_u64 x.
Proof. intros x Hx. rewrite ld_loL, (ld_hiL x Hx), ser_u64_splitL. reflexivity. Qed.



Definition SERWINP : Z := AddrPS.d_ser_win.

Lemma prpres_of_munch_k : forall LB SP (X : Z -> Prop) W m m', munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> ~ X a -> outside W a) -> rpres LB SP X m m'.
Proof. intros LB SP X W m m' MU WM COV a Ha _ NX. split; [| apply WM]. apply MU. rewrite wa_unsigned by lia. apply COV; assumption. Qed.

 
Lemma u64_words'P : forall x, 0 <= x < 2^64 ->
  DslState.ser_u32 (bv_swrap 32 (x + 0)) ++ DslState.ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 x)) 32) = DslState.ser_u64 x.
Proof. intros x Hx. rewrite Z.add_0_r, ser_u32_swrapL, (ld_hiL x Hx), ser_u64_splitL. reflexivity. Qed.

 
Lemma ser_i64_long : forall v, DslState.ser_i64 v = DslState.ser_u32 v ++ DslState.ser_u32 ((v mod 2^64) / 2^32).
Proof.
  intros v. unfold DslState.ser_i64, m64, ones64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (le_bytes 8 (v mod 2^64)) with (DslState.ser_u64 (v mod 2^64)). rewrite ser_u64_splitL. f_equal.
  apply ser_u32_modL. apply Z.mod_mod_divide. exists (2^32). reflexivity.
Qed.

Lemma pro_cells_xport : forall W m m' A cs, ro_cells psegsS m A cs -> munch W m m' -> disjoint_from W A (Z.of_nat (cells_size cs)) ->
  ro_cells psegsS m' A cs.
Proof.
  intros W m m' A cs [WF BY] MU D. split; [exact WF|]. eapply bytes_at_transport; [exact BY| exact MU|].
  rewrite cells_bytes_length by exact WF. exact D.
Qed.

 
Lemma zmsgP_cases_k : forall msg ma, zmsgP msg = Some ma ->
  (msg = MSG_NULL /\ ma = 0)
  \/ (exists e, -6 <= e <= 2 /\ msg = MSG_ERR e /\ ma = zerr_ptr e /\ msg <> MSG_NULL /\ 0 < ma)
  \/ (10 <= msg <= 27 /\ ma = zlit_addrP msg /\ 0 < ma).
Proof.
  intros msg ma H. unfold zmsgP in H.
  destruct (Z.eqb_spec msg MSG_NULL) as [E0|N0]; [injection H as <-; left; split; [exact E0| reflexivity]|]. right.
  Local Ltac zc k E N0 :=
    left; injection E as <-; exists k; split; [unfold Z_NEED_DICT, Z_STREAM_END, Z_ERRNO, Z_STREAM_ERROR, Z_DATA_ERROR, Z_MEM_ERROR, Z_BUF_ERROR; lia|];
    split; [assumption|]; split; [vm_compute; reflexivity|]; split; [exact N0| lia].
  destruct (Z.eqb_spec msg (MSG_ERR Z_NEED_DICT)) as [E|N1]; [zc Z_NEED_DICT H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_STREAM_END)) as [E|N2]; [zc Z_STREAM_END H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_ERRNO)) as [E|N3]; [zc Z_ERRNO H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_STREAM_ERROR)) as [E|N4]; [zc Z_STREAM_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_DATA_ERROR)) as [E|N5]; [zc Z_DATA_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_MEM_ERROR)) as [E|N6]; [zc Z_MEM_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR Z_BUF_ERROR)) as [E|N7]; [zc Z_BUF_ERROR H N0|].
  destruct (Z.eqb_spec msg (MSG_ERR (-6))) as [E|N8]; [zc (-6) H N0|].
  right.
  destruct ((10 <=? msg) && (msg <=? 27)) eqn:R; [injection H as <-| discriminate H].
  apply andb_prop in R as [R R']. apply Z.leb_le in R. apply Z.leb_le in R'.
  split; [lia|]. split; [reflexivity|].
  assert (C : msg = 10 \/ msg = 11 \/ msg = 12 \/ msg = 13 \/ msg = 14 \/ msg = 15 \/ msg = 16 \/ msg = 17
              \/ msg = 18 \/ msg = 19 \/ msg = 20 \/ msg = 21 \/ msg = 22 \/ msg = 23 \/ msg = 24 \/ msg = 25
              \/ msg = 26 \/ msg = 27) by lia.
  clear R R'. repeat (destruct C as [->|C]); try subst msg; cbv; reflexivity.
Qed.

 
Lemma phrep_frame : forall m m' HA id g, hrep m HA id g -> (forall a, hfp HA id g a -> m' (wa a) = m (wa a)) -> hrep m' HA id g.
Proof.
  intros m m' HA id g (Hid & (s0 & Hs & GC) & OE & ON & OC) AG.
  assert (AGS : forall a, s0 <= a < s0 + 80 -> m' (wa a) = m (wa a)).
  { intros a Ha. apply AG. exists (s0, Z.of_N SIZEOF_gz_header). split; [unfold head_ranges; rewrite Hs; left; reflexivity| cbn; lia]. }
  assert (AGB : forall k o, (forall r, In r (obuf_range HA (hkey id k) o) -> In r (head_ranges HA (id, g))) ->
            obuf_cells0 m HA (hkey id k) o -> obuf_cells0 m' HA (hkey id k) o).
  { intros k [l|] IN OB; [| exact I]. destruct OB as (p & Hp & RW & R). exists p. split; [exact Hp|]. split; [| exact R].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.rw_cells_agree; [exact RW|]. intros x Hx. apply AG. exists (p, Z.of_nat (length l)). split.
    - apply IN. unfold obuf_range. rewrite Hp. left; reflexivity.
    - cbn [fst snd]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.zbytes in Hx. cbn [cells_size csize Nat.add] in Hx. rewrite Nat.add_0_r in Hx. lia. }
  split; [exact Hid|]. split.
  - exists s0. split; [exact Hs|]. destruct GC as (G0 & G8 & GB & ex & nm & cm & GR). split; [exact G0|]. split; [exact G8|]. split; [exact GB|].
    exists ex, nm, cm. decompose [and] GR.
    repeat match goal with |- _ /\ _ => split end; try assumption;
      (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.rw_cells_agree; [eassumption| intros x Hx; apply AGS; cbn [cells_size csize Nat.add] in Hx; lia]).
  - split; [| split].
    + apply (AGB 1); [| exact OE]. intros r Hr. unfold head_ranges. rewrite Hs. cbn [app]. right. apply in_or_app. left. exact Hr.
    + apply (AGB 2); [| exact ON]. intros r Hr. unfold head_ranges. rewrite Hs. cbn [app]. right. apply in_or_app. right. apply in_or_app. left. exact Hr.
    + apply (AGB 3); [| exact OC]. intros r Hr. unfold head_ranges. rewrite Hs. cbn [app]. right. apply in_or_app. right. apply in_or_app. right. exact Hr.
Qed.

 
Lemma pto_bytes_unsigned : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  intros l FB. unfold to_bytes. rewrite map_map. induction FB as [|x l Hx FB IH]; cbn; [reflexivity|]. f_equal; [| exact IH].
  apply unsigned_lit8. exact Hx.
Qed.

 
Lemma pmsg_fold : forall m z ma, mem_inv psegsS m -> zmsgP (zs_msg z) = Some ma ->
  DslState.ser_str (if ma =? 0 then None else Some (map bv_unsigned (to_bytes (zmsg (zs_msg z))))) = DslZlib.ser_msg z.
Proof.
  intros m z ma MI ZM. unfold DslZlib.ser_msg. destruct (Z.eq_dec ma 0) as [EM|NM].
  - pose proof (proj1 (zmsgPr2_null _ _ ZM) EM) as EN. rewrite EN, EM. reflexivity.
  - replace (ma =? 0) with false by (symmetry; apply Z.eqb_neq; exact NM).
    replace (zs_msg z =? MSG_NULL) with false
      by (symmetry; apply Z.eqb_neq; intros X; exact (NM (proj2 (zmsgPr2_null _ _ ZM) X))).
    pose proof (zmsgPr2_str m _ ma MI ZM NM) as (_ & _ & _ & _ & _ & EFB).
    rewrite (pto_bytes_unsigned _ EFB). reflexivity.
Qed.

 
Definition ptag_post (x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (pc A : Z) (s out : list Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x10 x11 x13 : word) (m' : mem),
    ms' = MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 pc) fc None m' (seg_rom psegsS)
    /\ munch [(A, A + 20)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ pscellsS m' A (s ++ out).

 
 
 
 
Ltac pxkd mo mn MU WM :=
  repeat match goal with
  | H : mem_inv psegsS mo |- _ => clear H
  | H : pscellsS mo _ _ |- _ => clear H
  | H : rw_cells psegsS mo _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => clear H
  | H : stk psegsS mo ?l ?hh |- _ =>
      first [ let T := fresh "STx" in
              assert (T : stk psegsS mn l hh) by (eapply stk_transport_disjoint; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  | H : rw_cells psegsS mo ?X ?cs |- _ =>
      first [ let T := fresh "RC" in
              assert (T : rw_cells psegsS mn X cs) by (eapply rw_cells_transport; [exact H| exact MU| exact WM| cbn; lia]); clear H
            | clear H ]
  | H : ro_cells psegsS mo ?X ?cs |- _ =>
      first [ let T := fresh "RO" in
              assert (T : ro_cells psegsS mn X cs) by (eapply pro_cells_xport; [exact H| exact MU| cbn; lia]); clear H
            | clear H ]
  end.

Ltac psc_exactd := match goal with H : rw_cells psegsS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => exact H end.

 
Ltac pmaccd MU WM :=
  match type of MU with munch _ ?mo ?mn =>
  match goal with
  | MUA : munch [(?a, ?b); (?c, ?d)] ?m0 mo, WMA : wmono psegsS ?m0 mo |- _ =>
      let T1 := fresh "MUA" in let T2 := fresh "WMA" in
      assert (T1 : munch [(a, b); (c, d)] m0 mn)
        by (eapply munch_trans; [exact MUA| eapply munch_weaken; [| exact MU]]; unfold sub_fp; cbn [outside];
            intros ? HX; decompose [and] HX; repeat split; try exact I; lia);
      assert (T2 : wmono psegsS m0 mn) by (eapply wmono_trans; [exact WMA| exact WM]);
      clear MUA WMA MU WM
  end end.

 
Ltac pu32d SP off :=
  eapply evt_cut;
  [ eapply (p_dsl_ser_u32_spec SP); [assumption| eassumption| lia| assumption| reflexivity| assumption| assumption| assumption| lia| psc_exactd] |];
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let STn := fresh "ST" in let SCn := fresh "SC" in
  intros ms PO; destruct PO as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & STn & SCn);
  unfold pscellsS in SCn;
  rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + off))) by (cbn; lia);
  match type of MUn with munch _ ?mo _ => pxkd mo mN MUn WMn end;
  pmaccd MUn WMn.

 
Ltac pblkd :=
  let ms := fresh "ms" in let PO := fresh "PO" in let mN := fresh "mk" in let MUn := fresh "MU" in let WMn := fresh "WM" in
  let MIn := fresh "MI" in let SCn := fresh "SC" in
  intros ms PO;
  first [ destruct PO as (? & ? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & SCn)
        | destruct PO as (? & ? & ? & ? & ? & mN & -> & MUn & WMn & MIn & SCn)
        | destruct PO as (? & ? & ? & mN & -> & MUn & WMn & MIn & SCn) ];
  unfold pscellsS in SCn;
  match type of MUn with munch _ ?mo _ => pxkd mo mN MUn WMn end;
  pmaccd MUn WMn.

 
Ltac pw32d := match goal with H : rw_cells psegsS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
               first [rewrite lw_loL in H| rewrite ld_loL in H| rewrite Z.add_0_r, ser_u32_swrapL in H] end.
Ltac pi64fd t := match goal with H : rw_cells psegsS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; rewrite (i64_wordsL t) in H by lia end.
Ltac pu64fd x := match goal with H : rw_cells psegsS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
                  rewrite <- app_assoc in H; first [rewrite (u64_wordsL x) in H by lia| rewrite (u64_words'P x) in H by lia] end.
 
Ltac pm32d :=
  apply ser_u32_modL;
  unfold sx32, bv_signed, bv_swrap, bv_wrap, bv_half_modulus, bv_modulus;
  rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
  change (2 ^ Z.of_N 64) with 18446744073709551616; change (2 ^ Z.of_N 32) with 4294967296;
  change (Z.div 18446744073709551616 2) with 9223372036854775808; change (Z.div 4294967296 2) with 2147483648;
  change 18446744073709551615 with (Z.ones 64); rewrite ?Z.land_ones by lia;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2^16) with 65536; change (2^31) with 2147483648; change (2^32) with 4294967296; change (2^64) with 18446744073709551616;
  Z.div_mod_to_equations; lia.
Ltac pschd H := match goal with X : rw_cells psegsS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ => let Y := fresh in rename X into H end.
 
Ltac pi64d t := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 t) in H
      by (rewrite (ser_i64_splitL t) by lia; destruct (Z.ltb_spec t 0); f_equal; pm32d) end.
 
Ltac pu64d x := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_u64 x) in H
      by (rewrite ser_u64_splitL; f_equal; pm32d) end.
 
Ltac pi64ld v := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 v) in H
      by (rewrite ser_i64_long; f_equal; pm32d) end.
 
Ltac pmoded t := let H := fresh "SCx" in pschd H;
  match type of H with context [(?p ++ DslState.ser_u32 ?a) ++ DslState.ser_u32 ?b] =>
    rewrite <- (app_assoc p (DslState.ser_u32 a) (DslState.ser_u32 b)) in H;
    replace (DslState.ser_u32 a ++ DslState.ser_u32 b) with (DslState.ser_i64 t) in H
      by (rewrite (ser_i64_splitL t) by lia; replace (t <? 0) with false by (symmetry; apply Z.ltb_ge; lia); f_equal; pm32d) end.
 
Ltac pu32gd x := let H := fresh "SCx" in pschd H;
  match type of H with context [?p ++ DslState.ser_u32 ?a] =>
    replace (DslState.ser_u32 a) with (DslState.ser_u32 x) in H by pm32d end.

 
 
 
 
Lemma pcells_byte : forall (m : mem) (A : Z) (s acc : list Z) (b hv : Z),
  acc = firstn (Z.to_nat 4194304) s ->
  ((zlength acc < 4194304 /\ Z_to_bv 64 hv = Z_to_bv 64 (Z.lxor (fnv64 acc) b * 1099511628211)
    /\ rw_cells psegsS m A [C8 (Z_to_bv 64 hv); C8 (Z_to_bv 64 (zlength acc + 1));
                           C4 (Z_to_bv 64 (if zlength s <=? 4194304 then 0 else 1))])
   \/ (zlength acc = 4194304
       /\ rw_cells psegsS m A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 1)])) ->
  pscellsS m A (s ++ [b]).
Proof.
  intros m A s acc b hv -> CASES. unfold pscellsS.
  eapply (p_cells_convS (Z.to_nat 4194304) m A s [b] 1); [rewrite Z2Nat.id by lia; reflexivity| reflexivity| lia|].
  destruct CASES as [(R & HV & C)|(E & C)].
  - left. split; [lia|].
    replace (Z_to_bv 64 (fnv64 (firstn (Z.to_nat 4194304) s ++ [b]))) with (Z_to_bv 64 hv); [exact C|].
    rewrite HV. symmetry. rewrite fnv64_snocL. unfold fnv_step, m64, ones64, fnv_prime.
    change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones, Z_to_bv_mod64', Z.mul_comm by lia. reflexivity.
  - right. exists 0. split; [lia|]. split; [lia|].
    change (firstn (Z.to_nat 0) [b]) with (@nil Z). rewrite app_nil_r, Z.add_0_r. exact C.
Qed.

 
Lemma zlen_acc_app : forall (s bz : list Z),
  zlength (firstn (Z.to_nat 4194304) (s ++ bz)) = Z.min 4194304 (zlength (firstn (Z.to_nat 4194304) s) + zlength bz).
Proof.
  intros s bz. unfold zlength. rewrite !length_firstn, length_app. lia.
Qed.

 
Lemma zlen_acc_byte : forall (s acc : list Z) (b : Z), acc = firstn (Z.to_nat 4194304) s ->
  zlength (firstn (Z.to_nat 4194304) (s ++ [b])) = Z.min 4194304 (zlength acc + 1).
Proof. intros s acc b ->. rewrite zlen_acc_app. reflexivity. Qed.

 
Ltac sh22 := change 18446744073709551615 with (Z.ones 64) in *; rewrite ?Z.land_ones in * by lia;
             rewrite ?Z.shiftr_div_pow2 in * by lia; Z.div_mod_to_equations; lia.

 
Ltac pbyte_fold s acc b EACC tac :=
  match goal with H : rw_cells psegsS _ ?A [C8 (Z_to_bv 64 ?hv); C8 (Z_to_bv 64 (zlength acc + 1)); C4 _] |- _ =>
    apply (pcells_byte _ A s acc b hv EACC); left; split; [lia| split; [tac| exact H]] end.
Ltac pbyte_cap s acc b EACC :=
  match goal with H : rw_cells psegsS _ ?A [C8 (Z_to_bv 64 (fnv64 acc)); C8 (Z_to_bv 64 (zlength acc)); C4 (Z_to_bv 64 1)] |- _ =>
    apply (pcells_byte _ A s acc b (fnv64 acc) EACC); right; split; [lia| exact H] end.
