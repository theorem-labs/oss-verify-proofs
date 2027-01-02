(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA SASpFrame SASpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Seg Require SA_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.

Definition weight (kind tag : Z) : Z :=
  if negb (tag =? 0) && ((kind =? 0) || (DslBytes.m32 tag =? kind)) then 1 else 0.

Fixpoint count (kind : Z) (rows : list (Z * Z * Z)) : Z :=
  match rows with [] => 0 | (tag,_,_) :: rest => weight kind tag + count kind rest end.

Lemma weight_range kind tag : 0 <= weight kind tag <= 1.
Proof. unfold weight. destruct (_ && _)%bool; lia. Qed.

Lemma count_range kind rows : 0 <= count kind rows <= Z.of_nat (length rows).
Proof.
  induction rows as [|[[tag ptr] size] rows IH]; cbn [count length]; [lia|].
  pose proof (weight_range kind tag). lia.
Qed.

Lemma machine_weight kind tag : 0 <= kind < 256 -> 0 <= tag < 2^31 ->
  Z.land (Z.b2z (0 <? tag)) (Z.lor (Z.b2z (kind <? 1)) (Z.b2z (Z.lxor tag kind <? 1))) = weight kind tag.
Proof.
  intros K T. unfold weight. rewrite DslBytes.m32_mod.
  change DslBytes.two32 with (2^32). rewrite Z.mod_small by lia.
  assert (NX : 0 <= Z.lxor tag kind) by (apply Z.lxor_nonneg; lia).
  assert (E : (Z.lxor tag kind <? 1) = (tag =? kind)).
  { rewrite <- zb_lxor_eqb0. destruct (Z.ltb_spec (Z.lxor tag kind) 1), (Z.eqb_spec (Z.lxor tag kind) 0); try reflexivity; lia. }
  rewrite E. replace (0 <? tag) with (negb (tag =? 0))
    by (destruct (Z.ltb_spec 0 tag), (Z.eqb_spec tag 0); try reflexivity; lia).
  replace (kind <? 1) with (kind =? 0) by (destruct (Z.ltb_spec kind 1), (Z.eqb_spec kind 0); try reflexivity; lia).
  destruct (tag =? 0), (kind =? 0), (tag =? kind); reflexivity.
Qed.

Section Loop.
  Context {rc : runConstT}.

  Lemma run (F : actxA) SPE (RNG : ExecF.footprint) (Q : machine_state -> Prop)
      (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x15 x16 x17 x19 x21 x28 x29 x30 x31 : word) (kind : Z)
      (rows : list (Z * Z * Z)) :
    0 <= kind < 256 -> AddrAS.img_hi <= V_A F -> V_A F + VSIZE <= 2^64 ->
    rng RNG (V_A F) VSIZE -> mem_inv psegsAS m ->
    forall acc hA (x11 x13 x14 : word),
    (1 <= length rows)%nat -> 0 <= acc -> acc + Z.of_nat (length rows) <= 16 -> Forall h_wf rows ->
    hA + 24 * Z.of_nat (length rows) = V_A F + 576 -> rw_cells psegsAS m hA (hcells rows) ->
    (forall (y10 y11 y13 y14 : word), ExecF.evtF psegsAS RNG Q
      (MS (lregsSA F SPE x1 x5 x6 x7 y10 y11 (wz kind) y13 y14 x15 x16 x17 x19 (wz (acc + count kind rows)) x21 x28 x29 x30 x31)
        FR (wz (addr! (AddrAS.f_target_run + 0xcb8))) fc None m (seg_rom psegsAS))) ->
    ExecF.evtF psegsAS RNG Q
      (MS (lregsSA F SPE x1 x5 x6 x7 (wz hA) x11 (wz kind) x13 x14 x15 x16 x17 x19 (wz acc) x21 x28 x29 x30 x31)
        FR (wz (addr! (AddrAS.f_target_run + 0xc90))) fc None m (seg_rom psegsAS)).
  Proof.
    intros KK VI VB RV MI. unfold VSIZE in *.
    induction rows as [|[[tag ptr] size] rows IH]; intros acc hA x11 x13 x14 LEN A0 A16 HW END ROW K; [cbn in LEN; lia|].
    unfold lregsSA in K |- *. cbn [length] in LEN, A16, END.
    pose proof (Forall_inv HW) as tr. cbn in tr. unfold zi31, zu64 in tr.
    pose proof (Forall_inv_tail HW) as rest.
    change (hcells ((tag,ptr,size) :: rows)) with (hcells ([] ++ (tag,ptr,size) :: rows)) in ROW.
    apply (proj1 (hcells_split3 psegsAS m hA [] (tag,ptr,size) rows)) in ROW as (_ & head & tail).
    cbn [length] in head,tail. replace (hA + 24 * Z.of_nat 0) with hA in head by lia.
    replace (hA + 24 * Z.of_nat 0 + 24) with (hA+24) in tail by lia.
    unfold hcell in head.
    zstep. rewrite (sx32_small tag) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    rewrite (machine_weight kind tag KK ltac:(lia)).
    pose proof (weight_range kind tag) as inc. rewrite (swrap32_id (acc + weight kind tag)) by lia.
    zstep. cbn [count] in K.
    destruct rows as [|e rows'].
    - cbn [length Z.of_nat] in END. brF_f Br. clear Br. cbn [count] in K.
      rewrite Z.add_0_r in K. apply K.
    - cbn [length] in END,A16. brF_t Br. clear Br.
      eapply (IH (acc + weight kind tag) (hA+24)); [cbn; lia|lia|cbn in *; lia|exact rest|cbn in *; lia|exact tail|].
      intros. rewrite <- Z.add_assoc. apply K.
  Qed.
End Loop.
