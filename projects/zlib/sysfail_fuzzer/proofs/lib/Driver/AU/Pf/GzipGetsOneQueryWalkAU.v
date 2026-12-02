(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzipGetsOneContextAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition SA43_Q2 : Z := (addr! (AddrAUS.f_dsl_step + 0x484)).    
Definition SA43_Q3S : Z := (addr! (AddrAUS.f_dsl_step + 0x49c)).   

 
Local Ltac zat43 a :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ ?pg _ _ _ _) =>
    assert_succeeds (assert (bv_unsigned pg = a) by (vm_compute; reflexivity)) end.
Local Ltac zuntil43 a := do 32 (tryif zat43 a then idtac else zstep); zat43 a.

Local Ltac rn43A m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
    first [lazymatch goal with H : mem_inv psegsAUS mx |- _ => rename H into MI1 end | idtac "noMI"];
    first [lazymatch goal with H : munch _ m mx |- _ => rename H into MU1 end | idtac "noMU"];
    first [lazymatch goal with H : wmono psegsAUS m mx |- _ => rename H into WM1 end | idtac "noWM"]
  end.

 
Lemma seqz_val43A : forall rv, 0 <= rv < 2^64 -> Z.b2z (rv mod 18446744073709551616 <? 1) = if rv =? 0 then 1 else 0.
Proof.
  intros rv R. rewrite Z.mod_small by lia.
  destruct (Z.eqb_spec rv 0) as [->|NZ]; [reflexivity|].
  replace (rv <? 1) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Section SA43WalkQ.
  Context {rc : runConstT}.

   
  Lemma sa43_q1 : forall (Q : machine_state -> Prop) (RNG : footprint) (SFB q : Z) (sb : bv 8) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= q < 2^64 -> 0 <= SFB -> SFB + 32 <= 2^64 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (SFB + 26) [C1 sb] ->
    rng RNG (SFB + 26) 1 ->
    (forall m', munch [(SFB + 26, SFB + 27)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 26) [C1 (Z_to_bv 8 4)] ->
       evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz 4) x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 (wz q) x22 x23 x24 (wz (if q =? 0 then 1 else 0)) x26 x27 x28 x29 x30 x31)
                            FR (wz SA43_Q2) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz q) x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_GETS) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros QR S0 S1 MI C RS K. unfold SA43_RET_GETS, SA43_Q2 in *.
    pose proof (munch_refl [(SFB + 26, SFB + 27)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    zuntil43 (addr! (AddrAUS.f_dsl_step + 0x484)).
    first [ rewrite (seqz_val43A q QR)
          | match goal with |- context [Z.b2z ?cnd] =>
              replace (Z.b2z cnd) with (if q =? 0 then 1 else 0)
                by (rewrite ?Z.mod_small by lia; destruct (Z.eqb_spec q 0) as [E0|NZ];
                    [ rewrite ?E0; reflexivity
                    | first [ (replace cnd with false by (symmetry; apply Z.ltb_ge; lia); reflexivity)
                            | (rewrite (seqz_val43A q QR), (proj2 (Z.eqb_neq q 0) NZ); reflexivity) ] ])
            end
          | idtac ].
    rn43A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 26) _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "Q1GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  
  Lemma sa43_q2 : forall (Q : machine_state -> Prop) (RNG : footprint) (L : Z) (w pw : word) (m : mem) (FR : bvmap 5 word)
      (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= L -> L + 4 <= 2^64 -> L mod 4 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m L [C4 w] -> rng RNG L 4 ->
    (forall m', munch [(L, L + 4)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' L [C4 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA43_RET_ERR) x2 x3 x4 x5 x6 x7 x8 x9 pw (wz L) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x24 pw (wz L) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzerror) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x24 pw (wz L) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_Q2) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros L0 L1 L4 MI C RS K. unfold SA43_Q2, SA43_RET_ERR in *.
    pose proof (munch_refl [(L, L + 4)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    zuntil43 constr:(AddrAUS.f_gzerror).
    rn43A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx L _ |- _ => rename H into C1 end | idtac "noC"] end.
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "Q2GOAL"; match goal with |- ?G => idtac G end; fail 1].
  Qed.

  
  Lemma sa43_q3 : forall (Q : machine_state -> Prop) (RNG : footprint) (L SFB e : Z) (sb : bv 8) (pw : word) (m : mem)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    -2^31 <= e < 2^31 -> 0 <= L -> L + 4 <= 2^64 -> L mod 4 = 0 -> 0 <= SFB -> SFB + 32 <= 2^64 ->
    mem_inv psegsAUS m -> rw_cells psegsAUS m L [C4 (wz e)] -> rw_cells psegsAUS m (SFB + 26) [C1 sb] ->
    rng RNG L 4 -> rng RNG (SFB + 26) 1 ->
    (forall m', munch [(SFB + 26, SFB + 27)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (SFB + 26) [C1 (Z_to_bv 8 (-8))] ->
       evtF psegsAUS RNG Q (MS (mkR (wz SA43_RET_EOF) x2 x3 x4 x5 x6 x7 x8 x9 pw x11 x12 x13 x14 x15 x16 x17
                                 x18 (wz SFB) x20 x21 x24 pw (wz e) x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_gzeof) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
                              x18 (wz SFB) x20 x21 x24 pw (wz L) x25 x26 x27 x28 x29 x30 x31)
                         FR (wz SA43_RET_ERR) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros ER L0 L1 L4 S0 S1 MI CE C RE RS K. unfold SA43_RET_ERR, SA43_Q3S in *.
    pose proof (munch_refl [(SFB + 26, SFB + 27)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    
    zuntil43 (addr! (AddrAUS.f_dsl_step + 0x49c)).
    first [rewrite (sx32_small e) by lia | idtac].
     
    first [replace (wz (-8)) with (wz 18446744073709551608) by (apply bv_eq; reflexivity) | idtac].
    
    zuntil43 constr:(AddrAUS.f_gzeof).
    first [rewrite (sx32_small e) by lia | idtac].
    repeat rewrite Z.add_0_r.
    rn43A m.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mx _) =>
      first [lazymatch goal with H : rw_cells psegsAUS mx (SFB + 26) _ |- _ => rename H into C1 end | idtac "noC"] end.
    assert (E8a : Z_to_bv 8 18446744073709551608 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    assert (E8b : Z_to_bv 8 248 = Z_to_bv 8 (-8)) by (apply bv_eq; reflexivity).
    first [rewrite E8a in C1 | rewrite E8b in C1 | idtac].
    first [eapply K; [exact MU1| exact WM1| exact MI1| exact C1]
          | idtac "Q3GOAL"; match type of C1 with ?T => idtac "C1:" T end; match goal with |- ?G => idtac G end; fail 1].
  Qed.
End SA43WalkQ.
