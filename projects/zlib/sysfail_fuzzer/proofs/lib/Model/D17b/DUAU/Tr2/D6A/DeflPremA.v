(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflPremA to the zlib scripted driver library from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams_kit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

 
Definition CFG_TBL_A : Z := AddrAU.d_configuration_table.
Definition cfg_funcA (l : Z) : Z :=
  if l =? 0 then AddrAU.f_deflate_stored else if l <=? 3 then AddrAU.f_deflate_fast else AddrAU.f_deflate_slow.

 
Definition relro_noneA (m : word -> option byte) : Prop :=
  forall i, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= i < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI ->
    m (Mem.wa i) = None.

Section P. Context {rc : runConstT}.
   
  Definition dcfg_okA (m : word -> option byte) : Prop := relro_noneA m /\ shz0 psegs m CFG_TBL_A 160.

   
  Lemma relro_rdnA : forall m a, relro_noneA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO <= a ->
    a + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI ->
    rdn s6a_segs m (zw a) 8 = rdn s6a_segs (fun _ => None) (zw a) 8.
  Proof.
    intros m a HR A1 A2. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI in *.
    apply PropExec.rdn_ext; [rewrite u_zw_small by lia; lia|].
    intros x Hx. rewrite u_zw_small in Hx by lia.
    rewrite <- (Z_to_bv_bv_unsigned x). apply (HR (bv_unsigned x)).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI. lia.
  Qed.

  


  Lemma cfg_func_cellA : forall m l, 0 <= l <= 9 -> relro_noneA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell s6a_segs m (CFG_TBL_A + 16 * l + 8) 8 (cfg_funcA l).
  Proof.
    intros m l Hl HR.
    pose proof (relro_rdnA m) as E.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell. unfold CFG_TBL_A.
    rewrite E by (exact HR || (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_LO,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_HI; lia)).
    assert (Hl' : l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9) by lia.
    destruct Hl' as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
      (etransitivity; [vm_compute; reflexivity|]); f_equal;
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.STower.bytes_eq_of_unsigned'; vm_compute; reflexivity.
  Qed.

   
  Definition aslice_okA (m : word -> option byte) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (P n : Z) : Prop :=
    shz psegs m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P n
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG P n.

   
  Fixpoint nul_lenA (l : list Z) : nat :=
    match l with [] => O | b :: l' => if b =? 0 then O else Datatypes.S (nul_lenA l') end.

   
  Definition gzx_shA (m : word -> option byte) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
      (G E N C : Z) (h : gz_header) : Prop :=
    aslice_okA m RNG G 80
    /\ (E <> 0 -> 0 < Z.land (gzh_extra_len h) 65535 -> aslice_okA m RNG E (Z.land (gzh_extra_len h) 65535))
    /\ (forall l, gzh_name h = Some l -> aslice_okA m RNG N (Z.of_nat (nul_lenA l) + 1))
    /\ (forall l, gzh_comment h = Some l -> aslice_okA m RNG C (Z.of_nat (nul_lenA l) + 1))
     
    /\ (E <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG E 0).
End P.
