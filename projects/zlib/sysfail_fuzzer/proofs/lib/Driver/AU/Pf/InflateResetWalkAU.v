(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A13_walk SA_A15_walk SA_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A09_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP ASegKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_hset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import InflateResetLabelsAU.
Ltac kmem13A K m :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
    lazymatch goal with M : munch _ m mf |- _ =>
      lazymatch goal with W : wmono psegsAUS m mf |- _ =>
        lazymatch goal with I : mem_inv psegsAUS mf |- _ =>
          eapply (K mf); [exact M| exact W| exact I| ] end end end end.

Section Start.
  Context {rc : runConstT}.
  Variables (FR : bvmap 5 word) (fc : bv 32).
  Variables (S1 vA : Z).                     

  Lemma initialize : forall (Q : machine_state -> Prop) (RNG : footprint) (w0 : word) (m : mem)
      (x1 x2 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= S1 -> S1 + 120 <= 2^64 -> S1 mod 8 = 0 -> mem_inv psegsAUS m -> rw_cells psegsAUS m (S1 + 112) [C8 w0] ->
    rng RNG (S1 + 112) 8 ->
    (forall m', munch [(S1 + 112, S1 + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       rw_cells psegsAUS m' (S1 + 112) [C8 (wz 0)] ->
       evtF psegsAUS RNG Q (MS (mkR (wz WI) x2 x3 x4 x5 x6 x7 x8 (wz S1) x27 (wz (S1 + 112)) x12 x13 x14 x15 x16 x17
                                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            FR (wz AddrAUS.f_want_inf) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz S1) x10 x11 x12 x13 x14 x15 x16 x17
                              x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         FR (wz ENTRY) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31. intros S0 SB S8 MI C RS K. unfold ENTRY, WI in *.
    pose proof (munch_refl [(S1 + 112, S1 + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    do 4 zstep.
    kmem13A K m. assumption.
  Qed.

End Start.
Lemma low_word : forall m a n, rw_cells psegsAUS m a [C8 (wz n)] ->
 rw_cells psegsAUS m a [C1 (Z_to_bv 8 n);CB 7 (Z_to_le_bytes 7 (n ≫ 8))].
Proof.
 intros m a n [[wf atw] writable]. cbn [cells_bytes cbytes] in atw. rewrite SA_A15_walk.le8_Z_to_bvSA in atw.
 split;[split|exact writable]. split;[exact I|split;[reflexivity|exact I]]. cbn [cells_bytes cbytes Z_to_le_bytes app] in atw |- *. exact atw.
Qed.
Lemma low_which b : 0<=b<256 -> wz (Z.land b 1)=wz (b mod 2).
Proof. intros. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity. Qed.
Lemma low_base b : 0<=b<256 -> wz (Z.land b 7)=wz (b mod 8).
Proof. intros. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.
Section Steps.
Context {rc:runConstT}. Variables (FR:bvmap 5 word) (fc:bv 32).
Lemma which_read (Q:machine_state->Prop)(R:footprint) (V pv:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR (wz WHICH) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 (wz V) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz V) x28 x29 x30 x31) FR (wz WI) fc None m (seg_rom psegsAUS)).
Proof.
 intro k;unfold WI,WHICH in *;do 3 zstep;exact k.
Qed.
Lemma dispatch (Q:machine_state->Prop)(R:footprint) (sp V pv n b:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 0<=sp ->
 sp+128<=2^64 ->
 sp mod 8=0 ->
 0<=pv<2^64 ->
 0<=b<256 ->
 mem_inv psegsAUS m ->
 rw_cells psegsAUS m (sp+112) [C8(wz n)] ->
 rng R (sp+112) 8 ->
 (pv=0 -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 2) (wz pv) x23 x24 x25 x26 (wz V) x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
 (forall y11:word,pv<>0 -> b mod 2=0 -> evtF psegsAUS R Q (MS (mkR (wz IR) x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz pv) y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 0) (wz pv) (wz (DslZlib.WB_OF n)) x24 x25 x26 (wz V) x28 x29 x30 x31) FR (wz AddrAUS.f_inflateReset) fc None m (seg_rom psegsAUS))) ->
 (forall y11:word,pv<>0 -> b mod 2=1 -> evtF psegsAUS R Q (MS (mkR (wz BASE) x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz V) y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz 1) (wz pv) (wz (DslZlib.WB_OF n)) x24 x25 x26 (wz V) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 (wz sp) (wz b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 x24 x25 x26 (wz V) x28 x29 x30 x31) FR (wz WHICH) fc None m (seg_rom psegsAUS)).
Proof.
 intros lower ceiling aligned pr br mi hn sr null ordinary changed. unfold WHICH,BASE,IR,SAU_DEPI in *.
 zstep;destruct (Z.eq_dec pv 0) as [->|nz].
 - brF_f B0;do 3 zstep;exact (null eq_refl).
 - brF_t B0. pose proof (low_word _ _ _ hn) as byte. zstep;clear byte. zstep;zstep.
   rewrite ?(SA_A15_walk.wb_lbu64SA n),?(SA_A15_walk.wb_lbu64SAm n),?(low_which b br).
   destruct (Z.eq_dec (b mod 2) 0) as [zero|one].
   + rewrite zero. zstep;brF_t B1;do 2 zstep;eapply ordinary;assumption.
   + assert (eq:b mod 2=1) by (pose proof (Z.mod_pos_bound b 2 ltac:(lia));lia).
     rewrite eq. zstep;brF_f B1;do 3 zstep;eapply changed;assumption.
Qed.
Lemma mode_read (Q:machine_state->Prop)(R:footprint) (V b:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31:word) :
 0<=b<256 ->
 (evtF psegsAUS R Q (MS (mkR (wz MODE) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (b mod 8)) x25 x26 (wz V) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_u8) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz b) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz V) x28 x29 x30 x31) FR (wz BASE) fc None m (seg_rom psegsAUS)).
Proof.
 intros bnd k;unfold MODE,BASE in *;do 3 zstep;rewrite ?(low_base b bnd);exact k.
Qed.
Lemma reset_join (Q:machine_state->Prop)(R:footprint) (v:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz v) x26 x27 x28 x29 x30 x31) FR (wz JOIN) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz IR) fc None m (seg_rom psegsAUS)).
Proof.
 intro done;unfold IR,JOIN in *;do 2 zstep;exact done.
Qed.
Lemma after_reset2 (Q:machine_state->Prop)(R:footprint) (v V pv wb:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x25 x26 x28 x29 x30 x31:word) :
 -2^31<=v<2^31 ->
 (v<>0 -> evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 (wz wb) (wz v) x26 (wz V) x28 x29 x30 x31) FR (wz JOIN) fc None m (seg_rom psegsAUS))) ->
 (v=0 -> evtF psegsAUS R Q (MS (mkR (wz HSET) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz 4) (wz pv) (wz pv) (wz (wb+64)) x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 (wz wb) (wz 0) x26 (wz V) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_hset) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz v) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 (wz pv) x23 (wz wb) x25 x26 (wz V) x28 x29 x30 x31) FR (wz IR2) fc None m (seg_rom psegsAUS)).
Proof.
 intros bound bad good;unfold IR2,JOIN,HSET in *;zstep;zstep.
 destruct (Z.eq_dec v 0) as [->|nz].
 - brF_f B0;do 6 zstep;exact (good eq_refl).
 - brF_t_by B0 ltac:(first [lia|apply (SA_A13_walk.land64_nz13 v);[lia|exact nz|exact B0]]);exact (bad nz).
Qed.
Lemma filed (Q:machine_state->Prop)(R:footprint) (wb:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz wb) (wz wb) (wz 0) x26 x27 x28 x29 x30 x31) FR (wz JOIN) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz wb) x25 x26 x27 x28 x29 x30 x31) FR (wz HSET) fc None m (seg_rom psegsAUS)).
Proof.
 intro done;unfold JOIN,HSET in *;do 2 zstep;exact done.
Qed.
Lemma note (Q:machine_state->Prop)(R:footprint) (which wb v V:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x24 x26 x28 x29 x30 x31:word) :
 (evtF psegsAUS R Q (MS (mkR (wz NOTE) x2 x3 x4 x5 x6 x7 x8 x9 (wz V) (wz FMT) (wz which) (wz wb) (wz v) x15 x16 x17 x18 x19 x20 (wz which) x22 (wz wb) x24 (wz v) x26 (wz V) x28 x29 x30 x31) FR (wz AddrAUS.f_dsl_note) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz which) x22 (wz wb) x24 (wz v) x26 (wz V) x28 x29 x30 x31) FR (wz JOIN) fc None m (seg_rom psegsAUS)).
Proof.
 intro done;unfold JOIN,NOTE,FMT in *;do 7 zstep;exact done.
Qed.
Lemma finish (Q:machine_state->Prop)(R:footprint) (v:Z) (m:mem) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31:word) :
 -2^31<=v<2^31 ->
 (evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz (if v=?0 then 0 else 1)) x22 x23 x24 (wz v) x26 x27 x28 x29 x30 x31) FR (wz SAU_DEPI) fc None m (seg_rom psegsAUS))) ->
 evtF psegsAUS R Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 (wz v) x26 x27 x28 x29 x30 x31) FR (wz NOTE) fc None m (seg_rom psegsAUS)).
Proof.
 intros bound done;unfold NOTE,SAU_DEPI in *;do 2 zstep.
 change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616. rewrite (SU_A09_walk.snez_rcU9 v bound);exact done.
Qed.
End Steps.
