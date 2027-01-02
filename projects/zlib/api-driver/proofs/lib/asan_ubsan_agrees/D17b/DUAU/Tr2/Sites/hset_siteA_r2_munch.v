(*                      (                           ;            's                       a SEPARATE SIBLING, the placed
   ed.1 unchanged;              's GAP       ,                       ): AU SITE hset_siteA_r2_munch, the sibling of the placed
   sites/au/hset_siteA_r2 (ed.1, md5         , Required, not copied:    ). Tree path D17b/DUAU/Tr2/Sites/hset_siteA_r2_munch.v,
   module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2_munch.
   Use as a Section Hypothesis named HSETm : hset_siteA_r2_stmtm librep hp AI glob_shzA.
   WHY: ed.1's post keeps only presFA AI F (winVA F) m m'; a caller that reads memory outside V and the stack after the call
   (arm 10 reads its stream's cursors at pv + 8 / pv + 32, and the slot's z_stream lies in an arena block, which winVA does
   not keep) needs the call's own frame fact. The contract sites/au/dsl_hset_specA_r2 (dsl_hset_postA) states it:
   dsl_hset writes V's 16 handle slots and its own 16-byte frame below sp, nothing else.
   THE TEXT: hset_postA_r2m = ed.1's hset_postA_r2 word for word with TWO conjuncts more at its m',
   munch [(V_A F + 192, V_A F + 576); (ac_sp F - 16, ac_sp F)] m m' and wmono psegs m m'; hset_siteA_r2_stmtm = ed.1's
   hset_siteA_r2_stmt word for word (the same premises, in the same order) with hset_postA_r2m in its post; and the lemma
   hset_siteA_r2_stmtm_to_stmt : stmtm -> ed.1's stmt (drop the two conjuncts), so a proof of stmtm also gives ed.1.
   ed.1's local notation hset_c (V's cell record with slot [slot] re-filed) is restated here as the same local notation.
   Nothing else differs; no new premise. Statement only (and the one weakening lemma). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.   (* set_nth *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require deflate_push_siteA_r2.   (* MemInvAcR *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require hset_siteA_r2.   (* ed.1: hset_postA_r2, hset_siteA_r2_stmt, A_DSL_HSET_r2 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section HsetSiteAm.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** ed.1's local notation, restated *)
  Local Notation hset_c c slot k p n :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth (N.to_nat slot) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h c) (k, p, n))).

  (** ed.1's post with the call contract's two conjuncts more at its m' *)
  Definition hset_postA_r2m (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
      (slot : N) (e' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle DslZlib.zobj) (pv : Z)
      (FR : bvmap 5 word) (fc : bv 32) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31 : word) (ms' : machine_state) : Prop :=
    let d' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e') in
    let c' := hset_c c slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e') pv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e') in
    exists (y1 y5 y6 y7 y10 y11 y15 y16 y17 y28 y29 : word) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 x8 x9 y10 y11
                   (wz pv) (wz pv) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e')) y15 y16 y17
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 x30 x31) FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
      /\ MemInvAc librep hp AI glob_shzA F RNG d' s m' c'
      /\ pws c' = pws c
      /\ presFA AI F (winVA F) m m'
      (* the two conjuncts more (dsl_hset_specA_r2's dsl_hset_postA) *)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(V_A F + 192, V_A F + 576); (ac_sp F - 16, ac_sp F)] m m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m'.

  (** ed.1's statement with hset_postA_r2m in its post; the same premises, in the same order *)
  Definition hset_siteA_r2_stmtm : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (e' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.handle DslZlib.zobj) (pv : Z)
           (x1 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG ->
      deflate_push_siteA_r2.MemInvAcR librep hp AI glob_shzA
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) e'))
        F RNG d s m c ->
      (slot < 16)%N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0 = pv ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)
        = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e' ->
      (forall j, (j < slot)%N ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)
           = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j (pws c) 0 <> pv) ->
      hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e') pv -> 0 <= pv < 2^64 ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e' < 2^64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e' < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (hset_postA_r2m F RNG d s m c slot e' pv FR fc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (V_A F)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e')) (wz pv) (wz pv)
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e')) x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz hset_siteA_r2.A_DSL_HSET_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).

  (** ed.1's statement follows (drop the two conjuncts) *)
  Lemma hset_siteA_r2_stmtm_to_stmt : hset_siteA_r2_stmtm -> hset_siteA_r2.hset_siteA_r2_stmt librep hp AI glob_shzA.
  Proof.
    unfold hset_siteA_r2_stmtm, hset_siteA_r2.hset_siteA_r2_stmt. intros Hm. intros.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono; [eapply Hm; eassumption|].
    intros ms' P. unfold hset_postA_r2m in P. unfold hset_siteA_r2.hset_postA_r2. cbv zeta in P |- *.
    destruct P as (y1 & y5 & y6 & y7 & y10 & y11 & y15 & y16 & y17 & y28 & y29 & m' & E & MC & PW & PR & _ & _).
    exists y1, y5, y6, y7, y10, y11, y15, y16, y17, y28, y29, m'. tauto.
  Qed.
End HsetSiteAm.
