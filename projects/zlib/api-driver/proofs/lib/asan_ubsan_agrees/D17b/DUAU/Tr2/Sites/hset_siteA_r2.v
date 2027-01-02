(*                      (                           ;            's YES to the shape       , event         ;         R3,    ,
       ,    ,    ): AU SITE hset_siteA_r2, the ASan+UBSan (AU) arm-level twin of          's UBSan site                  (11-15
   D17b/DU/Sp/A_hset.v l.53-70, hset_siteA), carried to the AU vocabulary D17b/DUAU/Tr2 over the FREE librep / hp. Tree path
   D17b/DUAU/Tr2/Sites/hset_siteA_r2.v, module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.hset_siteA_r2.
   Use as a Section Hypothesis named hset_siteA_r2 : hset_siteA_r2_stmt librep hp AI glob_shzA.
   THE SITE: dsl_hset(V, kind, p, p, n) called from an inlined arm at sp = ac_sp F (r2 AU arm 10: the jal at target_run+0x1e14,
   ra +0x1e18, a1 = K_DEF = 3, a2 = a3 = the slot's stream word, a4 = hn | DEF_USED; arm 4 (           ) at target_run+0xbf4
   likewise). dsl_hset re-files V's FIRST (kind, p) triple's p and n; it is slot [slot]'s when no earlier slot of that kind
   holds the word p (FIRST, the DU twin's premise). The code is the 11-15 AU one (BYTECMP      ;            's
   sites/au/dsl_hset_specA_r2 contract: a 16-byte frame, writes V's 16 handle slots and its frame; x1 x5..x7 x10 x11 x15..x17
   x28 x29 written, the rest kept).
   Against the DU twin (each forced by the AU build):
   - the invariant: in, deflate_push_siteA_r2's MemInvAcR d' (MemInvAc with librep at the re-filed [d'], every other conjunct
     at the old [d]: V's cell record still holds the old n), imported (   ); out, MemInvAc at [d'] with V's cell re-filed (the
     DU twin's VAT / vm_rel / vmc_wf at the re-filed record, inside MemInvAc); presFA AI over winVA in place of munch over V's
     h range; actx_siteA / fpA; evtF over RNG with a post (the AU sites' form);
   - dsl_hset's 16-byte frame lies inside MemInvAc's ARM_STACK_A window (no extra premise).
   n' is a parameter (h_n e'), not tied to the old n (                  ). The model's hstore is the arm's own step: this site is
   V-level, as the DU twin. Nothing else differs; nothing is stronger. Statement only. *)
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
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DSL_HSET_r2 : Z := AddrAU.f_dsl_hset.

Section HsetSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** V's cell record with slot [slot] re-filed (the DU twin's, written out: no second constant,    ) *)
  Local Notation hset_c c slot k p n :=
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.set_h c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.KitFacts.set_nth (N.to_nat slot) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_h c) (k, p, n))).

  (** the post: back at the arm's return address (ret_pc x1) with sp, gp, tp and the callee-saved registers, a2 = a3 = p,
      a4 = n kept; the invariant at the re-filed D-state with V's cell re-filed; the words unchanged; the arm-level
      preservation over V *)
  Definition hset_postA_r2 (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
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
      /\ presFA AI F (winVA F) m m'.

  (** THE SITE: dsl_hset(V, kind, p, p, n) from an inlined arm at sp = ac_sp F, at the split invariant a library call that
      re-files slot [slot] leaves (deflate_push_siteA_r2.MemInvAcR) *)
  Definition hset_siteA_r2_stmt : Prop :=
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
      (* FIRST (the DU twin's): no earlier slot of that kind holds the word p *)
      (forall j, (j < slot)%N ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty)
           = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN j (pws c) 0 <> pv) ->
      hp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p e') pv -> 0 <= pv < 2^64 ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e' < 2^64 -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e' < 2^31 ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (hset_postA_r2 F RNG d s m c slot e' pv FR fc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x30 x31)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (V_A F)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind e')) (wz pv) (wz pv)
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n e')) x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DSL_HSET_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End HsetSiteA.
