(* EDITION 3 (                    ; SUPERSEDES                                 ;            's                     ,
   option (B)): the two cells' lower band bounds `ac_fr F + 32 <= pp` / `ac_fr F + 32 <= pb` become `ac_fr F + 64 <= pp` /
   `ac_fr F + 64 <= pb`. Why: the call law's slice_okA needs a 64-aligned window of writable shadow around each cell; ed.2's
   shw premise covers [ac_fr F + 32, ac_fr F + 480) and actx_siteA gives only ac_fr F mod 32 = 0, so a cell in
   [ac_fr F + 32, ac_fr F + 64) with ac_fr F mod 64 = 0 has its window start at ac_fr F, below the band. From ac_fr F + 64 the
   window start 64 * (pp / 64) >= ac_fr F + 32. Known users meet it (             AU_A09 at F + 176 / 192, AU_A11 at
   F + 208 / 224, AU_A04 at F + 128 / 144); each user must show it at its call. Everything else byte-identical to ed.2
   (                ). *)
(* EDITION 2 (                    ; SUPERSEDES                                 ;            's                     ): ONE premise
   added right after `shz psegs m pb 4 ->`, the locals band's shadow writable (ShadowWrA.shw over [ac_fr F + A_TR_LOCALS,
   + A_TR_LOCALS_N)), deflateGetDictionary ed.2's premise word for word: the call law ZdStmt2A.deflatePending_stmtA asks
   slice_okA of the two cells, whose asan_win needs a 64-aligned window of WRITABLE shadow; ed.1 gives only shz and MemInvAc
   has no shw over target_run's fake-frame locals band (evidence                                                                 ).
   Behind it: the AHEAP law FKSHW (        's fkshw_I and its band kit lemma). Plus its Require line (ShadowWrA ASpFrame);
   the rest byte-identical to ed.1 (                ). ROOTS: ed.1 users AU_A11 (         , published, not counted) and
   AU_A04 (not done); no counted row uses ed.1 (           ). *)
(*                             (                                     ;            's word       ;         R3, R7,    ,     ,
      ,    ): AU SITE deflatePending_siteO_r2, the ASan+UBSan (AU) twin of the UBSan arm-level site                                   
   (edition 2;           for       ), carried to the AU vocabulary D17b/DUAU/Tr2 over the FREE librep / hp in the arm-level form of
            's sites/au/deflateTune_siteA_r2 (           's YES       ). Tree path D17b/DUAU/Tr2/Sites/deflatePending_siteO_r2.v,
   module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflatePending_siteO_r2.
   Use as a Section Hypothesis named deflatePending_siteO_r2 : deflatePending_siteO_r2_stmt librep hp AI glob_shzA.
   THE SITE: deflatePending(s, &pend, &bits) called from the inlined arm at sp = ac_sp F on the stream of a K_DEF slot [slot].
   The two out-cells on the r2 AU pin are arm locals in target_run's fake frame F = ac_fr F (ASpFrame: pending.i @128 / bits.i
   @144, pending360.i @176 / pbits.i @192, pending495.i @208 / bits496.i @224), read from slots, and each arm passes its own pair
   (arm 11: the jal at target_run+0xb10, ra +0xb14, a1 = slot s1+104 = F + 208, a2 = slot s1+96 = F + 224): so the cells are the
   parameters [pp] / [pb] here (the DU twin's fixed SPF + 1152 / + 1204 become any 4-aligned pair in F's arm-locals band
   [ac_fr F + 32, ac_fr F + 480),     style), with their shadow addressable for 4 bytes (ShadowA.shz: deflatePending's ASan
   checks on the two 4-byte stores; an arm unpoisons them first, use-after-scope). The model is the DU twin's (deflatePending14_m).
   Against the DU twin (each forced by the AU build): MemInvAc (librep hp AI glob_shzA, at the footprint RNG) in and out,
   actx_siteA / fpA in place of pactx_ok, presFA AI in place of presP, RTlsA.RATP_A; the stack room as one premise an arm
   discharges from MemInvAc (stk_shz0 at ac_sp F over PEND_STACK_A = 16: the r2 AU deflatePending keeps a 16-byte frame and calls
   only the ASan report stubs,           dis/deflatePending_au.dis), with PEND_STACK_A_room. Nothing else differs; nothing is
   stronger. Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA ASpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DEFLATEPENDING_r2 : Z := AddrAU.f_deflatePending.
(** the stack a deflatePending call uses below its sp (its 16-byte frame, no calls) *)
Definition PEND_STACK_A : Z := 16.
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma PEND_STACK_A_room : PEND_STACK_A <= ARM_STACK_A.
Proof. unfold PEND_STACK_A, ARM_STACK_A. lia. Qed.

Section DpdSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the post (the DU twin's dpd_postO): back at the arm's return address with sp, gp, tp and the callee-saved registers,
      a0 = rc; the invariant at the same (d, s, c); the two cells; writes only to the two cells and below sp *)
  Definition dpd_postA_r2 (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (ds : deflate_state) (pp pb : Z) (jp jb : word)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(rcv, pending, bits) := deflatePending14_m ds in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ -2^31 <= rcv < 2^31 /\ 0 <= pending < 2^32 /\ -2^31 <= bits < 2^31
      /\ MemInvAc librep hp AI glob_shzA F RNG d s m' c
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' pp [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (if rcv =? Z_STREAM_ERROR then jp else Z_to_bv 64 pending)]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' pb [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 (if rcv =? Z_STREAM_ERROR then jb else Z_to_bv 64 bits)]
      /\ presFA AI F (fun a => pp <= a < pp + 4 \/ pb <= a < pb + 4) m m'
      /\ munch [(pp, pp + 4); (pb, pb + 4); (ac_lo F, ac_sp F)] m m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono psegs m m'.

  (** THE SITE: deflatePending(strm = slot's z_stream, &pend = pp, &bits = pb) from an inlined arm at sp = ac_sp F, the relation
      at [m] with V's cell record [c], slot [slot] a K_DEF stream *)
  Definition deflatePending_siteO_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (z : zstrm) (ds : deflate_state) (hnv pp pb : Z) (jp jb : word)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c ->
      (slot < 16)%N ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |} ->
      (* the two out-cells: 4-aligned words in F's arm-locals band, apart, addressable (their shadow) *)
      ac_fr F + 64 <= pp -> pp + 4 <= ac_fr F + 480 -> ac_fr F + 64 <= pb -> pb + 4 <= ac_fr F + 480 ->
      pp mod 4 = 0 -> pb mod 4 = 0 -> (pp + 4 <= pb \/ pb + 4 <= pp) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m pp [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jp] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m pb [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C4 jb] ->
      shz psegs m pp 4 -> shz psegs m pb 4 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m
        (ac_fr F + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ASpFrame.A_TR_LOCALS_N ->
      (* the room below the call sp (an arm has it over ARM_STACK_A in MemInvAc; PEND_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) PEND_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (dpd_postA_r2 F RNG d s m c ds pp pb jp jb FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)) (wz pp) (wz pb) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DEFLATEPENDING_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End DpdSiteA.
