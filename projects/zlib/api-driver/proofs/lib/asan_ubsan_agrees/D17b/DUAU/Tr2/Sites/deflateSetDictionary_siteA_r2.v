(*                      (                                           ;            's direction       ;         R3, R7,    ,
       ,    ,    ): AU SITE deflateSetDictionary_siteA_r2, the ASan+UBSan (AU) twin of my UBSan arm-level site
   sites/du/deflateSetDictionary_siteO_r2.v (        , proved         ), carried to the AU vocabulary D17b/DUAU/Tr2 over the
   FREE librep / hp (R7,               no representation names; the 11-15 AU route took ZdStmtA.deflateSetDictionary_stmtA over
   the concrete ZdRepA.srep_defA plus the re-file over LibRepFullA, Both/DUA/Sp/A6_setdictA.v SDICT / refile_defA_zok).
   Tree path D17b/DUAU/Tr2/Sites/deflateSetDictionary_siteA_r2.v, module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.deflateSetDictionary_siteA_r2.
   Use as a Section Hypothesis named deflateSetDictionary_siteA_r2 : deflateSetDictionary_siteA_r2_stmt librep hp AI glob_shzA.
   THE SITE: deflateSetDictionary(s, dp, n) called from the inlined arm at sp = ac_sp F (r2 AU arm 6: the jal at
   target_run+0x1b1c) on the stream of a K_DEF slot [slot] (a0 = the slot's z_stream word as V holds it), the dictionary [dc]
   staged in sc_dict's payload [dp] (the AU global AddrAU.d_sc_dict holds dp). Model: PURE,
   [Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc = (ds', zr)] (ZArmsGen.op_def_setdict), then
   [hstore slot K_DEF (ZO_def (zr_strm zr) ds') hnv]. The call is silent on the D side (evtF over the footprint RNG).
   Against the DU twin (each forced by the AU build):
   - MemInvAc (librep hp AI glob_shzA, at the footprint RNG) in and out, actx_siteA / fpA in place of pactx_ok;
   - the stack room as two premises an arm discharges from MemInvAc (stk_shz0 / stk_shw at ac_sp F over SD_STACK_A, the
     11-15 Both ZdStmtA value 288 + 4464: deflateSetDictionary keeps its 288-byte frame on r2 AU, `add sp,sp,-288` at
     deflateSetDictionary+0x0, and the zlib code is byte-equal up to address immediates), with SD_STACK_A_room;
   - the post's adler facts in the form the AU walk reads them (AU_A06_walk a6_s3, target_run+0x1b20 .. +0x1b4c): the
     z_stream word pv is 8-aligned (the UBSan check), 0 < pv, pv + 112 <= 2^47, the adler cell at pv + 96 (z_stream.adler; AddrAU
     has no struct-field rows: offsetof 96 on RV64, the DU twin's AddrU.o_z_stream__adler), its first shadow byte 0 (the ASan
     check at +0x1b30 .. +0x1b44 not taken), and the footprint covering the cell and that shadow byte.
   Note for the prover: deflateSetDictionary's fill_window / read_buf reach adler32 only (wrap 1; wrap 2 returns early), so
   the crc tables' shadow (11-15 Ck6aStmt.ck_tabs_shz0, from glob_shzA by the arm's 11-15 GS_CK) should not be needed; if it
   is, it is a law of glob_shzA for the prover's own Section. Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Definition A_DEFLATESETDICTIONARY_r2 : Z := AddrAU.f_deflateSetDictionary.
(** the stack a deflateSetDictionary call uses below its sp (11-15 Both DUA/Zd/ZdStmtA.v SD_STACK_A: its 288-byte frame and
    fill_window's 4464) *)
Definition SD_STACK_A : Z := 288 + 4464.
(** the room check: arm_stmtA gives the stack below sp only over ARM_STACK_A *)
Lemma SD_STACK_A_room : SD_STACK_A <= ARM_STACK_A.
Proof. unfold SD_STACK_A, ARM_STACK_A. lia. Qed.

Section DSetDictSiteA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.

  (** the call's post at the model's result [(ds', zr)] *)
  Definition dsetdict_postA_r2 (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS)
      (s : PStateA) (m : mem) (c : vmc) (slot : N) (hnv : Z) (ds' : deflate_state) (zr : ZRet)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let pv := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0 in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc' None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvAc librep hp AI glob_shzA F RNG
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_h d
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.set_nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d)
                 {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def (zr_strm zr) ds'); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |}))
           s m' c
      /\ presFA AI F (winVA F) m m'
      (* the adler facts the AU walk reads (AU_A06_walk a6_s3) *)
      /\ 0 < pv /\ pv + 112 <= 2 ^ 47 /\ pv mod 8 = 0
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m' (pv + 96) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (zs_adler (zr_strm zr)))]
      /\ 0 <= zs_adler (zr_strm zr) < 2^64
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro psegs m' (Z.shiftr (pv + 96) 3 + SHB) [Z_to_bv 8 0]
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (pv + 96) 8
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (Z.shiftr (pv + 96) 3 + SHB) 1.

  Definition deflateSetDictionary_siteA_r2_stmt : Prop :=
    forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc)
           (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state) (dp : Z) (dc : list Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      actx_siteA F -> fpA F RNG -> MemInvAc librep hp AI glob_shzA F RNG d s m c -> dinv d ->
      (slot < 16)%N ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_h d) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_empty
        = {| OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_kind := K_DEF; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_p := Some (ZO_def z ds); OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.h_n := hnv |} ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells psegs m AddrAU.d_sc_dict [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz dp)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at psegs m dp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Stdio.to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength dc <= 32768 ->
      (* the room below the call sp (an arm has both over ARM_STACK_A in MemInvAc; SD_STACK_A_room) *)
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m (ac_sp F) SD_STACK_A ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.stk_shw psegs m (ac_sp F) SD_STACK_A ->
      bv_unsigned x1 mod 2 = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF psegs RNG
        (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc in
           dsetdict_postA_r2 F RNG d s m c slot hnv ds' zr x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ms')
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslBytes.nthN slot (pws c) 0)) (wz dp) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Prelim.zlength dc))
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz A_DEFLATESETDICTIONARY_r2) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom psegs)).
End DSetDictSiteA.
