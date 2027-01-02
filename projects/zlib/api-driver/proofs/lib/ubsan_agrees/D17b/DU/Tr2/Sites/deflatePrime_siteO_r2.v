(*                              UBSan (DU) TWIN (        R3,    ,    ) of                                       (         ,
   md5         ), module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflatePrime_siteO_r2. The text below is the plain
   twin's with only D17b.DP -> D17b.DU (vocabulary             {PSpFrame, ArmStmtP}), AddrP -> AddrU, DPImg -> DUImg; the
   plain-root image-free theme file LibRepDef_r2 (def_slot_set) is imported unchanged. r2 UBSan call site: arm 9
   target_run+0xa78 ([mv a0,s0 ; mv a1,s1 ; mv a2,s2 ; jal deflatePrime]: bits = the byte mod 18, value = lo | hi << 8). The
   plain header that follows is the source record (its offsets are the plain pin's). Proof owner:        (   ). *)
(*                              SITE deflatePrime_siteO_r2 (        R3, R7,    ,    ), a DERIVED call site: the 11-15 arm 9
   proof called deflatePrime through ZD2's field D17b/DP/Zd/ZdStmt2DP.v l.346-360 (deflatePrime_stmtP) at a K_DEF slot of the
   concrete librepP and re-filed the slot: D17b/DP/Sp/P_dprimeO_p (PA_defslotO.def_slot_lowO / P_dquery.def_slot_low11 for the
   slot's srep_def and footprint; zd2_prime; the model facts A9_lem.dprime_blks14 / dprime_gzhead14, A_deffU.hpk_prime14 /
   dho_hpk; the re-file PA_refileOG.refile_def_outG). With librep FREE (R7) that step is ONE shared site over the free librep /
   hp, carried to r2: the call is made from an inlined arm at sp = SPF (arm 9: target_run+0x158c), a0 = the slot's address word,
   a1 = bits, a2 = value. The two state premises are deflatePrime_stmtP's, word for word.
   POST: deflatePrime_stmtP's zd_ret (callee-saved registers, sp, gp, tp and F kept; a0 = rc) with the relation re-packaged at
   the D-state whose slot holds (z, ds') at the SAME n (ZArmsGen.op_def_prime's hstore files exactly that, with the n the arm
   already wrote), the SAME cell record c, dinv kept, and nothing at or above SPF changed but V's window.
   Proof owner:        (ZdStmt2DP.deflatePrime_stmtP + LibRepP + PA_refileOG at the concrete instance). Use as a Section
   Hypothesis named deflatePrime_siteO_r2 : deflatePrime_siteO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.   (* def_slot_set *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Definition P_DEFLATEPRIME_r2 : Z := AddrU.f_deflatePrime.

Section DprimeSiteO.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition dprime_postO (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv bits value : Z)
      (FR : bvmap 5 word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    let '(ds', rcv) := Api14.deflatePrime14_m ds bits value in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= rcv < 2^31
      /\ MemInvPc librep hp F (def_slot_set d slot z ds' hnv) st m' c
      /\ dinv (def_slot_set d slot z ds' hnv)
      /\ presP F (winVP F) m m'.

  (** THE SITE: deflatePrime(strm = slot's z_stream, bits, value) from an inlined arm at sp = SPF, the relation opened at [m]
      with V's cell record [c], slot [slot] a K_DEF stream; deflatePrime_stmtP's two state premises *)
  Definition deflatePrime_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (slot : N) (z : zstrm) (ds : deflate_state) (hnv bits value : Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      -2^31 <= bits < 2^31 -> -2^31 <= value < 2^31 ->
      (Deflate.deflateStateCheck ds = false -> ds_pending ds = 0) ->
      (Deflate.deflateStateCheck ds = false -> ds_status ds = INIT_STATE \/ ds_status ds = GZIP_STATE) ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs (dprime_postO F d st m c slot z ds hnv bits value FR x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27)
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                 (wz (nthN slot (pws c) 0)) (wz bits) (wz value) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DEFLATEPRIME_r2) fc None m (seg_rom psegs)).
End DprimeSiteO.
