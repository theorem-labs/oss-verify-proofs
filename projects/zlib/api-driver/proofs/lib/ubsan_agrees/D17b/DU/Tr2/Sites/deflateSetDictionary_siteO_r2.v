(*                              SITE deflateSetDictionary_siteO_r2, UBSan (DU) TWIN (        R3, R7,    ,    ,    ,    ) of
                                                 (        ,       ), from 11-15 D17b/DP/Sp/A6PO.v l.411-610 (the call law
   ZdStmt2DP.zd2_setdict over ZD2, with SREP_DEF_ADLER_P l.120, SREP_DEF_RDI_P l.126 and the LibRepP re-file of the slot) and
   the 11-15 UBSan D17b/DU/Sp/A6_head.v l.93-95 (t6_s3: the UBSan alignment check of s, premise pv mod 8 = 0), carried to the
   r2 UBSan pin over the FREE librep / hp (R7). Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.deflateSetDictionary_siteO_r2.
   Proof owner:        (zlib call sites). The text is the plain twin's word for word except:
   - the UBSan image modules (AddrU, DUImg, DU RMalloc*, DU StdioFiles, DU RDriver_iface) and the UBSan r2 vocabulary
     D17b/DU/Tr2/{PSpFrame, ArmStmtP}; P_DEFLATESETDICTIONARY_r2 = AddrU.f_deflateSetDictionary; the adler cell at
     AddrU.o_z_stream__adler (96, as on plain);
   - ONE more conjunct in the post, the UBSan one: the slot's z_stream word is 8-aligned ([nthN slot (pws c) 0 mod 8 = 0]).
     The r2 UBSan arm 6 tests it right after the call (target_run+0x1350 and a1,s0,7 ; beqz ; target_run+0x1358 j to the
     unimp trap at target_run+0x2c80) before it loads s->adler; the 11-15 UBSan arm 6 had the same check with the same premise
     (A6_head.t6_s3), which it held from LibRepU's slot_rep (pv = A + 16) over a 16-aligned heap block: a fact the 11-15 arm
     held at that point, nothing stronger.
   THE SITE: deflateSetDictionary(s, dp, n) called from the inlined arm at sp = SPF (r2 UBSan arm 6: target_run+0x134c) on the
   stream of a K_DEF slot [slot] (a0 = the slot's address word as V holds it), the dictionary [dc] staged in dsl.c's sc_dict
   payload [dp] (the statics cell PDSL_STATICS + 24 holds dp). Model: PURE, [Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z)
   dc = (ds', zr)] (ZArmsGen.op_def_setdict), then [hstore slot K_DEF (ZO_def (zr_strm zr) ds') hnv]. The call is silent on
   the D side (evt). Use as a Section Hypothesis named deflateSetDictionary_siteO_r2 :
   deflateSetDictionary_siteO_r2_stmt librep hp. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep ArmSpec ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_DEFLATESETDICTIONARY_r2 : Z := AddrU.f_deflateSetDictionary.

Section DSetDictSite.
  Context {rc : runConstT}.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** the call's post at the model's result [(ds', zr)] *)
  Definition dsetdict_postO_r2 (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z)
      (ds' : deflate_state) (zr : ZRet) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7
                   x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) FR' (ret_pc x1) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ -2^31 <= zr_rc zr < 2^31
      /\ MemInvPc librep hp F
           (sd_h d (set_nthN slot (d_h d) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := hnv |})) st m' c
      /\ presP F (winVP F) m m'
      /\ rw_cells psegs m' (nthN slot (pws c) 0 + AddrU.o_z_stream__adler) [C8 (wz (zs_adler (zr_strm zr)))]
      /\ 0 <= zs_adler (zr_strm zr) < 2^64
      /\ nthN slot (pws c) 0 mod 8 = 0.   (* UBSan: the alignment the arm tests at target_run+0x1350 (11-15 A6_head.t6_s3) *)

  Definition deflateSetDictionary_siteO_r2_stmt : Prop :=
    forall (F : actxP) (d : DS) (st : PState) (m : word -> option byte) (c : vmc) (slot : N) (hnv : Z) (z : zstrm) (ds : deflate_state)
           (dp : Z) (dc : list Z)
           (x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (FR : bvmap 5 word) (fc : bv 32),
      pactx_ok F -> MemInvPc librep hp F d st m c -> dinv d ->
      (slot < 16)%N -> nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} ->
      rw_cells psegs m (PDSL_STATICS + 24) [C8 (wz dp)] ->
      bytes_at psegs m dp (to_bytes dc) -> Forall (fun b => 0 <= b < 256) dc -> zlength dc <= 32768 ->
      bv_unsigned x1 mod 2 = 0 -> frm0 fc ->
      evt psegs
        (fun ms' => let '(ds', zr) := Api14.deflateSetDictionary14_m ds (mkZCall [] 0 z) dc in
           dsetdict_postO_r2 F d st m c slot hnv ds' zr x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ms')
        (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (nthN slot (pws c) 0)) (wz dp) (wz (zlength dc))
                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (wz P_DEFLATESETDICTIONARY_r2) fc None m (seg_rom psegs)).
End DSetDictSite.
