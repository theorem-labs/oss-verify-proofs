(*                      (                    ;    ,     ;        RA-1, RA-2): THE PROOF OF ROW A_A11 (ASan arm 11,
   dsl.c OP_DEF_QUERY, inlined in target_run of the r2 ASan pin         ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_A11_proof. Statement:                 EDITION 2 (placed in      
   as D17b/DUA/Tr2/Seg/A_A11): Theorem A_A11_proof : Seg.A_A11.A_A11_stmt closes the row (Section A11Inst at the end).
   ROUTE (                  /       ; the     's        second writer): the 11-15         D17b/DUA/Sp/A11_top{PA,ZA,TA,A}.v
   and A11_topCA.v (replay-free) through           's relabel e12, restated on          's placed walk              
   (6dc9420a). WRITERS:              (Sections P11P / Arm11HeadA / P11T = topPA / topZA / topTA, merged here byte for byte
   from its drafts, with its MERGE-REQUIRES);           (the header, the     local copies, Section DefQuery11A = topA,
   Section A11Inst = the row;              ed.2 = P11C, a placed library text). HEADER MAP 11-15 -> r2 (each part states
   its own as well): V s11 -> s10; SHB s8 -> s6; the op index s5 (parked at 496 before deflatePending) -> s4 (parked at
   424 after it, by q11_pend); the locals' pointers &pend / &bits: frame words 88 / 80, then s6 / s5 -> frame words
   96 / 88 into s8 / s5; the handle's wb: frame word 240 -> 248; the status s6 -> s8; the arm's exit: the clamp -> the
   shared tail's A_tr_tailA.A_tr_clamp target_run + 0x5660; arm_regsA fixes s6 .. s11 (no s6 / s10 binders,
   arm_clampQA without s10).     local copies: the 11-15 image-free A11_modelA (q11A_someM, q11A_restM,
   op_def_queryA_split) and seven names of               (                  (a) / (b)); neither is placed in       
   Symbol plus offset only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader ZApiMisc.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem InitMem Nodes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StdioFilesA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA LibRepFullA FrameShA FrameFlagA ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdDeflRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA ImplA ImplAKit Callee6a FrameA Segs6a FrameOccA DKitDA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_notecntL A10_zlines.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_ksiteS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_lemA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import A8_modelA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A8_axA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA LibRepAP A_nsiteSo A_rsiteSo A_notemsgS A_kcurDS RelroLawsA A_zallocA A_hsiteS A_hsiteA A_nsiteS A_rsiteS A_kcurS ArmFrameA A_copyTA A8_tailA A_libfullA ArmKit25A A_ksiteA A_refileA A_noteKeepA ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require A10_modelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ATopKitA ASegKitA A_tr_tailA A_tr_closeA ASpKitS ASpPres AFrameWA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import AFpkTacA.   (*         release path *)
Local Coercion OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk_of_le :
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le >-> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplA.implMDA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.footprint.
#[local] Abbreviation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation wz z := (Z_to_bv 64 z).
(*           (row A_A11): above, the 11-15 top's header (           e12 A11_topA l.14-62; the unplaced, unused
   A10_segA / A10_topCA Requires dropped); below, the r2 texts the row reads (all placed in           , except ed.2 of
               , mine, which is placed before the row is published) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require A_A11_walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_wdsiteS A_inllwA A_inlrdS A_inlrdA A38_kitA A_leavesA A4_ubA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdStmtA ZdStmt2A A_dbStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateApi2 Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ArmStmtAS ArmBudA2 ArmBudAS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_A11.
(* MERGE-REQUIRES (            ): my Sections need these beyond row_header.v, in this order, after the header's own
   lines; the Imports are the e12 tops' own; the last line imports ArmStmtA again so its names stay LAST:
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateHpk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM1A A_stageSo A_inlrdPA A26_axA ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_sitesA PenvKeepA A_hputLS A_pendCloseA A_copyCS AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A11_topCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmKit25A LibRepA.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.
*)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require StrFun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require DeflateHpk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ArmKitM1A A_stageSo A_inlrdPA A26_axA ArmKitM2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_sitesA PenvKeepA A_hputLS A_pendCloseA A_copyCS AFpZoneA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A11_topCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require A_deffU A_copyL.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.PrintfL Require Printf_model Printf_lines Printf_zfmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Sp Require Import USpVm U_u8 U_u32 H_u16 H_bounded.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import ZHooksD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ArmKit25A LibRepA.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A11_topCA.   (* ed.2 e889750c *)

(* ===================================================================== *)
(**     LOCAL COPIES (         , row A_A11;                   (a) / (b)): the 11-15 image-free texts       does not
    place, under their own names, UNQUALIFIED here. A_A11's tops (topPA / topZA / topTA / topA) refer to them by these
    names. Qualified names (DslBytes.s, DslZlib.nl, DeflateApi2 / Deflate, Prelim.zlength) so that the text reads the
    same in any import order. *)
(* ===================================================================== *)

(** the 11-15 D17b/DUA/Sp/A11_modelA.v (                ): arm 11's model in named pieces. [op_def_queryA_split] is
    the definitional unfolding (reflexivity), so the pieces are ZArmsGen's text *)
Section P11MA.
  Context {rcA : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).
  Open Scope dmd_scope.

  (** with a stream: deflatePending, the header record the state's gzhead names, the note, the result *)
  Definition q11A_someM (hn : Z) (ds : deflate_state) (sl : Z)
      : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr zt zobj Z :=
    let slen := Z.land sl 1048575 in
    let '(rc, pending, bits) := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds in
    gzh <- ZArmsGen.hd_get (St:=PStateA) (ptr:=OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr) (ds_gzhead ds) ;;
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.znote (ptr:=OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr)
      psa_so set_so_psa
      (DslBytes.s "def_query wb="%string ++ sdecZ (WB_OF hn) ++ DslBytes.s " len="%string ++ udecZ slen
       ++ DslBytes.s " bound="%string
       ++ udecZ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflateBound_gm gzh ds slen)
       ++ DslBytes.s " cbound="%string ++ udecZ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen)
       ++ DslBytes.s " pend="%string ++ udecZ pending ++ DslBytes.s " bits="%string ++ sdecZ bits
       ++ DslBytes.s " rc="%string ++ sdecZ rc ++ DslZlib.nl) ;;;
    ret (rc_okZ rc).

  (** after the 32-bit read: no stream is SKIP *)
  Definition q11A_restM (w : option ZArmsGen.defh) (sl : Z)
      : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr zt zobj Z :=
    match w with
    | None => ret DSL_SKIP
    | Some (slot, hn, z, ds) => q11A_someM hn ds sl
    end.

  Lemma op_def_queryA_split :
    @ZArmsGen.op_def_query PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr (amallocD RESV) afreeD psa_so set_so_psa =
    (w <- @ZArmsGen.want_def PStateA OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr (amallocD RESV) afreeD psa_so set_so_psa ;;
     sl <- dsl_u32 ;;
     q11A_restM w sl).
  Proof. unfold q11A_restM, q11A_someM. reflexivity. Qed.
End P11MA.

(** the 11-15 D17b/DU/Sp/A11_lem.v (       ; image-free): the seven names arm 11's ASan tops use. The digit lengths are
    the placed A_copyTA's udecZ_lengthCT / sdecZ_lengthCT (as           /           / my A_A17 copies) *)
Definition query_line (wb slen bound cb pend bits rc : Z) : list Z :=
  DslBytes.s "def_query wb="%string ++ sdecZ wb ++ DslBytes.s " len="%string ++ udecZ slen
  ++ DslBytes.s " bound="%string ++ udecZ bound ++ DslBytes.s " cbound="%string ++ udecZ cb
  ++ DslBytes.s " pend="%string ++ udecZ pend ++ DslBytes.s " bits="%string ++ sdecZ bits
  ++ DslBytes.s " rc="%string ++ sdecZ rc ++ DslZlib.nl.

(** dsl.c  "def_query wb=%d len=%lu bound=%lu cbound=%lu pend=%u bits=%d rc=%d\n" *)
Lemma zline_def_query : forall wb slen bound cb pend bits rc,
  -2^31 <= wb < 2^31 -> 0 <= slen < 2^64 -> 0 <= bound < 2^64 -> 0 <= cb < 2^64 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 ->
  -2^31 <= rc < 2^31 ->
  renders ZF_def_query_wb [PA_i wb; PA_lu slen; PA_lu bound; PA_lu cb; PA_u pend; PA_i bits; PA_i rc]
    (query_line wb slen bound cb pend bits rc).
Proof. intros. unfold query_line, DslZlib.nl. pp_zline. Qed.

Lemma query_line_len : forall wb slen bound cb pend bits rc,
  1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength (query_line wb slen bound cb pend bits rc) <= 239.
Proof.
  intros. unfold query_line, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength, DslZlib.nl.
  pose proof (A_copyTA.sdecZ_lengthCT wb) as L1. pose proof (A_copyTA.udecZ_lengthCT slen) as L2.
  pose proof (A_copyTA.udecZ_lengthCT bound) as L3. pose proof (A_copyTA.udecZ_lengthCT cb) as L4.
  pose proof (A_copyTA.udecZ_lengthCT pend) as L5. pose proof (A_copyTA.sdecZ_lengthCT bits) as L6.
  pose proof (A_copyTA.sdecZ_lengthCT rc) as L7.
  generalize dependent (sdecZ wb). generalize dependent (udecZ slen). generalize dependent (udecZ bound).
  generalize dependent (udecZ cb). generalize dependent (udecZ pend). generalize dependent (sdecZ bits).
  generalize dependent (sdecZ rc). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.

Lemma query_line_bytes : forall wb slen bound cb pend bits rc,
  Forall (fun ch => 0 <= ch < 256) (query_line wb slen bound cb pend bits rc).
Proof.
  intros. unfold query_line, DslZlib.nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

(** %u reads the low 32 bits of the sign-extended u32 *)
Lemma sx32_u32_low : forall p, 0 <= p < 2^32 -> bv_unsigned (sx32 (Z_to_bv 64 p)) mod 2^32 = p.
Proof.
  intros p Hp. unfold sx32. rewrite !Z_to_bv_unsigned. change (bv_modulus 64) with (2^64).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648. change (2^64) with 18446744073709551616.
  change (2^32) with 4294967296 in *. Z.div_mod_to_equations. nia.
Qed.

(** deflatePending writes its outputs unless Z_STREAM_ERROR, and the model returns 0s then: the cells hold the model's values *)
Lemma pend_cells : forall ds rcv p b, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m ds = (rcv, p, b) ->
  (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 p) = Z_to_bv 64 p
  /\ (if rcv =? Z_STREAM_ERROR then Z_to_bv 64 0 else Z_to_bv 64 b) = Z_to_bv 64 b.
Proof.
  intros ds rcv p b E. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.DeflateApi2.deflatePending14_m in E.
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.deflateStateCheck ds); [injection E as <- <- <-; split; reflexivity|].
  match type of E with context [if ?c then _ else _] => destruct c end; injection E as <- <- <-; split; reflexivity.
Qed.

Lemma slen_mod : forall u, Z.land u 1048575 = u mod 2^20.
Proof. intros u. change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia. reflexivity. Qed.

(* ====              (row A_A11 second writer; owner          ;            ,                  ): Section P11P = the r2
   A11_topPA, from           's e12 base         , over the placed walk                         Names unqualified.
   CHANGED STATEMENT (row-internal; only arm11_headA uses it): q11_preA. OLD (11-15 roles): the locals' pointer words at
   frame 80 / 88 (l80 l88); at want_def's return s8 = SHB, s11 = V; at A11_LOC a1 = l88, a2 = l80, a3 = b1 * 256, a7 = b0,
   s2 = pw, s8 = SHB, s11 = V. NEW (A_A11_walk.q11_r1 .. q11_skip): the words at frame 88 / 96 (l88 l96; s5 / s8 load them);
   at want_def's return s6 = SHB, s10 = V; at A11_LOC a0 = (b2 mod 16) * 65536, a2 = b0, a3 = b1 * 256, s2 = pw, s5 = l88,
   s6 = SHB, s8 = l96, s10 = V; binders x22 / x26 -> x24 / x27. u32_four_u8A11: statement SAME, proof rewritten for speed
   (Qed 3.8 s -> < 0.2 s u). len20_11: SAME. The decimal 65536 / 16777216 / 1048575 are byte multipliers and the 20-bit
   mask, not addresses. ==== *)
(** four inlined cursor steps are the 32-bit read: the value, and the VM record after them *)
Lemma u32_four_u8A11 : forall (c : vmc) (P : list byte),
  u32_val c P = u8_val c P + 256 * u8_val (set_pc c (u8_pc c)) P
                + 65536 * u8_val (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))) P
                + 16777216 * u8_val (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
                                       (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))))) P
  /\ set_pc (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
                    (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))))
            (u8_pc (set_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c))))
                           (u8_pc (set_pc (set_pc c (u8_pc c)) (u8_pc (set_pc c (u8_pc c)))))))
     = set_pc c (u32_pc c P).
Proof.
  intros c P.
  assert (PC : forall v p, mv_pc (set_pc v p) = p) by (intros [] p; reflexivity).
  assert (FE : forall v p, mv_frame_end (set_pc v p) = mv_frame_end v) by (intros [] p; reflexivity).
  assert (SS : forall v p q, set_pc (set_pc v p) q = set_pc v q) by (intros [] p q; reflexivity).
  rewrite !(u8_pc_obyte _ P), !(u8_val_obyte _ P).
  rewrite ?PC, ?FE, ?SS, ?PC, ?FE.
  unfold u32_val, u32_pc, u32_fun.
  set (fe := mv_frame_end c). set (p0 := mv_pc c).
  destruct (obyte fe P p0) as [a p1]; cbn [fst snd].
  destruct (obyte fe P p1) as [b p2]; cbn [fst snd].
  destruct (obyte fe P p2) as [b3 p3]; cbn [fst snd].
  destruct (obyte fe P p3) as [b4 p4]; cbn [fst snd].
  split; reflexivity.
Qed.

(** the model's `sl & [a1115]` from the three pieces the image holds (a3 = b1 * 256, a7 = b0, a0 = (b2 mod 16) *
    65536, or-ed at A11_segA.q11_loc); the fourth byte is masked away *)
Lemma len20_11 : forall b0 b1 b2 b3, 0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  Z.land (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3) 1048575 = Z.lor (Z.lor (b1 * 256) b0) (b2 mod 16 * 65536).
Proof.
  intros b0 b1 b2 b3 R0 R1 R2 R3.
  rewrite (StrFun.lor_add (b1 * 256) b0 8) by (try lia; clear - R1; Z.div_mod_to_equations; lia).
  assert (RM : 0 <= b2 mod 16 < 16) by (apply Z.mod_pos_bound; lia).
  rewrite (StrFun.lor_add' (b1 * 256 + b0) (b2 mod 16 * 65536) 16)
    by (try lia; clear - RM; Z.div_mod_to_equations; lia).
  change 1048575 with (Z.ones 20). rewrite Z.land_ones by lia.
  clear - R0 R1 R2 R3. Z.div_mod_to_equations. lia.
Qed.

Section P11P.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  (* r2: over any window that holds V's (      's axWA; ax8A is axWA (winVA F)): arm 11 writes locals, so its
     invariant stands over the contract's window winArmA F *)
  #[local] Abbreviation AXW := (A_inlrdS.axWA librep hp AI glob_shzA).
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

  (** from want_def's return to A11_LOC (target_run + 0x1cc4): the model's dsl_u32 is run; [k] is what follows it *)
  Lemma q11_preA : forall {B : Type} (k : Z -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj B)
      (win : Z -> Prop) F RNG m0 (d0 d2 : DS) LA2 LBL ps frame K (d : DS) s m c errv (FB : Z) (pw l88 l96 : word)
      (Q : B * DS -> PStateA -> footprint -> machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31 : word),
    (forall a, winVA F a -> win a) ->
    AXW win F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m c [] errv ->
    actx_siteA F -> fpA F RNG -> 0 < zlength (d_prog d) -> 0 <= K ->
    0 <= ac_s1 F -> ac_s1 F + 704 <= 2 ^ 47 -> V_A F + 648 <= ac_s1 F ->
    rw_cells psegs m (ac_s1 F + 88) [C8 l88; C8 l96] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG (ac_s1 F + 88) 16 ->
    (forall (sl : Z) (d3 : DS) (m3 : mem) (c3 : vmc) (b0 b1 b2 : Z) (y1' y14 y15 y16 : word),
       AXW win F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d3 s m3 c3 [] errv ->
       0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
       Z.land sl 1048575 = Z.lor (Z.lor (b1 * 256) b0) (b2 mod 16 * 65536) ->
       mv_h c3 = mv_h c -> munch [(V_A F + 16, V_A F + 24)] m m3 -> wmono psegs m m3 -> presFA AI F win m m3 ->
       implMDA RNG (k sl d3) s Q
         (MS (mkR y1' (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) (wz (b2 mod 16 * 65536)) x11 (wz b0) (wz (b1 * 256))
                  y14 y15 y16 x17 pw x19 x20 l88 (wz SHB) x23 l96 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
             FR (wz A_A11_walk.A11_LOC) fc None m3 (seg_rom psegs))) ->
    implMDA RNG (bindD DslPrimD.dsl_u32 k d) s Q
      (MS (mkR y1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 (wz (ac_s1 F)) pw x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 (wz SHB) x23 x24 x25 (wz (V_A F)) x27 x28 x29 x30 x31)
          FR (ret_pc (wz A_A11_walk.A11_RET_WD)) fc None m (seg_rom psegs)).
  Proof.
    intros B k win F RNG m0 d0 d2 LA2 LBL ps frame K d s m c errv FB pw l88 l96 Q FR fc
           y1 x3 x4 x5 x6 x7 x8 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x27 x28 x29 x30 x31
           WIN AX AOK FP PLP K0 S0 S1H VS C80 R80 KK.
    assert (RDP : A_inlrdS.rd_piecesA F [(V_A F + 16, V_A F + 24)])
      by (unfold A_inlrdS.rd_piecesA; constructor; [left; cbn [fst snd]; lia| constructor]).
    (* ==== dsl_u32: the model, then the four inlined cursor steps, then ONE close ==== *)
    apply (A_hsiteA.implMDA_run_bind RNG DslPrimD.dsl_u32 ArmKitM2A.u32f); [intros st0; apply ArmKitM2A.dsl_u32_eval|].
    pose proof AX as (MO & _). cbn [app] in MO.
    pose proof (A_inlrdPA.rd_mach_ofA librep hp AI glob_shzA F RNG d s m c LA2 LBL errv AOK FP MO PLP)
      as (V1 & PB1 & MI1 & PRE1 & PL1 & SZP1 & RV1 & RP1 & FV1 & FPg1 & FPS1 & _).
    set (P1 := to_bytes (d_prog d)) in *.
    set (ca := set_pc c (u8_pc c)) in *.
    set (cb := set_pc ca (u8_pc ca)) in *.
    set (cc := set_pc cb (u8_pc cb)) in *.
    pose proof (u8_pre_next _ _ _ PRE1) as PREa. fold ca in PREa.
    pose proof (u8_pre_next _ _ _ PREa) as PREb. fold cb in PREb.
    pose proof (u8_pre_next _ _ _ PREb) as PREc. fold cc in PREc.
    apply A_zallocA.implMDA_prefix.
    eapply (A_A11_walk.q11_r1 FR fc (ac_s1 F) (V_A F) FB _ RNG m pw l88 l96 c P1);
      [ exact V1| exact PB1| exact MI1| exact PRE1| exact PL1| exact SZP1| exact RV1| exact RP1| exact FV1| exact FPg1
      | exact FPS1| exact S0| exact S1H| exact VS| exact C80| exact R80|].
    intros ma y10 y13 Va PBa MIa SZPa MUa WMa. fold ca in Va.
    eapply (A_A11_walk.q11_r2 FR fc (ac_s1 F) (V_A F) FB _ RNG ma ca P1);
      [ exact Va| exact PBa| exact MIa| exact PREa| exact PL1| exact SZPa| exact RV1| exact RP1| exact FV1| exact FPg1
      | exact FPS1|].
    intros mb y10b y14b Vb PBb MIb SZPb MUb WMb. fold cb in Vb.
    eapply (A_A11_walk.q11_r3 FR fc (ac_s1 F) (V_A F) FB _ RNG mb cb P1);
      [ exact Vb| exact PBb| exact MIb| exact PREb| exact PL1| exact SZPb| exact RV1| exact RP1| exact FV1| exact FPg1
      | exact FPS1|].
    intros mc y14c y15c Vc PBc MIc SZPc MUc WMc. fold cc in Vc.
    eapply (A_A11_walk.q11_skip FR fc (ac_s1 F) (V_A F) FB _ RNG mc cc);
      [ exact Vc| exact MIc| exact (proj1 PREc)| exact RV1| exact FV1|].
    intros m3 y14d V3 MI3 MUd WMd.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done. cbv beta.
    destruct (u32_four_u8A11 c P1) as (EU32 & EC4). fold ca cb cc in EU32, EC4.
    assert (MU3 : munch [(V_A F + 16, V_A F + 24)] m m3).
    { eapply munch_trans; [exact MUa|]. eapply munch_trans; [exact MUb|]. eapply munch_trans; [exact MUc| exact MUd]. }
    assert (WM3 : wmono psegs m m3).
    { eapply wmono_trans; [exact WMa|]. eapply wmono_trans; [exact WMb|]. eapply wmono_trans; [exact WMc| exact WMd]. }
    rewrite EC4 in V3.
    destruct (A_inlrdA.u32_close librep hp AI glob_shzA LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF
                win F RNG m0 d0 d2 LA2 LBL ps (ac_s1 F) frame K d s m m3 c [] errv
                [(V_A F + 16, V_A F + 24)] WIN AX AOK K0 V3 MI3 MU3 WM3 RDP) as (UV & AX3 & KS3).
    pose proof (u8_val_range c P1) as B0R. pose proof (u8_val_range ca P1) as B1R.
    pose proof (u8_val_range cb P1) as B2R. pose proof (u8_val_range cc P1) as B3R.
    refine (KK (fst (ArmKitM2A.u32f d)) (snd (ArmKitM2A.u32f d)) m3 (set_pc c (u32_pc c P1)) (u8_val c P1) (u8_val ca P1)
               (u8_val cb P1) _ _ _ _ AX3 B0R B1R B2R _ _ MU3 WM3 (proj2 KS3)).
    - rewrite UV, EU32. exact (len20_11 _ _ _ _ B0R B1R B2R B3R).
    - destruct c; reflexivity.
  Qed.
End P11P.

(* ====              (row A_A11 second writer): Section Arm11HeadA = the r2 A11_topZA, from           's e12 base         ,
   over Pf/A_A11_walk         , to          's interface (      ). Names unqualified: q11_preA (my P11P); q11A_someM,
   q11A_restM, op_def_queryA_split (         's     copies of A11_modelA).
   CHANGED STATEMENT (row-internal): arm11_headA. OLD: entry arm_regsA .. s2 s3 s4 (wz 11 in the 11-15 op slot) s6 s10 with
   binders s4 s6 s10; arm_clampQA .. s0 s10; the continuation state at A11_LOC2 in 11-15 roles. NEW: entry (A_A07's head
   form) arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 .. a7 s2 s3 (wz (Z.of_N 11)) s5 t3 .. t6, binders
   ra t0 t1 t2 s0 a0 .. a7 s2 s3 s5 t3 .. t6 (no s6 / s10); arm_clampQA .. s0 (no s10); the continuation state at A11_LOC2 =
            's q11_c1A conclusion state with x3 = gp, x4 = RATP_A, x8 = s0, x20 = wz 11, x22 = wz SHB,
   x23 = wz (shadow_of (ac_fr F)), x25 = wz (V_A F + 576), x27 = wz (V_A F + 192); free ra t0 t1 t2 a1 a4 .. a7 s3 t3 .. t6.
   The continuation premises are unchanged. Proof: the walk's r2 lemmas; frame words 88 / 96; SKIP closes through q11_tail
   and arm_clampQ_introA. ==== *)
Section Arm11HeadA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  #[local] Abbreviation ZKD := (zkillD_def (amallocD RESV) afreeD).
  #[local] Abbreviation ZKI := (zkillD_inf (amallocD RESV) afreeD).

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z11 : zstepD 11%N = ZArmsGen.op_def_query (amallocD RESV) afreeD psa_so set_so_psa.
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis GS_ACI : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites: want_def, stage_bytes *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB hp AI glob_shzA.

  (** THE HEAD: the arm's entry to A11_LOC2; [KZ] = the rest of the arm with a stream *)
  Lemma arm11_headA : forall (F : actxA) (RNG : footprint) (d : DS) (s : PStateA)
      (T : atrsA) (X : ascrA) (hv sn st h2 : word) (fsv : list cell)
      (ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (m : mem),
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG -> MemInvA LIB hp AI glob_shzA F RNG d s m ->
    cells_size fsv = 104%nat -> aframeA F T X hv sn st h2 fsv m -> afkA F m ->
    dinv d -> arm_roomA d ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok (ac_L F) RESV -> frm0 fc ->
    (forall (RNG1 : footprint) (d1 d3 : DS) (s1 : PStateA) (mZ m5 : mem) (c1 c3 : vmc) (LA LBL : list ablk3)
            (errv : word) (slot : N) (hn : Z) (z : zstrm) (ds : deflate_state) (pv sl b0 b1 b2 : Z)
            (FR3 : bvmap 5 word) (fc3 : bv 32) (y1 y5 y6 y7 y11 y14 y15 y16 y17 y19 y28 y29 y30 y31 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG RNG1 -> fpA F RNG1 ->
       presFA AI F (winVA F) m mZ -> mf 6 d d1 -> dinv d1 ->
       A_inlrdS.axWA LIB hp AI glob_shzA (winArmA F) F RNG1 mZ d1 d1 LA LBL (pws c1) (ac_s1 F)
         (aframe_cells (ac_fr F) T X (wz hn) sn st h2 fsv) 0 d3 s1 m5 c3 [] errv ->
       A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m5 ->
       rw_cells psegs m5 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m5 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)] ->
       rw_cells psegs m5 (ac_fr F + 208) [C4 (wz 0)] -> rw_cells psegs m5 (ac_fr F + 224) [C4 (wz 0)] ->
       (slot < 16)%N -> nthN slot (d_h d1) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} ->
       nthN slot (pws c1) 0 = pv -> 0 < pv < 2^64 -> 0 <= hn < 2^64 ->
       0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 ->
       Z.land sl 1048575 = Z.lor (Z.lor (b1 * 256) b0) (b2 mod 16 * 65536) ->
       frm0 fc3 -> mv_h c3 = mv_h c1 ->
       implMDA RNG1 (q11A_someM hn ds sl d3) s1
         (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 11%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
         (MS (mkR y1 (wz (ac_s1 F)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 (wz (ac_s1 F))
                  (wz (b2 mod 16 * 65536)) y11 (wz b0) (wz (b1 * 256)) y14 y15 y16 y17
                  (wz pv) y19 (wz (Z.of_N 11%N)) (wz (ac_fr F + 224)) (wz SHB) (wz (shadow_of (ac_fr F)))
                  (wz (ac_fr F + 208)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192)) y28 y29 y30 y31)
             FR3 (wz A_A11_walk.A11_LOC2) fc3 None m5 (seg_rom psegs))) ->
    implMDA RNG (zstepD 11%N d) s
      (A_tr_closeA.arm_clampQA LIB hp AI glob_shzA F RNG 11%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A) s0)
      (MS (arm_regsA F ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (Z.of_N 11%N)) s5
                     t3 t4 t5 t6)
          FR (wz (A_ARM_ENTRY 11%N)) fc None m (seg_rom psegs)).
  Proof.
    intros F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP [c MC] FSV AF AK DI [ROOM PLP] ARS FRM KZ.
    (* ---- open the invariant ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as MO0.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VHU & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM & VAB
                       & SMF0 & SMF32 & ATR).
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FAKR & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3).
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    destruct VFK as (cf & INF & VSZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    rewrite Z11, op_def_queryA_split.
    (* ---- target_run's frame, split at the out slot ---- *)
    unfold aframeA, aframe_cells in AF.
    set (flo := aflo_cells (ac_fr F) T X) in *.
    set (fhi := afhi_cells sn st h2 fsv) in *.
    assert (FLO : Z.of_nat (cells_size flo) = 568) by (subst flo; rewrite aflo_cells_size; reflexivity).
    assert (FSZw : forall w, Z.of_nat (cells_size (flo ++ C8 w :: fhi)) = 704).
    { intros w. change (flo ++ C8 w :: fhi) with (aframe_cells (ac_fr F) T X w sn st h2 fsv).
      rewrite (aframe_cells_size _ _ _ _ _ _ _ _ FSV). reflexivity. }
    assert (FHI : Z.of_nat (cells_size fhi) = 128).
    { pose proof (FSZw hv) as E. rewrite cells_size_app in E. cbn [cells_size csize] in E. lia. }
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F) flo (C8 hv :: fhi)) AF)
      as [FLO1 FR568].
    rewrite FLO in FR568.
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m (ac_s1 F + 568) [C8 hv] fhi)
                  FR568) as [S568 FHI1].
    change (Z.of_nat (cells_size [C8 hv])) with 8 in FHI1.
    replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) in FHI1 by lia.
    (* ==== q11_s0: the out slot := 0 ; want_def(V, &out) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    unfold arm_regsA. change (A_ARM_ENTRY 11%N) with A_A11_walk.A11_ENTRY.
    eapply (A_A11_walk.q11_s0 FR fc (ac_s1 F) (V_A F) (ac_fr F) _ RNG m hv);
      [ exact S568 | exact MI | unfold ARM_STACK_A in *; lia | unfold ARM_STACK_A in *; lia
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK| unfold ARM_STACK_A in *; lia| lia] | ].
    intros m2 C568' MI2 MU2 WM2.
    (* ---- the invariant after the store (A_minvA.minvc_close_armA, a stack-window footprint) ---- *)
    set (W0 := [(ac_s1 F + 568, ac_s1 F + 576)]) in MU2.
    assert (WA0 : warmA F W0 []).
    { subst W0. apply warmA_cons_stk; [unfold ARM_STACK_A in *; lia| lia|]. apply warmA_nil. }
    assert (DW0 : forall A0 n0, A0 + n0 <= ac_s1 F + 568 \/ ac_s1 F + 576 <= A0 -> disjoint_from W0 A0 n0).
    { intros A0 n0 H. subst W0. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (FRC2 : rw_cells psegs m2 (ac_s1 F) (flo ++ C8 (wz 0) :: fhi)).
    { apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2 (ac_s1 F) flo
                      (C8 (wz 0) :: fhi))). split.
      - eapply rw_cells_transport; [exact FLO1| exact MU2| exact WM2|]. apply DW0. rewrite FLO. left; lia.
      - rewrite FLO. apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m2
                                     (ac_s1 F + 568) [C8 (wz 0)] fhi)). split; [exact C568'|].
        change (Z.of_nat (cells_size [C8 (wz 0)])) with 8. replace (ac_s1 F + 568 + 8) with (ac_s1 F + 576) by lia.
        eapply rw_cells_transport; [exact FHI1| exact MU2| exact WM2|]. apply DW0. right; lia. }
    destruct (stk_split psegs m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(unfold ARM_STACK_A in *; lia)) as [STLm _].
    assert (ST2lo : stk psegs m2 (ac_lo F) (ac_s1 F)).
    { eapply stk_transport_disjoint; [exact STLm| exact MU2| exact WM2|]. apply DW0. left. lia. }
    assert (ST2F : stk psegs m2 (ac_lo F) (ac_sp F)).
    { pose proof (stk_release psegs m2 (ac_lo F) (ac_s1 F) _ ST2lo FRC2 ltac:(unfold ARM_STACK_A in *; lia)) as X0.
      rewrite (FSZw (wz 0)) in X0. replace (ac_s1 F + 704) with (ac_sp F) in X0 by lia. exact X0. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF))
      as (VB0 & _ & VBB).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in VB0, VBB.
    assert (V2 : VAT psegs m2 (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU2| exact WM2|]. rewrite vcells_size. apply DW0. left.
      unfold V_A, A_V_OFF, A_V_SIZE, VSIZE, ARM_STACK_A in *. lia. }
    assert (SO2 : stdout_file m2 (psa_so s)).
    { eapply (A_hsiteA.stdout_file_munchA W0 m m2); [exact SO| exact MU2| exact WM2| |]; apply DW0; left;
        unfold ARM_STACK_A in *; lia. }
    assert (SZ2 : stk_shz0 psegs m2 (ac_sp F) ARM_STACK_A).
    { unfold stk_shz0, shz0, u8ro in *.
      eapply bytes_at_transport; [exact SZ0| exact MU2|]. rewrite repeat_length, nshz_val by (unfold ARM_STACK_A in *; lia).
      apply DW0. left. rewrite shadow_of_div. unfold ARM_STACK_A, SHB in *. clear - AL AH ALO ALS AAB AB47 ESPn.
      Z.div_mod_to_equations; lia. }
    assert (SCR2 : scratch_okA m2 d LA).
    { eapply (A_hsiteA.scratch_okA_munchA W0 m m2 d d LA); [exact SCR| reflexivity| exact MU2| exact WM2| | | | |].
      1-4: apply DW0; left; unfold ARM_STACK_A in *; lia.
      intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m b HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb))
        as (_ & _ & BT). apply DW0. left. unfold ARM_STACK_A in *. lia. }
    assert (MC2 : MemInvAc LIB hp AI glob_shzA F RNG d s m2 c).
    { apply (A_minvA.minvc_close_armA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
               F RNG d d s s m m2 W0 [] c c LA LBL errv MO0 AOKs MU2 WM2 WA0);
        [ intros iv [] | exact MI2 | exact ST2F | exact SO2 | reflexivity | exact SZ2 | exact SCR2 | exact V2 | exact REL
        | exact WF | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | reflexivity | reflexivity | reflexivity ]. }
    assert (P02 : presFA AI F (winVA F) m m2)
      by exact (A_minvA.presF_armA AI F RNG s LA LBL m m2 W0 [] HP AOKs MU2 WM2 WA0 (fun iv H => match H with end)).
    assert (AK2 : afkA F m2) by exact (ASpKitS.afk_keepVA AI F m m2 AOK P02 AK).
    (* ==== want_def(V, &out) (WSITE) ==== *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG d s m2 c) MC2) as (LA2 & LBL2 & errv2 & MO2).
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (WSITE F RNG d s m2 c LA2 LBL2 errv2 (ac_s1 F + 568) (ac_s1 F) flo fhi (wz 0));
        [ exact AOKs | exact FP | exact MO2 | exact DI | exact SMF0 | exact SMF3
        | apply atraces_inA; [exact ATR| unfold ATRACES_A; left; reflexivity]
        | unfold A_d2wStmt.D2W_FREE_RAS;
          repeat (apply Forall_cons; [apply atraces_inA; [exact ATR| unfold ATRACES_A; cbn [In]; tauto]|]); apply Forall_nil
        | exact PLP | exact ROOM | exact ARS | exact FRC2
        | rewrite (FSZw (wz 0)); lia
        | clear - FLO ESPn; lia   (* r2: the contract set r4 (board                  ): the out slot below ac_sp F - 32 *)
        | clear - A32 ESPn; Z.div_mod_to_equations; lia
        | unfold ARM_STACK_A, A_wdsiteS.WD_STACK_A, KILL_STACK_A; lia
        | right; rewrite FLO; reflexivity
        | unfold A_A11_walk.A11_RET_WD; rewrite unsigned_lit by (cbn; lia); reflexivity
        | exact FRM ]. }
    cbv beta. intros [w d1] s1' RNG1 ms1 (FPLE1 & PO1).
    cbv beta iota delta [A_wdsiteS.wdA_postA] in PO1.
    destruct PO1 as (u0 & u1 & u2 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & u3 & u4 & u5 & u6 & FR1 & fc1 & m3 & c1 & pv & hv'
                     & -> & FRM1 & MC3 & FRC3 & PR23 & DI1 & MF1 & WV23 & WR).
    cbn [fst snd]. cbv beta iota.
    pose proof (ATopKitA.mf_of_mfA _ _ _ MF1) as MF1'.
    assert (PR03 : presFA AI F (winVA F) m m3) by (eapply (ASpPres.presFA_trans AI F); [exact P02| exact PR23]).
    assert (AK3 : afkA F m3) by exact (ASpKitS.afk_keepVA AI F m2 m3 AOK PR23 AK2).
    assert (FP1 : fpA F RNG1)
      by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.AFpZoneA.fpA_fpk AI F RNG RNG1 RNG _ _ m AOKs HP FPLE1 FP).
    (* ---- where the fake frame lies (as       's A38_kitA.layout38A derives it) ---- *)
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FBL : AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP).
    { clear - FKF FS AL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
      lia. }
    assert (AMB : amem_rng (ac_fr F) 512).
    { clear - FKF FS AL AH. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF.
      unfold amem_rng, SHB, HIGHMEM_LO. lia. }
    assert (SHD : Z.shiftr (ac_fr F) 3 = ac_fr F / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (S1R : 0 <= ac_s1 F /\ ac_s1 F + 704 <= 2 ^ 47 /\ ATOP + 4096 <= ac_s1 F)
      by (unfold ARM_STACK_A in ALS; clear - ALO ALS AAB AB47 ESPn AL AH; lia).
    (* ---- the invariant after want_def, opened; the phase invariant with no new block, based at this memory ---- *)
    destruct (proj1 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d1 s1' m3 c1) MC3) as (LA3 & LBL3 & errv3 & MO3).
    pose proof FP1 as (FSTK1 & _ & _ & _ & _ & _ & _ & FFR1 & FFRS1).
    pose proof (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Startup_kit.rw_cells_app psegs m3 (ac_s1 F) flo
                         (C8 hv' :: fhi)) FRC3) as [FLO3 _].
    assert (C80 : rw_cells psegs m3 (ac_s1 F + 88) [C8 (wz (ac_fr F + 224)); C8 (wz (ac_fr F + 208))])
      by exact (A_tr_closeA.rw_cells_takeA _ _ _ 2 (A_tr_closeA.rw_cells_skipA _ _ _ 11 FLO3)).
    assert (R80 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_s1 F + 88) 16)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK1| unfold ARM_STACK_A in *; lia| lia]).
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mfa_pc _ _ _ MF1); pose proof (mfa_fe _ _ _ MF1); lia).
    assert (AX0 : ax8A LIB hp AI glob_shzA F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) (ac_s1 F) (flo ++ C8 hv' :: fhi) 0 d1
                    s1' m3 c1 [] errv3).
    { pose proof MO3 as (_ & _ & _ & CH3 & _ & _ & LR3 & _).
      split; [exact MO3|]. split; [exact FRC3|]. split; [rewrite (FSZw hv'); lia|].
      split; [unfold ARM_STACK_A in *; lia|].
      split; [intros a Ha HC; split; [reflexivity| auto]|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [constructor; try reflexivity; try lia; exists []; reflexivity|].
      split; [exact DI1|]. split; [reflexivity|]. split; [exact LR3|].
      exact (arena_chain_blocks_ofA _ _ _ _ CH3). }
    (* ==== the model's 32-bit read against the four inlined cursor steps (q11_preA), at V's window ==== *)
    eapply (q11_preA LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF
              (fun sl => q11A_restM w sl) (winVA F) F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) _ 0 d1 s1' m3 c1 errv3
              (ac_fr F));
      [ intros a Ha; exact Ha | exact AX0 | exact AOKs | exact FP1 | rewrite (mfa_prog _ _ _ MF1); exact PLP | lia
      | lia | lia | unfold V_A, A_V_OFF; lia | exact C80 | exact R80 | ].
    intros sl d3 m4 c3 b0 b1 b2 y1' y14 y15 y16 AX3 B0R B1R B2R ESL MVH MU4 WM4 PR34.
    cbv beta.
    assert (AK4 : afkA F m4) by exact (ASpKitS.afk_keepVA AI F m3 m4 AOK PR34 AK3).
    (* the invariant over the contract's window (the arm writes locals from here on) *)
    assert (AXL4 : A_inlrdS.axWA LIB hp AI glob_shzA (winArmA F) F RNG1 m3 d1 d1 LA3 LBL3 (pws c1) (ac_s1 F)
                     (flo ++ C8 hv' :: fhi) 0 d3 s1' m4 c3 [] errv3).
    { destruct AX3 as (X1 & X2 & X3 & X4 & X5 & X6).
      split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split; [exact X4|]. split; [| exact X6].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact X5| exact WVA]. }
    pose proof AXL4 as (MO4 & _). cbn [app] in MO4.
    pose proof MO4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI4 & _).
    (* ==== THE LOCALS: afkA opened at pend (+ 208, shadow byte 26) and bits (+ 224, shadow byte 28) ==== *)
    destruct (A_inllwA.afk_split2A F m4 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat (-8) (-8)
                ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) eq_refl eq_refl AK4)
      as (REST4 & (j1 & L1) & (j2 & L2) & SH1 & SH2).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 176) with (ac_fr F + 208) in L1 by (unfold A_FK_LOC; lia).
    replace (ac_fr F + A_FK_LOC + Z.of_nat 192) with (ac_fr F + 224) in L2 by (unfold A_FK_LOC; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 22) with (Z.shiftr (ac_fr F) 3 + SHB + 26) in SH1
      by (unfold shadow_of; lia).
    replace (shadow_of (ac_fr F) + 4 + Z.of_nat 24) with (Z.shiftr (ac_fr F) 3 + SHB + 28) in SH2
      by (unfold shadow_of; lia).
    assert (R26 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (Z.shiftr (ac_fr F) 3 + SHB + 26) 1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS1| unfold shadow_of; lia| unfold shadow_of; lia]).
    assert (R28 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (Z.shiftr (ac_fr F) 3 + SHB + 28) 1)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS1| unfold shadow_of; lia| unfold shadow_of; lia]).
    assert (RLP : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 208) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    assert (RLB : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng RNG1 (ac_fr F + 224) 4)
      by (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFR1| lia| lia]).
    set (W4 := [(Z.shiftr (ac_fr F) 3 + SHB + 26, Z.shiftr (ac_fr F) 3 + SHB + 27); (ac_fr F + 208, ac_fr F + 212);
                (Z.shiftr (ac_fr F) 3 + SHB + 28, Z.shiftr (ac_fr F) 3 + SHB + 29); (ac_fr F + 224, ac_fr F + 228)]).
    assert (LWP : A_inllwA.lw_piecesA F W4).
    { unfold A_inllwA.lw_piecesA. subst W4. clear - F.
      repeat (apply Forall_cons;
              [cbn [fst snd]; unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF, shadow_of;
               first [left; lia| right; lia]|]).
      apply Forall_nil. }
    assert (LWR : Forall (fun iv : Z * Z =>
                (ac_fr F + A_FK_LOC + Z.of_nat 176 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (176 + 4))
                \/ (ac_fr F + A_FK_LOC + Z.of_nat 192 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (192 + 4))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 22 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 22))
                \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 24 <= fst iv
                    /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 24))
                \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W4).
    { subst W4. clear - F.
      repeat (apply Forall_cons;
              [cbn [fst snd]; unfold A_FK_LOC, shadow_of;
               first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia]|]).
      apply Forall_nil. }
    destruct w as [[[[slot hnv] z] ds0]|].
    2: { (* ======== no stream: SKIP ======== *)
      destruct WR as (-> & _).
      cbv beta iota delta [q11A_restM].
      apply A_hsiteA.implMDA_retD'.
      eapply (A_A11_walk.q11_loc FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 0 (Z_to_bv 8 (-8)) (Z_to_bv 8 (-8)) j1 j2);
        [ lia | exact AMB | lia | lia | lia | left; rewrite SHD; unfold SHB; clear - S1R FBL AL AH; Z.div_mod_to_equations; lia
        | exact MI4 | exact SH1 | exact SH2 | exact L1 | exact L2 | exact R26 | exact R28 | exact RLP | exact RLB
        | | intros m5 P0; exfalso; apply P0; reflexivity ].
      intros m5 _ MU5 WM5 MI5 C26 C28 CLP CLB. fold W4 in MU5.
      destruct (A_inllwA.lw_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winArmA F) F RNG1 m3 d1 d1
                  LA3 LBL3 (pws c1) (ac_s1 F) _ 0 d3 s1' m4 m5 c3 [] errv3 W4 (fun a H => H) AXL4 AOKs MI5 MU5 WM5 LWP)
        as (AX5 & KS5).
      pose proof (A_inllwA.loc_rest2_lwA F 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat m4 m5 W4 AOKs
                    ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) MU5 LWR REST4) as REST5.
      (* ---- q11_tail: the two shadow bytes poisoned again ---- *)
      eapply (A_A11_walk.q11_tail FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m5 (Z_to_bv 8 4) (Z_to_bv 8 4));
        [ exact AMB | exact MI5 | exact C26 | exact C28 | exact R26 | exact R28 | ].
      intros m6 MU6 WM6 MI6 C26' C28'.
      set (W2 := [(Z.shiftr (ac_fr F) 3 + SHB + 26, Z.shiftr (ac_fr F) 3 + SHB + 27);
                  (Z.shiftr (ac_fr F) 3 + SHB + 28, Z.shiftr (ac_fr F) 3 + SHB + 29)]) in MU6.
      assert (LWP2 : A_inllwA.lw_piecesA F W2).
      { unfold A_inllwA.lw_piecesA. subst W2. clear - F.
        repeat (apply Forall_cons;
                [cbn [fst snd]; unfold A_FK_LOC, A_FK_LSH_LO, A_FK_LSH_HI, V_A, A_V_OFF, shadow_of;
                 first [left; lia| right; lia]|]).
        apply Forall_nil. }
      assert (LWR2 : Forall (fun iv : Z * Z =>
                  (ac_fr F + A_FK_LOC + Z.of_nat 176 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (176 + 4))
                  \/ (ac_fr F + A_FK_LOC + Z.of_nat 192 <= fst iv /\ snd iv <= ac_fr F + A_FK_LOC + Z.of_nat (192 + 4))
                  \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 22 <= fst iv
                      /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 22))
                  \/ (shadow_of (ac_fr F) + 4 + Z.of_nat 24 <= fst iv
                      /\ snd iv <= shadow_of (ac_fr F) + 4 + Z.of_nat (S 24))
                  \/ (V_A F <= fst iv /\ snd iv <= V_A F + A_V_SIZE)) W2).
      { subst W2. clear - F.
        repeat (apply Forall_cons;
                [cbn [fst snd]; unfold A_FK_LOC, shadow_of;
                 first [left; lia| right; left; lia| right; right; left; lia| right; right; right; left; lia]|]).
        apply Forall_nil. }
      destruct (A_inllwA.lw_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winArmA F) F RNG1 m3 d1 d1
                  LA3 LBL3 (pws c1) (ac_s1 F) _ 0 d3 s1' m5 m6 c3 [] errv3 W2 (fun a H => H) AX5 AOKs MI6 MU6 WM6 LWP2)
        as (AX6 & KS6).
      pose proof (A_inllwA.loc_rest2_lwA F 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat m5 m6 W2 AOKs
                    ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) MU6 LWR2 REST5) as REST6.
      pose proof (ASegKitA.frameA_facts (ac_fr F) AMB) as (FB0 & FB1 & SB0 & SB1 & SEP).
      assert (CLP6 : rw_cells psegs m6 (ac_fr F + 208) [C4 (wz 0)]).
      { apply (ShadowKitA.rw_cells_munch psegs _ m5 m6 _ _ CLP MU6). intros x Hx. subst W2. cbn [outside].
        cbn [cells_size csize] in Hx. clear - Hx SEP. repeat split; try exact I; lia. }
      assert (CLB6 : rw_cells psegs m6 (ac_fr F + 224) [C4 (wz 0)]).
      { apply (ShadowKitA.rw_cells_munch psegs _ m5 m6 _ _ CLB MU6). intros x Hx. subst W2. cbn [outside].
        cbn [cells_size csize] in Hx. clear - Hx SEP. repeat split; try exact I; lia. }
      assert (AK6 : afkA F m6).
      { apply (A_inllwA.afk_join2A F m6 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat (-8) (-8) [C4 (wz 0)] [C4 (wz 0)]
                 ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) eq_refl eq_refl eq_refl eq_refl REST6).
        - replace (ac_fr F + A_FK_LOC + Z.of_nat 176) with (ac_fr F + 208) by (unfold A_FK_LOC; lia). exact CLP6.
        - replace (ac_fr F + A_FK_LOC + Z.of_nat 192) with (ac_fr F + 224) by (unfold A_FK_LOC; lia). exact CLB6.
        - replace (shadow_of (ac_fr F) + 4 + Z.of_nat 22) with (Z.shiftr (ac_fr F) 3 + SHB + 26)
            by (unfold shadow_of; lia). exact C26'.
        - replace (shadow_of (ac_fr F) + 4 + Z.of_nat 24) with (Z.shiftr (ac_fr F) 3 + SHB + 28)
            by (unfold shadow_of; lia). exact C28'. }
      (* ---- the clamp entry with s6 = 2 ---- *)
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
      pose proof AX6 as (MO6 & FRM6 & _ & _ & PR6 & _ & _ & _ & _ & MF6 & DI6 & _). cbn [app] in MO6.
      assert (MFA : mfA (6 + 0) d d3) by (eapply A8_axA.mfA_trans; [exact MF1| exact MF6| lia| lia]).
      assert (RBX : 0 <= DSL_SKIP < 2 ^ 64) by (unfold DSL_SKIP; lia).
      change (wz A_A11_walk.A11_EXIT) with (wz A_tr_tailA.A_T_CLAMP).
      refine (A_tr_closeA.arm_clampQ_introA LIB hp AI glob_shzA F RNG RNG1 11%N DSL_SKIP d d3 s1' T X hv' sn st h2 fsv m m6
                _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RBX _).
      eapply (A_copyTA.endR_of_mfA srep_defA srep_infA trepA tfpA hp AI glob_shzA F RNG RNG1 d d3 s1' m m6 c3 T X hv' sn
                st h2 fsv (6 + 0));
        [ exact FPLE1 | exact FP1 | exact ESP | exact AOK
        | apply (proj2 (MemInvAc_iff LIB hp AI glob_shzA F RNG1 d3 s1' m6 c3)); exists LA3, LBL3, errv3; exact MO6
        | exact FRM6 | exact AK6
        | eapply (ASpPres.presFA_trans AI F);
            [ eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR03| exact WVA] | exact PR6 ]
        | exact DI6 | exact (ATopKitA.mf_of_mfA _ _ _ MFA) | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FRM1 ]. }
    (* ======== a stream: the locals in scope, then [KZ] ======== *)
    destruct WR as (PVR & SLT & HNR & NTH1 & PWS1 & HV).
    assert (HV' : hv' = wz hnv) by (rewrite HV; destruct (Z.eqb_spec (ac_s1 F + 568) 0); [lia| reflexivity]).
    clear HV. subst hv'.
    cbv beta iota delta [q11A_restM].
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp.A_zallocA.implMDA_prefix.
    eapply (A_A11_walk.q11_loc FR1 fc1 (ac_s1 F) (V_A F) (ac_fr F) _ RNG1 m4 pv (Z_to_bv 8 (-8)) (Z_to_bv 8 (-8)) j1 j2);
      [ lia | exact AMB | lia | lia | lia | left; rewrite SHD; unfold SHB; clear - S1R FBL AL AH; Z.div_mod_to_equations; lia
      | exact MI4 | exact SH1 | exact SH2 | exact L1 | exact L2 | exact R26 | exact R28 | exact RLP | exact RLB
      | intros m5 P0; exfalso; lia | ].
    intros m5 _ MU5 WM5 MI5 C26 C28 CLP CLB. fold W4 in MU5.
    destruct (A_inllwA.lw_close LIB hp AI glob_shzA LR_FRAMEc LR_VM GS_ACI ACI_FILE ACI_BUF (winArmA F) F RNG1 m3 d1 d1
                LA3 LBL3 (pws c1) (ac_s1 F) _ 0 d3 s1' m4 m5 c3 [] errv3 W4 (fun a H => H) AXL4 AOKs MI5 MU5 WM5 LWP)
      as (AX5 & KS5).
    pose proof (A_inllwA.loc_rest2_lwA F 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat m4 m5 W4 AOKs
                  ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) MU5 LWR REST4) as REST5.
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    eapply (KZ RNG1 d1 d3 s1' m3 m5 c1 c3 LA3 LBL3 errv3 slot hnv z ds0 pv sl b0 b1 b2 FR1 fc1);
      [ exact FPLE1 | exact FP1 | exact PR03 | exact MF1' | exact DI1 | exact AX5 | exact REST5 | exact C26 | exact C28
      | exact CLP | exact CLB | exact SLT | exact NTH1 | exact PWS1 | exact PVR | exact HNR | exact B0R | exact B1R
      | exact B2R | exact ESL | exact FRM1 | exact MVH ].
  Qed.
End Arm11HeadA.

(* ====              (row A_A11 second writer): Section P11T = the r2 A11_topTA, from           's e12 base         , over
   Pf/A_A11_walk         , to          's interface (      ). Names unqualified: q11A_someM, query_line, query_line_len,
   query_line_bytes, sx32_u32_low, zline_def_query, slen_mod (         's     copies); A11_topCA.loc_ride11 (its ed.2).
   CHANGED STATEMENT (row-internal): q11_c4A. OLD: binders .. s0 s10; the frame aframe_cells (ac_fr F) T X ..; the start
   state at f_dsl_note in 11-15 roles (s5 = 11, s6 = FB + 208, s7 = shadow_of FB, s8 = SHB, s9 = 1, s10 free, s11 = V);
   arm_clampQA .. s0 s10. NEW: binders .. s0 (no s10); the frame aframe_cells (ac_fr F) T (AFrameWA.ascr_set248
   (AFrameWA.ascr_set424 X (Z.of_N 11)) (DslZlib.WB_OF hn)) .. (r2's q11_pend stores the op index at 424 and the wb at
   248); the start state =          's q11_c3A KK state: s2 = bnd, s3 = slen, s4 = rcv, s5 = FB + 224, s6 = SHB,
   s7 = shadow_of FB, s8 = FB + 208, s9 = V + 576, s10 = V, s11 = V + 192 (a0 .. a7 and the rest as before);
   arm_clampQA .. s0 (no s10). Every other premise is unchanged. Proof: q11_noted reloads s4 = 11 from the frame word 424
   (aflo word 53), then q11_tail and the clamp. ==== *)
Section P11T.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.

  Lemma q11_c4A : forall (F : actxA) (RNG0 RNG1 : footprint) (m00 m10 : mem) (d00 d3 : DS) (s1 : PStateA) (c3 : vmc)
      (LA10 LBL10 : list ablk3) (errv10 : word) (T : atrsA) (X : ascrA) (sn st h2 : word) (fsv : list cell)
      (hn sl rcv pend bits KT : Z) (ds : deflate_state) (s0 : word)
      (t0 t1 t2 t3 t4 t5 t6 : word) (FR3 : bvmap 5 word) (fc10 : bv 32),
    let slen := Z.land sl 1048575 in
    let bnd := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.dboundA (d_t d3) ds slen in
    actx_okA F -> ac_sp F = ac_s1 F + A_TRF_SIZE -> fpA F RNG0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFpZone.fpk (ac_L F) RNG0 RNG1 -> cells_size fsv = 104%nat ->
    MemInvAo LIB LibRepA.hpA AI glob_shzA F RNG1 d3 s1 m10 c3 LA10 LBL10 errv10 ->
    rw_cells psegs m10 (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set248 (AFrameWA.ascr_set424 X (Z.of_N 11%N)) (DslZlib.WB_OF hn)) (wz hn) sn st h2 fsv) ->
    presFA AI F (winArmA F) m00 m10 ->
    A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m10 ->
    rw_cells psegs m10 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m10 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)] ->
    rw_cells psegs m10 (ac_fr F + 208) [C4 (wz pend)] -> rw_cells psegs m10 (ac_fr F + 224) [C4 (wz bits)] ->
    rw_cells psegs m10 (ac_s1 F - 16) [C8 (wz rcv)] ->
    A_ksiteS.mfA KT d00 d3 -> 0 <= KT <= 16 -> arm_room d00 -> dinv d3 ->
    DeflateApi2.deflatePending14_m ds = (rcv, pend, bits) ->
    0 <= hn < 2^64 -> -2^31 <= rcv < 2^31 -> 0 <= pend < 2^32 -> -2^31 <= bits < 2^31 -> 0 <= bnd < 2^64 -> frm0 fc10 ->
    implMDA RNG1 (q11A_someM hn ds sl d3) s1
      (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG0 11%N d00 m00 T sn st fsv (wz (ac_gp F)) (wz RATP_A)
         s0)
      (MS (mkR (wz A_A11_walk.A11_RET_NOTE) (wz (ac_s1 F - 16)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 (wz (ac_s1 F))
               (wz (V_A F)) (wz A_A11_walk.A_FMT_def_query11) (wz (DslZlib.WB_OF hn)) (wz slen) (wz bnd)
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen)) (sx32 (wz pend)) (wz bits)
               (wz bnd) (wz slen) (wz rcv) (wz (ac_fr F + 224)) (wz SHB)
               (wz (shadow_of (ac_fr F))) (wz (ac_fr F + 208)) (wz (V_A F + 576)) (wz (V_A F)) (wz (V_A F + 192))
               t3 t4 t5 t6)
          FR3 (wz AddrA.f_dsl_note) fc10 None m10 (seg_rom psegs)).
  Proof.
    intros F RNG0 RNG1 m00 m10 d00 d3 s1 c3 LA10 LBL10 errv10 T X sn st h2 fsv hn sl rcv pend bits KT ds s0
           t0 t1 t2 t3 t4 t5 t6 FR3 fc10 slen bnd
           AOK ESP FP0 FPLE FSV MO10 FRM10 PR00 REST10 C26 C28 CLP CLB RC10 MFT KT0 ROOM DI3 EDP HNR RCR PNR BTR BDR FC10.
    pose proof (actx_okA_site F AOK) as AOKs.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INBF & TOP & FKR & FKA & VFK & SMF3 & UZ2 & UZ1 & RV & VIM
                       & VAB & SMF0 & SMF32 & ATR).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ESP as ESPn. unfold A_TRF_SIZE in ESPn.
    assert (LAY : (ac_lo F + (ARM_STACK_A - 704) <= ac_s1 F /\ ac_s1 F + 704 <= 2^47 /\ ATOP + 4096 <= ac_lo F /\ 0 <= ac_s1 F)
                  /\ (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= ATOP) /\ V_A F + VSIZE <= ac_lo F)
      by (eapply A38_kitA.layout38A; eassumption).
    destruct LAY as ((S1a & S1b & S1c & S1d) & (FBa & FBb) & VLO).
    unfold ARM_STACK_A in S1a.
    destruct VFK as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size] in FKF.
    assert (FS : 1128 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize cf)
      by (unfold A_V_OFF, A_V_SIZE in VSZ; lia).
    assert (FWIN : (AddrA.img_hi <= ac_fr F /\ ac_fr F + 1128 <= 2147446784)
                   \/ (17594333495296 <= ac_fr F /\ ac_fr F + 1128 <= ATOP)).
    { clear - FKF FS. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FKF. lia. }
    assert (AMB : amem_rng (ac_fr F) 512) by (clear - FWIN AH; unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (SHDs : Z.shiftr (ac_fr F) 3 = ac_fr F / 8) by (rewrite Z.shiftr_div_pow2 by lia; reflexivity).
    assert (FP1 : fpA F RNG1) by (fpAk FPLE; exact FP0).
    (* ---- the numbers ---- *)
    assert (SLR : 0 <= slen < 2^20).
    { unfold slen. rewrite slen_mod. apply Z.mod_pos_bound. lia. }
    pose proof (A_leavesA.compressBound_smallA slen SLR) as [_ CBR].
    assert (WBR : -2^31 <= DslZlib.WB_OF hn < 2^31).
    { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
      pose proof (Z.mod_pos_bound hn (2^8) ltac:(lia)). lia. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mfa_pc _ _ _ MFT); pose proof (mfa_fe _ _ _ MFT); lia).
    pose proof ROOM as (RM1 & RM2 & RM3).
    assert (OB3 : d_out_bytes d3 + 239 < 2^63).
    { pose proof (mfa_out_bytes _ _ _ MFT) as X0. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. }
    set (line := query_line (DslZlib.WB_OF hn) slen bnd
                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen) pend bits rcv).
    assert (LL : 1 <= zlength line <= 239)
      by exact (query_line_len _ _ _ _ _ _ _).
    (* ==== the model: the pending triple ; the header table's record (no machine step) ; the note ==== *)
    unfold q11A_someM. rewrite EDP. cbv beta iota zeta.
    apply (A_hsiteA.implMDA_run_bind RNG1 _ (fun d0 => (hd_lookup (zt_heads (d_t d0)) (ds_gzhead ds), d0)));
      [intros st0; reflexivity|].
    cbn [fst snd].
    apply A_hsiteA.implMDA_bindD_cps.
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.ImplAKit.implMDA_mono.
    { eapply (NSITE F RNG1 d3 s1 m10 c3 LA10 LBL10 errv10 ZF_def_query_wb line
                [PA_i (DslZlib.WB_OF hn); PA_lu slen; PA_lu bnd;
                 PA_lu (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Deflate.compressBound_m slen); PA_u pend; PA_i bits;
                 PA_i rcv]
                A_A11_walk.A_FMT_def_query11 (ac_s1 F - 16) [wz rcv]).
      - exact AOKs.
      - exact FP1.
      - exact MO10.
      - exact SMF0.
      - exact SMF3.
      - unfold ARM_STACK_A, A_nsiteS.NOTE_STACK_A in *. lia.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.Prelim.zlength. cbn [length Z.of_nat]. lia.
      - clear - A32 ESPn. Z.div_mod_to_equations. lia.
      - change (u64s [wz rcv]) with (cells_bytes [C8 (wz rcv)]).
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.SysStep.rw_cells_bytes_at. exact RC10.
      - vm_compute. reflexivity.
      - cbn [A_nsiteS.args_staticA app].
        split; [apply A8_tailA.arg_iA; [exact WBR| reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [exact BDR| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| rewrite unsigned_lit by lia; reflexivity]|].
        split; [split; [lia| apply sx32_u32_low; lia]|].
        split; [apply A8_tailA.arg_iA; [lia| reflexivity]|].
        split; [apply A8_tailA.arg_iA; [exact RCR| reflexivity]| exact I].
      - apply zline_def_query; [exact WBR| lia| exact BDR| lia| lia| lia| exact RCR].
      - vm_compute. reflexivity.
      - exact LL.
      - exact (query_line_bytes _ _ _ _ _ _ _).
      - exact OB3.
      - exact FC10. }
    cbv beta. intros [u11 d11] sN RNG11 ms11 (FPLE11 & PO11).
    destruct PO11 as (n0 & n1 & n2 & n3 & n4 & n5 & n6 & n7 & n8 & n9 & n10 & n11 & n12 & n13 & n14 & FR11 & fc11 & m11 & ->
                      & FC11 & ED11 & MO11 & PR1011 & MU1011 & WM1011 & KP11).
    cbn [snd] in ED11. subst d11. cbn [fst snd].
    set (dN := A_nsiteS.vnote_dA true line d3) in *.
    pose proof MO11 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI11 & _).
    assert (FP11 : fpA F RNG11) by (fpAk FPLE11; exact FP1).
    pose proof FP11 as (FSTK11 & FSTKS11 & FIMG11 & FIMGS11 & _ & _ & _ & FFR11 & FFRS11).
    (* ---- at m11: the frame (the note keeps every byte at or above its sp), the locals (outside V's window) ---- *)
    assert (FRM11 : rw_cells psegs m11 (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set248 (AFrameWA.ascr_set424 X (Z.of_N 11%N)) (DslZlib.WB_OF hn)) (wz hn) sn st h2 fsv))
      by exact (ATopKitA.keep_cells20 m10 m11 (ac_s1 F - 16) (ac_s1 F) _ ltac:(lia) ltac:(lia) KP11 FRM10).
    assert (REST11 : A_inllwA.loc_rest2A (ac_fr F) 176 4 22 192 4 24 m11)
      by exact (A_inllwA.loc_rest2_keepVA AI F 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat m10 m11 AOKs
                  ltac:(lia) ltac:(unfold A_FK_LOCSZ; lia) ltac:(lia) ltac:(lia) PR1011 REST10).
    assert (C26_11 : rw_cells psegs m11 (Z.shiftr (ac_fr F) 3 + SHB + 26) [C1 (Z_to_bv 8 4)]).
    { apply (A_inllwA.lw_keepVA AI F m10 m11 _ _ AOKs PR1011 C26). right.
      unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
    assert (C28_11 : rw_cells psegs m11 (Z.shiftr (ac_fr F) 3 + SHB + 28) [C1 (Z_to_bv 8 4)]).
    { apply (A_inllwA.lw_keepVA AI F m10 m11 _ _ AOKs PR1011 C28). right.
      unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI. cbn [cells_size csize]. lia. }
    assert (CLP11 : rw_cells psegs m11 (ac_fr F + 208) [C4 (wz pend)]).
    { apply (A_inllwA.lw_keepVA AI F m10 m11 _ _ AOKs PR1011 CLP). left.
      unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
    assert (CLB11 : rw_cells psegs m11 (ac_fr F + 224) [C4 (wz bits)]).
    { apply (A_inllwA.lw_keepVA AI F m10 m11 _ _ AOKs PR1011 CLB). left.
      unfold A_FK_LOC, V_A, A_V_OFF. cbn [cells_size csize]. lia. }
    (* ==== q11_noted: sp := s1 ; s6 = (rc != 0) ==== *)
    apply A_zallocA.implMDA_retD.
    assert (C424_11 : rw_cells psegs m11 (ac_s1 F + 424) [C8 (wz (Z.of_N 11%N))]).
    { pose proof FRM11 as FRMu. unfold aframe_cells in FRMu.
      exact (A_tr_closeA.rw_cells_takeA _ _ _ 1 (A_tr_closeA.rw_cells_skipA _ _ _ 53 FRMu)). }
    eapply (A_A11_walk.q11_noted FR11 fc11 (ac_s1 F) (V_A F) (ac_fr F) _ RNG11 m11 rcv (wz (Z.of_N 11%N)));
      [ exact RCR | lia | lia | exact MI11 | exact C424_11
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FSTK11| unfold ARM_STACK_A in *; lia| lia]
      | ].
    (* ==== q11_tail: the two locals go out of scope ==== *)
    eapply (A_A11_walk.q11_tail FR11 fc11 (ac_s1 F) (V_A F) (ac_fr F) _ RNG11 m11 (Z_to_bv 8 4) (Z_to_bv 8 4));
      [ exact AMB | exact MI11 | exact C26_11 | exact C28_11
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS11| unfold shadow_of; lia| unfold shadow_of; lia]
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.rng_sub; [exact FFRS11| unfold shadow_of; lia| unfold shadow_of; lia]
      | ].
    intros m12 MU12 WM12 MI12 S26x S28x.
    (* ---- the invariant over the two shadow bytes (      's close over the locals' window) ---- *)
    destruct (A_inllwA.minvo_lwA LIB LibRepA.hpA AI glob_shzA A_libfullA.lr_frame_full A_libfullA.lr_vm_full GS_FRAME
                ACI_FILE ACI_BUF F RNG11 dN sN m11 m12 _ LA10 LBL10 errv10
                [(Z.shiftr (ac_fr F) 3 + SHB + 26, Z.shiftr (ac_fr F) 3 + SHB + 27);
                 (Z.shiftr (ac_fr F) 3 + SHB + 28, Z.shiftr (ac_fr F) 3 + SHB + 29)]
                AOKs MO11 MU12 WM12 MI12) as (MO12 & PR1112).
    { unfold A_inllwA.lw_piecesA.
      constructor; [right; cbn [fst snd]; unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI; lia|].
      constructor; [right; cbn [fst snd]; unfold shadow_of, A_FK_LSH_LO, A_FK_LSH_HI; lia| constructor]. }
    assert (MC12 : MemInvAc LIB LibRepA.hpA AI glob_shzA F RNG11 dN sN m12 _)
      by (apply (proj2 (MemInvAc_iff LIB LibRepA.hpA AI glob_shzA F RNG11 dN sN m12 _)); exists LA10, LBL10, errv10; exact MO12).
    (* ---- at m12: the frame, the locals' pattern back ---- *)
    assert (KX12 : forall a, ac_fr F + 32 <= a < ac_fr F + 480
                     \/ (shadow_of (ac_fr F) + 4 <= a < shadow_of (ac_fr F) + 60 /\ a <> shadow_of (ac_fr F) + 26
                         /\ a <> shadow_of (ac_fr F) + 28) -> m12 (Mem.wa a) = m11 (Mem.wa a)).
    { intros a Ha. apply MU12. unfold shadow_of, SHB in Ha. rewrite ?SHDs in Ha.
      rewrite Mem.wa_unsigned by (clear - Ha FBa FBb AH; Z.div_mod_to_equations; lia).
      cbn [outside]. unfold SHB. rewrite ?SHDs. clear - Ha FWIN AH.
      repeat split; try exact I; Z.div_mod_to_equations; lia. }
    destruct (A11_topCA.loc_ride11 (ac_fr F) m11 m12 (wz pend) (wz bits) KX12 REST11 CLP11 CLB11) as (REST12 & CLP12 & CLB12).
    assert (FRM12 : rw_cells psegs m12 (ac_s1 F) (aframe_cells (ac_fr F) T (AFrameWA.ascr_set248 (AFrameWA.ascr_set424 X (Z.of_N 11%N)) (DslZlib.WB_OF hn)) (wz hn) sn st h2 fsv)).
    { eapply rw_cells_transport; [exact FRM11| exact MU12| exact WM12|].
      cbn [disjoint_from]. unfold SHB. rewrite ?SHDs. clear - FBa FBb S1a S1c AL AH.
      repeat split; try exact I; right; Z.div_mod_to_equations; lia. }
    assert (AK12 : afkA F m12).
    { apply (A_inllwA.afk_join2A F m12 176%nat 4%nat 22%nat 192%nat 4%nat 24%nat (-8) (-8) [C4 (wz pend)] [C4 (wz bits)]);
        [ lia | unfold A_FK_LOCSZ; lia | lia | reflexivity | reflexivity | reflexivity | reflexivity | exact REST12
        | replace (ac_fr F + A_FK_LOC + Z.of_nat 176) with (ac_fr F + 208) by (unfold A_FK_LOC; lia); exact CLP12
        | replace (ac_fr F + A_FK_LOC + Z.of_nat 192) with (ac_fr F + 224) by (unfold A_FK_LOC; lia); exact CLB12
        | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 22) with (Z.shiftr (ac_fr F) 3 + SHB + 26) by (unfold shadow_of; lia);
          exact S26x
        | replace (shadow_of (ac_fr F) + 4 + Z.of_nat 24) with (Z.shiftr (ac_fr F) 3 + SHB + 28) by (unfold shadow_of; lia);
          exact S28x ]. }
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (PR00_12 : presFA AI F (winArmA F) m00 m12).
    { eapply (A_hsiteA.presFA_transA AI F); [exact PR00|].
      eapply (A_hsiteA.presFA_transA AI F); [| exact PR1112].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR1011| exact WVA]. }
    (* ---- the model frame: KT + 1 notes ---- *)
    assert (M1 : mfA 1 d3 dN)
      by (apply A8_tailA.mfA_of_mf8; apply (ArmKit25A.vnote_d_mf true line d3 (proj2 LL) PC3)).
    assert (MT : mfA (KT + 1) d00 dN) by (eapply mfA_trans; [exact MFT| exact M1| lia| lia]).
    assert (DIN : dinv dN) by exact (ArmKit25A.vnote_d_dinv true line d3 (proj2 LL) OB3 DI3).
    (* ==== the end: the clamp entry (      's post) ==== *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ExecF.evtF_done.
    change (wz A_A11_walk.A11_EXIT) with (wz A_tr_tailA.A_T_CLAMP).
    change (if rcv =? 0 then 0 else 1) with (rc_okZ rcv).
    assert (RBX : 0 <= rc_okZ rcv < 2 ^ 64)
      by (unfold rc_okZ, DSL_OK, DSL_LIBERR; destruct (rcv =? Z_OK); lia).
    refine (A_tr_closeA.arm_clampQ_introA LIB LibRepA.hpA AI glob_shzA F RNG0 RNG11 11%N (rc_okZ rcv)
              d00 dN sN T (AFrameWA.ascr_set248 (AFrameWA.ascr_set424 X (Z.of_N 11%N)) (DslZlib.WB_OF hn)) (wz hn) sn st h2
              fsv m00 m12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RBX _).
    eapply (A_copyTA.endR_of_mfA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI glob_shzA
              F RNG0 RNG11 d00 dN sN m00 m12 _ T (AFrameWA.ascr_set248 (AFrameWA.ascr_set424 X (Z.of_N 11%N)) (DslZlib.WB_OF hn)) (wz hn) sn st h2 fsv (KT + 1));
      [ fptr; [exact FPLE| exact FPLE11] | exact FP11 | exact ESP | exact AOK | exact MC12 | exact FRM12 | exact AK12
      | exact PR00_12 | exact DIN | destruct MT; constructor; assumption
      | unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia | exact FC11 ].
  Qed.
End P11T.

(* ===================================================================== *)
(** ARM 11's TOP (the 11-15 D17b/DUA/Sp/A11_topA.v defquery11_A,                 , through           's relabel e12),
    r2 (         ): ArmStmtAS.arm_stmtAxTS at k = 11 over the r2 frame and register file. THE COMPOSITION, as 11-15:
    A_tr_closeA.implMDA_bindDA splits the arm's action at the clamp entry (r2: the shared tail's target_run + 0x5660);
    the walk to it is five pieces: arm11_headA (the entry to + 0x1cac: want_def, the 32-bit read, the two locals into
    scope; no stream: SKIP, closed there), A11_topCA.q11_c1A (the call's registers), q11_c2A (deflatePending writes the
    two locals), q11_c3A (the frame words 424 / 248, deflateBound, compressBound, the note's registers and the stacked
    rc), q11_c4A (the note, the op index back from 424, the locals out of scope, the clamp entry); the close is
    A_tr_closeA.arm_clampQ_closeA (the accounting). r2 vs 11-15: no s6 / s10 binders (r2 arm_regsA fixes s6 .. s11);
    the op index rides in s4 to q11_c3A, which parks it in 424; the frame X reaches q11_c3A unchanged.
    Section hypotheses: the 11-15 top's, the same names (        A11_topA.v l.85-106). *)
(* ===================================================================== *)
Section DefQuery11A.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the arm-family equation, at the ASan allocator and stdout *)
  Hypothesis Z11 : zstepD 11%N = ZArmsGen.op_def_query (amallocD RESV) afreeD psa_so set_so_psa.
  (** the representation's frame and VM laws and the shadow law, in the contract's forms *)
  Hypothesis LR_FRAMEc : forall m m' d ps LA LBL, LIB m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       (in_ablk3 LBL a \/ in_ablk3 (lib_arenaA LA) a \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', (in_ablk3 LBL a' \/ in_ablk3 (lib_arenaA LA) a') /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> LIB m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, LIB m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> LIB m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', glob_shzA m ->
    (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegs m (Mem.wa (shadow_of a)) <> None -> wview psegs m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzA m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
  (** the sites: want_def ; deflatePending ; deflateBound ; the note *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIB LibRepA.hpA AI glob_shzA.
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis DBOUND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.deflateBound_stmtA.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIB LibRepA.hpA AI glob_shzA.

  (** THE STATEMENT: ArmStmtAS.arm_stmtAxTS at k = 11 *)
  Theorem defquery11_A :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS RESV zstepD zkill_def zkill_inf zser_def zser_inf
      LIB LibRepA.hpA AI glob_shzA exit_kitA 11%N.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ArmStmtAS.arm_stmtAxTS.
    intros F RNG d s T X hv sn st h2 fsv ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 t3 t4 t5 t6 FR fc m
           AOK ESP FP MCx FSV AF AK DI RP BOK BLE BSK NB0 ARS -> -> -> FRM XK SMF2 TR S0B.
    pose proof RP as [ROOM PLP].
    (* ==== the split: the walk to the clamp entry, then the close (r2: no s10) ==== *)
    unfold arm_actA.
    eapply (A_tr_closeA.implMDA_bindDA RNG _ _ d s
              (A_tr_closeA.arm_clampQA LIB LibRepA.hpA AI glob_shzA F RNG 11%N d m T sn st fsv (wz (ac_gp F)) (wz RATP_A)
                 s0)).
    2: { intros a d' s' RNG' ms' HQ.
         eapply (A_tr_closeA.arm_clampQ_closeA LIB LibRepA.hpA AI glob_shzA LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF);
           [ exact AOK | exact ESP | reflexivity | exact BOK | exact BLE | exact BSK | exact HQ ]. }
    change (dtD_step (zlib_targetDA RESV zstepD zkill_def zkill_inf zser_def zser_inf) 11%N d) with (zstepD 11%N d).
    (* ==== the head: the entry to + 0x1cac (            's arm11_headA) ==== *)
    eapply (@arm11_headA rc RESV zstepD ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA LibRepA.hpA AI
              glob_shzA exit_kitA Z11 LR_FRAMEc LR_VM GS_FRAME ACI_FILE ACI_BUF WSITE
              F RNG d s T X hv sn st h2 fsv ra t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 t3 t4 t5 t6 FR fc m);
      [ exact AOK | exact ESP | exact FP | exact MCx | exact FSV | exact AF | exact AK | exact DI | exact RP | exact ARS
      | exact FRM | ].
    intros RNG1 d1 d3 s1 mZ m5 c1 c3 LA LBL errv slot hn z ds pv sl b0 b1 b2 FR3 fc3
           y1 y5 y6 y7 y11 y14 y15 y16 y17 y19 y28 y29 y30 y31
           FPK1 FP1 PRZ MF6 DI1 AX REST5 C26 C28 CLP CLB SLT NTH PWSL PVR HNR B0R B1R B2R ESL FC3 MVH.
    (* ==== stage 1 (r2): the call's registers ==== *)
    eapply (@A11_topCA.q11_c1A _ (q11A_someM hn ds sl)); [ exact B0R | exact B1R | exact B2R | ].
    rewrite <- ESL.
    pose proof AX as (_ & _ & _ & _ & _ & EH & _ & _ & _ & MF3 & DI3 & PWS3 & _).
    (* ==== stage 2: deflatePending(s, &pend, &bits) ==== *)
    eapply (@A11_topCA.q11_c2A rc AI glob_shzA GS_FRAME ACI_FILE ACI_BUF PEND _ (q11A_someM hn ds sl)
              F RNG1 mZ m5 d1 d3 s1 c3 LA LBL (pws c1) errv _ slot hn pv z ds _ FR3 fc3);
      [ exact AX | exact AOK | exact ESP | exact FP1 | exact REST5 | exact C26 | exact C28 | exact CLP | exact CLB
      | exact SLT | exact NTH | exact PWSL | exact PVR | exact FC3 | ].
    intros m7 rcv pending bits LA7 LBL7 errv7 fc7 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
           EDP MO7 FRM7 PR7 REST7 C26_7 C28_7 LP7 LB7 RCR PNR BTR FC7.
    destruct (pend_cells ds rcv pending bits EDP) as (EPc & EBc).
    rewrite EPc in LP7. rewrite EBc in LB7.
    assert (NTH3 : nthN slot (d_h d3) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |})
      by (rewrite EH; exact NTH).
    assert (PWSL3 : nthN slot (pws c3) 0 = pv) by (rewrite PWS3; exact PWSL).
    assert (SLR : 0 <= Z.land sl 1048575 < 2^20).
    { rewrite slen_mod. apply Z.mod_pos_bound. lia. }
    (* ==== stage 3: the frame words 424 / 248 ; deflateBound ; compressBound ; the note's registers ==== *)
    eapply (@A11_topCA.q11_c3A rc AI glob_shzA GS_FRAME ACI_FILE ACI_BUF DBOUND _ (q11A_someM hn ds sl)
              F RNG1 m7 d3 s1 c3 LA7 LBL7 errv7 T X sn st h2 fsv
              slot hn pv (Z.land sl 1048575) rcv pending bits z ds _ FR3 fc7);
      [ exact MO7 | exact FRM7 | exact AOK | exact ESP | exact FP1 | exact FSV | exact REST7 | exact C26_7 | exact C28_7
      | exact LP7 | exact LB7 | exact SLT | exact NTH3 | exact PWSL3 | exact PVR | exact HNR | exact SLR | exact PNR
      | exact BTR | exact FC7 | ].
    intros m10 LA10 LBL10 errv10 fc10 u0 u1 u2 u3 u4 u5 u6
           MO10 FRM10 PR710 REST10 C26_10 C28_10 CLP10 CLB10 RC10 BDR FC10.
    (* ==== stage 4: the note ; the op index back ; the locals out of scope ; the clamp entry ==== *)
    assert (WVA : forall a, winVA F a -> winArmA F a)
      by (intros a Ha; unfold winArmA, winVA, V_A, A_V_OFF, A_V_SIZE, A_FK_LOC in *; lia).
    assert (PR0_10 : presFA AI F (winArmA F) m m10).
    { eapply (A_hsiteA.presFA_transA AI F); [eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PRZ| exact WVA]|].
      eapply (A_hsiteA.presFA_transA AI F); [exact PR7|].
      eapply (ASpPres.presFA_weaken AI F (winVA F)); [exact PR710| exact WVA]. }
    assert (MFT : mfA (6 + 0) d d3)
      by (eapply A8_axA.mfA_trans; [exact (A_libfullA.mfA_of_mf8 6 d d1 MF6)| exact MF3| lia| lia]).
    eapply (@q11_c4A rc AI glob_shzA GS_FRAME ACI_FILE ACI_BUF NSITE
              F RNG RNG1 m m10 d d3 s1 c3 LA10 LBL10 errv10 T X sn st h2 fsv
              hn sl rcv pending bits (6 + 0) ds s0 u0 u1 u2 u3 u4 u5 u6 FR3 fc10);
      [ exact AOK | exact ESP | exact FP | exact FPK1 | exact FSV | exact MO10 | exact FRM10 | exact PR0_10 | exact REST10
      | exact C26_10 | exact C28_10 | exact CLP10 | exact CLB10 | exact RC10 | exact MFT | lia | exact ROOM | exact DI3
      | exact EDP | exact HNR | exact RCR | exact PNR | exact BTR | exact BDR | exact FC10 ].
  Qed.
End DefQuery11A.

(** ===== THE ROW:                 edition 2 (RA-1 instance), in        RA-2's bundle form, lifted by     (as A_A07_proof's
    A07Inst / my A_A17_proof's A17Inst) ===== *)
Section A11Inst.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  Variable exit_kitA : mem -> Prop.
  #[local] Abbreviation LIBi := (LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA).

  (** the op's equation (as the top's Z11) *)
  Hypothesis Z11 : zstepD 11%N = ZArmsGen.op_def_query (amallocD RESV) afreeD psa_so set_so_psa.
  (** RA-2: the two law bundles, at the instance *)
  Hypothesis RL : LibRepA.rep_lawsA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** the sites (the top's WSITE / PEND / DBOUND / NSITE), at the instance *)
  Hypothesis WSITE : A_wdsiteS.want_def_siteA_stmt RESV LIBi LibRepA.hpA AI glob_shzA.
  Hypothesis PEND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis DBOUND : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd.A_dbStmt.deflateBound_stmtA.
  Hypothesis NSITE : A_nsiteSo.note_siteAo_stmt LIBi LibRepA.hpA AI glob_shzA.
  (** the budget lift's two pure model facts for op 11 (   ; the composition discharges them) *)
  Hypothesis BK11 : ArmBudA2.bud_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 11%N.
  Hypothesis BKK11 : ArmBudA2.blk_keepA RESV zstepD zkill_def zkill_inf zser_def zser_inf (fun _ => True) 11%N.

  Theorem A_A11_proof :
    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A11.A_A11_stmt RESV zstepD zkill_def zkill_inf zser_def zser_inf
      AI glob_shzA exit_kitA.
  Proof.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg.A_A11.A_A11_stmt.
    pose proof (LibRepAP.LIB_LAWS_A_ok ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA RL) as LL.
    destruct LAWS as [LSF LFF LGS LFILE LBUF LRSEG LBUFH LDSLC LERRNO LGOT LSTDC LAUXV LSSP].
    apply ArmBudAS.arm_stmtAxTSB_of0; [| exact BK11| exact BKK11].
    eapply defquery11_A.
    all: first [ exact Z11 | exact WSITE | exact PEND | exact DBOUND | exact NSITE
               | exact (LibRepA.ll_frameA _ _ LL) | exact (LibRepA.ll_vmA _ _ LL)
               | exact LGS | exact LFILE | exact LBUF ].
  Qed.
End A11Inst.
