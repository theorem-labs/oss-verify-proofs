(*                                 (                      ;                      /       ; form agreed with                     ):
   STATEMENT HEADER of the four UBSan serializer kinds, the arm_machP fields am_ser_raw / am_ser_zbuf / am_ser_inf / am_ser_def
   (      D17b/DU/Tr2/ArmStmtP.v 57331415 l.416-420), at the r2 UBSan dsl_serialize (dsl.c fa6ddf48). Statements only.
   Tree path D17b/DU/Tr2/Sp/SerKindsU.v. Provers (           ), each in its own file:
     ser_raw_U  : ser_raw_U_stmt   and  ser_zbuf_U : ser_zbuf_U_stmt                  (D17b/DU/Tr2/Sp/U_serrawT.v)
     ser_inf_U  : ser_inf_U_stmt                                                 
     ser_def_U  : ser_def_U_stmt                                                 
   Form:
   - every type IS ArmStmtP.ser_stmtP <librep> <hp> K_<kind> <streamf> (the record field's type), nothing stronger.
   - K_RAW / K_ZBUF: generic in librep / hp (R7); premises = the three arm_machP laws the walk uses, word for word
     (ArmStmtP l.354-356 lr_frame, l.363-364 lr_vm, l.392-395 lr_bytes). No library call.
   - K_INF / K_DEF: dsl_serialize calls zlib (inflateMark, inflateGetDictionary / deflatePending, deflateBound,
     deflateGetDictionary), so, as every r2 call-site proof (    step 2; e.g. du/deflateTune_siteO_r2_proof), at DU LibRepP's
     librepP / hpP over its Variables srep_def srep_inf trep tfp, with LibRepP's six frame laws (word for word as in
     du/deflateTune_siteO_r2_proof l.131-141), the srep-level read laws (v2: SREP_INF_ZS / SREP_DEF_ZS, srep_def_rdi) and the
     zlib contracts as premises (    b): ZiStmtDU.zi_libDU (zi_mark, zi_getdict); ZdStmtDU.zd_libDU (zd_pending, zd_bound)
     and ZdStmt2DU.zd_lib2DU (zd2_getdict).
   v2                   (         's        note): + SREP_INF_ZS in ser_inf_U_body, + SREP_DEF_ZS and srep_def_rdi in
   ser_def_U_body. v1 f9e39eed is superseded; ser_raw_U_stmt / ser_zbuf_U_stmt unchanged.
   - the serializer model: zser_inf / zser_def := ZArmsModel.ZSI / ZSD (      D17b/DslSpec/ZArmsModel.v 33751df2 l.42-43,
     unbuilt), written out over the built D17b/DslSpec/ZSerPub.v          (convertible by delta;            ):
       ZSI t n z st = ZSerPub.ser_inf_pub n z st
       ZSD t n z ds = ZSerPub.ser_def_pub n z ds (hd_lookup (zt_heads t) (ds_gzhead ds)).
     Checked field for field against r2 UBSan dsl_serialize (                    ):                                             
   r2 UBSan code (symbol + offset): dispatch dsl_serialize+0x14..+0x34; K_RAW / K_ZBUF +0x14c, +0x2cc; K_INF +0x3c .. +0x148;
   K_DEF +0x15c .. +0x2c8; window tail +0x2c8 .. +0x2e4 (-1 at +0x2dc); rc 0 +0x2e8; epilogue +0x2ec .. +0x300; UBSan trap
   (null / misaligned p) +0x304. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk RunConst Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DslSpec Require ZSerPub.   (*            sm1: the fa6ddf48 public-only serializer *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZdStmtDU ZdStmt2DU ZiStmtDU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.   (* zsrep: full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require ZdRdiDefU.        (* dsk_rdi: full name *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP LibRepP.   (* LAST *)
Open Scope Z_scope.
Import ListNotations.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SerKindsU.
  Context {rc : runConstT}.

  (** K_RAW / K_ZBUF (generic; the walk: one dsl_ser_bytes of the slot's bytes) *)
  Definition ser_raw_U_stmt : Prop :=
    forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
      (forall m m' d ps LA LBL, librep m d ps LA LBL ->
          (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
          arena_blocks_of d LA -> librep m' d ps LA LBL) ->
      (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
          d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
      (forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
          h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
          h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
          /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t) ->
      ser_stmtP librep hp K_RAW ser_bytes_streamf.

  Definition ser_zbuf_U_stmt : Prop :=
    forall (librep : mem -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
      (forall m m' d ps LA LBL, librep m d ps LA LBL ->
          (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
          arena_blocks_of d LA -> librep m' d ps LA LBL) ->
      (forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
          d_arena d' = d_arena d -> librep m d' ps LA LBL) ->
      (forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
          h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
          h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
          /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t) ->
      ser_stmtP librep hp K_ZBUF ser_bytes_streamf.

  (** K_INF / K_DEF: at DU LibRepP's librepP / hpP over its Variables, the frame laws and the zlib contracts *)
  Section AtLibRepP.
    Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
    Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
    Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
    Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.

    (** LibRepP's frame laws (as du/deflateTune_siteO_r2_proof l.131-141) *)
    Definition srep_laws : Prop :=
      (forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
          (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds)
      /\ (forall m m' L HA pv z st, srep_inf m L HA pv z st ->
          (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st)
      /\ (forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
          (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds)
      /\ (forall m L L' HA pv z st, srep_inf m L HA pv z st ->
          (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st)
      /\ (forall m m' t LA HA, trep m t LA HA ->
          (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA)
      /\ (forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a).

    (** v2 (                ): the srep-level laws the walks read through, by their existing r2 names and texts:
        SREP_INF_ZS (DU sites LibRepCurInf_r2_proof l.77), SREP_DEF_ZS (LibRepDef2_r2_proof l.114; 11-15 DU A6.v:98),
        srep_def_rdi (        's DU Tr2/Sp/LibRepNoWin13          l.32; carries zd2_getdict's no-patch-13 premise) *)
    Definition ser_inf_U_body : Prop :=
      srep_laws ->
      (forall m L HA pv z st, srep_inf m L HA pv z st -> exists S, ZRepU.zsrep m pv S z) ->   (* SREP_INF_ZS *)
      zi_libDU srep_inf ->
      ser_stmtP (librepP srep_def srep_inf trep tfp) hpP K_INF
        (ser_inf_streamf (fun (t : DslZlib.zt) (n : Z) (z : zstrm) (st : inflate_state) => ZSerPub.ser_inf_pub n z st)).

    Definition ser_def_U_body : Prop :=
      srep_laws ->
      (forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, ZRepU.zsrep m pv S z) ->   (* SREP_DEF_ZS *)
      (forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z) ->      (* srep_def_rdi *)
      zd_libDU srep_def trep -> zd_lib2DU srep_def trep ->
      ser_stmtP (librepP srep_def srep_inf trep tfp) hpP K_DEF
        (ser_def_streamf (fun (t : DslZlib.zt) (n : Z) (z : zstrm) (ds : deflate_state) =>
                            ZSerPub.ser_def_pub n z ds (hd_lookup (zt_heads t) (ds_gzhead ds)))).
  End AtLibRepP.

  Definition ser_inf_U_stmt : Prop := forall srep_def srep_inf trep tfp, ser_inf_U_body srep_def srep_inf trep tfp.
  Definition ser_def_U_stmt : Prop := forall srep_def srep_inf trep tfp, ser_def_U_body srep_def srep_inf trep tfp.
End SerKindsU.
