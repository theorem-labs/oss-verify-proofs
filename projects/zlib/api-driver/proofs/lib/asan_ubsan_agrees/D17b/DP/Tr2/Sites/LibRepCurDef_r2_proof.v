(*                      for        (                   , RULING    ;       's Plan A of       ): PROOF of the theme file
                                   (         , md5         ) at the concrete representation
   librep := Tr2/LibRepP.librepP srep_def srep_inf trep tfp, hp := hpP.
   Section = Tr2/LibRepP.v's Section LibRepP Variables and Hypotheses (l.638-671, word for word) PLUS the 11-15 srep-level
   hypotheses of arm 10 (D17b/DP/Sp/P_dpushO.v:443-448, word for word, same names), each discharged at the composition's
   instance by its 11-15 prover:
     SREP_DEF_RDI_P (P_dpushO.v:443)     <- LibRepPNoWin13.srep_def_rdi_P
     SREP_DEF_ZS_P  (P_dpushO.v:444)     <- ZdLawsP.srep_def_zs_ok (D17b/DP/Zd/ZdLawsP.v:373)
     SDC            (P_dpushO.v:445)     <- ZdLawsP.srep_def_cur_ok (ZdLawsP.v:232)
     SDCF           (P_dpushO.v:446-448) <- ZdLawsP.srep_def_cur_frame_ok (ZdLawsP.v:236)
   ZRepLawsP.zs_curwP / cur_ivlP (11-15 ZRepLawsP.v:113/116; not built for r2) are LibRepCurDef_r2.zs_curwR and
   LibRepCur_r2_proof.cur_ivlP (the same texts).
   Theorems: LibRepCur_def_cells_r2_ok, LibRepCur_def_frame_r2_ok (on LibRepCur_r2_proof.minvc_strm_write), LibRepCur_def_rdi_r2_ok,
   LibRepCur_def_cnt_r2_ok : the four *_stmt of LibRepCurDef_r2 at (librepP ..) hpP, over the Section above.
   Print Assumptions of each theorem: the 13 PrimInt63 / PrimString / PrimArray names only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec ZHooksD ZLiftFacts LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepCurDef_r2 LibRepCur_r2_proof.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section LibRepCurDefProof.
  Context {rc : runConstT}.
  (** Tr2/LibRepP.v l.638-671, word for word *)
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> zt -> list block -> (Z -> option Z) -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Variable tfp : zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis trep_cells : forall m t LA HA, trep m t LA HA -> exists cs, cells_size cs = 48%nat /\ rw_cells psegs m (PDSL_STATICS + 40) cs.
  Hypothesis trep_begin : forall m t (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z),
      zt_ihdr t = 0 -> zt_heads t = [] -> zt_ibufs t = [] -> zt_win t = arr_make (Z.of_N SC_WIN) 0 ->
      rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
      rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
      trep m t [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] (fun _ => None).
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> trep m t' LA HA.
  (** the 11-15 srep-level hypotheses of arm 10 (P_dpushO.v:443-448), word for word *)
  Hypothesis SREP_DEF_RDI_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  Hypothesis SREP_DEF_ZS_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists S, ZRepP.zsrep m pv S z.
  Hypothesis SDC : forall m L HA pv z ds, srep_def m L HA pv z ds -> exists ni ai no ao : word, zs_curwR m pv ni ai no ao.
  Hypothesis SDCF : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, (fp_strm pv a /\ ~ cur_ivlP pv a) \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) ->
      (exists ni ai no ao : word, zs_curwR m' pv ni ai no ao) -> srep_def m' L HA pv z ds.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).

  Theorem LibRepCur_def_cells_r2_ok : LibRepCur_def_cells_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_def_cells_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    destruct (slot_strm_minv srep_def srep_inf trep tfp F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    split; [lia|]. split; [lia|]. exact (SDC _ _ _ _ _ _ SREP).
  Qed.

  Theorem LibRepCur_def_rdi_r2_ok : LibRepCur_def_rdi_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_def_rdi_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    destruct (slot_strm_minv srep_def srep_inf trep tfp F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    exact (SREP_DEF_RDI_P _ _ _ _ _ _ SREP).
  Qed.

  Theorem LibRepCur_def_cnt_r2_ok : LibRepCur_def_cnt_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_def_cnt_r2_stmt.
    intros F d st m c slot z ds AOK MI SLT HPS.
    destruct (slot_strm_minv srep_def srep_inf trep tfp F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & SREP).
    destruct (SREP_DEF_ZS_P _ _ _ _ _ _ SREP) as (S & ZS).
    unfold ZRepP.zsrep, ZRepP.zsrep_hz in ZS.
    destruct ZS as (_ & _ & _ & _ & T1 & T2 & T3 & T4 & _ & _ & R1 & R2 & R3 & R4 & _).
    unfold zs_cntR. exact (conj T1 (conj T2 (conj T3 (conj T4 (conj R1 (conj R2 (conj R3 R4))))))).
  Qed.

  (** SDCF at the relation: the four cursor words written (LibRepCur_r2_proof.minvc_strm_write + SDCF) *)
  Theorem LibRepCur_def_frame_r2_ok : LibRepCur_def_frame_r2_stmt LIB hpP.
  Proof.
    unfold LibRepCur_def_frame_r2_stmt.
    intros F d st m m' c slot z ds ni ai no ao AOK MI SLT HPS MU WM MI' CW.
    destruct (slot_strm_minv srep_def srep_inf trep tfp F d st m c slot (ZO_def z ds) AOK MI SLT HPS eq_refl)
      as (LA & LBL & HA & blk & LRX & HP & INb & EPV & SZ & TOP & A0 & _).
    pose proof ATOP_hi as AH.
    refine (minvc_strm_write srep_def srep_inf trep srep_def_frame srep_inf_frame srep_def_map srep_inf_map tfp trep_frame trep_fp
              F d st m m' c slot (ZO_def z ds) _ AOK MI SLT HPS eq_refl MU WM MI' _ _).
    - unfold wbelow, cur_ivlsR. change AddrP.o_z_stream__next_in with 0. change AddrP.o_z_stream__avail_in with 8.
      change AddrP.o_z_stream__next_out with 24. change AddrP.o_z_stream__avail_out with 32. repeat constructor; cbn; lia.
    - intros LBL' HA' BLKS SREPm.
      apply (SDCF m m' _ HA' _ z ds SREPm).
      + intros a [[FS NC]|FB]; [| exact (BLKS a FB)].
        unfold fp_strm in FS. change (Z.of_N SIZEOF_z_stream) with 112 in FS.
        apply MU. rewrite wa_unsigned by lia. unfold cur_ivlsR. cbn [outside]. unfold cur_ivlP in NC.
        change AddrP.o_z_stream__next_in with 0 in NC |- *. change AddrP.o_z_stream__avail_in with 8 in NC |- *.
        change AddrP.o_z_stream__next_out with 24 in NC |- *. change AddrP.o_z_stream__avail_out with 32 in NC |- *.
        split; [lia| split; [lia| exact I]].
      + exists ni, ai, no, ao. exact CW.
  Qed.
End LibRepCurDefProof.
