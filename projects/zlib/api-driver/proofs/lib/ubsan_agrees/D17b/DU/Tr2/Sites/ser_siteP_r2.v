(*                                ,            site statement ser_siteP_r2, the UBSan (DU) TWIN of the plain ser_siteP_r2 drafted
   by               (                                              ; same names, same text up to the DU vocabulary).
   11-15                                       (ser_siteP: target_run's dsl_serialize call for a live slot), its post
   P_fr_vobj.v:185 (ser_sitepost), its Section premise P_fr_vobj.v:57 (AMP : arm_machP); ser_val copied word for word from the
   11-15 D17b/DP/Sp/P_vop_lib.v:161, same name (P_vop_lib is image-dependent: it imports P_tr_Vc / P_frame_hdr, not built for
   r2). Tree path: D17b/DU/Tr2/Sites/ser_siteP_r2.v (module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.ser_siteP_r2).
   Proof owner:        (call sites;    ). Users: U_V1_HEAD (the     , ra = P_SER_RA_SNAP = target_run+0x41c) and U_V5_SUB5
   (expect obj, ra = P_SER_RA_OBJ = target_run+0x269c).
   Carried to r2 UBSan (nothing stronger): the vocabulary D17b/DU/Tr2/{PSpFrame, ArmStmtP, PSpInv}, D17b/DU/Tr2/Seg/SegBase
   (spctx_ok); the S struct at SPF + P_S_OFF = SPF + 264 (11-15: the literal 296) and its 220-byte rest at SPF + P_S_OFF + 20
   (11-15: 316). r2 UBSan code check (symbol + offset, the r2 UBSan pin): both call sites pass a0 = kind, a1 = the slot word,
   a2 = n, a3 = &S = sp + 264 (      target_run+0x3f8 .. +0x418; obj: target_run+0x2668 .. +0x2698), the 11-15 shape (the
   ser_stmtP convention of DU Tr2/ArmStmtP). RULING     check: every address the post uses is bounded by a premise (SPF by
   spctx_ok, the S cells by the rw_cells premise, ra by the two call sites, p / n / i by nth_error over V's record).
   Use as [Hypothesis ser_siteP_r2 : ser_siteP_r2_stmt.] and call it as the 11-15 text calls ser_siteP:
   [ser_siteP_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP F K d st m c i kd p n rest ra ...]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslRunDFacts DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** dsl_serialize of the zlib target EVALUATED: the stream a pure function of (d_t, payload, n) (11-15 P_vop_lib.v:161) *)
Definition ser_val (zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z)
           (d : DS) (p : option DslZlib.zobj) (n : Z) : option (list Z) :=
  match p with
  | Some (DslZlib.ZO_raw bs) | Some (DslZlib.ZO_zbuf bs) => Some bs
  | Some (DslZlib.ZO_def z ds) => Some (zser_def (d_t d) n z ds)
  | Some (DslZlib.ZO_inf z st) => Some (zser_inf (d_t d) n z st)
  | None => None
  end.

Section SerSitePr2.
  Context {rc : runConstT}.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  #[local] Abbreviation mem := (word -> option byte).

  (** the post at the call's ra (P_fr_vobj.v:185): callee-saved kept, a0 = r, [MemInvP] of the same [d], S per the stream *)
  Definition ser_sitepost (F : actxP) (d : DS) (st : PState) (m : mem) (e : handle DslZlib.zobj) (rest : list byte) (ra : Z)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (r : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR (wz ra) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvP librep hp F d st m' /\ presP F (winVSP F) m m'
      /\ rw_cells psegs m' (ac_sp F + P_S_OFF + 20) [CB 220 rest]
      /\ match ser_val zser_def zser_inf d (h_p e) (h_n e) with
         | Some stream => r = 0 /\ PS_cellsN m' F stream
         | None => r = 1 /\ rw_cells psegs m' (ac_sp F + P_S_OFF) [C8 (wz P_FNV_BASIS); C8 (wz 0); C4 (wz 0)]
         end.

  (** the dsl_serialize site: slot [i] live (kind kd <> 0), S = {basis, 0, 0} at SPF + P_S_OFF, ra one of the two call sites
      (P_fr_vobj.v:197, the lemma's body inside its Section) *)
  Definition ser_siteP_r2_body : Prop :=
    forall F K (d : DS) st m c (i : Z) kd p n (rest : list byte) (ra : Z)
      (t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    spctx_ok F K -> dconst K d -> dinv d -> MemInvPc librep hp F d st m c ->
    rw_cells psegs m (ac_sp F + P_S_OFF) (ser_cells P_FNV_BASIS 0 0 rest) ->
    0 <= i < 16 -> nth_error (mv_h c) (Z.to_nat i) = Some (kd, p, n) -> kd <> 0 ->
    (ra = P_SER_RA_SNAP \/ ra = P_SER_RA_OBJ) -> frm0 fc ->
    let e := nthN (Z.to_N i) (d_h d) h_empty in
    h_kind e = kd /\ h_n e = n /\
    evt psegs (ser_sitepost F d st m e rest ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
      (MS (mkR (wz ra) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz kd) (wz p) (wz n) (wz (ac_sp F + P_S_OFF)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz P_DSL_SERIALIZE) fc None m (seg_rom psegs)).
End SerSitePr2.

(** THE SITE STATEMENT = the 11-15 lemma P_fr_vobj.ser_siteP after its Section closes (premise AMP, P_fr_vobj.v:57), carried
    to r2 UBSan. Use as [Hypothesis ser_siteP_r2 : ser_siteP_r2_stmt.] *)
Definition ser_siteP_r2_stmt {rc : runConstT} : Prop :=
  forall (zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z)
         (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit)
         (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit)
         (zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z) (zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z)
         (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp -> ser_siteP_r2_body zser_def zser_inf librep hp.
