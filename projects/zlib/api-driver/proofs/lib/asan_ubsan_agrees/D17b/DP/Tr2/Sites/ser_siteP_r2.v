(*                                ,        site statement ser_siteP_r2. 11-15                                       (ser_siteP:
   target_run's call of dsl_serialize from the      loop or from expect obj, slot i live), its post P_fr_vobj.v:185
   (ser_sitepost), its Section premise P_fr_vobj.v:57 (AMP) and the definition it names P_vop_lib.v:161 (ser_val, body word for
   word under its 11-15 name: P_vop_lib is image-dependent). Tree path: D17b/DP/Tr2/Sites/ser_siteP_r2.v.
   Carried to r2 (nothing stronger): the r2 vocabulary Tr2/{PSpFrame, ArmStmtP, PSpInv}, Tr2/Seg/SegBase (spctx_ok); S at
   SPF + P_S_OFF = SPF + 280 (11-15: the literal 296), its 220-byte rest at SPF + P_S_OFF + 20 (11-15: 316); the two return
   addresses P_SER_RA_SNAP = target_run+0x550 and P_SER_RA_OBJ = target_run+0x30e8 (Tr2/ArmStmtP). Proof route (11-15
   P_fr_vobj.v:208-287): kinds 1..4 by AMP's am_ser_raw / am_ser_zbuf / am_ser_def / am_ser_inf; any other kind by the walk of
   dsl_serialize's default path (r2: dsl_serialize+0x0..+0x34, +0xf0, +0xf4, +0x44c..+0x460; frame 48, saves ra s0 s1 s2; 11-15
   P_tr_Vo.v:83 tr_ser_default, frame 64). Callers: P_V5_SUB5 (expect obj), P_V1_HEAD (the     ).
   Use as [Hypothesis ser_siteP_r2 : ser_siteP_r2_stmt.] and call it as
   [ser_siteP_r2 zstepD zkill_def zkill_inf zser_def zser_inf librep hp AMP F K d st m c i kd p n rest ra ...]. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import SegBase.   (* LAST *)
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** dsl_serialize of the zlib target evaluated: the stream a pure function of (d_t, payload, n) (P_vop_lib.v:161) *)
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
  #[local] Abbreviation MINV := (MemInvP librep hp).
  #[local] Abbreviation mem := (word -> option byte).

  (** the post at the return address (P_fr_vobj.v:185): MemInvP of the same [d], S's 220-byte rest kept, the stream's close in S
      (or S untouched and r = 1 when the slot holds no serializable payload) *)
  Definition ser_sitepost (F : actxP) (d : DS) (st : PState) (m : mem) (e : handle DslZlib.zobj) (rest : list byte) (ra : Z)
      (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (ms' : machine_state) : Prop :=
    exists (r : Z) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR (wz ra) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (wz ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MINV F d st m' /\ presP F (winVSP F) m m'
      /\ rw_cells psegs m' (ac_sp F + P_S_OFF + 20) [CB 220 rest]
      /\ match ser_val zser_def zser_inf d (h_p e) (h_n e) with
         | Some stream => r = 0 /\ PS_cellsN m' F stream
         | None => r = 1 /\ rw_cells psegs m' (ac_sp F + P_S_OFF) [C8 (wz P_FNV_BASIS); C8 (wz 0); C4 (wz 0)]
         end.

  (** the lemma's body inside its Section (P_fr_vobj.v:197) *)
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

(** THE SITE STATEMENT = the 11-15 lemma P_fr_vobj.ser_siteP after its Section closes, carried to r2: for any model functions and
    any representation with the 11-15 Section premise AMP. Use as [Hypothesis ser_siteP_r2 : ser_siteP_r2_stmt.] *)
Definition ser_siteP_r2_stmt {rc : runConstT} : Prop :=
  forall (zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z)
         (zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit)
         (zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit)
         (zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z)
         (zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z)
         (librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop) (hp : option DslZlib.zobj -> Z -> Prop),
    arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp ->
    ser_siteP_r2_body zser_def zser_inf librep hp.
