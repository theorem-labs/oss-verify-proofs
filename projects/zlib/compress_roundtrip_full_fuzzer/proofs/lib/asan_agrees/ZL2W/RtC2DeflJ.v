(** * ZL2W.RtC2DeflJ — ONE deflate() call at J inside a walk, at zlib's DEFAULT allocator words (              ,
                ; compress2's deflate call,                  (R)).  NEW.
    The donor is pc-inflate's W5AD/G clone of W5AR/G/DAA_Stmt4.deflate_in_cpsG4 (haI), entered by RtC2Kit.JM_cpsV2 with
    the act unchanged (deflate has no model effect at J); the model link is my RtDeflAXJK's (DRebase64.dm0w_call64,
    RtDeflKitM, RtDeflAdlerA), re-imaged to haI (RtDeflKitMd / RtDeflKitCd / RtM0DRepAd).  [deflJd]'s pre is the
    donor's environment in raw form (no envAX), its post the call's result at D4dLoop.rt_dcall. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Ceiling Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Prog.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA RtM2Defs RtM2Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtDeflKitA RtDeflKitA2 RtDeflAdlerA RtM0DRepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtM0DRepAd RtDeflKitMd RtDeflKitCd RtC2Kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflateRel OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IDcRTG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebase64.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Dinv6G OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2 Require D4d14 RtDeflate14.   (* [14]                 the 1.4 deflate call, as RtDeflJKA / RtMSpecA *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_env OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Stmt4 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation asegs := RtImageA.rta_psegs.
Local Notation wz := (Z_to_bv 64).
(* kitfix4 alias stage: Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad expanded *)
(* kitfix4 alias stage: Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA expanded *)
(* kitfix4 alias stage: Module RDA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd expanded *)
(* kitfix4 alias stage: Module RDG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG expanded *)
(* kitfix4 alias stage: Module KA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA expanded *)
(* kitfix4 alias stage: Module KA2 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA2 expanded *)
(* kitfix4 alias stage: Module KM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd expanded *)
Module KCo := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitCd.
(* kitfix4 alias stage: Module AD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA expanded *)
(* kitfix4 alias stage: Module S4 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Stmt4 expanded *)
(* kitfix4 alias stage: Module ZDF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface expanded *)
(* kitfix4 alias stage: Module ZDI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA expanded *)
(* kitfix4 alias stage: Module DRW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt expanded *)
(* kitfix4 alias stage: Module DRF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces expanded *)
(* kitfix4 alias stage: Module DS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState expanded *)
(* kitfix4 alias stage: Module ZIf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface expanded *)
(* kitfix4 alias stage: Module DIn := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance expanded *)
(* kitfix4 alias stage: Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G expanded *)
(* kitfix4 alias stage: Module DSf := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe expanded *)
(* kitfix4 alias stage: Module IDG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IDcRTG expanded *)
(* kitfix4 alias stage: Module DH := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt expanded *)
(* kitfix4 alias stage: Module D4L := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4dLoop expanded *)
(* kitfix4 alias stage: Module ZGG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG expanded *)
(* kitfix4 alias stage: Module ZGGs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs expanded *)
(* kitfix4 alias stage: Module ZEL := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL expanded *)
(* kitfix4 alias stage: Module PZD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep expanded *)
(* kitfix4 alias stage: Module ZD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep expanded *)
(* kitfix4 alias stage: Module ZAK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit expanded *)
(* kitfix4 alias stage: Module ZLI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface expanded *)
(* kitfix4 alias stage: Module RTF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF expanded *)
(* kitfix4 alias stage: Module DIM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA expanded *)
(* kitfix4 alias stage: Module RLp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop expanded *)
Local Notation dcore := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.Deflate.deflate_core.
Local Notation dl_S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_S.
Local Notation cs_total_in := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_total_in.
Local Notation cs_total_out := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_total_out.
Local Notation ds_strm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_strm.
Local Notation zpub := RtM2Run.zpub.
Local Notation zbytes := RtM2Defs.zbytes.
Local Notation rlen := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtLoop.rlen.

(** the donor's footprint at the call: the callee's stack, the stream, the five blocks, the room *)
Definition dfootJ (L : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dlay) (WS HS LB Q room lo sp : Z) : list (Z * Z) :=
  [(lo, sp); (dl_S L, dl_S L + 112); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_As L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_As L + 5968); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Aw L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Aw L + 2 * WS);
   (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Ap L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Ap L + 2 * WS); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Ah L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Ah L + 2 * HS); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Ab L, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_Ab L + 4 * LB);
   (Q, Q + room)].

Section DeflJd.
Context {CE__ : Ceiling} {AR__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Hypothesis DONOR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Stmt4.deflate_in_cpsG4 RT.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.mr_pcl vmgrow_stable MR RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis AF : art_facts RT.
(**             's DPATHG (RtDeflAXJK l.119), at the W5AD statement *)
Hypothesis DPATHG : forall (x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.deflate_state) (zc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.ZCall) (flush : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Dinv6G.dinvq6G x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.dcall_wf zc ->
  0 <= flush <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_BLOCK -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input zc) < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_avail_out zc < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.DAA_Stmt4.defl_pathgA4 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input zc) flush (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_w_size x) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_hash_size x) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_lit_bufsize x)
    (dcore (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.set_strm x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call zc)) flush) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.set_strm x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call zc)).
Context {St : Type}.

Definition deflJd_post (Σ : rts RT) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (lo : Z) (m : mem)
    (L : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dlay) (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate.DSt) (P Q room fl : Z) (din : list Z)
    (Σ' : rts RT) (ms' : machine_state) : Prop :=
  exists (rc : Z) (t1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate.DSt) (used : Z) (made : list Z)
         (sF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.deflate_state) (zq' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zstrm) (m' : mem) (p1' p2' : list byte),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.D4d14.rt_dcall14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtDeflate14.deflate t din room fl = (rc, t1, used, made)
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz (rc mod 2 ^ 64)) m' ms'
    /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
    /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp)
         (dfootJ L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t) Q room lo (bv_unsigned sp)) m m'
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.DREPqAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.haI asegs m' L sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t1) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t1) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t1) zq' /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.zrelA sF zq'
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sF t1
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t1 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t1 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t1 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t
    /\ rw_cells asegs m' (dl_S L) (zpub (P + used) (rlen din - used) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin t1) (Q + rlen made) (room - rlen made)
                                         (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtout t1) p1' p2')
    /\ bytes_at asegs m' Q (zbytes made) /\ Forall (fun x => 0 <= x < 256) made
    /\ 0 <= used <= rlen din /\ rlen made <= room /\ - 2 ^ 31 <= rc < 2 ^ 31
    /\ wr_at asegs m' Q room
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.za_same RT Σ Σ' KCo.CD_AX.

Theorem deflJd : forall {A} (act : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.Monad.M St A) (s : St) (Qk : A -> St -> rts RT -> machine_state -> Prop) (Σ : rts RT)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) F (fc : fcsr0)
    (m : mem) (lo : Z) (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.RDR.dblk5 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (L : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dlay)
    (sa : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.deflate_state) (zq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zstrm) (t : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate.DSt)
    (P Q room fl : Z) (din : list Z) (p1 p2 : list byte) (gq kq : Z),
  tp = wz OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.D_defs.TP_A ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.dblk_atA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr b L ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.DREPqAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.haI asegs m L sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t) zq -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.zrelA sa zq -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w sa t ->
  rw_cells asegs m (dl_S L) (zpub P (rlen din) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin t) Q room (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtout t) p1 p2) ->
  bytes_at asegs m P (zbytes din) -> Forall (fun x => 0 <= x < 256) din ->
  (din = [] \/ exists pc kc, In (pc, kc) (rt_live RT Σ)
                            /\ ~ In (pc, kc) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t)) /\ (pc, kc) <> (gq, kq)
                            /\ pc <= P /\ P + rlen din <= pc + kc) ->
  In (gq, kq) (rt_live RT Σ) -> ~ In (gq, kq) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t)) ->
  gq <= Q -> Q + room <= gq + kq -> wr_at asegs m Q room ->
  (gq + kq <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.shad 0
   \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.Shadow.shad 0x800000000000 <= gq) ->
  (forall c, In c (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t)) -> In c (rt_live RT Σ)) ->
  0 <= rlen din < 2 ^ 31 -> 0 < room < 2 ^ 31 -> 0 <= fl <= 4 -> 0 <= P -> P + rlen din < 2 ^ 64 -> 0 <= Q ->
  Q + room < 2 ^ 64 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin t + rlen din < 2 ^ 64 ->
  ART RT Σ m -> mem_inv asegs m -> stk asegs m lo (bv_unsigned sp) -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  bv_unsigned sp + 16 <= USTACK_TOP -> bv_unsigned sp mod 16 = 0 -> bv_unsigned sp <= rt_ceil RT Σ ->
  (exists f k, In (f, k) (rt_frames RT Σ) /\ f <= dl_S L /\ dl_S L + 112 <= f + fs_size k - 8) ->
  dl_S L mod 8 = 0 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZA_kit.zsh asegs m (dl_S L) 14 -> (length (rt_frames RT Σ) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.ZA_FRAMES <= FRAMES_MAX)%nat ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.L_libA.LIB_A m ->
  lo + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.ZA_DEFL_STACK <= bv_unsigned sp -> KCo.CD_AX <= rt_credit RT Σ ->
  (forall Σ' ms', deflJd_post Σ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo m L t P Q room fl din Σ' ms' ->
     JM step nexit silent MR RT act s Qk Σ' ms') ->
  JM step nexit silent MR RT act s Qk Σ
    (entry_st ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_S L)) (wz fl) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
              F fc OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.ZA_DEFLATE m).
Proof using step nexit silent MR RT DONOR MR_P MR_mat AF DPATHG St.
  intros A act s Qk Σ ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo
    b L sa zq t P Q room fl din p1 p2 gq kq.
  intros TPE HB DRQ ZR DM0 PUB BYT BYTF CIN INR NQ PQ1 PQ2 WR ASH LV RIN RRM RFL P0 P64 Q0 Q64 TIN64
    ART0 MI0 STK0 LOW TOP AL16 CEIL (f & k & INf & F1 & F2) S8 ZSH FRM LIBm LOSP CRED HK.
  set (WS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t) in *. set (HS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t) in *. set (LB := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t) in *.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseFaces.dm0w_inv sa t DM0) as DINV.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.adler_dm0w sa t DM0) as ADR.
  assert (ETI : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin t = cs_total_in (ds_strm sa)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dtin_dm0w sa t DM0).
  assert (ETO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtout t = cs_total_out (ds_strm sa)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dtout_dm0w sa t DM0).
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA2.wr_at_u8arrA m Q room ltac:(lia) WR) as (rest0 & LR0 & UARR).
  set (tin := cs_total_in (ds_strm sa)) in *. set (tout := cs_total_out (ds_strm sa)) in *.
  assert (PUB' : rw_cells asegs m (dl_S L) (zpub P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength din) tin Q room tout p1 p2)).
  { rewrite <- ETI, <- ETO. exact PUB. }
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.DREPAGs_callA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.haI m L sa WS HS LB (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq) P Q din room tin tout p1 p2
                (conj (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dzq_zNA _ asegs m L zq (proj1 DRQ)) (proj2 DRQ)) PUB') as DREP0.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.din_callA m L P Q din BYT) as DIN0.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.dout_callA m L P Q rest0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq)) UARR) as DOUT0.
  set (L' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.dl_ioA L P Q) in *.
  set (dM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.mcallA sa din room tin tout zq) in *.
  assert (DENV : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZAr_envL.denvAG RT Σ m L' WS HS LB (bv_unsigned sp) lo).
  { constructor; try assumption.
    left. exists f, k. split; [exact INf| split; [exact F1| exact F2]]. }
  pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
  pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FRL & _ & FRA).
  pose proof (af_live_range RT AF Σ m gq kq ART0 INR) as (R0 & RL & RG).
  assert (HIL : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength din < 2 ^ 31) by (clear - RIN; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength, rlen in *; lia).
  assert (WF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq)))
    by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dcall_wf_callA sa t zq din room DM0 ZR BYTF HIL RRM).
  pose proof (proj1 (proj1 DINV)) as (DW & DXx).
  destruct (proj2 DRQ) as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SZw & SZh & SZl)].
  set (KD := fun (v : word) (m' : mem) =>
               v = Z_to_bv 64 (snd (dcore dM fl) mod 2 ^ 64)
               /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.DREPAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.haI asegs m' L' (fst (dcore dM fl)) WS HS LB
               /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.dout asegs m' L' rest0 (ds_strm (fst (dcore dM fl)))).
  set (C3 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_wpost dM (fst (dcore dM fl)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.defl_forced_core dM fl)).
  set (POSTP := fun (Σ' : rts RT) (ms' : machine_state) => exists (v : word) (m' : mem),
                  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RetF.ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
                  /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
                  /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.slow_W L' WS HS LB rest0 lo (bv_unsigned sp)) m m'
                  /\ KD v m').
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtJMcpsP.JM_cpsV2P step nexit silent MR RT MR_mat MR_P act s Qk Σ _
           (fun Σ' Pm => Pm = POSTP Σ' /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.za_same RT Σ Σ' C3)).
  - (* the donor *)
    intros PMc HV HM.
    eapply cps_conseq.
    + refine (DONOR Σ PMc ra sp gp tp t0 t1 t2 s0 s1 _ _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
                fc m L' WS HS LB dM fl din rest0 lo HV HM eq_refl eq_refl TPE DREP0 DIN0 DOUT0 DENV
                _ _ _ _ _ _ _ _ _ _ _ _ _ _).
      * (* G1: the stack budget *) exact LOSP.
      * (* G2: the cost *)
        assert (AIc : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq))) < 2 ^ 31)
          by (cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input]; clear - RIN; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength, rlen in *; lia).
        pose proof (KCo.costG_le sa _ fl (conj DW DXx) AIc) as CG. eapply Z.le_trans; [exact CG| exact CRED].
      * (* G3: the blocks below lo *) exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA2.dlay_belowAG_ofA RT AF Σ m L' _ _ _ sp lo DENV ltac:(clear - LOSP; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.ZA_DEFL_STACK, RT_STACK in LOSP; lia)).
      * (* G4: input / output separation *)
        assert (RB : forall y, In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L WS HS LB) -> fst y + snd y <= gq \/ gq + kq <= fst y).
        { intros y Hy.
          assert (NE : y <> (gq, kq)) by (intros E; subst y; exact (NQ Hy)).
          pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA2.live_apartA RT AF Σ m y (gq, kq) ART0 (LV y Hy) INR NE) as AP. cbn [fst snd] in AP. exact AP. }
        pose proof (RB _ ltac:(left; reflexivity)) as Rb. pose proof (RB _ ltac:(right; left; reflexivity)) as Rh.
        pose proof (RB _ ltac:(do 2 right; left; reflexivity)) as Rp. pose proof (RB _ ltac:(do 3 right; left; reflexivity)) as Rw.
        pose proof (RB _ ltac:(do 4 right; left; reflexivity)) as Rs. cbn [fst snd] in Rb, Rh, Rp, Rw, Rs.
        pose proof (FRA _ _ INR) as RF.
        assert (S2 : dl_S L + 112 <= 0x800000000000) by (clear - F1 F2 FRL SP0R; unfold STACK_WIN, USTACK_TOP in *; lia).
        assert (RL' : gq + kq <= lo) by (clear - RL LOW; lia).
        assert (RG' : gq + kq <= 0x10000 \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.di_top OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.haI <= gq).
        { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.haI. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.A.ZG_drep.di_top]. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.ZA_SEGTOP, SEGTOP_A in *. exact RG. }
        apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.dio_ofA _ L WS HS LB P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength din) Q (Z.of_nat (length rest0)) lo (bv_unsigned sp) gq kq f
                 (fs_size k) R0 RL' RG' PQ1 ltac:(rewrite LR0; exact PQ2) ltac:(apply Nat2Z.is_nonneg)
                 Rb Rh Rp Rw Rs F1 F2 RF ASH ltac:(clear - FR0 F1; lia) S2 ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength; apply Nat2Z.is_nonneg)).
        intros NP.
        destruct CIN as [-> | (pc & kc & Hpk & NEk & NEo & Hp1 & Hp2)].
        { exfalso. clear - NP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength in NP. cbn in NP. lia. }
        assert (NEC : forall y, In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepG.dchunksAG L WS HS LB) -> fst y + snd y <= pc \/ pc + kc <= fst y).
        { intros y Hy. assert (NE : y <> (pc, kc)) by (intros E; subst y; exact (NEk Hy)).
          pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA2.live_apartA RT AF Σ m y (pc, kc) ART0 (LV y Hy) Hpk NE) as AP. cbn [fst snd] in AP. exact AP. }
        pose proof (NEC _ ltac:(left; reflexivity)) as Cb. pose proof (NEC _ ltac:(right; left; reflexivity)) as Chh.
        pose proof (NEC _ ltac:(do 2 right; left; reflexivity)) as Cp. pose proof (NEC _ ltac:(do 3 right; left; reflexivity)) as Cw.
        pose proof (NEC _ ltac:(do 4 right; left; reflexivity)) as Cs. cbn [fst snd] in Cb, Chh, Cp, Cw, Cs.
        pose proof (af_live_range RT AF Σ m pc kc ART0 Hpk) as (C0 & CL & _).
        pose proof (FRA _ _ Hpk) as CF.
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA2.live_apartA RT AF Σ m (pc, kc) (gq, kq) ART0 Hpk INR NEo) as CRo. cbn [fst snd] in CRo.
        exists pc, kc. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength, rlen in *.
        split; [exact C0|]. split; [clear - CL LOW; lia|]. split; [exact Hp1|]. split; [exact Hp2|].
        split; [clear - CL SP0R; unfold STACK_WIN, USTACK_TOP in *; lia|].
        split; [exact CRo|]. split; [exact Cb|]. split; [exact Chh|]. split; [exact Cp|]. split; [exact Cw|].
        split; [exact Cs| exact CF].
      * (* G5: the input placement *)
        destruct CIN as [-> | (pc & kc & Hpk & _ & _ & Hp1 & Hp2)]; [left; reflexivity|].
        right. left. exists pc, kc. split; [exact Hpk|].
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_NI L') with P. clear - Hp1 Hp2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength, rlen in *. lia.
      * (* G6: the output in the room's chunk *)
        right. exists gq, kq. split; [exact INR|].
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.dl_NO L') with Q. clear - PQ1 PQ2 LR0. lia.
      * (* G7 *) clear - RFL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_BLOCK. lia.
      * (* G8: sym_end *)
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_sym_end dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_sym_end sa).
        rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflateRel.df_symend sa DW), SZl. reflexivity.
      * (* G9 *) exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflateRel.df_look sa DW).
      * (* G10 *)
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1.dx_sn sa DXx) as SN.
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1.dx_nsym sa DXx) as NS.
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_sym_next dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_sym_next sa). clear - SN NS. lia.
      * (* G11 *)
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.RefDeflSafeI1.dx_ma sa DXx) as MA.
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_match_available dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_match_available sa). clear - MA. lia.
      * (* G12: the path *)
        assert (HAO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq)) < 2 ^ 31) by (cbn; clear - RRM; lia).
        pose proof (DPATHG sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq)) fl DINV WF ltac:(clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_BLOCK; lia) HIL HAO)
          as PA.
        rewrite SZw, SZh, SZl in PA. exact PA.
      * (* G13 *)
        cbn [dM OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.mcallA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.set_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input].
        clear - RIN. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength in *. lia.
      * (* G14: the output fits the room *)
        destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.mcallA_RA sa zq din room fl ZR ADR (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.bytes_mod_idA din BYTF)) as (_ & E1 & _).
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.dinvq6G_core sa
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl DINV
                      (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dcall_wf_dcall sa t din room DM0 BYTF HIL RRM) ltac:(clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_BLOCK; lia)) as CORE.
        cbv zeta in CORE. destruct CORE as (_ & _ & _ & OUT1 & AO1 & _).
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (ds_strm sa) din room)) with room in OUT1.
        cbv delta [dM tin tout]. rewrite E1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA.
        cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.ds_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.set_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_out_rev OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cset_adler].
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.dc_res, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.call_strm.
        apply Nat2Z.inj_le. clear - OUT1 AO1 LR0. lia.
    + intros c Hc. exact Hc.
    + intros c (Σ' & HA & HZ). exists Σ', (POSTP Σ'). split; [exact HA| split; [reflexivity| exact HZ]].
  - (* the transfer: the last conjunct of Rp's za_same *)
    intros Σ' Pm (_ & ZS) mo HM0. destruct ZS as (_ & _ & _ & _ & _ & TR). exact (TR mo HM0).
  - (* the post *)
    intros Σ' Pm ms' (-> & ZSm) POST.
    apply HK.
    destruct POST as (v & m' & RET & AFT & PRES & (EV & DREP' & DOUT')).
    assert (FLB : 0 <= fl <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_BLOCK) by (clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.Z_BLOCK; lia).
    (* the model's call *)
    assert (TINt : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate.zs_totalin
                     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Deflate.d_strm t)
                   + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk.zlen din < 2 ^ 64).
    { rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebaseStmt.dm0w_totalin sa t DM0). rewrite ETI in TIN64.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec.PngModel.Chunk.zlen, rlen in *. exact TIN64. }
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebase64.dm0w_call64 sa t din room fl DM0 BYTF HIL RRM TINt
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IDcRTG.m2f_ofG fl ltac:(clear - RFL; lia))) as (t1q & ERT & DM01).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DRebase64.dm0w_call_tot64 sa t din room fl _ _ _ _ DM0 BYTF HIL RRM TINt
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IDcRTG.m2f_ofG fl ltac:(clear - RFL; lia)) ERT) as (TT1 & TO1).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.mcallA_RA sa zq din room fl ZR ADR (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.bytes_mod_idA din BYTF)) as (Erc & E1 & E3).
    change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.mcallA sa din room tin tout zq) with dM in Erc, E1, E3.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.dinvq6G_core sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl DINV
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dcall_wf_dcall sa t din room DM0 BYTF HIL RRM) FLB) as CORE.
    cbv zeta in CORE. destruct CORE as (DINV1 & NI1 & AI1 & OUT1 & AO1 & RC1).
    pose proof AFT as (ART' & MI' & WM & STKd).
    set (dR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DCallRT.dc_res sa din room fl) in *.
    set (sF := fst dR) in *. set (rcF := snd dR) in *.
    set (x1 := fst (dcore dM fl)) in *.
    assert (NI1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (ds_strm sa) din room)))
      by exact NI1.
    assert (AI1' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_in (ds_strm sF)
                   = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (ds_strm sa) din room))) by exact AI1.
    assert (OUT1' : Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_out_rev (ds_strm sF))) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_out (ds_strm sF) = room) by exact OUT1.
    assert (AO1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_out (ds_strm sF)) by exact AO1.
    assert (RC1' : - 2 ^ 31 <= rcF < 2 ^ 31) by exact RC1.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength in NI1', AI1'. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input] in NI1', AI1'. rewrite length_map in NI1', AI1'.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.DJunk6G.deflate_core_dinv6G sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl (proj1 DINV)
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dcall_wf_dcall sa t din room DM0 BYTF HIL RRM) FLB) as (_ & _ & DP).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateSafe.dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & _ & _ & _ & _ & FBo & _).
    assert (FB : Forall (fun x => 0 <= x < 256) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF))) by exact FBo.
    clear FBo.
    assert (LOUT : length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_out_rev (ds_strm sF))).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt. apply length_rev. }
    (* the machine's end state at L, and its fields against sF's *)
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.drep_backA _ m' L P Q x1 _ _ _ DREP') as ((p1' & p2' & PUB2) & DZQ' & DST').
    pose proof DST' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R1 & R2 & R3)].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.IDcRTG.dm0w_dszW sF t1q DM01) as (Q1 & Q2 & Q3).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.setA_fields (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_adler (ds_strm x1)) sF) as SF. rewrite <- E1 in SF.
    destruct SF as (SFni & SFai & SFti & SFor & SFao & SFto & SFmsg & SFdt & SFst & SFws & SFhs & SFlb).
    (* one syntactic form for the call state everywhere (the lets were set before some facts existed) *)
    subst x1 dM tin tout.
    set (tin := cs_total_in (ds_strm sa)) in *. set (tout := cs_total_out (ds_strm sa)) in *.
    set (dM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.mcallA sa din room tin tout zq) in *. set (x1 := fst (dcore dM fl)) in *.
    assert (EG : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t1q = WS /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t1q = HS /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t1q = LB).
    { clear - Q1 Q2 Q3 R1 R2 R3 SFws SFhs SFlb. split; [lia| split; lia]. }
    destruct EG as (G1 & G2 & G3).
    assert (DST1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.A.ZG_drepGs.DSTAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Z_dimgA.haI asegs m' L sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gWS t1q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gHS t1q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepG.gLB t1q)).
    { rewrite G1, G2, G3. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.setA_back x1 sF E1) as EB. rewrite EB. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA.
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.DSTAGs_set_strmA. exact DST'. }
    assert (ZR1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.zrelA sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.zstrm_of_cs (ds_strm x1))).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtM0DRepAd.zrelA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.zstrm_of_cs. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zs_msg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zs_data_type OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zs_adler].
      rewrite SFmsg, SFdt. split; [reflexivity|]. split; [reflexivity|].
      match goal with |- _ \/ ?st = ?g => destruct (Z.eq_dec st g) as [EGZ|NGZ] end; [right; exact EGZ| left].
      rewrite (E3 NGZ). reflexivity. }
    assert (ETq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin t1q = cs_total_in (ds_strm sF)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dtin_dm0w sF t1q DM01).
    assert (EOq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtout t1q = cs_total_out (ds_strm sF)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.dtout_dm0w sF t1q DM01).
    assert (PUBp : rw_cells asegs m' (dl_S L)
              (zpub (P + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) (rlen din - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtin t1q)
                    (Q + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF))) (room - rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF)))
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.DhRt.rt_dtout t1q) p1' p2')).
    { assert (EAI : rlen din - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_in (ds_strm x1))
        by (unfold rlen; clear - AI1' SFai; lia).
      assert (EAO : room - rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_out (ds_strm x1))
        by (unfold rlen; rewrite LOUT; clear - OUT1' SFao; lia).
      assert (ENO : Q + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = Q + Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_out_rev (ds_strm x1))))
        by (unfold rlen; rewrite LOUT, SFor; reflexivity).
      rewrite EAI, EAO, ENO, ETq, EOq, <- SFni, <- SFti, <- SFto. exact PUB2. }
    assert (BO : bytes_at asegs m' Q (zbytes (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF)))).
    { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.dout_backA m' L P Q rest0 (ds_strm x1) DOUT') as U.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_drep.outv, u8arr in U. destruct U as (U & _).
      apply bytes_at_app in U. destruct U as (U & _).
      unfold zbytes, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt, <- SFor. exact U. }
    assert (WPQ' : wr_at asegs m' Q room) by exact (wr_at_transport _ _ _ _ _ WR WM).
    (* the cost *)
    assert (AIc : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq))) < 2 ^ 31).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_avail_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zc_input]. clear - RIN. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.ZIface.zlength, rlen in *. lia. }
    assert (W0 : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W x1).
    { rewrite E1. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflAdlerA.setA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_adler (ds_strm x1)) sF)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Zg_defl_ifaceA.za_W sF).
      apply KCo.za_W_nonneg; [exact (proj1 (proj1 DINV1))| clear - NI1' AI1'; lia]. }
    pose proof (KCo.wpostG_le sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitMd.zNA zq))) fl x1 (conj DW DXx) AIc W0)
      as WP.
    assert (WP' : C3 <= KCo.CD_AX) by exact WP.
    clear WP.
    (* the post *)
    unfold deflJd_post.
    exists rcF, t1q, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)), (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.cs_output (ds_strm sF)), sF, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z.DeflateState.zstrm_of_cs (ds_strm x1)), m', p1', p2'.
    split; [exact ERT|].
    split; [rewrite EV, Erc in RET; exact RET|].
    split; [exact AFT|].
    split.
    { replace (dfootJ L WS HS LB Q room lo (bv_unsigned sp)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.slow_W L' WS HS LB rest0 lo (bv_unsigned sp)).
      - exact PRES.
      - unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AD.G.Z_defl_iface.slow_W, dfootJ, L', OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtDeflKitA.dl_ioA. cbn. rewrite LR0. reflexivity. }
    split; [split; [exact DZQ'| exact DST1]|].
    split; [exact ZR1|]. split; [exact DM01|].
    split; [exact G1|]. split; [exact G2|]. split; [exact G3|].
    split; [exact PUBp|]. split; [exact BO|]. split; [exact FB|].
    split; [unfold rlen; clear - NI1'; lia|].
    split; [unfold rlen; rewrite LOUT; clear - OUT1' AO1'; lia|].
    split; [exact RC1'|]. split; [exact WPQ'|].
    destruct ZSm as (ELV & EFR & ESP & EVS & CR' & ETR).
    split; [exact ELV|]. split; [exact EFR|]. split; [exact ESP|]. split; [exact EVS|]. split; [clear - CR' WP'; lia| exact ETR].
Qed.
End DeflJd.
