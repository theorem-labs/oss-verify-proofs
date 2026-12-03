(*                           (          s2): 26 Module aliases removed, uses qualified (                   ); the
   Requires of W5BR/G/DAA_Stmt4 and DAA_Stmt4F dropped (route (W): the B DONOR names neither) *)
(*                           (          s1, route (W)): DONOR repointed to W5BR/G/DAA_Stmt4FB.deflate_in_cpsG4FB (mmap-port,         , B's path predicate) and DPATHG to B's defl_pathgB4 (                           ). *)
(*                           (          s3):             's F4 carry of RtDeflAXJK (        ) at B, with one
   hand patch:               ->           's B twin                (the carry's twin map lacked the row). *)
(*               (          ): ZL2W/RtDeflBXJK.v from ZL2W/RtDeflAXJK.v, stage md5                                  *)
(** * ZL2W.RtDeflBXJK — the AX deflate and deflate_file K twins (              ,           ; route (V)).  NEW.
    F4 r2 (                         ,           s3; RtM2ZDefsJKB F4 r2         ): the spec's cost is the call's own
    charge (RtDeflCostAX.costAX), its need the donor's entry credit (needAX = CD_AX), the state potential dpotAX with
    dpb = 1 and dpc = 4; the output potential opot / opb and the two model facts POUT (Pd-out) / PDG (Pd) are
    Section premises.  Before F4 one cost at least CD_AX did both jobs.
    F4 r3 (RtM2ZDefsJKB F4 r3 cc6494b0): the leaves are on ZL2W/GzCallJ3B's call_contractJ3, the cost takes the result;
    at AX costAX does not read it, so each theorem is GzCallJ3B.call_contractJ2_3 of the J2 proof.
    F4 r5 (RtM2ZDefsJKB F4 r5         ; the fake-frame fix,           s1): a fake frame costs no credit, so deflate
    spends 0. The donor is W5AR/G/DAA_Stmt4F.deflate_in_cpsG4F (no credit premise, spend 0), the old closed
    theorem run at the ghost-credit signature W5A/A/RT_ghost. At AX the spec's cost, need and state potential
    are 0 (costF / needF / dpotF), so its one F4 conjunct is 0 + 0 <= 0; POUT, PDG, opot / opb and RtDeflCostAX
    (r2 / r3) are gone. The text above r5 is history.

    [rta_deflate_AXJK] is RtM2ZDefsJKB.rta_deflate_specJK at the AX instance (envAX, frameAX, clientAX, dsrA / dsownA,
    glk2, ffrAX / ffheldAX, and cin := RtDeflInpBX.cinpAX, route (a)); [rta_deflate_file_AXJK] is rta_deflate_spec_fileJK
    there.  Both go through RtGlueJB.glueJ_ret: ACT and SRC from RtDeflJKB and [src3]; BPRE builds the donor's entry
    (W5AR/G/DAA_Stmt4.deflate_in_cpsG4, its 14 premises); BPOST reads the donor's post back into the K post (the model
    call by M0J/DRebase64, the adler step by RtDeflAdlerB, the frame and env by RtW5AGlueBX, the kept bytes by
    RtDeflKitPB).  The two differ only at the input placement: deflate_file's input may also lie in an owned block.
    Section hypotheses, each an AX-instance obligation:
    - DONOR (ruling a2; F4 r5: the free form; at B route (W): W5BR/G/DAA_Stmt4FB.deflate_in_cpsG4FB, over B's path
      predicate): discharged by W5BR/G/DAA_Stmt4FB.deflate_in_closedG4FB (memcpyV,
      memsetV, stack_malloc_contractVF 1, art_facts; at RTCA W5D/RtcaRCVF.rtca_deflate_donorF_of);
    - MR_clV, MR_mat, AF, ART_fr_held (             ), ZSTK (ZA_DEFL_STACK <= zstk ZDeflate), DPATHG (            's DAA_DPathG form, at B over
      Zg_defl_path4B.defl_pathgB4: B's path proof Zg_defl_pathBrB.defl_pathgB4_ok gives it);
    - GKCS GKS GKC GK5 GKSH: RtW5AGlueBX's KCS KS KC K5 KSH, word for word (       confirms each at RTBA). *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame ITree Nodes RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS Require Import ShapeAlg AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gz Require Import GzDefs GzRel GzContracts.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import RtLoop RtMProg.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtImageB RtKitB RtM2Defs RtM2MemDefs RtM2Run RtM2ZDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import GzCallJB RtM2ZDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require Import RtEnvBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtGlueJPB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtEnvBXLawsJK RtEnvBXLawsJK2 RtShomeB RtGlueJB RtM2ZDefsJKB
  RtM0DRepB RtDeflJKB RtDeflKitB RtDeflKitB2 RtDeflKitMB RtDeflAdlerB RtDeflKitCB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeI1
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebase64.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6G OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DCallRT.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtW5AGlueBX RtEnvB0 RtDeflKitPB RtM2ShB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtDeflInpBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
(* F4 r5 marker *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_path4B.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAA_Stmt4FB.
(** F4 r5: at AX deflate spends 0, so the spec's cost, need and state potential are all 0 *)
Definition costF {A B Bt Rr : Type} (O1 O2 : list (A * Z)) (pq : A) (kq : Z) (ds : B) (S P Q room fl : Z)
    (din : list Z) (p1 p2 : list Bt) (r : Rr) : Z := 0.
Definition needF {A B Bt : Type} (O1 O2 : list (A * Z)) (pq : A) (kq : Z) (ds : B) (S P Q room fl : Z)
    (din : list Z) (p1 p2 : list Bt) : Z := 0.
Definition dpotF {B : Type} (ds : B) : Z := 0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require GzCallJ3B.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_W5N_P_Z_infl_defs.slia_W5N_P_Z_infl_defs. (* slia pin (        applier): winner W5N/P/Z_infl_defs.v *)
Local Notation dl_S := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.dl_S.
Local Notation cs_total_in := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_total_in.
Local Notation cs_total_out := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_total_out.
Local Notation ds_strm := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_strm.

Section DeflAXJK.
Context {CE__ : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Ceiling.Ceiling} {AR__ : RtMSpecA.AsanRes}.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Variable rt_slot5 : rts RT -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts RT -> Z -> Z.
Variable rt_allowB : rts RT -> Prop.
Local Notation ARTr := (ART RT).
Local Notation livr := (rt_live RT).
Local Notation frr := (rt_frames RT).
Local Notation sp0r := (rt_sp0 RT).
Local Notation ceilr := (rt_ceil RT).
Local Notation St := Prog.PState.
Local Notation env := (envAX (St := St) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (rts RT) ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5 rt_allowB).
Local Notation glkF := (RtEnvBXLawsJK2.glk2 (St := St) RT OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ARTr livr frr sp0r ceilr rt_slot5 rt_cstatic rt_flag5
                          rt_allowB).
Variables (cu : list Z -> Z -> Z * list Z * Z) (u2win : list Z -> Z -> bool).
Local Notation z := (RtMSpecA.rzc_specA cu u2win).
Variable zstk : rt_zcallee -> Z.

Hypothesis DONOR : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.DAA_Stmt4FB.deflate_in_cpsG4FB RT.
Hypothesis MR_P : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtJMcpsPB.mr_pcl vmgrow_stable MR RT.
Hypothesis MR_mat : forall mm mo mo', MR mm mo -> same_but_materialized mo mo' -> MR mm mo'.
Hypothesis AF : art_facts RT.
Hypothesis ART_fr_held : forall (Σ Σ' : rts RT) (m : mem) (f : Z), ART RT Σ m -> ART RT Σ' m ->
  rt_frames RT Σ' = [(f, 5%nat)] -> rt_frames RT Σ = [(f, 5%nat)].
(** the instance's stack budget for deflate, and its cost at least the kit's constant *)
Hypothesis ZSTK : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Z_defl_iface.ZA_DEFL_STACK <= zstk ZDeflate.
(**             's W5AR/G/DAA_DPathG (                ) *)
Hypothesis DPATHG : forall (x : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state) (zc : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.ZCall) (flush : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6G.dinvq6G x -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.dcall_wf zc ->
  0 <= flush <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input zc) < 2 ^ 31 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_avail_out zc < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_path4B.defl_pathgB4 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input zc) flush (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_w_size x) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_hash_size x) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_lit_bufsize x)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.deflate_core (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.set_strm x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call zc)) flush)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.set_strm x (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call zc)).
(** the W5A post glue's runtime facts (RtW5AGlueBX's KCS KS KC K5 KSH, word for word;        confirms each at RTBA) *)
Hypothesis GKCS : forall a, rt_cstatic a -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.client_static a.
Hypothesis GKS : forall (Σ Σ' : rts RT) (m m' : mem) x,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv rtb_psegs m -> mem_inv rtb_psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_frames RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_sp0 RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_sp0 RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_vsh RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_vsh RT Σ ->
  ((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_sp0 RT Σ - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.STACK_WIN <= x < OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.USTACK_TOP)
   \/ (exists p n, In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_live RT Σ) /\ In (p, n) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_live RT Σ') /\ p <= x < p + n)) ->
  m' (wa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.shad x)) = m (wa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.shad x))
  /\ (wview rtb_psegs m (wa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.shad x)) <> None ->
      wview rtb_psegs m' (wa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.shad x)) <> None).
Hypothesis GKC : forall (Σ Σ' : rts RT) (m m' : mem) f a,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ART RT Σ' m' -> mem_inv rtb_psegs m -> mem_inv rtb_psegs m' ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_frames RT Σ = [(f, 5%nat)] -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_frames RT Σ ->
  (f + 2040 <= a < f + 2048 \/ a = rt_flag5 Σ f) ->
  m' (wa a) = m (wa a) /\ (wview rtb_psegs m (wa a) <> None -> wview rtb_psegs m' (wa a) <> None).
Hypothesis GK5 : forall (Σ Σ' : rts RT) (m m' : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ART RT Σ' m' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_frames RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_frames RT Σ -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_sp0 RT Σ' = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_sp0 RT Σ ->
  (forall f, rt_slot5 Σ f -> rt_slot5 Σ' f) /\ (forall f, rt_flag5 Σ' f = rt_flag5 Σ f) /\ (rt_allowB Σ -> rt_allowB Σ').
Hypothesis GKSH : forall (Σ : rts RT) (m : mem), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.ART RT Σ m -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2ShB.sha_consts m.


(** ** SRC with the donor's data FIXED: the entry state's registers and memory, the donor's layout, sizes, state,
    flush, room bytes and floor, and a side predicate X on that data (the K call's facts, chosen at the theorem) *)
Local Notation dcore := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Deflate.deflate_core.
Local Notation dlayT := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.dlay.

Definition KD3 (L : dlayT) (WS HS LB : Z) (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state) (fl : Z) (rest0 : list byte) (v : word) (m' : mem) : Prop :=
  v = Z_to_bv 64 (snd (dcore d fl) mod 2 ^ 64)
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.DREPAGs OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR
       rtb_psegs m' L (fst (dcore d fl)) WS HS LB
  /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.dout rtb_psegs m' L rest0 (ds_strm (fst (dcore d fl))).

Definition W3 (L : dlayT) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (sp : word) : list (Z * Z) :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Z_defl_iface.slow_W L WS HS LB rest0 lo (bv_unsigned sp).

(* F4 r5: the free donor (DAA_Stmt4F) spends 0 *)
Definition C3 (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state) (fl : Z) : Z := 0.

Definition XP : Type := dlayT -> Z -> Z -> Z -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state -> Z -> list byte -> mem -> Prop.

Definition entS (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     F (Z_to_bv 64 (rta_zcallee_pc ZDeflate)) fc None m (seg_rom rtb_psegs).

Definition SPRE3 (X : XP) (Σ : rts RT) (ms : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (L : dlayT) (WS HS LB : Z) (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state)
         (fl : Z) (rest0 : list byte),
    ms = entS ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    /\ X L WS HS LB d fl rest0 m /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo <= bv_unsigned sp
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflJKB.DPRE RT Σ ms ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo (W3 L WS HS LB rest0 lo sp) (C3 d fl) m
         (KD3 L WS HS LB d fl rest0).

Definition POSTMS3 (X : XP) (Σ : rts RT) (ms : machine_state) (Σ' : rts RT) (ms' : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (L : dlayT) (WS HS LB : Z) (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state)
         (fl : Z) (rest0 : list byte),
    ms = entS ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
    /\ X L WS HS LB d fl rest0 m /\ rt_sp0 RT Σ - STACK_WIN <= lo /\ lo <= bv_unsigned sp
    /\ (exists (v : word) (m' : mem), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RetF.ret_stF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v m' ms'
          /\ rt_after RT Σ' (bv_unsigned sp) lo m m'
          /\ rt_pres_fp (rt_live RT Σ) (rt_frames RT Σ) (bv_unsigned sp) (W3 L WS HS LB rest0 lo sp) m m'
          /\ KD3 L WS HS LB d fl rest0 v m')
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.za_same RT Σ Σ' (C3 d fl).

Lemma src3 : forall (X : XP) (Σ : rts RT) (PMc : Model -> Prop) (ms : machine_state),
  vmgrow_stable PMc -> mat_stable PMc -> SPRE3 X Σ ms ->
  cps rtb_psegs (ASTA RT Σ PMc (eq ms)) (fun c => exists Σ' : rts RT, ASTA RT Σ' PMc (POSTMS3 X Σ ms Σ') c).
Proof.
  intros X Σ PMc ms HV HM (ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & s2 & s3
                           & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & L & WS & HS
                           & LB & d & fl & rest0 & EMS & HX & HLO1 & HLO2 & HD).
  eapply cps_conseq; [exact (HD PMc HV HM)| intros c Hc; exact Hc|].
  intros c (Σ' & HA & HZ). exists Σ'.
  eapply AST_conseq; [exact HA| | intros mo Hmo; exact Hmo].
  intros ms' Hms'.
  exists ra, sp, gp, tp, t0, t1, t2, s0, s1, a0, a1, a2, a3, a4, a5, a6, a7, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11,
    t3, t4, t5, t6, F, fc, m, lo, L, WS, HS, LB, d, fl, rest0.
  split; [exact EMS|]. split; [exact HX|]. split; [exact HLO1|]. split; [exact HLO2|]. split; [exact Hms'| exact HZ].
Qed.

Theorem rta_deflate_AXJK :
  @RtM2ZDefsJKB.rta_deflate_specJK step nexit silent MR RT St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr rcX z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr env (frameAX (St := St))
    (clientAX (St := St)) zstk (RtM0DRepB.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) glkF costF needF
    (ffrAX (St := St)) (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX
    (fun ds : zDS z => dpotF (snd ds)).
Proof.
  intros kcr rrm O1 O2 pq kq ds S P Q room fl din p1 p2 Hcost.
  (* F4 r3: the AX charge is fixed by the call's arguments (the model is pure), so the J3 contract is the J2 one
     at the constant post link *)
  apply GzCallJ3B.call_contractJ2_3 with (glpost := glkF (kcr - 0) rrm).
  pose (XK := fun (L : dlayT) (WS HS LB : Z) (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state) (fl' : Z) (rest0 : list byte) (m0 : mem) =>
          exists (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.RDR.dblk5 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (L0 : dlayT) (sa : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state) (zq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zstrm),
            fst ds = Some b /\ L = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dl_ioA L0 P Q /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dblk_atA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L0 /\ dl_S L0 = S
            /\ WS = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS (snd ds) /\ HS = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS (snd ds) /\ LB = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB (snd ds)
            /\ d = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) zq
            /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.zrelA sa zq /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w sa (snd ds) /\ fl' = fl /\ Z.of_nat (length rest0) = room).
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtGlueJPB.glueJ_retP step nexit silent MR RT env (frameAX (St := St)) _ _ vmgrow_stable MR_P MR_mat).
  - intros s. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflJKB.act_dcall.
  - exact (src3 XK).
  - (* BPRE *)
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
    intros ENV GL PRE LOS SPA FRM0.
    destruct GL as ((GLX & KC1 & RM1) & CE1).
    destruct PRE as (-> & -> & DSR & PUB & BYT & BYTF & CLP & CIN & PQ1 & PQ2 & WR & (S0 & PSsep) & RIN & RRM & RFL & P0 & P64
                     & Q0 & Q64 & RM0 & (CLI & S8) & HOME & PSTK & ACCS & ACCP & ACCQ & TIN64 & WPQ).
    destruct ds as [ob t].
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsrA_elim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ob t m S DSR) as (b & L & sa & zq & -> & HB & ES & DRQ & ZR & DM0).
    subst S.
    pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                       & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.held_frames_AXk RT rt_flag5 ART_fr_held Σ c s m (dl_S L) 112 ART0 HOME) as FR1.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.strm_ok_AXk RT rt_flag5 ART_fr_held Σ c s m (dl_S L) ART0 HOME S8 ACCS) as SOK.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.dm0w_inv sa t DM0) as DINV.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.adler_dm0w sa t DM0) as ADR.
    assert (ETI : zc_dtin z (Some b, t) = cs_total_in (ds_strm sa)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtin_dm0w sa t DM0).
    assert (ETO : zc_dtout z (Some b, t) = cs_total_out (ds_strm sa)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtout_dm0w sa t DM0).
    assert (CH : map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))
                 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))
      by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA_chunks OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L t HB).
    assert (LV : forall ch, In ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))
                   -> In ch (rt_live RT Σ)).
    { intros ch Hch. apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. right. rewrite CH. exact Hch. }
    set (L' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dl_ioA L P Q).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.denvAG_ofGLX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT AF rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m _ sp tp lo L'
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) GLX CE1 SPA FR1 LV SOK) as DENV.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.wr_at_u8arrA m Q room ltac:(clear - RRM; lia) WR) as (rest0 & LR0 & UARR).
    set (tin := cs_total_in (ds_strm sa)) in *. set (tout := cs_total_out (ds_strm sa)) in *.
    assert (PUB' : rw_cells rtb_psegs m (dl_S L) (zpub P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din) tin Q room tout p1 p2)).
    { rewrite <- ETI, <- ETO. exact PUB. }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.DREPAGs_callA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR m L sa
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq) P Q din room tin tout p1 p2
                  (conj (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dzq_zNA _ rtb_psegs m L zq (proj1 DRQ)) (proj2 DRQ)) PUB') as DREP0.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.din_callA m L P Q din BYT) as DIN0.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dout_callA m L P Q rest0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)) UARR) as DOUT0.
    set (dM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room tin tout zq) in *.
    assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
    exists ra, sp, gp, tp, t0, t1, t2, s0, s1, (Z_to_bv 64 (dl_S L)), (Z_to_bv 64 fl), a2, a3, a4, a5, a6, a7, s2, s3,
      s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, F, fc, m, lo, L', (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t), (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t), (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t), dM, fl,
      rest0.
    split; [reflexivity|]. split.
    { exists b, L, sa, zq. split; [reflexivity|]. split; [reflexivity|]. split; [exact HB|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact ZR|].
      split; [exact DM0|]. split; [reflexivity| exact LR0]. }
    split; [clear - SP0LO; unfold STACK_WIN_X, STACK_WIN in *; lia|]. split; [exact LOSP|].
    intros PMc HV HM.
    refine (DONOR Σ PMc ra sp gp tp t0 t1 t2 s0 s1 _ _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.mkFc fc FRM0) m L' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) dM fl din
              rest0 lo HV HM eq_refl eq_refl TPE DREP0 DIN0 DOUT0 DENV _ _ _ _ _ _ _ _ _ _ _ _ _).
    all: pose proof (proj1 (proj1 DINV)) as (DW & DXx).
    all: destruct (proj2 DRQ) as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SZw & SZh & SZl)].
    all: assert (HIL : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din < 2 ^ 31) by (clear - RIN; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *; lia).
    all: assert (WF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)))
           by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_callA sa t zq din room DM0 ZR BYTF HIL RM0).
    + (* G1: the stack budget *) pose proof ZSTK as ZS. clear - ZS LOS. lia.
    + (* G3: the blocks below lo *) exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.dlay_belowAG_ofA RT AF Σ m L' _ _ _ sp lo DENV LOSP).
    + (* G4: input / output separation *)
      assert (INRo : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, kq) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2))).
      { apply in_map_iff. exists (pq, kq). split; [reflexivity|]. apply in_or_app. right. left. reflexivity. }
      assert (INR : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, kq) (rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. exact INRo. }
      pose proof (af_live_range RT AF Σ m _ _ ART0 INR) as (R0 & RL & RG).
      assert (NDp : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2)
                                ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))).
      { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_lA _ _ ND) as N1. rewrite map_app, CH in N1. exact N1. }
      assert (RB : forall y, In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t)) ->
                     fst y + snd y <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq <= fst y).
      { intros y Hy. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ _ _ NDp INRo Hy) as NE.
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.live_apartA RT AF Σ m y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, kq) ART0 (LV y Hy) INR (fun E => NE (eq_sym E))) as AP.
        cbn [fst snd] in AP. exact AP. }
      pose proof (RB _ ltac:(left; reflexivity)) as Rb. pose proof (RB _ ltac:(right; left; reflexivity)) as Rh.
      pose proof (RB _ ltac:(do 2 right; left; reflexivity)) as Rp. pose proof (RB _ ltac:(do 3 right; left; reflexivity)) as Rw.
      pose proof (RB _ ltac:(do 4 right; left; reflexivity)) as Rs. cbn [fst snd] in Rb, Rh, Rp, Rw, Rs.
      pose proof SOK as (S8' & (f & k & INf & F1 & F2) & _).
      pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FRL & _ & FRA).
      pose proof (FRA _ _ INR) as RF.
      pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
      assert (ASH : RtEnvB5.apart_shA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq)).
      { rewrite Forall_forall in APO. apply APO. unfold fp_of. rewrite map_app. apply in_or_app. left.
        apply in_map_iff. exists (pq, kq). split; [reflexivity|]. apply in_or_app. right. left. reflexivity. }
      unfold RtEnvB5.apart_shA in ASH. cbn [fst snd] in ASH. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.ZI.ZS_SIZEOF in F2.
      assert (LR0' : Z.of_nat (length rest0) = room) by exact LR0.
      assert (FZ : f + fs_size k <= rt_sp0 RT Σ - STACK_WIN) by exact FRL.
      assert (SPW : rt_sp0 RT Σ - STACK_WIN <= lo) by (clear - SP0LO; unfold STACK_WIN_X, STACK_WIN in *; lia).
      assert (S2 : dl_S L + 112 <= 0x800000000000).
      { clear - F1 F2 FZ SP0R. unfold STACK_WIN, USTACK_TOP in *. lia. }
      assert (RL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq <= lo) by (clear - RL SPW; lia).
      assert (RG' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq <= 0x10000 \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.di_top
                      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq).
      { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR.
        cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.di_top].
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.ZA_SEGTOP, SEGTOP_A in *. exact RG. }
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dio_ofA _ L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din) Q (Z.of_nat (length rest0)) lo
               (bv_unsigned sp) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq f (fs_size k) R0 RL' RG' PQ1
               ltac:(rewrite LR0'; exact PQ2) ltac:(apply Nat2Z.is_nonneg) Rb Rh Rp Rw Rs F1 F2 RF ASH ltac:(clear - S0; lia) S2
               ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength; apply Nat2Z.is_nonneg)).
      intros NP.
      destruct CIN as [(pc & kc & Hpk & Hp1 & Hp2) | (N0 & I1)].
      * assert (INC : In (pc, kc) (rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hpk).
        pose proof (af_live_range RT AF Σ m _ _ ART0 INC) as (C0 & CL & _).
        assert (NEC : forall y, In y (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))) ->
                        fst y + snd y <= pc \/ pc + kc <= fst y).
        { intros y Hy. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ _ _ ND Hy Hpk) as NE.
          assert (Hy' : In y (rt_live RT Σ)) by (apply INCL; apply in_or_app; left; exact Hy).
          exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.live_apartA RT AF Σ m y (pc, kc) ART0 Hy' INC NE). }
        assert (CB : forall y, In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t)) ->
                       fst y + snd y <= pc \/ pc + kc <= fst y).
        { intros y Hy. apply NEC. rewrite map_app. apply in_or_app. right. rewrite CH. exact Hy. }
        pose proof (NEC _ ltac:(rewrite map_app; apply in_or_app; left; exact INRo)) as CRo. cbn [fst snd] in CRo.
        pose proof (CB _ ltac:(left; reflexivity)) as Cb. pose proof (CB _ ltac:(right; left; reflexivity)) as Chh.
        pose proof (CB _ ltac:(do 2 right; left; reflexivity)) as Cp. pose proof (CB _ ltac:(do 3 right; left; reflexivity)) as Cw.
        pose proof (CB _ ltac:(do 4 right; left; reflexivity)) as Cs. cbn [fst snd] in Cb, Chh, Cp, Cw, Cs.
        pose proof (FRA _ _ INC) as CF.
        assert (CL' : pc + kc <= lo) by (clear - CL SPW; lia).
        assert (C47 : pc + kc <= 2 ^ 47) by (clear - CL SP0R; unfold STACK_WIN, USTACK_TOP in *; lia).
        exists pc, kc. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *.
        split; [exact C0|]. split; [exact CL'|]. split; [exact Hp1|]. split; [exact Hp2|]. split; [exact C47|].
        split; [clear - CRo; lia|]. split; [exact Cb|]. split; [exact Chh|]. split; [exact Cp|]. split; [exact Cw|].
        split; [exact Cs| exact CF].
      * exfalso. clear - N0 NP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *. lia.
    + (* G5: the input placement *)
      destruct CIN as [(pc & kc & Hpk & Hp1 & Hp2) | (N0 & I1)].
      * right. left. exists pc, kc. split; [apply INCL; apply in_or_app; right; exact Hpk|].
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.dl_NI L') with P. clear - Hp1 Hp2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *. lia.
      * left. destruct din as [|x din']; [reflexivity|]. exfalso. unfold rlen in N0. cbn [length] in N0. clear - N0. lia.
    + (* G6: the output in the room's chunk *)
      right. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq), kq. split.
      * apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left.
        apply in_map_iff. exists (pq, kq). split; [reflexivity|]. apply in_or_app. right. left. reflexivity.
      * change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.dl_NO L') with Q. clear - PQ1 PQ2 LR0. lia.
    + (* G7 *) clear - RFL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK. lia.
    + (* G8: sym_end *)
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_end dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_end sa).
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.df_symend sa DW), SZl. reflexivity.
    + (* G9 *) exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.df_look sa DW).
    + (* G10 *)
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeI1.dx_sn sa DXx) as SN.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeI1.dx_nsym sa DXx) as NS.
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_next dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_next sa). clear - SN NS. lia.
    + (* G11 *)
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeI1.dx_ma sa DXx) as MA.
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_match_available dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_match_available sa). clear - MA. lia.
    + (* G12: the path *)
      assert (HAO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)) < 2 ^ 31) by (cbn; clear - RM0; lia).
      pose proof (DPATHG sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)) fl DINV WF ltac:(clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK; lia) HIL HAO)
        as PA.
      rewrite SZw, SZh, SZl in PA. exact PA.
    + (* G13 *)
      cbn [dM OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.set_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input].
      clear - RIN. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength in *. lia.
    + (* G14: the output fits the room *)
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA_RA sa zq din room fl ZR ADR (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.bytes_mod_idA din BYTF)) as (_ & E1 & _).
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.dinvq6G_core sa
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl DINV
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_dcall sa t din room DM0 BYTF HIL RM0) ltac:(clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK; lia)) as CORE.
      cbv zeta in CORE. destruct CORE as (_ & _ & _ & OUT1 & AO1 & _).
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room)) with room in OUT1.
      cbv delta [dM tin tout]. rewrite E1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflAdlerB.setA.
      cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.set_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cset_adler].
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DCallRT.dc_res, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.call_strm.
      apply Nat2Z.inj_le. clear - OUT1 AO1 LR0. lia.
  - (* BPOST *)
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Σ' ms'.
    intros ENV GL PRE LOS SPA FRM0 POST.
    destruct GL as ((GLX & KC1 & RM1) & CE1).
    destruct PRE as (-> & -> & DSR & PUB & BYT & BYTF & CLP & CIN & PQ1 & PQ2 & WR & (S0 & PSsep) & RIN & RRM & RFL & P0 & P64
                     & Q0 & Q64 & RM0 & (CLI & S8) & HOME & PSTK & ACCS & ACCP & ACCQ & TIN64 & WPQ).
    destruct POST as (ra' & sp' & gp' & tp' & t0' & t1' & t2' & s0' & s1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                      & s2' & s3' & s4' & s5' & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m0
                      & lo0 & L & WS & HS & LB & d & fl' & rest0 & EMS & HX & LO1 & LO2 & (v & m' & RET & AFT & PRES & KD) & ZSm).
    unfold entS in EMS. injection EMS; intros.
    subst ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4'
      t5' t6' F' fc' m0.
    destruct ds as [ob t].
    destruct HX as (b & L0 & sa & zq & Eb & EL & HB & ES & EWS & EHS & ELB & Ed & ZR & DM0 & Efl & LR0).
    cbn [fst snd] in Eb, EWS, EHS, ELB, DM0. subst ob L WS HS LB d fl'. subst S.
    (* the model's call *)
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.dm0w_inv sa t DM0) as DINV.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.adler_dm0w sa t DM0) as ADR.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.bytes_mod_idA din BYTF) as EINP.
    assert (HIL : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din < 2 ^ 31) by (clear - RIN; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *; lia).
    assert (TINt : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Deflate.zs_totalin
                     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Deflate.d_strm t)
                   + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.zlen din < 2 ^ 64).
    { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtin_dm0w sa t DM0) as E. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w_totalin sa t DM0) as E2.
      change (zc_dtin z (Some b, t)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin t) in TIN64.
      rewrite E in TIN64. rewrite E2. clear - TIN64. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.zlen, rlen in *.
      exact TIN64. }
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebase64.dm0w_call64 sa t din room fl DM0 BYTF HIL RM0 TINt
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.m2f_ofG fl RFL)) as (t1q & ERT & DM01).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebase64.dm0w_call_tot64 sa t din room fl _ _ _ _ DM0 BYTF HIL RM0 TINt
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.m2f_ofG fl RFL) ERT) as (TT1 & TO1).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA_RA sa zq din room fl ZR ADR EINP) as (Erc & E1 & E3).
    assert (FLB : 0 <= fl <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK) by (clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK; lia).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.dinvq6G_core sa
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl DINV
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_dcall sa t din room DM0 BYTF HIL RM0) FLB) as CORE.
    cbv zeta in CORE. destruct CORE as (DINV1 & NI1 & AI1 & OUT1 & AO1 & RC1).
    (* the post's runtime pieces *)
    destruct AFT as (ART' & MI' & WM & STKd).
    destruct ZSm as (ELV & EFR & ESP & EVS & CR' & ZAtr).
    destruct RET as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & EMS'). subst ms'.
    destruct KD as (EV & DREP' & DOUT').
    pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                       & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.held_frames_AXk RT rt_flag5 ART_fr_held Σ c s m (dl_S L0) 112 ART0 HOME) as FR1.
    pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
    (* the model's states: the call's result dR = (sF, rcF); the machine's end state x1 differs from sF in adler only *)
    set (dR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DCallRT.dc_res sa din room fl) in *.
    set (sF := fst dR) in *. set (rcF := snd dR) in *.
    set (x1 := fst (dcore (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) zq) fl)) in *.
    assert (DI1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6G.dinvq6G sF) by exact DINV1.
    assert (NI1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room)))
      by exact NI1.
    assert (AI1' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in (ds_strm sF)
                   = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room))) by exact AI1.
    assert (OUT1' : Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev (ds_strm sF))) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_out (ds_strm sF) = room) by exact OUT1.
    assert (AO1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_out (ds_strm sF)) by exact AO1.
    assert (RC1' : - 2 ^ 31 <= rcF < 2 ^ 31) by exact RC1.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength in NI1', AI1'. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input] in NI1', AI1'. rewrite length_map in NI1', AI1'.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.deflate_core_dinv6G sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl (proj1 DINV)
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_dcall sa t din room DM0 BYTF HIL RM0) FLB) as (_ & _ & DP).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & _ & _ & _ & _ & FBo & _).
    assert (FB : Forall (fun x => 0 <= x < 256) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF))) by exact FBo.
    clear FBo.
    assert (LOUT : length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev (ds_strm sF))).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt. apply length_rev. }
    (* the machine's end state at L0, and its fields against sF's *)
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.drep_backA _ m' L0 P Q x1 _ _ _ DREP') as ((p1' & p2' & PUB') & DZQ' & DST').
    pose proof DST' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R1 & R2 & R3)].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.dm0w_dszW sF t1q DM01) as (Q1 & Q2 & Q3).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.setA_fields (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_adler (ds_strm x1)) sF) as SF. rewrite <- E1 in SF.
    destruct SF as (SFni & SFai & SFti & SFor & SFao & SFto & SFmsg & SFdt & SFst & SFws & SFhs & SFlb).
    assert (EG : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t1q = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t1q = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t1q = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t).
    { clear - Q1 Q2 Q3 R1 R2 R3 SFws SFhs SFlb. split; [lia| split; lia]. }
    destruct EG as (G1 & G2 & G3).
    assert (DST1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.DSTAGs
                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR rtb_psegs m' L0 sF
                     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t1q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t1q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t1q)).
    { rewrite G1, G2, G3. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.setA_back x1 sF E1) as EB. rewrite EB. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflAdlerB.setA.
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.DSTAGs_set_strmA. exact DST'. }
    assert (ZR1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.zrelA sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.zstrm_of_cs (ds_strm x1))).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.zrelA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.zstrm_of_cs. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zs_msg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zs_data_type OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zs_adler].
      rewrite SFmsg, SFdt. split; [reflexivity|]. split; [reflexivity|].
      match goal with |- _ \/ ?st = ?g => destruct (Z.eq_dec st g) as [EGZ|NGZ] end; [right; exact EGZ| left].
      rewrite (E3 NGZ). reflexivity. }
    assert (DSR1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (Some b, t1q) m' (dl_S L0)).
    { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsrA_intro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L0 sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.zstrm_of_cs (ds_strm x1)) t1q m' HB); [| exact ZR1| exact DM01].
      split; [exact DZQ'| exact DST1]. }
    (* the totals *)
    assert (ETq : zc_dtin z (Some b, t1q) = cs_total_in (ds_strm sF)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtin_dm0w sF t1q DM01).
    assert (EOq : zc_dtout z (Some b, t1q) = cs_total_out (ds_strm sF)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtout_dm0w sF t1q DM01).
    assert (DTIN : zc_dtin z (Some b, t1q) = (zc_dtin z (Some b, t) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) mod 2 ^ 64).
    { change (zc_dtin z (Some b, t1q)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin t1q). change (zc_dtin z (Some b, t)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin t).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin. rewrite TT1. rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    assert (DTOUT : zc_dtout z (Some b, t1q) = (zc_dtout z (Some b, t) + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF))) mod 2 ^ 64).
    { change (zc_dtout z (Some b, t1q)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtout t1q). change (zc_dtout z (Some b, t)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtout t).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtout. rewrite TO1. unfold rlen, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.zlen.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    assert (PUBp : exists p1x p2x : list byte, rw_cells rtb_psegs m' (dl_S L0)
              (zpub (P + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) (rlen din - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) (zc_dtin z (Some b, t1q))
                    (Q + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF))) (room - rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)))
                    (zc_dtout z (Some b, t1q)) p1x p2x)).
    { exists p1', p2'.
      assert (EAI : rlen din - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in (ds_strm x1))
        by (unfold rlen; clear - AI1' SFai; lia).
      assert (EAO : room - rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_out (ds_strm x1))
        by (unfold rlen; rewrite LOUT; clear - OUT1' SFao; lia).
      assert (ENO : Q + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = Q + Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev (ds_strm x1))))
        by (unfold rlen; rewrite LOUT, SFor; reflexivity).
      rewrite EAI, EAO, ENO, ETq, EOq, <- SFni, <- SFti, <- SFto. exact PUB'. }
    assert (BO : bytes_at rtb_psegs m' Q (zbytes (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)))).
    { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dout_backA m' L0 P Q rest0 (ds_strm x1) DOUT') as U.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.outv, u8arr in U. destruct U as (U & _).
      apply bytes_at_app in U. destruct U as (U & _).
      unfold zbytes, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt, <- SFor. exact U. }
    assert (CB112 : exists j : list byte, rw_cells rtb_psegs m' (dl_S L0) [CB 112 j]).
    { destruct DREP' as ((q1 & q2 & q3 & qr & ZS) & _).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.rw_cells_CBA m' _ _ ZS) as (j & J). exists j. exact J. }
    assert (WPQ' : wr_at rtb_psegs m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq) by exact (wr_at_transport _ _ _ _ _ WPQ WM).
    (* the owned list after the call is the one before: the stream's geometry is the call's *)
    assert (EO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t1q) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)).
    { destruct b as [[[[q0 q1] q2] q3] q4]. rewrite !(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA_some OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr), G1, G2, G3. reflexivity. }
    assert (CH : map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))
                 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))
      by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA_chunks OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L0 t HB).
    assert (GEO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_geo RT Σ L0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) Q (Z.of_nat (length rest0)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                    (rcX_ff c) lo0 (bv_unsigned sp)).
    { split.
      { intros y Hy. apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. right. rewrite CH. exact Hy. }
      split.
      { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. apply in_map_iff. exists (pq, kq).
        split; [reflexivity| apply in_or_app; right; left; reflexivity]. }
      split; [exact PQ1|]. split; [clear - PQ2 LR0; lia|]. split; [exact FR1|].
      split; [exact HS1|]. split; [clear - HS2; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsB.rta_ff_size in HS2; lia|]. split; [exact LO1| exact LO2]. }
    assert (ILK : incl (rcX_live c) (rt_live RT Σ)).
    { intros x Hx. apply INCL. apply in_or_app. right. exact Hx. }
    assert (NDO : forall x y, In x (rcX_live c) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.heap6 L0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq y ->
                    y <> x).
    { intros x y Hx Hy. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ y x ND); [| exact Hx].
      rewrite map_app. apply in_or_app. destruct Hy as [Hy| ->].
      - right. rewrite CH. exact Hy.
      - left. apply in_map_iff. exists (pq, kq). split; [reflexivity| apply in_or_app; right; left; reflexivity]. }
    (* the libc cells, the env, the frame, the kept blocks *)
    assert (LIB' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.LIB_A m').
    { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha.
      pose proof (LIB_FP_mid _ Ha) as RL. apply (PRES a).
      - right; left. exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.LIB_img _ Ha)).
      - unfold W3. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_out_static RT AF Σ m L0 P Q _ _ _ rest0 lo0 (bv_unsigned sp) (rcX_ff c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                            _ ART0 GEO).
        clear - RL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvB0.RTA_SEGTOP in RL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.SEGTOP_A. lia. }
    assert (STK' : stk rtb_psegs m' lo (bv_unsigned sp))
      by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvB0.stk_wmonoA0 m m' lo (bv_unsigned sp) STK0 WM).
    assert (INCL' : incl (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)) ++ rcX_live c)
                      (rt_live RT Σ')) by (rewrite ELV; exact INCL).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.envAXS_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB GK5 GKSH c s s m m'
                  ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))
                  ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)) sp tp lo Σ Σ'
                  GLX ART' MI' STK' EFR ESP EVS INCL' ND APO LIB') as ENVS'.
    assert (FRAME : frameAX (St := St) c s s m m' sp [(dl_S L0, dl_S L0 + 112)]).
    { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.frameAX_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB GKCS GKS GKC c s s m m'
               ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)) sp tp lo Σ Σ'
               [(dl_S L0, dl_S L0 + 112)] (rcX_live c) GLX ART' MI' EFR ESP EVS FR1).
      - intros x Hx. exact Hx.
      - exact ILK.
      - rewrite ELV. exact ILK.
      - intros a HC Ho. apply (PRES a); [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.aclient_monoA _ _ _ _ _ ILK HC)|].
        unfold W3. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_out_aclient RT AF Σ m L0 P Q _ _ _ rest0 lo0 (bv_unsigned sp) (rcX_ff c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                            (rcX_live c) _ ART0 GEO ILK NDO HC).
        cbn [outside] in Ho. destruct Ho as (Ho & _). clear - Ho. lia.
      - intros a _ _ W. exact (WM a W). }
    assert (KEEP : keeps rtb_psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2)) m m').
    { intros xw Hx. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.fp_in_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2) (bv_unsigned xw) Hx) as (q & Hq & Hr).
      assert (Hq1 : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2))).
      { apply in_map. apply in_app_or in Hq. apply in_or_app. destruct Hq as [Hq|Hq]; [left; exact Hq| right; right; exact Hq]. }
      assert (Hl : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. exact Hq1. }
      assert (NDm : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2)
                                ++ map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)))).
      { rewrite <- map_app. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_lA _ _ ND). }
      split; [| apply WM].
      apply (PRES xw).
      - right; right; left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (fst q)), (snd q). split; [exact Hl| exact Hr].
      - unfold W3. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_out_live RT AF Σ m L0 P Q _ _ _ rest0 lo0 (bv_unsigned sp) (rcX_ff c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                            (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) _ ART0 GEO Hl Hr).
        intros y Hy E. destruct Hy as [Hy| Ey].
        + rewrite <- CH in Hy. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ _ _ NDm Hq1 Hy (eq_sym E)).
        + subst y.
          assert (NDl : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O1 ++ oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (pq, kq) :: map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O2)).
          { rewrite <- (map_cons (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (pq, kq) O2), <- map_app. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_lA _ _ NDm). }
          assert (HIn : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O1 ++ map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O2)).
          { rewrite <- map_app. apply in_map. exact Hq. }
          exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.nodup_mid_neqA _ _ _ _ NDl HIn (eq_sym E)). }
    (* the cost *)
    pose proof (Z.le_refl 0) as CDX1.
    assert (AIc : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room (cs_total_in (ds_strm sa))
                                                         (cs_total_out (ds_strm sa)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq))) < 2 ^ 31).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input]. clear - RIN. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *. lia. }
    assert (W0 : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_ifaceA.za_W x1).
    { rewrite E1. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_ifaceA.za_W (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflAdlerB.setA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_adler (ds_strm x1)) sF))
        with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_ifaceA.za_W sF).
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitCB.za_W_nonneg; [exact (proj1 (proj1 DI1))| clear - NI1' AI1'; lia]. }
    (* F4 r5: the free donor spends 0 *)
    assert (WP' : C3 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) zq) fl <= 0)
      by exact (Z.le_refl 0).
    (* the goal *)
    unfold GzCallJB.gz_postJ2, gz_post, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflJKB.dcall_aval. cbn [snd].
    rewrite ERT. cbv beta iota zeta. cbn [fst snd ms_mem]. rewrite EO.
    split.
    + do 18 eexists. split; [reflexivity|].
      split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.fc_ok fc2)|].
      split; [exists Σ'; exact ENVS'|].
      split; [exact FRAME|].
      split; [exact KEEP|].
      split; [rewrite EV, Erc; reflexivity|].
      split; [exact RC1'|].
      split; [exact DSR1|].
      split; [exact DTIN|].
      split; [exact DTOUT|].
      split; [exact PUBp|].
      split; [exact BO|].
      split; [exact FB|].
      split; [unfold rlen; clear - NI1'; lia|].
      split; [unfold rlen; rewrite LOUT; clear - OUT1' AO1'; lia|].
      split; [exact CB112|]. split; [exact WPQ'|].
      (* F4 r5: deflate spends 0, so the charge and the state potential are both 0 *)
      exact (Z.le_refl 0).
    + split; [split; [exact ENVS'| split]|].
      * (* the credit, by an explicit chain: kcr - 0 <= credit - C3 <= credit' (C3 = 0, F4 r5) *)
        exact (Z.le_trans _ _ _ (Z.sub_le_mono _ _ _ _ KC1 (Z.le_trans _ _ _ WP' CDX1)) CR').
      * rewrite ELV. exact RM1.
      * rewrite <- CE1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_ceil. rewrite EVS. reflexivity.
  - (* SRCT: the donor's ARTM transfer, the last conjunct of its post's za_same *)
    intros Σ0 ms0 Σ1 ms1 _ HP mo HM0. unfold POSTMS3 in HP. decompose [ex and] HP.
    match goal with H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.za_same _ _ _ _ |- _ => destruct H as (_ & _ & _ & _ & _ & TR) end.
    exact (TR mo HM0).
Qed.

Theorem rta_deflate_file_AXJK :
  @RtM2ZDefsJKB.rta_deflate_spec_fileJK step nexit silent MR RT St OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr rcX z OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr env (frameAX (St := St))
    (clientAX (St := St)) zstk (RtM0DRepB.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) glkF costF needF
    (ffrAX (St := St)) (ffheldAX (St := St) (rts RT) ARTr frr rt_flag5) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflInpBX.cinpAX
    (fun ds : zDS z => dpotF (snd ds)).
Proof.
  intros kcr rrm O1 O2 pq kq ds S P Q room fl din p1 p2 Hcost.
  (* F4 r3: the AX charge is fixed by the call's arguments (the model is pure), so the J3 contract is the J2 one
     at the constant post link *)
  apply GzCallJ3B.call_contractJ2_3 with (glpost := glkF (kcr - 0) rrm).
  pose (XK := fun (L : dlayT) (WS HS LB : Z) (d : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state) (fl' : Z) (rest0 : list byte) (m0 : mem) =>
          exists (b : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.RDR.dblk5 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr) (L0 : dlayT) (sa : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.deflate_state) (zq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zstrm),
            fst ds = Some b /\ L = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dl_ioA L0 P Q /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dblk_atA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L0 /\ dl_S L0 = S
            /\ WS = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS (snd ds) /\ HS = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS (snd ds) /\ LB = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB (snd ds)
            /\ d = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) zq
            /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.zrelA sa zq /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w sa (snd ds) /\ fl' = fl /\ Z.of_nat (length rest0) = room).
  eapply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtGlueJPB.glueJ_retP step nexit silent MR RT env (frameAX (St := St)) _ _ vmgrow_stable MR_P MR_mat).
  - intros s. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflJKB.act_dcall.
  - exact (src3 XK).
  - (* BPRE *)
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ.
    intros ENV GL PRE LOS SPA FRM0.
    destruct GL as ((GLX & KC1 & RM1) & CE1).
    destruct PRE as (-> & -> & DSR & PUB & BYT & BYTF & CLPF & PQ1 & PQ2 & WR & (S0 & PSsep) & RIN & RRM & RFL & P0 & P64
                     & Q0 & Q64 & RM0 & (CLI & S8) & HOME & ACCS & ACCP & ACCQ & TIN64 & WPQ).
    destruct ds as [ob t].
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsrA_elim OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr ob t m S DSR) as (b & L & sa & zq & -> & HB & ES & DRQ & ZR & DM0).
    subst S.
    pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                       & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.held_frames_AXk RT rt_flag5 ART_fr_held Σ c s m (dl_S L) 112 ART0 HOME) as FR1.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.strm_ok_AXk RT rt_flag5 ART_fr_held Σ c s m (dl_S L) ART0 HOME S8 ACCS) as SOK.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.dm0w_inv sa t DM0) as DINV.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.adler_dm0w sa t DM0) as ADR.
    assert (ETI : zc_dtin z (Some b, t) = cs_total_in (ds_strm sa)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtin_dm0w sa t DM0).
    assert (ETO : zc_dtout z (Some b, t) = cs_total_out (ds_strm sa)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtout_dm0w sa t DM0).
    assert (CH : map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))
                 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))
      by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA_chunks OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L t HB).
    assert (LV : forall ch, In ch (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))
                   -> In ch (rt_live RT Σ)).
    { intros ch Hch. apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. right. rewrite CH. exact Hch. }
    set (L' := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dl_ioA L P Q).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.denvAG_ofGLX OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT AF rt_slot5 rt_cstatic rt_flag5 rt_allowB Σ c s m _ sp tp lo L'
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) GLX CE1 SPA FR1 LV SOK) as DENV.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.wr_at_u8arrA m Q room ltac:(clear - RRM; lia) WR) as (rest0 & LR0 & UARR).
    set (tin := cs_total_in (ds_strm sa)) in *. set (tout := cs_total_out (ds_strm sa)) in *.
    assert (PUB' : rw_cells rtb_psegs m (dl_S L) (zpub P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din) tin Q room tout p1 p2)).
    { rewrite <- ETI, <- ETO. exact PUB. }
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.DREPAGs_callA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR m L sa
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq) P Q din room tin tout p1 p2
                  (conj (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dzq_zNA _ rtb_psegs m L zq (proj1 DRQ)) (proj2 DRQ)) PUB') as DREP0.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.din_callA m L P Q din BYT) as DIN0.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dout_callA m L P Q rest0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)) UARR) as DOUT0.
    set (dM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room tin tout zq) in *.
    assert (TPE : tp = Z_to_bv 64 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.TP_A) by (rewrite ETP; reflexivity).
    exists ra, sp, gp, tp, t0, t1, t2, s0, s1, (Z_to_bv 64 (dl_S L)), (Z_to_bv 64 fl), a2, a3, a4, a5, a6, a7, s2, s3,
      s4, s5, s6, s7, s8, s9, s10, s11, t3, t4, t5, t6, F, fc, m, lo, L', (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t), (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t), (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t), dM, fl,
      rest0.
    split; [reflexivity|]. split.
    { exists b, L, sa, zq. split; [reflexivity|]. split; [reflexivity|]. split; [exact HB|]. split; [reflexivity|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact ZR|].
      split; [exact DM0|]. split; [reflexivity| exact LR0]. }
    split; [clear - SP0LO; unfold STACK_WIN_X, STACK_WIN in *; lia|]. split; [exact LOSP|].
    intros PMc HV HM.
    refine (DONOR Σ PMc ra sp gp tp t0 t1 t2 s0 s1 _ _ a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F
              (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.mkFc fc FRM0) m L' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) dM fl din
              rest0 lo HV HM eq_refl eq_refl TPE DREP0 DIN0 DOUT0 DENV _ _ _ _ _ _ _ _ _ _ _ _ _).
    all: pose proof (proj1 (proj1 DINV)) as (DW & DXx).
    all: destruct (proj2 DRQ) as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (SZw & SZh & SZl)].
    all: assert (HIL : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din < 2 ^ 31) by (clear - RIN; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *; lia).
    all: assert (WF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.dcall_wf (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)))
           by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_callA sa t zq din room DM0 ZR BYTF HIL RM0).
    + (* G1: the stack budget *) pose proof ZSTK as ZS. clear - ZS LOS. lia.
    + (* G3: the blocks below lo *) exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.dlay_belowAG_ofA RT AF Σ m L' _ _ _ sp lo DENV LOSP).
    + (* G4: input / output separation *)
      assert (INRo : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, kq) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2))).
      { apply in_map_iff. exists (pq, kq). split; [reflexivity|]. apply in_or_app. right. left. reflexivity. }
      assert (INR : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, kq) (rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. exact INRo. }
      pose proof (af_live_range RT AF Σ m _ _ ART0 INR) as (R0 & RL & RG).
      assert (NDp : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2)
                                ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))).
      { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_lA _ _ ND) as N1. rewrite map_app, CH in N1. exact N1. }
      assert (RB : forall y, In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t)) ->
                     fst y + snd y <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq <= fst y).
      { intros y Hy. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ _ _ NDp INRo Hy) as NE.
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.live_apartA RT AF Σ m y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, kq) ART0 (LV y Hy) INR (fun E => NE (eq_sym E))) as AP.
        cbn [fst snd] in AP. exact AP. }
      pose proof (RB _ ltac:(left; reflexivity)) as Rb. pose proof (RB _ ltac:(right; left; reflexivity)) as Rh.
      pose proof (RB _ ltac:(do 2 right; left; reflexivity)) as Rp. pose proof (RB _ ltac:(do 3 right; left; reflexivity)) as Rw.
      pose proof (RB _ ltac:(do 4 right; left; reflexivity)) as Rs. cbn [fst snd] in Rb, Rh, Rp, Rw, Rs.
      pose proof SOK as (S8' & (f & k & INf & F1 & F2) & _).
      pose proof (af_frames_range RT AF Σ m f k ART0 INf) as (FR0 & FRL & _ & FRA).
      pose proof (FRA _ _ INR) as RF.
      pose proof (af_sp0_range RT AF Σ m ART0) as SP0R.
      assert (ASH : RtEnvB5.apart_shA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq)).
      { rewrite Forall_forall in APO. apply APO. unfold fp_of. rewrite map_app. apply in_or_app. left.
        apply in_map_iff. exists (pq, kq). split; [reflexivity|]. apply in_or_app. right. left. reflexivity. }
      unfold RtEnvB5.apart_shA in ASH. cbn [fst snd] in ASH. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.ZI.ZS_SIZEOF in F2.
      assert (LR0' : Z.of_nat (length rest0) = room) by exact LR0.
      assert (FZ : f + fs_size k <= rt_sp0 RT Σ - STACK_WIN) by exact FRL.
      assert (SPW : rt_sp0 RT Σ - STACK_WIN <= lo) by (clear - SP0LO; unfold STACK_WIN_X, STACK_WIN in *; lia).
      assert (S2 : dl_S L + 112 <= 0x800000000000).
      { clear - F1 F2 FZ SP0R. unfold STACK_WIN, USTACK_TOP in *. lia. }
      assert (RL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq <= lo) by (clear - RL SPW; lia).
      assert (RG' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq + kq <= 0x10000 \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.di_top
                      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq).
      { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR.
        cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.di_top].
        unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_dimgA.ZA_SEGTOP, SEGTOP_A in *. exact RG. }
      apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dio_ofA _ L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) P (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din) Q (Z.of_nat (length rest0)) lo
               (bv_unsigned sp) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq f (fs_size k) R0 RL' RG' PQ1
               ltac:(rewrite LR0'; exact PQ2) ltac:(apply Nat2Z.is_nonneg) Rb Rh Rp Rw Rs F1 F2 RF ASH ltac:(clear - S0; lia) S2
               ltac:(unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength; apply Nat2Z.is_nonneg)).
      intros NP.
      destruct CLPF as [(_ & [(pc & kc & Hpk & Hp1 & Hp2) | (N0 & I1)] & PSTK)
                       | (qo & ko & Hqo & Hq1 & Hq2)].
      * assert (INC : In (pc, kc) (rt_live RT Σ)) by (apply INCL; apply in_or_app; right; exact Hpk).
        pose proof (af_live_range RT AF Σ m _ _ ART0 INC) as (C0 & CL & _).
        assert (NEC : forall y, In y (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))) ->
                        fst y + snd y <= pc \/ pc + kc <= fst y).
        { intros y Hy. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ _ _ ND Hy Hpk) as NE.
          assert (Hy' : In y (rt_live RT Σ)) by (apply INCL; apply in_or_app; left; exact Hy).
          exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.live_apartA RT AF Σ m y (pc, kc) ART0 Hy' INC NE). }
        assert (CB : forall y, In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t)) ->
                       fst y + snd y <= pc \/ pc + kc <= fst y).
        { intros y Hy. apply NEC. rewrite map_app. apply in_or_app. right. rewrite CH. exact Hy. }
        pose proof (NEC _ ltac:(rewrite map_app; apply in_or_app; left; exact INRo)) as CRo. cbn [fst snd] in CRo.
        pose proof (CB _ ltac:(left; reflexivity)) as Cb. pose proof (CB _ ltac:(right; left; reflexivity)) as Chh.
        pose proof (CB _ ltac:(do 2 right; left; reflexivity)) as Cp. pose proof (CB _ ltac:(do 3 right; left; reflexivity)) as Cw.
        pose proof (CB _ ltac:(do 4 right; left; reflexivity)) as Cs. cbn [fst snd] in Cb, Chh, Cp, Cw, Cs.
        pose proof (FRA _ _ INC) as CF.
        assert (CL' : pc + kc <= lo) by (clear - CL SPW; lia).
        assert (C47 : pc + kc <= 2 ^ 47) by (clear - CL SP0R; unfold STACK_WIN, USTACK_TOP in *; lia).
        exists pc, kc. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *.
        split; [exact C0|]. split; [exact CL'|]. split; [exact Hp1|]. split; [exact Hp2|]. split; [exact C47|].
        split; [clear - CRo; lia|]. split; [exact Cb|]. split; [exact Chh|]. split; [exact Cp|]. split; [exact Cw|].
        split; [exact Cs| exact CF].
      * exfalso. clear - N0 NP. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *. lia.
      * (* the file spec's second case: the input in an owned block of O1 ++ O2 *)
        assert (HQo : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo, ko) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2))).
        { apply in_map_iff. exists (qo, ko). split; [reflexivity|]. apply in_app_or in Hqo. apply in_or_app.
          destruct Hqo as [H|H]; [left; exact H| right; right; exact H]. }
        assert (INC : In (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo, ko) (rt_live RT Σ)).
        { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. exact HQo. }
        pose proof (af_live_range RT AF Σ m _ _ ART0 INC) as (C0 & CL & _).
        assert (NEo : (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo, ko) <> (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq, kq)).
        { assert (NDl : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O1 ++ oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (pq, kq) :: map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O2)).
          { rewrite <- (map_cons (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (pq, kq) O2), <- map_app. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_lA _ _ NDp). }
          assert (HIn : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (qo, ko)) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O1 ++ map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O2)).
          { rewrite <- map_app. apply in_map. exact Hqo. }
          exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.nodup_mid_neqA _ _ _ _ NDl HIn). }
        pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.live_apartA RT AF Σ m _ _ ART0 INC INR NEo) as CRo. cbn [fst snd] in CRo.
        assert (CB : forall y, In y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t)) ->
                       fst y + snd y <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo \/ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo + ko <= fst y).
        { intros y Hy. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ _ _ NDp HQo Hy) as NE.
          pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.live_apartA RT AF Σ m y (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo, ko) ART0 (LV y Hy) INC (fun E => NE (eq_sym E))) as AP.
          cbn [fst snd] in AP. exact AP. }
        pose proof (CB _ ltac:(left; reflexivity)) as Cb. pose proof (CB _ ltac:(right; left; reflexivity)) as Chh.
        pose proof (CB _ ltac:(do 2 right; left; reflexivity)) as Cp. pose proof (CB _ ltac:(do 3 right; left; reflexivity)) as Cw.
        pose proof (CB _ ltac:(do 4 right; left; reflexivity)) as Cs. cbn [fst snd] in Cb, Chh, Cp, Cw, Cs.
        pose proof (FRA _ _ INC) as CF.
        assert (CL' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo + ko <= lo) by (clear - CL SP0LO; unfold STACK_WIN_X, STACK_WIN in *; lia).
        assert (C47 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo + ko <= 2 ^ 47) by (clear - CL SP0R; unfold STACK_WIN, USTACK_TOP in *; lia).
        exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo), ko.
        split; [exact C0|]. split; [exact CL'|]. split; [exact Hq1|].
        split; [clear - Hq2; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *; lia|]. split; [exact C47|].
        split; [clear - CRo; lia|]. split; [exact Cb|]. split; [exact Chh|]. split; [exact Cp|]. split; [exact Cw|].
        split; [exact Cs| exact CF].
    + (* G5: the input placement *)
      destruct CLPF as [(_ & [(pc & kc & Hpk & Hp1 & Hp2) | (N0 & I1)] & PSTK)
                       | (qo & ko & Hqo & Hq1 & Hq2)].
      * right. left. exists pc, kc. split; [apply INCL; apply in_or_app; right; exact Hpk|].
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.dl_NI L') with P. clear - Hp1 Hp2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *. lia.
      * left. destruct din as [|x din']; [reflexivity|]. exfalso. unfold rlen in N0. cbn [length] in N0. clear - N0. lia.
      * (* the file spec's second case: the input in an owned block of O1 ++ O2 *)
        right. left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr qo), ko. split.
        { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. apply in_map_iff. exists (qo, ko).
          split; [reflexivity|]. apply in_app_or in Hqo. apply in_or_app.
          destruct Hqo as [H|H]; [left; exact H| right; right; exact H]. }
        change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.dl_NI L') with P. clear - Hq1 Hq2. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *. lia.
    + (* G6: the output in the room's chunk *)
      right. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq), kq. split.
      * apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left.
        apply in_map_iff. exists (pq, kq). split; [reflexivity|]. apply in_or_app. right. left. reflexivity.
      * change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.dl_NO L') with Q. clear - PQ1 PQ2 LR0. lia.
    + (* G7 *) clear - RFL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK. lia.
    + (* G8: sym_end *)
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_end dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_end sa).
      rewrite (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.df_symend sa DW), SZl. reflexivity.
    + (* G9 *) exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflateRel.df_look sa DW).
    + (* G10 *)
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeI1.dx_sn sa DXx) as SN.
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeI1.dx_nsym sa DXx) as NS.
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_next dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_sym_next sa). clear - SN NS. lia.
    + (* G11 *)
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefDeflSafeI1.dx_ma sa DXx) as MA.
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_match_available dM) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_match_available sa). clear - MA. lia.
    + (* G12: the path *)
      assert (HAO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)) < 2 ^ 31) by (cbn; clear - RM0; lia).
      pose proof (DPATHG sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room tin tout (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq)) fl DINV WF ltac:(clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK; lia) HIL HAO)
        as PA.
      rewrite SZw, SZh, SZl in PA. exact PA.
    + (* G13 *)
      cbn [dM OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.set_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input].
      clear - RIN. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength in *. lia.
    + (* G14: the output fits the room *)
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA_RA sa zq din room fl ZR ADR (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.bytes_mod_idA din BYTF)) as (_ & E1 & _).
      pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.dinvq6G_core sa
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl DINV
                    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_dcall sa t din room DM0 BYTF HIL RM0) ltac:(clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK; lia)) as CORE.
      cbv zeta in CORE. destruct CORE as (_ & _ & _ & OUT1 & AO1 & _).
      change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_avail_out (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room)) with room in OUT1.
      cbv delta [dM tin tout]. rewrite E1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflAdlerB.setA.
      cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.ds_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.set_strm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cset_adler].
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DCallRT.dc_res, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.call_strm.
      apply Nat2Z.inj_le. clear - OUT1 AO1 LR0. lia.
  - (* BPOST *)
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo Σ Σ' ms'.
    intros ENV GL PRE LOS SPA FRM0 POST.
    destruct GL as ((GLX & KC1 & RM1) & CE1).
    destruct PRE as (-> & -> & DSR & PUB & BYT & BYTF & CLPF & PQ1 & PQ2 & WR & (S0 & PSsep) & RIN & RRM & RFL & P0 & P64
                     & Q0 & Q64 & RM0 & (CLI & S8) & HOME & ACCS & ACCP & ACCQ & TIN64 & WPQ).
    destruct POST as (ra' & sp' & gp' & tp' & t0' & t1' & t2' & s0' & s1' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7'
                      & s2' & s3' & s4' & s5' & s6' & s7' & s8' & s9' & s10' & s11' & t3' & t4' & t5' & t6' & F' & fc' & m0
                      & lo0 & L & WS & HS & LB & d & fl' & rest0 & EMS & HX & LO1 & LO2 & (v & m' & RET & AFT & PRES & KD) & ZSm).
    unfold entS in EMS. injection EMS; intros.
    subst ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4'
      t5' t6' F' fc' m0.
    destruct ds as [ob t].
    destruct HX as (b & L0 & sa & zq & Eb & EL & HB & ES & EWS & EHS & ELB & Ed & ZR & DM0 & Efl & LR0).
    cbn [fst snd] in Eb, EWS, EHS, ELB, DM0. subst ob L WS HS LB d fl'. subst S.
    (* the model's call *)
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseFaces.dm0w_inv sa t DM0) as DINV.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.adler_dm0w sa t DM0) as ADR.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.bytes_mod_idA din BYTF) as EINP.
    assert (HIL : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength din < 2 ^ 31) by (clear - RIN; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *; lia).
    assert (TINt : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Deflate.zs_totalin
                     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Deflate.d_strm t)
                   + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.zlen din < 2 ^ 64).
    { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtin_dm0w sa t DM0) as E. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebaseStmt.dm0w_totalin sa t DM0) as E2.
      change (zc_dtin z (Some b, t)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin t) in TIN64.
      rewrite E in TIN64. rewrite E2. clear - TIN64. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.zlen, rlen in *.
      exact TIN64. }
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebase64.dm0w_call64 sa t din room fl DM0 BYTF HIL RM0 TINt
                (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.m2f_ofG fl RFL)) as (t1q & ERT & DM01).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DRebase64.dm0w_call_tot64 sa t din room fl _ _ _ _ DM0 BYTF HIL RM0 TINt
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.m2f_ofG fl RFL) ERT) as (TT1 & TO1).
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA_RA sa zq din room fl ZR ADR EINP) as (Erc & E1 & E3).
    assert (FLB : 0 <= fl <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK) by (clear - RFL; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.Z_BLOCK; lia).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.dinvq6G_core sa
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl DINV
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_dcall sa t din room DM0 BYTF HIL RM0) FLB) as CORE.
    cbv zeta in CORE. destruct CORE as (DINV1 & NI1 & AI1 & OUT1 & AO1 & RC1).
    (* the post's runtime pieces *)
    destruct AFT as (ART' & MI' & WM & STKd).
    destruct ZSm as (ELV & EFR & ESP & EVS & CR' & ZAtr).
    destruct RET as (u0 & u1 & u2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & u3 & u4 & u5 & u6 & F2 & fc2 & EMS'). subst ms'.
    destruct KD as (EV & DREP' & DOUT').
    pose proof GLX as (ART0 & MI0 & STK0 & LOSP & SEGLO & SP0LO & LOCE & CEU & BU & INCL & INCLF & SHC & SHD & SHT & LO8
                       & APO & APL & LIVLO & FFR & FFLO & FFSH & SLOT & SPB & ND & ELO & FFCLS & STAT & ETP & EFL & ALB & LIBm & SPB0).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.held_frames_AXk RT rt_flag5 ART_fr_held Σ c s m (dl_S L0) 112 ART0 HOME) as FR1.
    pose proof HOME as (FF & (EFF & _) & _ & HS1 & HS2). subst FF.
    (* the model's states: the call's result dR = (sF, rcF); the machine's end state x1 differs from sF in adler only *)
    set (dR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DCallRT.dc_res sa din room fl) in *.
    set (sF := fst dR) in *. set (rcF := snd dR) in *.
    set (x1 := fst (dcore (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) zq) fl)) in *.
    assert (DI1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Dinv6G.dinvq6G sF) by exact DINV1.
    assert (NI1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room)))
      by exact NI1.
    assert (AI1' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in (ds_strm sF)
                   = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room))) by exact AI1.
    assert (OUT1' : Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev (ds_strm sF))) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_out (ds_strm sF) = room) by exact OUT1.
    assert (AO1' : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_out (ds_strm sF)) by exact AO1.
    assert (RC1' : - 2 ^ 31 <= rcF < 2 ^ 31) by exact RC1.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength in NI1', AI1'. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input] in NI1', AI1'. rewrite length_map in NI1', AI1'.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.deflate_core_dinv6G sa (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzW.DInstance.dcall (ds_strm sa) din room) fl (proj1 DINV)
                  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dcall_wf_dcall sa t din room DM0 BYTF HIL RM0) FLB) as (_ & _ & DP).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateSafe.dpost_ok in DP. cbv zeta in DP. destruct DP as (_ & _ & _ & _ & _ & _ & _ & FBo & _).
    assert (FB : Forall (fun x => 0 <= x < 256) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF))) by exact FBo.
    clear FBo.
    assert (LOUT : length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev (ds_strm sF))).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt. apply length_rev. }
    (* the machine's end state at L0, and its fields against sF's *)
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.drep_backA _ m' L0 P Q x1 _ _ _ DREP') as ((p1' & p2' & PUB') & DZQ' & DST').
    pose proof DST' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (R1 & R2 & R3)].
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDcRTG.dm0w_dszW sF t1q DM01) as (Q1 & Q2 & Q3).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.setA_fields (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_adler (ds_strm x1)) sF) as SF. rewrite <- E1 in SF.
    destruct SF as (SFni & SFai & SFti & SFor & SFao & SFto & SFmsg & SFdt & SFst & SFws & SFhs & SFlb).
    assert (EG : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t1q = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t1q = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t1q = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t).
    { clear - Q1 Q2 Q3 R1 R2 R3 SFws SFhs SFlb. split; [lia| split; lia]. }
    destruct EG as (G1 & G2 & G3).
    assert (DST1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepGs.DSTAGs
                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.Zr_dinit_ifaceAR.haR rtb_psegs m' L0 sF
                     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t1q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t1q) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t1q)).
    { rewrite G1, G2, G3. pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.setA_back x1 sF E1) as EB. rewrite EB. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflAdlerB.setA.
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.DSTAGs_set_strmA. exact DST'. }
    assert (ZR1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.zrelA sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.zstrm_of_cs (ds_strm x1))).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.zrelA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.zstrm_of_cs. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zs_msg OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zs_data_type OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zs_adler].
      rewrite SFmsg, SFdt. split; [reflexivity|]. split; [reflexivity|].
      match goal with |- _ \/ ?st = ?g => destruct (Z.eq_dec st g) as [EGZ|NGZ] end; [right; exact EGZ| left].
      rewrite (E3 NGZ). reflexivity. }
    assert (DSR1 : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsrA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (Some b, t1q) m' (dl_S L0)).
    { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsrA_intro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L0 sF (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.zstrm_of_cs (ds_strm x1)) t1q m' HB); [| exact ZR1| exact DM01].
      split; [exact DZQ'| exact DST1]. }
    (* the totals *)
    assert (ETq : zc_dtin z (Some b, t1q) = cs_total_in (ds_strm sF)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtin_dm0w sF t1q DM01).
    assert (EOq : zc_dtout z (Some b, t1q) = cs_total_out (ds_strm sF)) by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.dtout_dm0w sF t1q DM01).
    assert (DTIN : zc_dtin z (Some b, t1q) = (zc_dtin z (Some b, t) + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) mod 2 ^ 64).
    { change (zc_dtin z (Some b, t1q)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin t1q). change (zc_dtin z (Some b, t)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin t).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtin. rewrite TT1. rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    assert (DTOUT : zc_dtout z (Some b, t1q) = (zc_dtout z (Some b, t) + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF))) mod 2 ^ 64).
    { change (zc_dtout z (Some b, t1q)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtout t1q). change (zc_dtout z (Some b, t)) with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtout t).
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.DhRt.rt_dtout. rewrite TO1. unfold rlen, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel.Chunk.zlen.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    assert (PUBp : exists p1x p2x : list byte, rw_cells rtb_psegs m' (dl_S L0)
              (zpub (P + OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) (rlen din - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF)) (zc_dtin z (Some b, t1q))
                    (Q + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF))) (room - rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)))
                    (zc_dtout z (Some b, t1q)) p1x p2x)).
    { exists p1', p2'.
      assert (EAI : rlen din - OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_next_in (ds_strm sF) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in (ds_strm x1))
        by (unfold rlen; clear - AI1' SFai; lia).
      assert (EAO : room - rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_out (ds_strm x1))
        by (unfold rlen; rewrite LOUT; clear - OUT1' SFao; lia).
      assert (ENO : Q + rlen (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)) = Q + Z.of_nat (length (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_out_rev (ds_strm x1))))
        by (unfold rlen; rewrite LOUT, SFor; reflexivity).
      rewrite EAI, EAO, ENO, ETq, EOq, <- SFni, <- SFti, <- SFto. exact PUB'. }
    assert (BO : bytes_at rtb_psegs m' Q (zbytes (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output (ds_strm sF)))).
    { pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.dout_backA m' L0 P Q rest0 (ds_strm x1) DOUT') as U.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.outv, u8arr in U. destruct U as (U & _).
      apply bytes_at_app in U. destruct U as (U & _).
      unfold zbytes, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_output. rewrite <- rev_alt, <- SFor. exact U. }
    assert (CB112 : exists j : list byte, rw_cells rtb_psegs m' (dl_S L0) [CB 112 j]).
    { destruct DREP' as ((q1 & q2 & q3 & qr & ZS) & _).
      destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.rw_cells_CBA m' _ _ ZS) as (j & J). exists j. exact J. }
    assert (WPQ' : wr_at rtb_psegs m' (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq) by exact (wr_at_transport _ _ _ _ _ WPQ WM).
    (* the owned list after the call is the one before: the stream's geometry is the call's *)
    assert (EO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t1q) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)).
    { destruct b as [[[[q0 q1] q2] q3] q4]. rewrite !(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA_some OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr), G1, G2, G3. reflexivity. }
    assert (CH : map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))
                 = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.dchunksAG L0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t))
      by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA_chunks OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr b L0 t HB).
    assert (GEO : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_geo RT Σ L0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) Q (Z.of_nat (length rest0)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                    (rcX_ff c) lo0 (bv_unsigned sp)).
    { split.
      { intros y Hy. apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. right. rewrite CH. exact Hy. }
      split.
      { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. apply in_map_iff. exists (pq, kq).
        split; [reflexivity| apply in_or_app; right; left; reflexivity]. }
      split; [exact PQ1|]. split; [clear - PQ2 LR0; lia|]. split; [exact FR1|].
      split; [exact HS1|]. split; [clear - HS2; unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM2FsB.rta_ff_size in HS2; lia|]. split; [exact LO1| exact LO2]. }
    assert (ILK : incl (rcX_live c) (rt_live RT Σ)).
    { intros x Hx. apply INCL. apply in_or_app. right. exact Hx. }
    assert (NDO : forall x y, In x (rcX_live c) -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.heap6 L0 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gWS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gHS t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.gLB t) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq y ->
                    y <> x).
    { intros x y Hx Hy. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ y x ND); [| exact Hx].
      rewrite map_app. apply in_or_app. destruct Hy as [Hy| ->].
      - right. rewrite CH. exact Hy.
      - left. apply in_map_iff. exists (pq, kq). split; [reflexivity| apply in_or_app; right; left; reflexivity]. }
    (* the libc cells, the env, the frame, the kept blocks *)
    assert (LIB' : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.LIB_A m').
    { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.L_libA.LIB_A_loc m m' LIBm). intros a Ha.
      pose proof (LIB_FP_mid _ Ha) as RL. apply (PRES a).
      - right; left. exact (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_clx.LIB_img _ Ha)).
      - unfold W3. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_out_static RT AF Σ m L0 P Q _ _ _ rest0 lo0 (bv_unsigned sp) (rcX_ff c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                            _ ART0 GEO).
        clear - RL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvB0.RTA_SEGTOP in RL. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.SEGTOP_A. lia. }
    assert (STK' : stk rtb_psegs m' lo (bv_unsigned sp))
      by exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtEnvB0.stk_wmonoA0 m m' lo (bv_unsigned sp) STK0 WM).
    assert (INCL' : incl (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)) ++ rcX_live c)
                      (rt_live RT Σ')) by (rewrite ELV; exact INCL).
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.envAXS_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB GK5 GKSH c s s m m'
                  ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t))
                  ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)) sp tp lo Σ Σ'
                  GLX ART' MI' STK' EFR ESP EVS INCL' ND APO LIB') as ENVS'.
    assert (FRAME : frameAX (St := St) c s s m m' sp [(dl_S L0, dl_S L0 + 112)]).
    { apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtW5AGlueBX.frameAX_w5a OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr RT rt_slot5 rt_cstatic rt_flag5 rt_allowB GKCS GKS GKC c s s m m'
               ((O1 ++ (pq, kq) :: O2) ++ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)) sp tp lo Σ Σ'
               [(dl_S L0, dl_S L0 + 112)] (rcX_live c) GLX ART' MI' EFR ESP EVS FR1).
      - intros x Hx. exact Hx.
      - exact ILK.
      - rewrite ELV. exact ILK.
      - intros a HC Ho. apply (PRES a); [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.aclient_monoA _ _ _ _ _ ILK HC)|].
        unfold W3. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_out_aclient RT AF Σ m L0 P Q _ _ _ rest0 lo0 (bv_unsigned sp) (rcX_ff c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                            (rcX_live c) _ ART0 GEO ILK NDO HC).
        cbn [outside] in Ho. destruct Ho as (Ho & _). clear - Ho. lia.
      - intros a _ _ W. exact (WM a W). }
    assert (KEEP : keeps rtb_psegs (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2)) m m').
    { intros xw Hx. destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.fp_in_A OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (O1 ++ O2) (bv_unsigned xw) Hx) as (q & Hq & Hr).
      assert (Hq1 : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2))).
      { apply in_map. apply in_app_or in Hq. apply in_or_app. destruct Hq as [Hq|Hq]; [left; exact Hq| right; right; exact Hq]. }
      assert (Hl : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (rt_live RT Σ)).
      { apply INCL. apply in_or_app. left. rewrite map_app. apply in_or_app. left. exact Hq1. }
      assert (NDm : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (O1 ++ (pq, kq) :: O2)
                                ++ map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepB.dsownA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gptr (Some b, t)))).
      { rewrite <- map_app. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_lA _ _ ND). }
      split; [| apply WM].
      apply (PRES xw).
      - right; right; left. exists (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (fst q)), (snd q). split; [exact Hl| exact Hr].
      - unfold W3. apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.w3_out_live RT AF Σ m L0 P Q _ _ _ rest0 lo0 (bv_unsigned sp) (rcX_ff c) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr pq) kq
                            (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) _ ART0 GEO Hl Hr).
        intros y Hy E. destruct Hy as [Hy| Ey].
        + rewrite <- CH in Hy. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_neqA _ _ _ _ NDm Hq1 Hy (eq_sym E)).
        + subst y.
          assert (NDl : List.NoDup (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O1 ++ oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr (pq, kq) :: map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O2)).
          { rewrite <- (map_cons (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) (pq, kq) O2), <- map_app. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB2.nodup_app_lA _ _ NDm). }
          assert (HIn : In (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr q) (map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O1 ++ map (oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.gaddr) O2)).
          { rewrite <- map_app. apply in_map. exact Hq. }
          exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitPB.nodup_mid_neqA _ _ _ _ NDl HIn (eq_sym E)). }
    (* the cost *)
    pose proof (Z.le_refl 0) as CDX1.
    assert (AIc : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA din room (cs_total_in (ds_strm sa))
                                                         (cs_total_out (ds_strm sa)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.zNA zq))) < 2 ^ 31).
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitB.callA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cstrm_of_call. cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_avail_in OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zc_input]. clear - RIN. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.zlength, rlen in *. lia. }
    assert (W0 : 0 <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_ifaceA.za_W x1).
    { rewrite E1. change (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_ifaceA.za_W (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflAdlerB.setA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateState.cs_adler (ds_strm x1)) sF))
        with (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.G.Zg_defl_ifaceA.za_W sF).
      apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitCB.za_W_nonneg; [exact (proj1 (proj1 DI1))| clear - NI1' AI1'; lia]. }
    (* F4 r5: the free donor spends 0 *)
    assert (WP' : C3 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflKitMB.mcallA sa din room (cs_total_in (ds_strm sa)) (cs_total_out (ds_strm sa)) zq) fl <= 0)
      by exact (Z.le_refl 0).
    (* the goal *)
    unfold GzCallJB.gz_postJ2, gz_post, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtDeflJKB.dcall_aval. cbn [snd].
    rewrite ERT. cbv beta iota zeta. cbn [fst snd ms_mem]. rewrite EO.
    split.
    + do 18 eexists. split; [reflexivity|].
      split; [exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Fcsr0.fc_ok fc2)|].
      split; [exists Σ'; exact ENVS'|].
      split; [exact FRAME|].
      split; [exact KEEP|].
      split; [rewrite EV, Erc; reflexivity|].
      split; [exact RC1'|].
      split; [exact DSR1|].
      split; [exact DTIN|].
      split; [exact DTOUT|].
      split; [exact PUBp|].
      split; [exact BO|].
      split; [exact FB|].
      split; [unfold rlen; clear - NI1'; lia|].
      split; [unfold rlen; rewrite LOUT; clear - OUT1' AO1'; lia|].
      split; [exact CB112|]. split; [exact WPQ'|].
      (* F4 r5: deflate spends 0, so the charge and the state potential are both 0 *)
      exact (Z.le_refl 0).
    + split; [split; [exact ENVS'| split]|].
      * (* the credit, by an explicit chain: kcr - 0 <= credit - C3 <= credit' (C3 = 0, F4 r5) *)
        exact (Z.le_trans _ _ _ (Z.sub_le_mono _ _ _ _ KC1 (Z.le_trans _ _ _ WP' CDX1)) CR').
      * rewrite ELV. exact RM1.
      * rewrite <- CE1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.rt_ceil. rewrite EVS. reflexivity.
  - (* SRCT: the donor's ARTM transfer, the last conjunct of its post's za_same *)
    intros Σ0 ms0 Σ1 ms1 _ HP mo HM0. unfold POSTMS3 in HP. decompose [ex and] HP.
    match goal with H : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.za_same _ _ _ _ |- _ => destruct H as (_ & _ & _ & _ & _ & TR) end.
    exact (TR mo HM0).
Qed.
End DeflAXJK.
