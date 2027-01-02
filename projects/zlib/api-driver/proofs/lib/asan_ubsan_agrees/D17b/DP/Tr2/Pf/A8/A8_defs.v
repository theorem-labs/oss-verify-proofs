(*                       arm 8's own shared pieces for its stages: implMD_bind_cps (r2 P_A00 proof l.150), the bands
   (11-15 P_dhdrO_site.v l.67 a8_bands at the r2 frame; P_dhdrO_r.v l.127-155 a8_bands_keepVO / _hsetO / _pscratchO), and the
   STATEMENTS of the stages R (11-15 P_dhdrO_r.v l.266, dhdr_ways) and F (11-15 P_dhdrO_f.v l.324, dhdr_body) at the r2
   frame and registers: s3 = op, s4 = the stream, s5 = 1, s6 = cfg, s7 = &V.h[16], s8 = rewound, s9 = basis, s10 = cfg_len,
   s11 = 2 (11-15: s5 = the stream, s4 = rewound, s6 = statics, s7 = SPF+1112, s8 = 1). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_head A8_model.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** (r2 P_A00 proof l.150) the bind in continuation-passing form *)
Lemma implMD_bind_cps : forall {A B} (mm : MD PState bptr DslZlib.zt DslZlib.zobj A) (f : A -> MD PState bptr DslZlib.zt DslZlib.zobj B) (d : DS) st Q ms,
  implM psegs (mm d) st (fun r st' ms' => implM psegs (f (fst r) (snd r)) st' Q ms') ms -> implM psegs (bindD mm f d) st Q ms.
Proof. intros A B mm f d st Q ms H. eapply implMD_bind; [exact H|]. intros a d' s' ms' H1. exact H1. Qed.

(** the arm's five scratch cells: the outgoing band [SPF, +80), the op spill word [SPF+264, +272), the hn word at SPF+280,
    the rest of the line band [SPF+288, +520), the locals [SPF+1168, +1224) *)
Definition a8_bands (F : actxP) (m : mem) (hnv : Z) : Prop :=
  (exists scr : list byte, rw_cells psegs m (ac_sp F) [CB 80 scr])
  /\ (exists h0 : list byte, rw_cells psegs m (ac_sp F + 264) [CB 8 h0])
  /\ rw_cells psegs m (ac_sp F + 280) [C8 (Z_to_bv 64 hnv)]
  /\ (exists h2 : list byte, rw_cells psegs m (ac_sp F + 288) [CB 232 h2])
  /\ (exists loc : list byte, rw_cells psegs m (ac_sp F + 1168) [CB 56 loc]).

Lemma a8_line_band : forall m A w h2, rw_cells psegs m A [C8 w] -> rw_cells psegs m (A + 8) [CB 232 h2] ->
  exists hl, rw_cells psegs m A [CB 240 hl].
Proof.
  intros m A w h2 H1 H2.
  assert (L2 : length h2 = 232%nat) by (destruct H2 as [[W _] _]; cbn in W; destruct W as [W _]; exact W).
  assert (R : rw_cells psegs m A ([C8 w] ++ [CB 232 h2])).
  { apply (proj2 (rw_cells_app psegs m A [C8 w] [CB 232 h2])). split; [exact H1|].
    cbn [cells_size csize]. replace (A + Z.of_nat 8) with (A + 8) by lia. exact H2. }
  exists (le8 w ++ h2).
  eapply rw_cells_recast; [exact R| | |].
  - cbn. repeat split; try exact I; rewrite ?length_app, ?L2; reflexivity.
  - cbn [cells_bytes cbytes app]. rewrite !app_nil_r. reflexivity.
  - reflexivity.
Qed.

Lemma a8_bands_pscratchO : forall F m hnv, a8_bands F m hnv -> pscratch F m.
Proof.
  intros F m hnv ((scr & S0) & (h0 & S1) & HN & (h2 & S2) & (loc & S3)).
  unfold pscratch, P_HN_OFF, P_S_OFF, P_LOCALS_OFF. split; [exists scr; exact S0|]. split; [exists h0; exact S1|].
  split; [| exists loc; exact S3].
  replace (ac_sp F + 288) with (ac_sp F + 280 + 8) in S2 by lia.
  exact (a8_line_band m (ac_sp F + 280) _ h2 HN S2).
Qed.

Section Bands.
Context {rc : runConstT}.
(** (11-15 P_dhdrO_r.v l.127) across a step that keeps everything outside V's window (a library call's re-file) *)
Lemma a8_bands_keepVO : forall F m m' hnv, pactx_ok F -> a8_bands F m hnv -> presP F (winVP F) m m' -> a8_bands F m' hnv.
Proof.
  intros F m m' hnv AOK ((scr & B0) & (h0 & B1) & B2 & (h2 & B3) & (loc & B4)) PR.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
  assert (K : forall A cs, rw_cells psegs m A cs -> ac_sp F <= A -> A + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF ->
              rw_cells psegs m' A cs).
  { intros A cs H HA HB. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact H| exact PR| exact HA| unfold P_V_OFF in HB; lia|].
    intros a Ha X. unfold winVP, P_V_OFF in X, HB. lia. }
  split; [exists scr; apply K; [exact B0| lia| cbn; unfold P_V_OFF; lia]|].
  split; [exists h0; apply K; [exact B1| lia| cbn; unfold P_V_OFF; lia]|].
  split; [apply K; [exact B2| lia| cbn; unfold P_V_OFF; lia]|].
  split; [exists h2; apply K; [exact B3| lia| cbn; unfold P_V_OFF; lia]|].
  exists loc. eapply (rw_cells_presP_keepO F (winVP F) m m'); [exact B4| exact PR| lia| cbn; lia|].
  intros a Ha X. unfold winVP, P_V_OFF in X. cbn in Ha. lia.
Qed.

(** (11-15 P_dhdrO_r.v l.136) across the K_DEF scan's stores (V's handle table) *)
Lemma a8_bands_hsetO : forall F m m' hnv, pactx_ok F -> a8_bands F m hnv ->
  munch [(ac_sp F + 520 + 192, ac_sp F + 520 + 576)] m m' -> wmono psegs m m' -> a8_bands F m' hnv.
Proof.
  intros F m m' hnv AOK ((scr & B0) & (h0 & B1) & B2 & (h2 & B3) & (loc & B4)) MU WM.
  pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
  split; [exists scr; eapply rw_cells_transport; [exact B0| exact MU| exact WM| cbn; lia]|].
  split; [exists h0; eapply rw_cells_transport; [exact B1| exact MU| exact WM| cbn; lia]|].
  split; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| cbn; lia]|].
  split; [exists h2; eapply rw_cells_transport; [exact B3| exact MU| exact WM| cbn; lia]|].
  exists loc. eapply rw_cells_transport; [exact B4| exact MU| exact WM| cbn; lia].
Qed.
End Bands.

Section Stmts.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** STAGE R (11-15 P_dhdrO_r.v l.266-288, dhdr_ways): from the return of want_def with a live K_DEF slot to the arm's post *)
  Definition dhdr_ways_stmt : Prop :=
    forall (F : actxP) (d dM : DS) (m mM : mem) (st : PState) (cM : vmc)
      (slot : N) (z : zstrm) (ds : deflate_state) (hnv pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x20 x24 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dM st mM cM -> dinv dM -> mf 6 d dM -> d_nbits dM = 0 ->
    (slot < 16)%N ->
    nthN slot (d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} -> nthN slot (pws cM) 0 = pv ->
    0 <= hnv < 2^64 -> 0 < pv < 2^64 ->
    a8_bands F mM hnv -> presP F (winArmP F) m mM -> frm0 fc ->
    implM psegs ((pre <- a8_preMO slot hnv z ds ;;
                  match pre with
                  | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret DSL_SKIP
                  | Some (ds1, z1, hn1, rewound) => a8_bodyMO slot hnv ds1 z1 hn1 rewound
                  end) dM) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
               (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               x20 (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) x24
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_RET_WD) fc None mM (seg_rom psegs)).

  (** STAGE F (11-15 P_dhdrO_f.v l.324-344, dhdr_body): from the header's grant (+0x3278) to the arm's post *)
  Definition dhdr_body_stmt : Prop :=
    forall (F : actxP) (d dM : DS) (m mM : mem) (st : PState) (cM : vmc)
      (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    MemInvPc librep hp F dM st mM cM -> dinv dM -> mf 6 d dM -> d_nbits dM = 0 ->
    (slot < 16)%N ->
    nthN slot (d_h dM) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |} -> nthN slot (pws cM) 0 = pv ->
    Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15 -> -2^31 <= rw < 2^31 ->
    a8_bands F mM hn -> presP F (winArmP F) m mM -> frm0 fc ->
    implM psegs (a8_bodyMO slot hn ds1 z1 hn1 rw dM) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 x8 x9
               x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) (Z_to_bv 64 2) x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_GRANT) fc None mM (seg_rom psegs)).
End Stmts.
