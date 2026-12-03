(*                     (api r2          PLAIN, lps         ): ARM 18 (OP_INF_HEADER) on r2, THE FOUR INLINED-ZALLOC SITES: the
   machine pieces of A18_grant / A18_opt stitched around the callee-level zalloc sites,                 11-15 text
   D17b/DP/Sp/P_infhdrO_zs.v (               r2) with the r2 offsets, frame and registers.
   r2 changes against 11-15:
   - over the FREE librep / hp (        R1,    , R7): the 11-15 pending relation LIBpend (built on the concrete librepP) is
              's shared LibRepPin_r2.librepPin librep LA0 b (    's word       ;      no second pin definition); its frame law
     is LibRepPin_r2.pin_frame at the Section hypothesis LR_FRAME (arm_machP.lr_frame's shape), its arena law pin_arena;
   - the 11-15 callee-level lemmas P_zinlO.zinl_mallocO / zinl_grantO are the published r2 sites zinl_mallocO_r2 /
     zinl_grantO_r2 (         , R3), Section hypotheses; zinl_grantO_r2 is taken at every representation R (it is generic over
     librep in 11-15: lead's ruling "forall R, <site>_stmt R hp",          's message       );
   - zinl_refusedO (11-15 P_zinlO.v l.157, a pure model lemma) is proved here under its name (   );
   - the extra buffer's grant runs at the entry memory (no spill), the name buffer's after the two spills at SPF+64 (s6, a3;
     11-15: SPF+88, s6 only), the comment buffer's after the op spill at SPF+264 (11-15: no spill there): each spill re-frames
     the opened invariant (Tr2/Sp/PA_fr_lib.minvc_reframe) at the spill's memory, as the 11-15 name buffer's did;
   - every NO-STREAM / CAP way out ends at target_run+0x3acc (P_ACCT; 11-15 target_run+0x3c84).
   Built against                         (read only). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MState Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 LibRepPin_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Seg Require Import P_A18_head P_A18_grant P_A18_opt.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma zbv_add_comm16 : forall n, Z_to_bv 64 (n + 16) = Z_to_bv 64 (16 + n).
Proof. intros n. f_equal. lia. Qed.

Section ZsArm18.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (**      the frame law of the free librep (arm_machP.lr_frame's shape); 11-15: the four srep / trep frame laws l.84-90 *)
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> librep m' d ps LA LBL.
  (** 11-15 l.93: the heap's contract *)
  Hypothesis MALLOC : rmalloc_stmt.
  (** R3 sites (11-15: the proved lemmas P_zinlO.zinl_mallocO / zinl_grantO) *)
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  Hypothesis zinl_grantO_r2 : forall R : mem -> DS -> list Z -> list block -> list block -> Prop, zinl_grantO_r2_stmt R hp.

  #[local] Abbreviation PIN := (librepPin librep).

  (** P_zinlO.v l.157 (11-15), proved here by      the cap refuses, the model returns false *)
  Lemma zinl_refusedO :
    forall (d : DS) (st : PState) (n : Z) (Q : bool * DS -> PState -> machine_state -> Prop) (ms : machine_state),
      0 <= n <= 65536 -> 0 <= d_live d -> 4194304 < d_live d + (16 + n) ->
      evt psegs (Q (false, d) st) ms ->
      implM psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st Q ms.
  Proof.
    intros d st n Q ms NR LV0 BIG K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply implM_getD. cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    - apply implMD_ret. exact K.
    - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia.
  Qed.

  (* ===================================================================== *)
  (** ** THE HEADER: dsl_zalloc(80) from want_inf's return (a0 = the stream pv, not NULL), target_run+0xddc          *)
  (* ===================================================================== *)
  Definition zih_post (LA0 : list block) (d0 : DS) (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem)
      (pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      match r with
      | (false, d') => d' = d /\ st' = st /\
          exists y10 y11 y12 : word,
            ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz pv) x9 y10 y11 y12 x13 x14 x15 x16 x17
                          x18 x19 x20 x21 x22 x23 x24 x25 x26 (wz 2) x28 x29 x30 x31) FR (wz P_ACCT) fc None m (seg_rom psegs)
      | (true, d') => exists (p : bptr) (A : Z) (m' : mem) (errv' : word) (t0 t1 t2 a1 a4 a5 a6 a7 t3 t4 t5 t6 : word),
          d' = zgrant d p (16 + 80)
          /\ zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m (ac_sp F) 80 st' m' errv' p A
          /\ ms' = MS (mkR (wz P_IH_RET_MS0) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 (wz pv) (wz A) (wz (mv_live c + 96)) a1
                           (wz (mv_frame_end c)) (wz (mv_pc c)) a4 a5 a6 a7 (wz 96) x19 x20 x21 x22 x23 x24 x25 x26 (wz 2) t3 t4 t5 t6)
                      FR (wz P_IH_RD0) fc None m' (seg_rom psegs)
      end.

  Definition zih_site_stmt : Prop :=
    forall (LA0 : list block) (d0 : DS) F (d : DS) st m c LA LBL errv (pv : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    PIN LA0 d0 m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) (ac_sp F) -> 0 < pv < 2^64 ->
    implM psegs (DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz SIZEOF_gz_header d) st
      (zih_post LA0 d0 F d st c LA LBL m pv FR fc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x28 x29 x30 x31)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_IH_RET_WI) fc None m (seg_rom psegs)).

  Lemma zih_site : zih_site_stmt.
  Proof.
    unfold zih_site_stmt.
    intros LA0 d0 F d st m c LA LBL errv pv FR fc x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST PVP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & _ & _).
    pose proof (vw_live _ WF) as RLV.
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _).
    pose proof BAND as (af & rp & PC).
    change SIZEOF_gz_header with (Z.to_N 80).
    unfold wz.
    apply implM_prefix'.
    eapply (oih_s1 _ (ac_sp F) pv af rp (ac_k F) c m FR fc); [lia| lia| lia| exact V| exact WFC| exact PC| lia| | |].
    - intros X. exfalso. lia.
    - (* ---- the live cap refuses: the model returns false; the machine is at target_run+0x3acc ---- *)
      intros y10 y11 y12 _ C. apply evt_done.
      eapply (zinl_refusedO d st 80); [lia| lia| lia|].
      apply evt_done. unfold zih_post. split; [reflexivity|]. split; [reflexivity|]. exists y10, y11, y12. reflexivity.
    - (* ---- the cap passes: the call (zinl_mallocO_r2), then memset and the link (oih_s2), then the grant ---- *)
      intros y11 y12 _ C. apply evt_done.
      eapply implM_post_evt.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) 80 d st (ac_lb F ++ LA ++ LBL) m FR fc errv);
          [exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| unfold ZINL_STACK_P, RMALLOC_STACK; lia| exact ERR| exact MEMI| lia| lia| lia]. }
      cbv beta. intros [ok dz] st' ms' PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      unfold wz.
      rewrite (ret_pc_even P_IH_RET_MAL0) by (unfold P_IH_RET_MAL0; cbn; lia).
      assert (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V| left; unfold P_V_OFF; lia]. }
      eapply (oih_s2 _ (ac_sp F) A c junk m2 FR fc); [lia| lia| lia| exact V2| exact WFC| exact MI2| | |].
      + intros _. split; [exact BLK2| lia].
      + intros X. exfalso. lia.
      + intros m' y5 y6 y7 z11 z14 z15 z16 z17 y28 y29 y30 y31 _ V' BLK' MU' WM' MI'. apply evt_done.
        assert (GP : zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m (ac_sp F) 80 st' m' errv2 p A).
        { eapply (zinl_grantO_r2 (PIN LA0 d0) (pin_frame librep LA0 d0 LR_FRAME) (pin_arena librep LA0 d0)
                    F d st st' m m2 m' c LA LBL errv errv2 (ac_sp F) 80 p A);
            first [exact AOK| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact A16| exact MALP
                  | exact MU'| exact WM'| exact MI'| exact BLK'| exact V'| idtac].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia). }
        unfold zih_post.
        exists p, A, m', errv2, y5, y6, y7, z11, z14, z15, z16, z17, y28, y29, y30, y31.
        split; [reflexivity|]. split; [exact GP| reflexivity].
  Qed.

  (* ===================================================================== *)
  (** ** THE EXTRA BUFFER: (if em = 0 then false else dsl_zalloc(em)), em = (l0 + 256 h0) % 257, at target_run+0x2b60  *)
  (* ===================================================================== *)
  Definition zie_post (LA0 : list block) (d0 : DS) (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem)
      (em h0 : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      match r with
      | (false, d') => d' = d /\ st' = st /\
          exists y10 y11 y12 y18 : word,
            ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 y10 y11 y12 (wz 0) (wz (256 * h0)) x15 x16 x17
                          y18 x19 (wz em) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_IH_MOD1) fc None m (seg_rom psegs)
      | (true, d') => exists (p : bptr) (A : Z) (m' : mem) (errv' : word) (t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
          em <> 0 /\ d' = zgrant d p (16 + em)
          /\ zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m (ac_sp F) em st' m' errv' p A
          /\ ms' = MS (mkR (wz P_IH_RET_MS1) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 (wz (A + 16))
                           a4 a5 a6 a7 (wz (em + 16)) x19 (wz em) x19 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                      FR (wz P_IH_MOD1) fc None m' (seg_rom psegs)
      end.

  Definition zie_site_stmt : Prop :=
    forall (LA0 : list block) (d0 : DS) F (d : DS) st m c LA LBL errv (l0 h0 em : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    PIN LA0 d0 m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) (ac_sp F) ->
    0 <= l0 < 256 -> 0 <= h0 < 256 -> em = (l0 + 256 * h0) mod 257 ->
    implM psegs ((if (Z.to_N em =? 0)%N then DslPrimD.ret false else DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N em)) d) st
      (zie_post LA0 d0 F d st c LA LBL m em h0 FR fc x1 x5 x6 x7 x8 x9 x15 x16 x17 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz (mv_live c)) (wz l0) x12 x13 (wz (256 * h0)) x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_IH_MOD0) fc None m (seg_rom psegs)).

  Lemma zie_site : zie_site_stmt.
  Proof.
    unfold zie_site_stmt.
    intros LA0 d0 F d st m c LA LBL errv l0 h0 em FR fc x1 x5 x6 x7 x8 x9 x12 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST L0 H0 EM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & _ & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _).
    pose proof (vw_live _ WF) as RLV. pose proof (wf_live c WFC) as RLC. unfold zu64 in RLC.
    pose proof (Z.mod_pos_bound (l0 + 256 * h0) 257 ltac:(lia)) as EMR. rewrite <- EM in EMR.
    subst em.
    unfold wz.
    apply implM_prefix'.
    eapply (oih_s4 _ (ac_sp F) (mv_live c) l0 h0 m FR fc); [lia| lia| exact MEMI| lia| lia| lia| |].
    - (* ---- exit S: em = 0 (the model's ret false) or the cap refuses (zinl_refusedO) ---- *)
      intros y10 y11 y12 y18 COND. apply evt_done.
      destruct (Z.eq_dec ((l0 + 256 * h0) mod 257) 0) as [E0|EN0].
      + replace (Z.to_N ((l0 + 256 * h0) mod 257) =? 0)%N with true by (rewrite E0; reflexivity).
        apply implMD_ret. apply evt_done. unfold zie_post.
        split; [reflexivity|]. split; [reflexivity|]. exists y10, y11, y12, y18. reflexivity.
      + replace (Z.to_N ((l0 + 256 * h0) mod 257) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
        destruct COND as [X|C]; [exfalso; exact (EN0 X)|].
        eapply (zinl_refusedO d st ((l0 + 256 * h0) mod 257)); [lia| lia| lia|].
        apply evt_done. unfold zie_post. split; [reflexivity|]. split; [reflexivity|]. exists y10, y11, y12, y18. reflexivity.
    - (* ---- exit M: em <> 0 and the cap passes: malloc (zinl_mallocO_r2), oih_s5, the grant ---- *)
      intros y11 y12 y13 EN0 C. apply evt_done.
      replace (Z.to_N ((l0 + 256 * h0) mod 257) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
      rewrite (zbv_add_comm16 ((l0 + 256 * h0) mod 257)).
      eapply implM_post_evt.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) ((l0 + 256 * h0) mod 257) d st (ac_lb F ++ LA ++ LBL) m FR fc errv);
          [exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| unfold ZINL_STACK_P, RMALLOC_STACK; lia| exact ERR| exact MEMI| lia| lia| lia]. }
      cbv beta. intros [ok dz] st' ms' PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      unfold wz.
      rewrite (ret_pc_even P_IH_RET_MAL1) by (unfold P_IH_RET_MAL1; cbn; lia).
      rewrite <- (zbv_add_comm16 ((l0 + 256 * h0) mod 257)).
      assert (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V| left; unfold P_V_OFF; lia]. }
      eapply (oih_s5 _ (ac_sp F) ((l0 + 256 * h0) mod 257) A c junk m2 FR fc); [lia| lia| lia| lia| exact V2| exact WFC| exact MI2| | |].
      + intros _. split; [rewrite (Z.add_comm _ 16); exact BLK2| lia].
      + intros X. exfalso. lia.
      + intros m' y5 y6 y7 z10 z11 z12 z14 z15 z16 z17 y28 y29 y30 y31 _ V' BLK' MU' WM' MI'. apply evt_done.
        rewrite (Z.add_comm _ 16) in V', MU'. rewrite (zbv_add_comm16 ((l0 + 256 * h0) mod 257)) in BLK'.
        assert (GP : zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m (ac_sp F) ((l0 + 256 * h0) mod 257) st' m' errv2 p A).
        { eapply (zinl_grantO_r2 (PIN LA0 d0) (pin_frame librep LA0 d0 LR_FRAME) (pin_arena librep LA0 d0)
                    F d st st' m m2 m' c LA LBL errv errv2 (ac_sp F) ((l0 + 256 * h0) mod 257) p A);
            first [exact AOK| exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1| exact IB2| exact IB3| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact A16| exact MALP
                  | exact MU'| exact WM'| exact MI'| exact BLK'| exact V'| idtac].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia). }
        unfold zie_post.
        exists p, A, m', errv2, y5, y6, y7, z10, z11, z12, z14, z15, z16, z17, y28, y29, y30, y31.
        split; [lia|]. split; [reflexivity|]. split; [exact GP| reflexivity].
  Qed.

  (** the pinned relation with its two lists pinned too (11-15 P_infhdrO_zs.LIBpin l.305 over LibRepPin_r2.librepPin): a
      re-framed invariant (PA_fr_lib.minvc_reframe packs its lists) gives them back by this conjunct *)
  Definition PINL (LA0 : list block) (d0 : DS) (LAp LBLp : list block) (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
    LA = LAp /\ LBL = LBLp /\ PIN LA0 d0 m d ps LA LBL.
  Lemma pinl_frame : forall LA0 d0 LAp LBLp m m' d ps LA LBL, PINL LA0 d0 LAp LBLp m d ps LA LBL ->
      (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
      arena_blocks_of d LA -> PINL LA0 d0 LAp LBLp m' d ps LA LBL.
  Proof.
    intros LA0 d0 LAp LBLp m m' d ps LA LBL (E1 & E2 & LP) AG AB.
    split; [exact E1| split; [exact E2| eapply (pin_frame librep LA0 d0 LR_FRAME); eassumption]].
  Qed.
  Lemma pinl_vm : forall LA0 d0 LAp LBLp m d d' ps LA LBL, PINL LA0 d0 LAp LBLp m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
      d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> PINL LA0 d0 LAp LBLp m d' ps LA LBL.
  Proof.
    intros LA0 d0 LAp LBLp m d d' ps LA LBL (E1 & E2 & LP) H1 H2 H3 H4.
    split; [exact E1| split; [exact E2| eapply pin_vm; eassumption]].
  Qed.

  (** the goals minvc_reframe leaves, each closed by name (11-15 zin_site's list) *)
  Ltac reframeIH := first [ assumption | (split; [reflexivity| split; [reflexivity| assumption]]) | reflexivity
                          | (eapply arena_chain_blocks_of; eassumption)
                          | (unfold wbelow, P_LOCALS_OFF; repeat constructor; cbn; lia)
                          | (unfold zlength in *; lia) ].

  (* ===================================================================== *)
  (** ** THE NAME BUFFER: (if nm = 0 then false else dsl_zalloc(nm)), nm = (l1 + 256 h1) % 129, at target_run+0x37b8. The
      grant spills s6 (the low byte of u16 #3) and a3 (the extra buffer) to sp + 64 before the call, so the invariant is
      re-framed at the spill's memory m64 (PA_fr_lib.minvc_reframe over PINL) and the grant is read from there.      *)
  (* ===================================================================== *)
  Definition zin_post (LA0 : list block) (d0 : DS) (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem)
      (nm h1 pe : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      match r with
      | (false, d') => d' = d /\ st' = st /\
          exists y10 y11 y12 y18 : word,
            ms' = MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 y10 y11 y12 (wz pe) x14 x15 x16 x17
                          y18 x19 x20 (wz P_IH_C129V) x22 x23 (wz nm) x25 (wz 0) x27 x28 x29 x30 x31) FR (wz P_IH_MOD2) fc None m (seg_rom psegs)
      | (true, d') => exists (p : bptr) (A : Z) (m64 m' : mem) (errv' : word)
                            (t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
          nm <> 0 /\ d' = zgrant d p (16 + nm)
          /\ munch [(ac_sp F + 64, ac_sp F + 80)] m m64 /\ wmono psegs m m64 /\ rw_cells psegs m64 (ac_sp F + 64) [C8 x22; C8 (wz pe)]
          /\ zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m64 (ac_sp F) nm st' m' errv' p A
          /\ ms' = MS (mkR (wz P_IH_RET_MS2) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 (wz pe)
                           a4 a5 a6 a7 (wz (nm + 16)) x19 x20 (wz P_IH_C129V) x22 x23 (wz nm) x25 (wz (A + 16)) x27 t3 t4 t5 t6)
                      FR (wz P_IH_MOD2) fc None m' (seg_rom psegs)
      end.

  Definition zin_site_stmt : Prop :=
    forall (LA0 : list block) (d0 : DS) F (d : DS) st m c LA LBL errv (l1 h1 nm pe : Z) (w64 w72 : word) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x25 x27 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    PIN LA0 d0 m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) (ac_sp F) ->
    0 <= l1 < 256 -> 0 <= h1 < 256 -> nm = (l1 + 256 * h1) mod 129 -> 0 <= pe < 2^64 ->
    rw_cells psegs m (ac_sp F + 64) [C8 w64; C8 w72] ->
    implM psegs ((if (Z.to_N nm =? 0)%N then DslPrimD.ret false else DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N nm)) d) st
      (zin_post LA0 d0 F d st c LA LBL m nm h1 pe FR fc x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x22 x23 x25 x27 x28 x29 x30 x31)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 (wz pe) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 (wz l1) x25 (wz (256 * h1)) x27 x28 x29 x30 x31) FR (wz P_IH_MOD1) fc None m (seg_rom psegs)).

  Lemma zin_site : zin_site_stmt.
  Proof.
    unfold zin_site_stmt.
    intros LA0 d0 F d st m c LA LBL errv l1 h1 nm pe w64 w72 FR fc x1 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
           x25 x27 x28 x29 x30 x31 AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST L1 H1 EN PER W64.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & _ & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _).
    pose proof (vw_live _ WF) as RLV.
    pose proof (Z.mod_pos_bound (l1 + 256 * h1) 129 ltac:(lia)) as NMR.
    subst nm.
    unfold wz.
    apply implM_prefix'.
    eapply (oih_s6 _ (ac_sp F) l1 h1 c m FR fc); [lia| lia| exact MEMI| exact V| exact WFC| lia| lia| lia| |].
    - (* ---- exit S: nm = 0 (the model's ret false) or the cap refuses ---- *)
      intros y10 y11 y12 y18 COND. apply evt_done.
      destruct (Z.eq_dec ((l1 + 256 * h1) mod 129) 0) as [E0|EN0].
      + replace (Z.to_N ((l1 + 256 * h1) mod 129) =? 0)%N with true by (rewrite E0; reflexivity).
        apply implMD_ret. apply evt_done. unfold zin_post.
        split; [reflexivity|]. split; [reflexivity|]. exists y10, y11, y12, y18. reflexivity.
      + replace (Z.to_N ((l1 + 256 * h1) mod 129) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
        destruct COND as [X|C]; [exfalso; exact (EN0 X)|].
        eapply (zinl_refusedO d st ((l1 + 256 * h1) mod 129)); [lia| lia| lia|].
        apply evt_done. unfold zin_post. split; [reflexivity|]. split; [reflexivity|]. exists y10, y11, y12, y18. reflexivity.
    - (* ---- exit A: the spills and the call (oih_s7), malloc (zinl_mallocO_r2) at the spills' memory, oih_s8, the grant ---- *)
      intros y10 y11 y12 EN0 C. apply evt_done.
      replace (Z.to_N ((l1 + 256 * h1) mod 129) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
      apply implM_prefix'.
      eapply (oih_s7 _ (ac_sp F) pe ((l1 + 256 * h1) mod 129 + 16) w64 w72 m FR fc); [lia| lia| lia| lia| exact MEMI| exact W64|].
      intros m64 W64' MU64 WM64 MI64. apply evt_done.
      assert (V64 : VAT psegs m64 (ac_sp F + P_V_OFF) c).
      { unfold VAT, P_V_OFF in *. eapply rw_cells_transport; [exact V| exact MU64| exact WM64| rewrite vcells_size; cbn; lia]. }
      assert (ST64 : stk psegs m64 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU64| exact WM64| cbn; lia]).
      assert (BAND64 : PCONSTS_any F m64)
        by (eapply pconsts_transport; [exact BAND| exact MU64| exact WM64| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (MC64 : MemInvPc (PINL LA0 d0 LA LBL) hp F d st m64 c).
      { eapply (minvc_reframe (PINL LA0 d0 LA LBL) hp (pinl_frame LA0 d0 LA LBL) (pinl_vm LA0 d0 LA LBL) F d d st m m64 [(ac_sp F + 64, ac_sp F + 80)] c c LA LBL errv).
        all: try reframeIH. }
      clear V REL CH SCR HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX BAND V64 ST64 BAND64.
      pose proof MC64 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & (ELA & ELBL & LR) & AEF & SO & PAY & CFG & IB1' & IB2' & IB3'
                          & ERR & UP & UR & MEMI & ST & AUX).
      subst LA1 LBL1.
      rewrite (zbv_add_comm16 ((l1 + 256 * h1) mod 129)).
      eapply implM_post_evt.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) ((l1 + 256 * h1) mod 129) d st (ac_lb F ++ LA ++ LBL) m64 FR fc errv1);
          [exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| unfold ZINL_STACK_P, RMALLOC_STACK; lia| exact ERR| exact MEMI| lia| lia| lia]. }
      cbv beta. intros [ok dz] st' ms' PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      unfold wz.
      rewrite (ret_pc_even P_IH_RET_MAL2) by (unfold P_IH_RET_MAL2; cbn; lia).
      rewrite <- (zbv_add_comm16 ((l1 + 256 * h1) mod 129)).
      assert (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V| left; unfold P_V_OFF; lia]. }
      assert (W642 : rw_cells psegs m2 (ac_sp F + 64) [C8 x22; C8 (Z_to_bv 64 pe)]).
      { eapply rheap_pres_rw_cells; [exact HPR| exact W64'| left; lia]. }
      eapply (oih_s8 _ (ac_sp F) ((l1 + 256 * h1) mod 129) A pe x22 c junk m2 FR fc);
        [lia| lia| lia| lia| lia| exact V2| exact WFC| exact MI2| exact W642| | |].
      + intros _. split; [rewrite (Z.add_comm _ 16); exact BLK2| lia].
      + intros X. exfalso. lia.
      + intros m' y5 y6 y7 z10 z11 z12 z14 z15 z16 z17 y28 y29 y30 y31 _ V' BLK' W64'' MU' WM' MI'. apply evt_done.
        rewrite (Z.add_comm _ 16) in V', MU'. rewrite (zbv_add_comm16 ((l1 + 256 * h1) mod 129)) in BLK'.
        assert (GP : zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m64 (ac_sp F) ((l1 + 256 * h1) mod 129) st' m' errv2 p A).
        { eapply (zinl_grantO_r2 (PIN LA0 d0) (pin_frame librep LA0 d0 LR_FRAME) (pin_arena librep LA0 d0)
                    F d st st' m64 m2 m' c LA LBL errv1 errv2 (ac_sp F) ((l1 + 256 * h1) mod 129) p A);
            first [exact AOK| exact V| exact REL| exact WF1| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact A16| exact MALP
                  | exact MU'| exact WM'| exact MI'| exact BLK'| exact V'| idtac].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia). }
        unfold zin_post.
        exists p, A, m64, m', errv2, y5, y6, y7, z10, z11, z12, z14, z15, z16, z17, y28, y29, y30, y31.
        split; [lia|]. split; [reflexivity|]. split; [exact MU64|]. split; [exact WM64|]. split; [exact W64'|]. split; [exact GP| reflexivity].
  Qed.

  (* ===================================================================== *)
  (** ** THE COMMENT BUFFER: (if cm = 0 then false else dsl_zalloc(cm)), cm = (l2 + 256 h2) % 129, at target_run+0x3850.
      The op spill at sp + 264 comes first on BOTH ways (r2), so both posts name the spill's memory m264; the grant's
      invariant is re-framed there (PA_fr_lib.minvc_reframe over PINL).                                              *)
  (* ===================================================================== *)
  Definition zic_post (LA0 : list block) (d0 : DS) (F : actxP) (d : DS) (st : PState) (c : vmc) (LA LBL : list block) (m : mem)
      (cm h2 pe : Z) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x23 x24 x25 x26 x28 x29 x30 x31 : word)
      : bool * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      match r with
      | (false, d') => d' = d /\ st' = st /\
          exists (m264 : mem) (y10 y11 y12 y18 : word),
            munch [(ac_sp F + 264, ac_sp F + 272)] m m264 /\ wmono psegs m m264 /\ rw_cells psegs m264 (ac_sp F + 264) [C8 x19]
            /\ mem_inv psegs m264
            /\ ms' =MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 y10 y11 y12 (wz pe) x14 x15 x16 x17
                          y18 x19 x20 (wz cm) (wz 0) x23 x24 x25 x26 (wz (256 * h2)) x28 x29 x30 x31) FR (wz P_IH_FILL) fc None m264 (seg_rom psegs)
      | (true, d') => exists (p : bptr) (A : Z) (m264 m' : mem) (errv' : word) (t0 t1 t2 a0 a1 a2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
          cm <> 0 /\ d' = zgrant d p (16 + cm)
          /\ munch [(ac_sp F + 264, ac_sp F + 272)] m m264 /\ wmono psegs m m264 /\ rw_cells psegs m264 (ac_sp F + 264) [C8 x19]
          /\ zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m264 (ac_sp F) cm st' m' errv' p A
          /\ ms' = MS (mkR (wz P_IH_RET_MS3) (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 (wz pe)
                           a4 a5 a6 a7 (wz (cm + 16)) (wz A) x20 (wz cm) (wz (A + 16)) x23 x24 x25 x26 (wz pe) t3 t4 t5 t6)
                      FR (wz P_IH_FILL) fc None m' (seg_rom psegs)
      end.

  Definition zic_site_stmt : Prop :=
    forall (LA0 : list block) (d0 : DS) F (d : DS) st m c LA LBL errv (l2 h2 cm pe : Z) (w264 : word) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26 x28 x29 x30 x31 : word),
    pactx_ok F ->
    VAT psegs m (ac_sp F + P_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> PCONSTS_any F m ->
    arena_chain psegs m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    PIN LA0 d0 m d (pws c) LA LBL ->
    aef_cells psegs PAEF_BLOCK PAEF_EXT m d -> stdout_file m (ps_so st) ->
    bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegs m RERRNO [C4 errv] -> stdout_ptr_cells m -> prelro_cells0 m -> mem_inv psegs m -> rauxv_ok m (ac_ab F) ->
    stk psegs m (ac_lo F) (ac_sp F) ->
    0 <= l2 < 256 -> 0 <= h2 < 256 -> cm = (l2 + 256 * h2) mod 129 -> 0 <= pe < 2^64 ->
    rw_cells psegs m (ac_sp F + 264) [C8 w264] ->
    implM psegs ((if (Z.to_N cm =? 0)%N then DslPrimD.ret false else DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N cm)) d) st
      (zic_post LA0 d0 F d st c LA LBL m cm h2 pe FR fc x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x19 x20 x23 x24 x25 x26 x28 x29 x30 x31)
      (MS (mkR x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 x10 x11 x12 (wz pe) x14 x15 x16 x17
               x18 x19 x20 (wz P_IH_C129V) (wz l2) x23 x24 x25 x26 (wz (256 * h2)) x28 x29 x30 x31) FR (wz P_IH_MOD2) fc None m (seg_rom psegs)).

  Lemma zic_site : zic_site_stmt.
  Proof.
    unfold zic_site_stmt.
    intros LA0 d0 F d st m c LA LBL errv l2 h2 cm pe w264 FR fc x1 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x23 x24 x25 x26
           x28 x29 x30 x31 AOK V REL WF BAND CH SCR HP LR AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR MEMI AUX ST L2 H2 EC PER W264.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & _ & _).
    pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ELV & _).
    pose proof (vw_live _ WF) as RLV.
    pose proof (Z.mod_pos_bound (l2 + 256 * h2) 129 ltac:(lia)) as CMR.
    subst cm.
    unfold wz.
    apply implM_prefix'.
    eapply (oih_s9 _ (ac_sp F) l2 h2 pe w264 c m FR fc); [lia| lia| exact MEMI| exact V| exact WFC| lia| lia| lia| lia| exact W264| |].
    - (* ---- exit S: cm = 0 (the model's ret false) or the cap refuses; the op spill is done ---- *)
      intros m264 y10 y11 y12 y18 COND W264' MU264 WM264 MI264 V264. apply evt_done.
      destruct (Z.eq_dec ((l2 + 256 * h2) mod 129) 0) as [E0|EN0].
      + replace (Z.to_N ((l2 + 256 * h2) mod 129) =? 0)%N with true by (rewrite E0; reflexivity).
        apply implMD_ret. apply evt_done. unfold zic_post.
        split; [reflexivity|]. split; [reflexivity|]. exists m264, y10, y11, y12, y18.
        split; [exact MU264|]. split; [exact WM264|]. split; [exact W264'|]. split; [exact MI264| reflexivity].
      + replace (Z.to_N ((l2 + 256 * h2) mod 129) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
        destruct COND as [X|C]; [exfalso; exact (EN0 X)|].
        eapply (zinl_refusedO d st ((l2 + 256 * h2) mod 129)); [lia| lia| lia|].
        apply evt_done. unfold zic_post. split; [reflexivity|]. split; [reflexivity|]. exists m264, y10, y11, y12, y18.
        split; [exact MU264|]. split; [exact WM264|]. split; [exact W264'|]. split; [exact MI264| reflexivity].
    - (* ---- exit M: the op spill, malloc (zinl_mallocO_r2) at the spill's memory, oih_s10, the grant ---- *)
      intros m264 y11 y12 EN0 C W264' MU264 WM264 MI264 V264. apply evt_done.
      replace (Z.to_N ((l2 + 256 * h2) mod 129) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
      assert (ST264 : stk psegs m264 (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU264| exact WM264| cbn; lia]).
      assert (BAND264 : PCONSTS_any F m264)
        by (eapply pconsts_transport; [exact BAND| exact MU264| exact WM264| unfold P_BAND_OFF; cbn; lia| unfold P_PRIME_OFF; cbn; lia]).
      assert (MC264 : MemInvPc (PINL LA0 d0 LA LBL) hp F d st m264 c).
      { eapply (minvc_reframe (PINL LA0 d0 LA LBL) hp (pinl_frame LA0 d0 LA LBL) (pinl_vm LA0 d0 LA LBL) F d d st m m264 [(ac_sp F + 264, ac_sp F + 272)] c c LA LBL errv).
        all: try reframeIH. }
      clear V REL CH SCR HP LR AEF SO PAY CFG ERR UP UR MEMI ST AUX BAND ST264 BAND264.
      pose proof MC264 as (LA1 & LBL1 & errv1 & V & REL & WF1 & BAND & CH & SCR & HP & (ELA & ELBL & LR) & AEF & SO & PAY & CFG & IB1' & IB2' & IB3'
                          & ERR & UP & UR & MEMI & ST & AUX).
      subst LA1 LBL1.
      rewrite (zbv_add_comm16 ((l2 + 256 * h2) mod 129)).
      eapply implM_post_evt.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) ((l2 + 256 * h2) mod 129) d st (ac_lb F ++ LA ++ LBL) m264 FR fc errv1);
          [exact HP| exact AUX| lia| exact AB47| exact ST| exact CE| unfold ZINL_STACK_P, RMALLOC_STACK; lia| exact ERR| exact MEMI| lia| lia| lia]. }
      cbv beta. intros [ok dz] st' ms' PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      unfold wz.
      rewrite (ret_pc_even P_IH_RET_MAL3) by (unfold P_IH_RET_MAL3; cbn; lia).
      rewrite <- (zbv_add_comm16 ((l2 + 256 * h2) mod 129)).
      assert (V2 : VAT psegs m2 (ac_sp F + P_V_OFF) c).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V| left; unfold P_V_OFF; lia]. }
      eapply (oih_s10 _ (ac_sp F) ((l2 + 256 * h2) mod 129) A pe c junk m2 FR fc); [lia| lia| lia| lia| lia| exact V2| exact WFC| exact MI2| | |].
      + intros _. split; [rewrite (Z.add_comm _ 16); exact BLK2| lia].
      + intros X. exfalso. lia.
      + intros m' y5 y6 y7 z10 z11 z12 z14 z15 z16 z17 y28 y29 y30 y31 _ V' BLK' MU' WM' MI'. apply evt_done.
        rewrite (Z.add_comm _ 16) in V', MU'. rewrite (zbv_add_comm16 ((l2 + 256 * h2) mod 129)) in BLK'.
        assert (GP : zinl_grantP (PIN LA0 d0) hp F d st c LA LBL m264 (ac_sp F) ((l2 + 256 * h2) mod 129) st' m' errv2 p A).
        { eapply (zinl_grantO_r2 (PIN LA0 d0) (pin_frame librep LA0 d0 LR_FRAME) (pin_arena librep LA0 d0)
                    F d st st' m264 m2 m' c LA LBL errv1 errv2 (ac_sp F) ((l2 + 256 * h2) mod 129) p A);
            first [exact AOK| exact V| exact REL| exact WF1| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG
                  | exact IB1'| exact IB2'| exact IB3'| exact ERR| exact UP| exact UR| exact MEMI| exact AUX| exact ST| exact A16| exact MALP
                  | exact MU'| exact WM'| exact MI'| exact BLK'| exact V'| idtac].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia). }
        unfold zic_post.
        exists p, A, m264, m', errv2, y5, y6, y7, z10, z11, z12, z14, z15, z16, z17, y28, y29, y30, y31.
        split; [lia|]. split; [reflexivity|]. split; [exact MU264|]. split; [exact WM264|]. split; [exact W264'|].
        split; [exact GP| reflexivity].
  Qed.
End ZsArm18.
