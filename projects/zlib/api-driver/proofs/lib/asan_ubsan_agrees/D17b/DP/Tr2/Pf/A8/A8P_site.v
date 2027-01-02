(*                       r2 PLAIN ARM 8, THE ALLOCATION PHASE's COMMON PART,                 11-15 text
   D17b/DP/Sp/P_dhdrO_site.v (      ; w2 plain source) to the r2 frame and the FREE librep (R7), over A8P_pin.rpinE:
     - [a8_struct] / [a8_struct_keepO] (the gz_header struct's four parts; word for word);
     - [wsA]: the raw stores' class, r2 bounds V = [SPF + 520, SPF + 1168) (11-15 [SPF + 536, SPF + 1184));
     - [keepbO], [fresh_not_inO], [presP_wsA], [hbufO_keepO], [hbufO_storeO], [in_pre_heapO], [pre_rangeO] (word for word,
       the r2 pactx_ok's seven conjuncts and the r2 winArmP);
     - [cstr_pinO]: the GENERIC site cstr_siteG_r2 run at R := LibRepPin_r2.librepPin librep LA0 b (    's word        (2)),
       its laws by LibRepPin_r2.pin_frame / pin_vm; its post packaged again at rpinE (A8P_pin.pend_close);
     - [zinl_pin_closeO]: zinl_grantO_r2's post at librepPin packaged the same way;
     - [a8K] (what every stage carries), [a8K_next], [a8_bands_siteO], [a8_bands_storeO], [a8K_storeO] (A8P_pin.minvp_edit).
   r2 changes beyond the frame: PCONSTS_any has two parts (band A at SPF + 80, the prime at SPF + 272; [pconsts_siteO]);
   rpinE carries (4 <= length LA0) (A8P_pin).
   SECTION HYPOTHESES: LR_FRAME (arm_machP.lr_frame shape,    ; 11-15 l.146-152 srep_def_frame .. trep_fp);
   cstr_siteG_r2 : forall R, cstr_siteG_r2_stmt R hp (sites/cstr_siteG_r2.v; 11-15 l.153 MALLOC + A_cstrGO.cstr_siteG). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_ctx.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO PA_mut PA_zsite P_take.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import note_siteG_r2 LibRepPin_r2 HdNew_r2 dsl_zalloc_spec_r2
     zinl_mallocO_r2 zinl_grantO_r2 cstr_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_mem A8_defs A8P_pin.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** the gz_header struct in the block at [A] (the struct is A + 16), in four parts (11-15 l.76, word for word) *)
Definition a8_struct (m : mem) (A tx tm xfl osv xl hc pe pn pc : Z) : Prop :=
  rw_cells psegs m (A + 16) [C4 (Z_to_bv 64 tx); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 tm); C4 (Z_to_bv 64 xfl); C4 (Z_to_bv 64 osv)]
  /\ rw_cells psegs m (A + 40) (midT pe xl pn pc)
  /\ rw_cells psegs m (A + 84) [C4 (Z_to_bv 64 hc)]
  /\ rw_cells psegs m (A + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4)].

Lemma a8_struct_keepO : forall (m m' : mem) (hb : block) tx tm xfl osv xl hc pe pn pc, blk_size hb = 96 ->
  a8_struct m (blk_addr hb) tx tm xfl osv xl hc pe pn pc ->
  (forall A0 cs, rw_cells psegs m A0 cs -> blk_addr hb <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr hb + blk_size hb ->
     rw_cells psegs m' A0 cs) ->
  a8_struct m' (blk_addr hb) tx tm xfl osv xl hc pe pn pc.
Proof.
  intros m m' hb tx tm xfl osv xl hc pe pn pc HBS (S1 & S2 & S3 & S4) K. rewrite HBS in K.
  split; [apply (K _ _ S1); [lia| cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S2); [lia| unfold midT; cbn [cells_size csize Nat.add]; lia]|].
  split; [apply (K _ _ S3); [lia| cbn [cells_size csize Nat.add]; lia]|].
  apply (K _ _ S4); [lia| cbn [cells_size csize Nat.add]; lia].
Qed.

(* ===================================================================== *)
(** ** the footprint class of the phase's raw stores (11-15 l.100; r2 V = [SPF + 520, SPF + 1168)) *)
(* ===================================================================== *)
Definition wsA (F : actxP) (pre : list block) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z => (ac_sp F + 520 <= fst iv /\ snd iv <= ac_sp F + 1168)
                            \/ (exists b, In b pre /\ blk_addr b + 16 <= fst iv /\ snd iv <= blk_addr b + blk_size b)) W.

Lemma wsA_wedit : forall F pre W, ac_lo F <= ac_sp F -> wsA F pre W -> wedit F pre W.
Proof.
  intros F pre W LO H. unfold wedit. eapply Forall_impl; [| exact H].
  intros [l h] [X|X]; cbn [fst snd] in *; [left; unfold P_SAVES_OFF; lia| right; exact X].
Qed.

Lemma wsA_disjoint : forall F pre W B k, wsA F pre W ->
  (B + k <= ac_sp F + 520 \/ ac_sp F + 1168 <= B) ->
  (forall b, In b pre -> B + k <= blk_addr b + 16 \/ blk_addr b + blk_size b <= B) -> disjoint_from W B k.
Proof.
  intros F pre W B k WE H1 H2. induction W as [|[l h] W IH]; cbn; [exact I|].
  apply Forall_cons_iff in WE. destruct WE as [F1 F2]. cbn [fst snd] in F1.
  split; [| apply IH; exact F2]. destruct F1 as [F1|(b & Hb & F1)]; [lia| specialize (H2 b Hb); lia].
Qed.
Lemma wsA_outside : forall F pre W x, wsA F pre W ->
  (x < ac_sp F + 520 \/ ac_sp F + 1168 <= x) ->
  (forall b, In b pre -> x < blk_addr b + 16 \/ blk_addr b + blk_size b <= x) -> outside W x.
Proof.
  intros F pre W x WE H1 H2. induction W as [|[l h] W IH]; cbn; [exact I|].
  apply Forall_cons_iff in WE. destruct WE as [F1 F2]. cbn [fst snd] in F1.
  split; [| apply IH; exact F2]. destruct F1 as [F1|(b & Hb & F1)]; [lia| specialize (H2 b Hb); lia].
Qed.

(** a filed buffer rides anything that keeps the cells inside the blocks of [pre] (11-15 l.128, word for word) *)
Lemma hbufO_keepO : forall (m m' : mem) (pre pre' : list block) o b p, hbufO m pre o b p ->
  (forall x, In x pre -> In x pre') ->
  (forall b0 A0 cs, In b0 pre -> rw_cells psegs m A0 cs -> blk_addr b0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 ->
     rw_cells psegs m' A0 cs) ->
  hbufO m' pre' o b p.
Proof.
  intros m m' pre pre' o b p HB INC K. unfold hbufO in *. destruct o as [l|]; [| exact HB].
  destruct HB as (Hb & Ep & Sz & RC & FB & LN).
  split; [exact (INC b Hb)|]. split; [exact Ep|]. split; [exact Sz|]. split; [| split; [exact FB| exact LN]].
  apply (K b _ _ Hb RC); [lia| cbn [cells_size csize]; lia].
Qed.

(** the constant band across a site's transport clause (r2: band A and the prime, both below V) *)
Lemma pconsts_siteO : forall F (m m' : mem), PCONSTS_any F m ->
  (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs) ->
  PCONSTS_any F m'.
Proof.
  intros F m m' (af & rp & BA & BP) TRC. exists af, rp. unfold PCONSTS. split.
  - apply (TRC _ _ BA); [unfold P_BAND_OFF; lia| rewrite const_cells_size; change (Z.of_nat 184) with 184; unfold P_BAND_OFF, P_V_OFF; lia].
  - apply (TRC _ _ BP); [unfold P_PRIME_OFF; lia| cbn [cells_size csize Nat.add]; unfold P_PRIME_OFF, P_V_OFF; lia].
Qed.

Section Arm8Site.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis cstr_siteG_r2 : forall R, cstr_siteG_r2_stmt R hp.
  #[local] Abbreviation RPIN := (rpinE librep).

  (* ------------------------------------------------------------------- *)
  (** *** blocks of [pre] (11-15 l.159-235)                               *)
  (* ------------------------------------------------------------------- *)
  Lemma in_pre_heapO : forall (LB pre LA0 LBL : list block) b, In b pre -> In b (LB ++ (pre ++ LA0) ++ LBL).
  Proof using Type. intros LB pre LA0 LBL b Hb. apply in_or_app; right; apply in_or_app; left; apply in_or_app; left; exact Hb. Qed.

  Lemma pre_rangeO : forall st (LB pre LA0 LBL : list block) m b, RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In b pre ->
    0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= ATOP
    /\ (blk_addr b + blk_size b <= AddrP.img_lo \/ AddrP.img_hi <= blk_addr b).
  Proof using Type.
    intros st LB pre LA0 LBL m b HP Hb.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_pre_heapO LB pre LA0 LBL b Hb)) as (R1 & R2 & R3 & R4 & R5).
    split; [exact R1|]. split; [exact R3|]. split; [exact R4| exact R5].
  Qed.

  (** a site's raw client view keeps every cell inside a block of [pre] (its window lies in target_run's frame) *)
  Lemma keepbO : forall F (X : Z -> Prop) st pre LA0 LBL m m',
    pactx_ok F -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
    rpres (ac_lb F ++ (pre ++ LA0) ++ LBL) (ac_sp F) X m m' -> (forall a, X a -> ac_sp F <= a) ->
    forall b A0 cs, In b pre -> rw_cells psegs m A0 cs -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
      rw_cells psegs m' A0 cs.
  Proof using Type.
    intros F X st pre LA0 LBL m m' AOK HP RP XS b A0 cs Hb RC H1 H2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL m b HP Hb) as (Q1 & Q3 & Q4 & Q5).
    eapply rpres_rw_cells; [exact RP| exact RC| |].
    - right. right. exists b. split; [apply in_pre_heapO; exact Hb| split; [exact H1| exact H2]].
    - intros a Ha Xa. pose proof (XS a Xa). lia.
  Qed.

  (** a block granted on top of the list is none of [pre] *)
  Lemma fresh_not_inO : forall st (LB pre LA0 LBL : list block) m nb, RHEAP st (LB ++ (nb :: pre ++ LA0) ++ LBL) m -> ~ In nb pre.
  Proof using Type.
    intros st LB pre LA0 LBL m nb HP Hin.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    rewrite map_app in ND. apply NoDup_app_remove_l in ND. cbn [app map] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI _].
    apply NI. apply in_map. apply in_or_app. left. apply in_or_app. left. exact Hin.
  Qed.

  (** a raw store of the class keeps the arm's client view *)
  Lemma presP_wsA : forall F st pre LA0 LBL m m' W,
    pactx_ok F -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m -> munch W m m' -> wmono psegs m m' -> wsA F pre W ->
    presP F (winArmP F) m m'.
  Proof using Type.
    intros F st pre LA0 LBL m m' W AOK HP MU WM WS a Ha HC.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    unfold pclient, winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF, plib_w, GLOBALS_TOP, PRELRO_LO, PRELRO_HI,
      PLIB_W_LO, PLIB_W_HI in HC.
    destruct HC as [[H1 H2]|[(b' & Hb' & Hr)|[HC NU]]].
    - eapply wsA_outside; [exact WS| lia|].
      intros b Hb. destruct (pre_rangeO st (ac_lb F) pre LA0 LBL m b HP Hb) as (Q1 & Q3 & Q4 & Q5). right. lia.
    - assert (INL : In b' (ac_lb F ++ LA0 ++ LBL)) by (apply in_or_app; left; exact Hb').
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; left; exact Hb')) as (R1 & R2 & R3 & R4 & R5).
      eapply wsA_outside; [exact WS| left; lia|].
      intros b Hb.
      assert (D : blk_addr b + blk_size b <= blk_addr b' \/ blk_addr b' + blk_size b' <= blk_addr b)
        by (eapply pre_apart_allO; [exact HP| exact Hb| exact INL]).
      lia.
    - eapply wsA_outside; [exact WS| left; lia|].
      intros b Hb. destruct (pre_rangeO st (ac_lb F) pre LA0 LBL m b HP Hb) as (Q1 & Q3 & Q4 & Q5). lia.
  Qed.

  (** a filed buffer rides a store into another block of [pre] *)
  Lemma hbufO_storeO : forall st (LB pre LA0 LBL : list block) (m m' : mem) o b p (hb : block) l h,
    RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In hb pre -> (o <> None -> b <> hb) ->
    blk_addr hb <= l -> h <= blk_addr hb + blk_size hb ->
    munch [(l, h)] m m' -> wmono psegs m m' -> hbufO m pre o b p -> hbufO m' pre o b p.
  Proof using Type.
    intros st LB pre LA0 LBL m m' o b p hb l h HP Hhb NE L1 L2 MU WM HB.
    unfold hbufO in *. destruct o as [bs|]; [| exact HB].
    destruct HB as (Hb & Ep & Sz & RC & FB & LN).
    split; [exact Hb|]. split; [exact Ep|]. split; [exact Sz|]. split; [| split; [exact FB| exact LN]].
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|].
    assert (NEB : b <> hb) by (apply NE; discriminate).
    pose proof (heap_apartO st _ m b hb HP (in_pre_heapO LB pre LA0 LBL b Hb) (in_pre_heapO LB pre LA0 LBL hb Hhb) NEB) as D.
    cbn [disjoint_from cells_size csize fst snd]. split; [| exact I]. lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the dsl_cstr site at the pinned relation (11-15 l.243-337)      *)
  (* ------------------------------------------------------------------- *)
  Definition cstr_pin_post (F : actxP) (d : DS) (c : vmc) (LA0 : list block) (bD : DS) (pre : list block) (m : mem)
      (x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) (FR : bvmap 5 word) (fc : bv 32) (x1 : word)
      : option (list Z) * DS -> PState -> machine_state -> Prop :=
    fun r st' ms' =>
      exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (c' : vmc),
        ms' = MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP) t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                 FR (ret_pc x1) fc None m' (seg_rom psegs)
        /\ mf 0 d (snd r) /\ dinv (snd r) /\ d_h (snd r) = d_h d
        /\ mv_bits c' = mv_bits c /\ mv_nbits c' = mv_nbits c /\ pws c' = pws c
        /\ (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
        /\ presP F (winVP F) m m'
        /\ (forall b A0 cs, In b pre -> rw_cells psegs m A0 cs -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
              rw_cells psegs m' A0 cs)
        /\ match fst r with
           | None => a0 = wz 0 /\ MemInvPc (RPIN LA0 bD pre) hp F (snd r) st' m' c'
           | Some bs => exists nbk : block,
               a0 = wz (blk_addr nbk + 16) /\ MemInvPc (RPIN LA0 bD (nbk :: pre)) hp F (snd r) st' m' c'
               /\ ~ In nbk pre /\ blk_size nbk = 16 + zlength bs
               /\ rw_cells psegs m' (blk_addr nbk + 16) [CB (length bs) (map (fun v => Z_to_bv 8 v) bs)]
               /\ 1 <= zlength bs <= 129 /\ Forall (fun v => 0 <= v < 256) bs /\ In 0 bs
           end.

  Lemma cstr_pinO : forall (F : actxP) (d : DS) (st : PState) (m : mem) (c : vmc) (LA0 : list block) (bD : DS) (pre : list block)
      (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> MemInvPc (RPIN LA0 bD pre) hp F d st m c -> dinv d -> frm0 fc ->
    implM psegs (DslPrimD.dsl_cstr raw_malloc DslZlib.Lz CSTR_CAP d) st
      (cstr_pin_post F d c LA0 bD pre m x3 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 FR fc x1)
      (MS (mkR x1 (wz (ac_sp F)) x3 (wz RATP) x5 x6 x7 x8 x9 (wz (ac_sp F + P_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz P_DSL_CSTR_r2) fc None m (seg_rom psegs)).
  Proof using LR_FRAME cstr_siteG_r2.
    intros F d st m c LA0 bD pre FR fc x1 x3 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           AOK MC DI FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    destruct MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof LR as [ELA [L4 LP]]. subst LA.
    eapply implMD_mono.
    { eapply (cstr_siteG_r2 (librepPin librep LA0 bD) (pin_frame librep LA0 bD LR_FRAME) (pin_vm librep LA0 bD)
                F d st m c (pre ++ LA0) LBL errv (ac_sp F) FR fc);
        [ exact AOK | exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact LP | exact AEF | exact SO | exact PAY | exact CFG
        | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact MEMI | exact AUX | exact ST
        | unfold P_CSTR_STACK, P_ZALLOC_STACK, RMALLOC_STACK, ARM_STACK_P in *; lia | lia | exact A16 | exact DI | exact FRM ]. }
    unfold P_TR_FRAME, ARM_STACK_P in *.
    intros [o d'] st' ms' PO. unfold cstrG_post in PO. cbv beta iota zeta in PO.
    destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & errv' & EMS & COM & RELt & WFt & DKt & MFt & DIt & CASE).
    destruct COM as (MI' & ST' & ERR' & AUX' & SOE & AEF' & SO' & PAY' & CFG' & UP' & UR' & TRC & PR' & RP').
    set (dt := snd (takeD CSTR_CAP d)) in *.
    set (ct := take_vmc c (to_bytes (d_prog d)) (Z.of_N CSTR_CAP)) in *.
    pose proof DKt as (K_pg & K_cf & K_fe & K_h & K_t & K_ar & K_bl & K_sc & K_an & K_ob & K_ow & K_dg & K_ts).
    assert (BAND' : PCONSTS_any F m') by exact (pconsts_siteO F m m' BAND TRC).
    assert (IB2t : ac_cfg F + zlength (d_cfg dt) <= ac_pay F) by (rewrite K_cf; exact IB2).
    assert (IB3t : ac_pay F + zlength (d_prog dt) <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite K_pg; exact IB3).
    assert (KEEPB : forall b A0 cs, In b pre -> rw_cells psegs m A0 cs -> blk_addr b <= A0 ->
                      A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m' A0 cs).
    { eapply (keepbO F (winVP F) st pre LA0 LBL m m' AOK HP RP'). intros a Xa. unfold winVP, P_V_OFF in Xa. lia. }
    unfold cstr_pin_post.
    destruct o as [bs|].
    - cbv beta iota in CASE.
      destruct CASE as (p & A & ED & EA0 & RB & LIVE & V' & REL' & WF' & CH' & SCR' & HP' & LR' & CELLS & LEN & BYTES & NUL).
      subst d'.
      exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', (zgrow_c ct A (16 + zlength bs)).
      cbn [fst snd].
      assert (PCt : d_pc dt <= d_fe dt) by (pose proof (vw_cur _ WFt) as X; lia).
      destruct (zgrant_fields dt p (16 + zlength bs)) as (_ & G_h & _).
      split; [exact EMS|].
      split; [exact (mf_trans 0 0 _ _ _ MFt (zgrant_mf dt p (16 + zlength bs) PCt) ltac:(lia) ltac:(lia))|].
      split; [apply zgrant_dinv; [exact DIt| lia| exact LIVE]|].
      split; [rewrite G_h; exact K_h|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact TRC|]. split; [exact PR'|]. split; [exact KEEPB|].
      exists (p, A, 16 + zlength bs).
      split; [exact EA0|].
      split. { exact (pend_close librep hp LA0 bD pre F dt st' m' ct LBL errv' p A (16 + zlength bs)
                        IB1 IB2t IB3t MI' ST' ERR' AUX' AEF' SO' PAY' CFG' UP' UR' BAND' V' REL' WF' CH' SCR' HP' LR' L4). }
      split; [exact (fresh_not_inO st' (ac_lb F) pre LA0 LBL m' (p, A, 16 + zlength bs) HP')|].
      split; [reflexivity|]. split; [exact CELLS|]. split; [exact LEN|]. split; [exact BYTES| exact NUL].
    - cbv beta iota in CASE.
      destruct CASE as (ED & EA0 & V' & CH' & SCR' & HP' & LR').
      subst d'.
      exists t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, m', ct.
      cbn [fst snd].
      split; [exact EMS|]. split; [exact MFt|]. split; [exact DIt|]. split; [exact K_h|].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact TRC|]. split; [exact PR'|]. split; [exact KEEPB|].
      split; [exact EA0|].
      exists (pre ++ LA0), LBL, errv'.
      split; [exact V'|]. split; [exact RELt|]. split; [exact WFt|]. split; [exact BAND'|]. split; [exact CH'|]. split; [exact SCR'|].
      split; [exact HP'|]. split; [split; [reflexivity| split; [exact L4| exact LR']]|].
      split; [exact AEF'|]. split; [exact SO'|]. split; [exact PAY'|]. split; [exact CFG'|].
      split; [exact IB1|]. split; [exact IB2t|]. split; [exact IB3t|]. split; [exact ERR'|]. split; [exact UP'|]. split; [exact UR'|].
      split; [exact MI'|]. split; [exact ST'| exact AUX'].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the inlined dsl_zalloc's grant at the pinned relation (11-15 l.342) *)
  (* ------------------------------------------------------------------- *)
  Lemma zinl_pin_closeO : forall F (d : DS) st st' c LA0 bD pre LBL m m' errv' n p A,
    pactx_ok F -> PCONSTS_any F m -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m -> (4 <= length LA0)%nat ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F ->
    ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    zinl_grantP (librepPin librep LA0 bD) hp F d st c (pre ++ LA0) LBL m (ac_sp F) n st' m' errv' p A ->
    MemInvPc (RPIN LA0 bD ((p, A, 16 + n) :: pre)) hp F (zgrant d p (16 + n)) st' m' (zgrow_c c A (16 + n))
    /\ ~ In (p, A, 16 + n) pre
    /\ (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs)
    /\ presP F (winVP F) m m'
    /\ (forall b A0 cs, In b pre -> rw_cells psegs m A0 cs -> blk_addr b <= A0 -> A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b ->
          rw_cells psegs m' A0 cs)
    /\ rblock_range A (16 + n)
    /\ rw_cells psegs m' (A + 16) [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof using Type.
    intros F d st st' c LA0 bD pre LBL m m' errv' n p A AOK BAND HP L4 IB1 IB2 IB3 GP.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct GP as (ZC & BR & LV & VG & RELG & WFG & CHG & SCRG & HPG & LRG & QCG).
    destruct ZC as (MI' & ST' & ERR' & AUX' & SOE & AEF' & SO' & PAY' & CFG' & UP' & UR' & TRC & PR' & RP').
    assert (BAND' : PCONSTS_any F m') by exact (pconsts_siteO F m m' BAND TRC).
    split. { exact (pend_close librep hp LA0 bD pre F d st' m' c LBL errv' p A (16 + n)
                      IB1 IB2 IB3 MI' ST' ERR' AUX' AEF' SO' PAY' CFG' UP' UR' BAND' VG RELG WFG CHG SCRG HPG LRG L4). }
    split; [exact (fresh_not_inO st' (ac_lb F) pre LA0 LBL m' (p, A, 16 + n) HPG)|].
    split; [exact TRC|]. split; [exact PR'|].
    split. { eapply (keepbO F (vwin_al (ac_sp F + P_V_OFF)) st pre LA0 LBL m m' AOK HP RP'). intros a Xa. unfold vwin_al, P_V_OFF in Xa. lia. }
    split; [exact BR| exact QCG].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** what every stage of the phase carries (11-15 l.374-465)         *)
  (* ------------------------------------------------------------------- *)
  Definition a8K (F : actxP) (d : DS) (m : mem) (slot : N) (hn hnv hn1 rw pv : Z) (z1 : zstrm) (ds1 : deflate_state)
      (LA0 : list block) (bD : DS) (hb : block)
      (pre : list block) (dC : DS) (st : PState) (mC : mem) (cC : vmc) : Prop :=
    MemInvPc (RPIN LA0 bD pre) hp F dC st mC cC /\ dinv dC /\ mf 6 d dC
    /\ (slot < 16)%N /\ nthN slot (d_h dC) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z1 ds1); h_n := hn1 |}
    /\ nthN slot (pws cC) 0 = pv /\ (Z.land hn1 DEF_USED = 0 \/ WB_OF hn1 <= 15) /\ WB_OF hnv = WB_OF hn /\ -2^31 <= rw < 2^31
    /\ In hb pre /\ blk_size hb = 96
    /\ a8_bands F mC hnv /\ presP F (winArmP F) m mC.

  Lemma winVP_armO : forall F a, winVP F a -> winArmP F a.
  Proof using Type. intros F a H. unfold winVP, winArmP, P_V_OFF, P_S_OFF, P_SAVES_OFF in *. lia. Qed.

  Lemma a8K_next : forall F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre pre' (dC dC' : DS) st st' mC mC' cC cC',
    a8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    MemInvPc (RPIN LA0 bD pre') hp F dC' st' mC' cC' -> dinv dC' -> mf 0 dC dC' -> d_h dC' = d_h dC -> pws cC' = pws cC ->
    (forall b, In b pre -> In b pre') -> a8_bands F mC' hnv -> presP F (winArmP F) mC mC' ->
    a8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre' dC' st' mC' cC'.
  Proof using Type.
    intros F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre pre' dC dC' st st' mC mC' cC cC'
           (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA) MC' DI' MF' EH EP INC BD' PR'.
    split; [exact MC'|]. split; [exact DI'|].
    split; [exact (mf_trans 6 0 _ _ _ MF MF' ltac:(lia) ltac:(lia))|].
    split; [exact SLT|]. split; [rewrite EH; exact NTH|]. split; [rewrite EP; exact PWSL|].
    split; [exact USED|]. split; [exact WBE|]. split; [exact RWR|]. split; [exact (INC hb INhb)|]. split; [exact HBS|].
    split; [exact BD'|]. eapply presP_trans; [exact PRA| exact PR'].
  Qed.

  (** the bands across a site: what lies in [SPF, V) rides by the site's transport clause, the locals by its window *)
  Lemma a8_bands_siteO : forall F m m' hnv, pactx_ok F -> a8_bands F m hnv ->
    (forall A0 cs, rw_cells psegs m A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m' A0 cs) ->
    presP F (winVP F) m m' -> a8_bands F m' hnv.
  Proof using Type.
    intros F m m' hnv AOK ((scr & B0) & (h0 & B1) & B2 & (h2 & B3) & (loc & B4)) TRC PR.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    split; [exists scr; apply (TRC _ _ B0); [lia| cbn [cells_size csize Nat.add]; unfold P_V_OFF; lia]|].
    split; [exists h0; apply (TRC _ _ B1); [lia| cbn [cells_size csize Nat.add]; unfold P_V_OFF; lia]|].
    split; [apply (TRC _ _ B2); [lia| cbn [cells_size csize Nat.add]; unfold P_V_OFF; lia]|].
    split; [exists h2; apply (TRC _ _ B3); [lia| cbn [cells_size csize Nat.add]; unfold P_V_OFF; lia]|].
    exists loc. eapply rw_cells_presP_keepO; [exact B4| exact PR| lia| cbn [cells_size csize Nat.add]; lia|].
    intros a Ha Y. unfold winVP, P_V_OFF in Y. cbn [cells_size csize Nat.add] in Ha. lia.
  Qed.

  (** the bands across a raw store of the class *)
  Lemma a8_bands_storeO : forall F st pre LA0 LBL m m' W hnv, pactx_ok F -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
    a8_bands F m hnv -> munch W m m' -> wmono psegs m m' -> wsA F pre W -> a8_bands F m' hnv.
  Proof using Type.
    intros F st pre LA0 LBL m m' W hnv AOK HP ((scr & B0) & (h0 & B1) & B2 & (h2 & B3) & (loc & B4)) MU WM WS.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    assert (DJ : forall B k, ac_sp F <= B -> (B + k <= ac_sp F + 520 \/ ac_sp F + 1168 <= B) -> disjoint_from W B k).
    { intros B k H1 H2. eapply wsA_disjoint; [exact WS| exact H2|].
      intros b Hb. destruct (pre_rangeO st (ac_lb F) pre LA0 LBL m b HP Hb) as (Q1 & Q3 & Q4 & Q5). right. lia. }
    split; [exists scr; eapply rw_cells_transport; [exact B0| exact MU| exact WM| apply DJ; [lia| cbn [cells_size csize Nat.add]; lia]]|].
    split; [exists h0; eapply rw_cells_transport; [exact B1| exact MU| exact WM| apply DJ; [lia| cbn [cells_size csize Nat.add]; lia]]|].
    split; [eapply rw_cells_transport; [exact B2| exact MU| exact WM| apply DJ; [lia| cbn [cells_size csize Nat.add]; lia]]|].
    split; [exists h2; eapply rw_cells_transport; [exact B3| exact MU| exact WM| apply DJ; [lia| cbn [cells_size csize Nat.add]; lia]]|].
    exists loc. eapply rw_cells_transport; [exact B4| exact MU| exact WM| apply DJ; [lia| cbn [cells_size csize Nat.add]; lia]].
  Qed.

  (** a raw store of the class: the relation by A8P_pin.minvp_edit, the rest by the class *)
  Lemma a8K_storeO : forall F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre (dC dC' : DS) st mC mC' cC cC' W,
    pactx_ok F -> a8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    munch W mC mC' -> wmono psegs mC mC' -> wsA F pre W -> mem_inv psegs mC' ->
    VAT psegs mC' (ac_sp F + P_V_OFF) cC' -> vm_rel hp (ac_pay F) (ac_cfg F) dC' cC' -> vm_wf dC' -> dinv dC' -> mf 0 dC dC' ->
    mv_arena cC' = mv_arena cC -> mv_h cC' = mv_h cC -> dkeep dC dC' ->
    a8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC' st mC' cC'.
  Proof using LR_FRAME.
    intros F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC dC' st mC mC' cC cC' W
           AOK K MU WM WS MI' V' REL' WF' DI' MF' EAR EHV DK.
    pose proof K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA.
    pose proof DK as (K_pg & K_cf & K_fe & K_h & K_t & K_ar & K_bl & K_sc & K_an & K_ob & K_ow & K_dg & K_ts).
    assert (RNG : forall b, In b pre -> blk_addr b + blk_size b <= ATOP)
      by (intros b Hb; destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC b HP Hb) as (_ & _ & Q4 & _); exact Q4).
    assert (DJ : forall B k, (B + k <= ac_sp F + 520 \/ ac_sp F + 1168 <= B) -> ATOP <= B -> disjoint_from W B k).
    { intros B k H1 H2. eapply wsA_disjoint; [exact WS| exact H1|]. intros b Hb. pose proof (RNG b Hb). right. lia. }
    assert (BAND' : PCONSTS_any F mC').
    { eapply pconsts_transport; [exact BAND| exact MU| exact WM| |];
        (unfold P_BAND_OFF, P_PRIME_OFF; apply DJ; [left; lia| lia]). }
    assert (ST' : stk psegs mC' (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. apply DJ; [left; lia| lia]. }
    assert (MC' : MemInvPc (RPIN LA0 bD pre) hp F dC' st mC' cC').
    { eapply (minvp_edit librep hp LR_FRAME LA0 bD pre F dC dC' st mC mC' W cC cC');
        first [ exact AOK | exact MC | exact BAND' | exact MU | exact WM | exact MI' | exact ST' | exact V' | exact REL' | exact WF'
              | exact EAR | exact EHV | exact K_ar | exact K_h | exact K_t | exact K_bl | exact K_pg | exact K_cf | exact K_sc | exact K_an
              | (apply wsA_wedit; [lia| exact WS]) ]. }
    eapply (a8K_next F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre pre dC dC' st st mC mC' cC cC' K MC' DI' MF' K_h);
      [ unfold pws; rewrite EHV; reflexivity | intros b Hb; exact Hb
      | exact (a8_bands_storeO F st pre LA0 LBL mC mC' W hnv AOK HP BD MU WM WS)
      | exact (presP_wsA F st pre LA0 LBL mC mC' W AOK HP MU WM WS) ].
  Qed.
End Arm8Site.
