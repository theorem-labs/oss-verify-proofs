(*                         (claim                         , for       ): the PROOF of the site                                     
   (                   's statement as republished by             on the     's              , h_n := Z.lor hn DEF_USED) at the
   concrete representation Tr2/LibRepP.librepP / hpP.
   ROUTE: the 11-15 arm 10 text D17b/DP/Sp/P_dpushO.v (w2) l.767-940: the slot's stream (def_slot_lowO10 l.464), the scratch layer
   (l.772-805), the call law ZdStmt2DP.zd2_deflate (l.815-847), the scratch layer at the new memory (l.852-910), the block
   invariant (l.925-930, here the R3 site blk_deflate_gm_r2), the re-file at hn | DEF_USED (PA_refileOG.refile_def_out_nG,
   l.911-940) for the library representation; the rest of the invariant at the ORIGINAL D-state by Tr2/Sp/PA_supdS's transports
   (the form of PA_refileOG.refile_def_out_nG's own proof, l.299-343 there); presP with no window by the same rpres.
   Section hypotheses (the 11-15 Section Arm10 laws it uses, by name, P_dpushO.v): srep_def_frame :414, srep_inf_frame :416,
   srep_def_map :418, srep_inf_map :420, trep_frame :422, trep_fp :424, ZD2 :434, SREP_DEF_RDI_P :443; and the R3 site
   blk_deflate_gm_r2 (                                  4e56718d; 11-15 ZdRdiSymLoU.blk_deflate_gm, P_dpushO.v l.928).
   Local lemmas (RULING    ) name their 11-15 source; presP_none_supdS is new (PA_supdS.presP_supdS plus V's bytes from the munch).
   Every lia names its facts (clear -): the call's side goals took 77 s in a full context. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 DeflateGz.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Bytes Mem Frame MState Exec Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU ZdHdrpApiU ZdNoGuardU ZdRdiDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsDef2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure ArmKitP LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DeflKeepSt ZDefStatus ZDefKeepG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_supd PA_supdS ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require PA_model PA_refileOG P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import LibRepCurDef_r2 blk_deflate_gm_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import deflate_push_site_r2.   (* LAST; c299b966 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** 11-15 P_dpushO.v:84-89, :175-179 (local tactics) *)
Ltac zlenD := cbv beta delta [ZIface.zlength Prelim.zlength] in *.
Local Ltac natliaD := try change 16384%nat with (Z.to_nat 16384); try change 8192%nat with (Z.to_nat 8192);
  try change 32768%nat with (Z.to_nat 32768); lia.
Local Ltac ncbnD := cbn [blk_addr blk_size fst snd cells_size csize]; rewrite ?Nat.add_0_r;
  try change 32768%nat with (Z.to_nat 32768); try change 16384%nat with (Z.to_nat 16384);
  try change 8192%nat with (Z.to_nat 8192); rewrite ?Z2Nat.id by (clear; lia).

(** 11-15 P_dpushO.v:194: deflate() keeps the state's blocks *)
Lemma deflate_gm_blksO : forall gzh ds zc fl ds' zr, DeflateGz.deflate_gm gzh ds zc fl = (ds', zr) -> def_blks ds' = def_blks ds.
Proof.
  intros gzh ds zc fl ds' zr E.
  destruct (Deflate.deflateStateCheck ds) eqn:DC.
  - assert (DC' : Deflate.deflateStateCheck (set_strm ds (cstrm_of_call zc)) = true).
    { destruct (Deflate.deflateStateCheck (set_strm ds (cstrm_of_call zc))) eqn:X; [reflexivity|].
      exfalso. assert (L : dleg ds) by (eapply dleg_of_sk; [symmetry; apply sk_set_strm| exact X]). unfold dleg in L. congruence. }
    unfold DeflateGz.deflate_gm, DeflateGz.deflate_core_g in E. cbv zeta in E. rewrite DC' in E. cbn [orb] in E. injection E as <- _.
    apply ZArmsDef2.def_blks_of_bk. apply bk_set_strm_call.
  - destruct (deflate_gm_facts _ _ _ _ _ _ E DC) as [B _]. exact (ZArmsDef2.def_blks_of_bk _ _ B).
Qed.

(** 11-15 P_dpushO.v:207: sc_out's three cells after deflate fill its 16384 bytes *)
Lemma out_split16384O : forall (l : list Z) (oc : Z), zlength l <= oc -> 0 <= oc <= 16384 ->
  (length l + (Z.to_nat (oc - zlength l) + (16384 - Z.to_nat oc + 0)))%nat = 16384%nat.
Proof. intros l oc H1 H2. unfold zlength in *. change 16384%nat with (Z.to_nat 16384). lia. Qed.

(** 11-15 P_dpushO.v:352 *)
Lemma arena_tail_sepO {rc : runConstT} : forall st LB LA LBL m sb bt, RHEAP st (LB ++ LA ++ LBL) m -> In sb (lib_arena LA) -> In bt (scr_tail LA) ->
  blk_addr sb + blk_size sb <= blk_addr bt \/ blk_addr bt + blk_size bt <= blk_addr sb.
Proof.
  intros st LB LA LBL m sb bt HP Hs Hbt.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (H1 : In sb (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hs).
  assert (H2 : In bt (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
  destruct (bptr_eq_dec (blk_id sb) (blk_id bt)) as [E|NE].
  - pose proof (nodup_map_inj blk_id _ sb bt ND H1 H2 E) as <-. exfalso. exact (lib_arena_not_tail st LB LA LBL m sb HP Hs Hbt).
  - exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE).
Qed.

(** 11-15 P_dpushO.v:365 *)
Lemma scr_tail4O : forall (LA LA0 : list block) (b4 b3 b2 b1 : block), LA = LA0 ++ [b4; b3; b2; b1] -> scr_tail LA = [b3; b2; b1].
Proof.
  intros LA LA0 b4 b3 b2 b1 E. unfold scr_tail. rewrite E, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.

(** 11-15 D17b/DP/Sp/A_stageO.v scr_sep23 (r2 text: Tr2/Sites/stage_siteP_stmt_r2_proof.v:120) *)
Lemma scr_sep23O {rc : runConstT} : forall st (LB LA LBL LA0 : list block) m (b4 b3 b2 b1 : block),
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] ->
  blk_addr b3 + blk_size b3 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b3.
Proof.
  intros st LB LA LBL LA0 m b4 b3 b2 b1 HP ELA. pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (ND4 : List.NoDup (map blk_id [b4; b3; b2; b1])).
  { rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. rewrite ELA, map_app in ND.
    apply NoDup_app_remove_l in ND. exact ND. }
  cbn [map] in ND4. inversion ND4 as [|x4 l4 N4 ND3]. inversion ND3 as [|x3 l3 N3 ND2].
  assert (NE : blk_id b3 <> blk_id b2) by (intros E; apply N3; left; symmetry; exact E).
  eapply RMalloc_ifaceP.RHEAP_blocks_disjoint_proof; [exact HP| | | exact NE];
    apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn; tauto.
Qed.

(** Tr2/Sp/PA_supdS.v:82 xl_heapS, restated outside its Section (its argument list there depends on the Section's use) *)
Lemma xl_heapO {rc : runConstT} : forall XL st LB LA LBL m a, RHEAP st (LB ++ LA ++ LBL) m -> libdomS LA LBL XL -> XL a ->
  a < ATOP /\ (a < AddrP.img_lo \/ AddrP.img_hi <= a).
Proof.
  intros XL st LB LA LBL m a HP XLH Ha. destruct (XLH a Ha) as [(b & Hb & Hr)|[(b & Hb & Hr)|(b & Hb & Hr)]].
  - assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5). lia.
  - assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5). lia.
  - assert (HbL : In b (LB ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & R2 & R3 & R4 & R5). lia.
Qed.

(** presP with NO window: PA_supdS.presP_supdS gives every client byte but V's window (Tr2/Sp/PA_supd.lupX holds that window);
    V's bytes come from the call's munch itself, every interval of which ends at or below sp, and its writability from wmono *)
Lemma presP_none_supdS {rc : runConstT} : forall F st LA LBL XL m m' (W : list (Z * Z)),
  RHEAP st (ac_lb F ++ LA ++ LBL) m -> pactx_ok F -> rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m' ->
  libdomS LA LBL XL -> munch W m m' -> wmono psegs m m' -> Forall (fun iv : Z * Z => snd iv <= ac_sp F) W ->
  presP F (fun _ => False) m m'.
Proof.
  intros F st LA LBL XL m m' W HP AOK PR XLH MU WM WB a Ha HC.
  pose proof (presP_supdS F st LA LBL XL m m' HP AOK PR XLH) as PW.
  destruct HC as [[H1 _]|HC].
  - destruct (Z_lt_le_dec a (ac_sp F + P_V_OFF)) as [LV|GV]; [apply PW; [exact Ha| left; split; [exact H1| unfold winVP; lia]]|].
    destruct (Z_lt_le_dec a (ac_sp F + P_V_OFF + 648)) as [LV'|GV']; [| apply PW; [exact Ha| left; split; [exact H1| unfold winVP; lia]]].
    split; [| apply WM].
    apply MU. rewrite wa_unsigned by lia. apply PA_refileOG.outside_forallG. intros iv Hiv Ra.
    pose proof (proj1 (Forall_forall _ _) WB iv Hiv) as X. unfold P_V_OFF in *. lia.
  - apply PW; [exact Ha| right; exact HC].
Qed.

Section DPushSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis ZD2 : zd_lib2DP srep_def trep.
  (** 11-15 P_dpushO.v:443 (LibRepPNoWin13.srep_def_rdi_P) *)
  Hypothesis SREP_DEF_RDI_P : forall m L HA pv z ds, srep_def m L HA pv z ds -> ZdRdiDefU.dsk_rdi ds z.
  (** R3 site for 11-15 ZdRdiSymLoU.blk_deflate_gm (P_dpushO.v l.928; its module does not build on r2) *)
  Hypothesis blk_deflate_gm_r2 : blk_deflate_gm_r2_stmt.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  (** 11-15 P_dpushO.v:464 *)
  Lemma def_slot_lowO10 : forall F (d : DS) st m c LA LBL HA slot z ds hn pv,
    RHEAP st (ac_lb F ++ LA ++ LBL) m -> LIBX m d (pws c) LA LBL HA -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |} -> nthN slot (pws c) 0 = pv ->
    srep_def m (bmap (d_blocks d) LBL) HA pv z ds
    /\ (forall a, fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (def_blks ds) a -> 0 <= a < ATOP /\ (a < AddrP.img_lo \/ AddrP.img_hi <= a))
    /\ Forall (fun iv : Z * Z => 0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv)) (strm_ivls (bmap (d_blocks d) LBL) pv ds)
    /\ (exists sblk, In sblk (lib_arena LA) /\ blk_addr sblk + 16 <= pv /\ pv + 112 <= blk_addr sblk + blk_size sblk).
  Proof.
    intros F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL.
    pose proof (LibRepP.lux_slot_rep LRX) as SL.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SL (N.to_nat slot) SLT') as SR. unfold slot_rep in SR.
    rewrite nthN_nth in NTH. rewrite nthN_nth in PWSL. rewrite NTH, PWSL in SR. cbn [h_kind h_p kind_of] in SR.
    destruct SR as (_ & _ & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ). change (Z.of_N SIZEOF_z_stream) with 112 in SBSZ.
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact (LibRepP.pay_arena_sub _ _ INsblk)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SB1 & SB2 & SB3 & SB4 & SB5).
    split; [exact SREP|]. split; [| split].
    - intros a [Ha|(b0 & blk0 & Hb0 & Hblk0 & R0)].
      + unfold fp_strm in Ha. change (Z.of_N SIZEOF_z_stream) with 112 in Ha. clear -Ha EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + assert (IN0 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). clear -R0 R1 R3 R4 R5. lia.
    - unfold strm_ivls. constructor.
      + cbn [fst snd]. unfold ZSTRM_SIZE. clear -EPV SBSZ SB1 SB3 SB4 SB5. lia.
      + apply PA_refileOG.blk_ivls_forallG. intros b blk Hb E.
        assert (IN0 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN0) as (R1 & _ & R3 & R4 & R5). cbn [fst snd]. clear -R1 R3 R4 R5. lia.
    - exists sblk. split; [exact (LibRepP.pay_arena_sub _ _ INsblk)| lia].
  Qed.

  Theorem deflate_push_site_r2_proof : deflate_push_site_r2_stmt LIB hpP.
  Proof.
    unfold deflate_push_site_r2_stmt.
    intros F d st m c LA LBL errv slot z ds hn inb cap flush sin sout
           ra gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc Q
           AOK MNL LR DI SLT NTH SCI SCO SINR SOUTR CUR INB IBY INL CAPR FLR GP TP RAE FRM K.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB0 & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* the frame bounds, while the context is small (every later lia gets an explicit clear:    ) *)
    assert (SPR : 0 <= ac_sp F < 2^64) by lia.
    assert (SP63 : ac_sp F <= 2^63) by lia.
    assert (LOSP : ac_lo F <= ac_sp F) by lia.
    assert (ZDPRE : zd_pre m (ac_lo F) (Z_to_bv 64 (ac_sp F)) ra fc).
    { unfold zd_pre. rewrite (unsigned_lit (ac_sp F)) by exact SPR.
      pose proof MNL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI0 & ST0 & _).
      split; [exact MEMI0|]. split; [exact ST0|]. split; [unfold ZdStmtDP.ZD_STACK_P; lia|].
      split; [exact A16|]. split; [exact RAE| exact FRM]. }
    pose proof MNL as (V & REL & WF & BAND & CH & SCR & HP & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct LR as [HA LRX].
    set (pv := nthN slot (pws c) 0) in *.
    assert (PWSL : nthN slot (pws c) 0 = pv) by reflexivity.
    (* ---- the slot's stream and its header facts (11-15 l.767-771) ---- *)
    destruct (def_slot_lowO10 F d st m c LA LBL HA slot z ds hn pv HP LRX SLT NTH PWSL) as (SREP & SFP & SIV & (sblk & INsblk & SB1 & SB2)).
    pose proof (LibRepP.lux_trep LRX) as TR.
    assert (ZOK : zt_slot_ok (d_t d) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hn |}).
    { rewrite <- NTH, nthN_nth. exact (lux_slot_ok srep_def srep_inf trep tfp m d (pws c) LA LBL HA (N.to_nat slot) LRX ltac:(lia)). }
    unfold zt_slot_ok in ZOK. cbn [h_p h_n] in ZOK. destruct ZOK as (GZ & DH).
    assert (INsblkL : In sblk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INsblk).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INsblkL) as (SR1 & SR2 & SR3 & SR4 & SR5).
    (* ---- the scratch layer: sc_in / sc_out are the words the statics hold (11-15 l.772-805) ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & q1 & q2 & q3 & q4 & A1 & A2 & B3 & B4 & k1 & k2 & k3 & ELA & SCC & K1 & K2 & K3).
    assert (IQ1 : In (q1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 3 right; left; reflexivity).
    assert (IQ2 : In (q2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; do 2 right; left; reflexivity).
    assert (IQ3 : In (q3, B3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; cbn [In]; right; left; reflexivity).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IQ1) as (R11 & R12 & R13 & R14 & R15).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IQ2) as (R21 & R22 & R23 & R24 & R25).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IQ3) as (R31 & R32 & R33 & R34 & R35).
    cbn [blk_addr blk_size fst snd] in R11, R12, R13, R14, R15, R21, R22, R23, R24, R25, R31, R32, R33, R34, R35.
    assert (ESIO : sin = A1 + 16 /\ sout = A2 + 16).
    { pose proof (proj1 (rw_cells_app psegs m _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) SCC) as [X Y].
      pose proof (proj1 (rw_cells_app psegs m _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]) Y) as [Z' _].
      replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in Z' by (cbn; lia).
      pose proof (P_infO_lib.rw_cells_C8_eqO _ _ _ _ SCI X) as EX. pose proof (P_infO_lib.rw_cells_C8_eqO _ _ _ _ SCO Z') as EZ.
      apply (f_equal bv_unsigned) in EX, EZ. rewrite !unsigned_lit in EX, EZ by (clear - SINR SOUTR R11 R14 R21 R24 AH; lia).
      split; assumption. }
    destruct ESIO as [-> ->].
    pose proof (scr_tail4O LA LA0 _ _ _ _ ELA) as TL.
    assert (TIN1 : In (q1, A1, 8208) (scr_tail LA)) by (rewrite TL; right; right; left; reflexivity).
    assert (TIN2 : In (q2, A2, 16400) (scr_tail LA)) by (rewrite TL; right; left; reflexivity).
    assert (TIN3 : In (q3, B3, 32784) (scr_tail LA)) by (rewrite TL; left; reflexivity).
    pose proof (scr_last_sep st (ac_lb F) LA LBL LA0 m _ _ _ _ (q2, A2, 16400) HP ELA ltac:(apply in_or_app; right; cbn [In]; right; right; left; reflexivity)) as SEP21. cbn in SEP21.
    pose proof (scr_sep23O st (ac_lb F) LA LBL LA0 m _ _ _ _ HP ELA) as SEP32. cbn in SEP32.
    pose proof (arena_tail_sepO st (ac_lb F) LA LBL m sblk _ HP INsblk TIN1) as SEPz1.
    pose proof (arena_tail_sepO st (ac_lb F) LA LBL m sblk _ HP INsblk TIN2) as SEPz2.
    cbn [blk_addr blk_size fst snd] in SEPz1, SEPz2.
    assert (CUR' : zs_cursors m pv (A1 + 16) (zlength inb) (A2 + 16) cap) by exact CUR.
    pose proof (rw_cells_split_CB psegs m (A2 + 16) [] 16384 k2 [] [Z.to_nat cap; (16384 - Z.to_nat cap)%nat] K2
                  ltac:(cbn [sum_nat]; clear - CAPR; natliaD)) as K2'.
    cbn [mk_CB_cells app] in K2'.
    lazymatch type of K2' with rw_cells _ _ _ (CB _ ?u1 :: CB _ ?u2 :: _) => set (ka := u1) in K2'; set (kb := u2) in K2' end.
    pose proof (proj1 (rw_cells_app psegs m (A2 + 16) [CB (Z.to_nat cap) ka] [CB (16384 - Z.to_nat cap) kb]) K2') as [KA KB].
    cbn [cells_size csize Nat.add] in KB. rewrite Nat.add_0_r, Z2Nat.id in KB by (clear - CAPR; lia).
    set (L := bmap (d_blocks d) LBL) in *.
    (* ---- the call law's frame premises (deflatePrime_siteO_r2_proof's form) ---- *)
    assert (SAP : stk_apart L pv ds (ac_lo F) (Z_to_bv 64 (ac_sp F))).
    { unfold stk_apart. rewrite (unsigned_lit (ac_sp F)) by exact SPR.
      eapply Forall_impl; [| exact SIV]. intros [l h] (H1 & H2 & _). cbn [fst snd] in *. right. clear - H2 CE. lia. }
    assert (PVI : pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv).
    { inversion SIV as [|iv0 ivs P0 _]. cbn [fst snd] in P0. unfold ZSTRM_SIZE in P0. clear - P0. lia. }
    assert (RDI : ZdRdiDefU.dsk_rdi ds z) by exact (SREP_DEF_RDI_P _ _ _ _ _ _ SREP).
    destruct (DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall inb cap z) flush) as [ds' zr] eqn:ECALL.
    (* ==== deflate(s, flush) at callee level (ZdStmt2DP.zd2_deflate), sp = SPF (11-15 l.815-847) ==== *)
    eapply evt_cut.
    { eapply (zd2_deflate _ _ ZD2 L HA LA (d_t d) m FR fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                (ac_lo F) pv flush (A1 + 16) (A2 + 16) cap inb z ds ka);
        [ exact SREP | exact TR | exact ZDPRE | exact SAP | exact UR | exact CE | exact PVI | exact CUR' | exact INB | exact IBY
        | clear - INL; lia
        | exact KA | clear - CAPR; lia
        | clear - R25 CAPR; lia | clear - R21; lia | right; clear - R24 CAPR CE; lia
        | unfold Z_NO_FLUSH, Z_TREES; clear - FLR; lia
        | exact (ZdNoGuardU.rdi_deflate_bad_false _ ds z _ _ _ RDI)
        | clear - R11; lia
        | right; clear - R14 INL CE; zlenD; lia
        | intros a Ra; split;
          [ intros Fs; unfold fp_strm in Fs; change (Z.of_N SIZEOF_z_stream) with 112 in Fs; clear - Fs Ra SEPz1 SB1 SB2 INL; zlenD; lia
          | intros (b0' & blk0 & Hb0 & Hblk0 & R0);
            exact (PA_refileOG.scr_blk_apartG st (ac_lb F) LA LBL m (q1, A1, 8208) blk0 a HP TIN1 ltac:(left; eapply bmap_In; exact Hblk0) R0
                     ltac:(cbn; clear - Ra INL; zlenD; lia)) ]
        | intros a Ra; split; [| split];
          [ intros Fs; unfold fp_strm in Fs; change (Z.of_N SIZEOF_z_stream) with 112 in Fs; clear - Fs Ra SEPz2 SB1 SB2 CAPR; lia
          | intros (b0' & blk0 & Hb0 & Hblk0 & R0);
            exact (PA_refileOG.scr_blk_apartG st (ac_lb F) LA LBL m (q2, A2, 16400) blk0 a HP TIN2 ltac:(left; eapply bmap_In; exact Hblk0) R0
                     ltac:(cbn; clear - Ra CAPR; lia))
          | clear - Ra SEP21 INL CAPR; zlenD; lia ]
        | rewrite (unsigned_lit (ac_sp F)) by exact SPR; exact SP63
        | unfold ZSTRM_SIZE; clear - SB2 SR4 AH; lia
        | clear - R14 INL AH; zlenD; lia
        | clear - R24 CAPR AH; lia
        | exact (proj1 DH)
        | intros NZ; destruct GZ as [G0|(_ & (N1 & N2) & XL & _)]; [contradiction| exact (conj N1 (conj N2 XL))]
        | intros m' MUx; rewrite (unsigned_lit (ac_sp F)) in MUx by exact SPR;
          exact (PA_refileOG.trep_munch_outG srep_def srep_inf trep tfp trep_frame trep_fp F d st m c LA LBL HA slot z ds hn pv
                   [(A2 + 16 - 1, A2 + 16 + cap)] (ac_lo F) (ac_sp F) HP LRX DI SLT NTH PWSL
                   ltac:(constructor; [exists (q2, A2, 16400); split; [exact TIN2| cbn; clear - CAPR; lia]| constructor]) CE m' MUx) ]. }
    intros ms6 PO6. rewrite ECALL in PO6. cbn beta iota in PO6.
    destruct PO6 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc6 & m6 & -> & FRM6 & RCR & MU6 & WM6 & MI6 & ST6
                     & SREP6 & CUR6 & (junk' & OUT6) & CONR & OUTR & OUTB & HDRP6).
    rewrite (unsigned_lit (ac_sp F)) in MU6, ST6 by exact SPR.
    (* ---- the call's write set: the stream, its blocks, sc_out's first cap bytes (heap), the free stack ---- *)
    assert (SIVB : Forall (fun iv : Z * Z => exists B, In B (ac_lb F ++ LA ++ LBL) /\ blk_addr B <= fst iv /\ snd iv <= blk_addr B + blk_size B)
                     (strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + cap)])).
    { apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + exists sblk. split; [exact INsblkL|]. cbn [fst snd]. unfold ZSTRM_SIZE. clear - SB1 SB2. lia.
        + apply PA_refileOG.blk_ivls_forallG. intros b blk Hb E. exists blk.
          split; [apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact E| cbn [fst snd]; clear; lia].
      - constructor; [exists (q2, A2, 16400); split; [exact IQ2| cbn; clear - CAPR; lia]| constructor]. }
    assert (WD : Forall (fun iv : Z * Z => (0 <= fst iv /\ snd iv <= ATOP /\ (snd iv <= AddrP.img_lo \/ AddrP.img_hi <= fst iv))
                             \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F))
                   ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + cap)]) ++ [(ac_lo F, ac_sp F)])).
    { apply Forall_app. split.
      - eapply Forall_impl; [| exact SIVB]. intros [l h] (B & HB & B1 & B2). cbn [fst snd] in *. left.
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HB) as (X1 & _ & X3 & X4 & X5). clear - B1 B2 X1 X3 X4 X5. lia.
      - constructor; [right; cbn [fst snd]; clear; lia| constructor]. }
    assert (WB : Forall (fun iv : Z * Z => snd iv <= ac_sp F) ((strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + cap)]) ++ [(ac_lo F, ac_sp F)])).
    { eapply Forall_impl; [| exact WD]. intros [l h] X. cbn [fst snd] in *. clear - X CE LOSP. lia. }
    (* ---- the opened invariant's cells at m6 (PA_refileOG.refile_def_out_nG's transports) ---- *)
    assert (V6 : VAT psegs m6 (ac_sp F + P_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU6| exact WM6|]. rewrite vcells_size. apply PA_refileOG.disjoint_of_forallG.
      eapply Forall_impl; [| exact WD]. intros [l h] X. cbn [fst snd] in *. unfold VSIZE, P_V_OFF. clear - X CE LOSP. lia. }
    assert (BAND6 : PCONSTS_any F m6).
    { apply (pconsts_transport F m m6 _ BAND MU6 WM6); (apply PA_refileOG.disjoint_of_forallG;
        eapply Forall_impl; [| exact WD]; intros [l h] X; cbn [fst snd] in *; unfold P_BAND_OFF, P_PRIME_OFF; clear - X CE LOSP; lia). }
    assert (HP6 : RHEAP st (ac_lb F ++ LA ++ LBL) m6).
    { eapply (RMalloc_ifaceP.RHEAP_frame_proof st _ m m6 _ HP MU6 WM6). apply Forall_app. split.
      - eapply Forall_impl; [| exact SIVB]. intros iv (B & HB & B1 & B2). right. right. exists B. split; [exact HB| clear - B1 B2; lia].
      - constructor; [left; cbn [fst snd]; clear - CE; lia| constructor]. }
    assert (ERR6 : rw_cells psegs m6 RERRNO [C4 errv]).
    { eapply rw_cells_transport; [exact ERR| exact MU6| exact WM6|]. apply PA_refileOG.disjoint_of_forallG.
      eapply Forall_impl; [| exact WD]. intros [l h] X. cbn [fst snd cells_size csize Nat.add] in *. unfold RERRNO. clear - X CE AL AH. lia. }
    assert (AUX6 : rauxv_ok m6 (ac_ab F)).
    { eapply (rauxv_ok_frame m m6 (ac_ab F) _ AUX MU6 WM6). eapply Forall_impl; [| exact WD]. intros [l h] X. cbn [fst snd] in *.
      unfold RAUXV_CELL. clear - X CE AL AH AAB AB47 ALO LOSP. lia. }
    set (XL := fun a => fp_strm pv a \/ fp_blks L (def_blks ds) a \/ (exists iv, In iv [(A2 + 16, A2 + 16 + cap)] /\ fst iv <= a < snd iv)).
    assert (XDOM : libdomS LA LBL XL).
    { intros a [Fs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|(iv & Hiv & Ra)]].
      - right. left. exists sblk. split; [exact INsblk|]. unfold fp_strm in Fs. change (Z.of_N SIZEOF_z_stream) with 112 in Fs. clear - Fs SB1 SB2. lia.
      - left. exists blk0. split; [eapply bmap_In; exact Hblk0| exact R0].
      - right. right. destruct Hiv as [<-|[]]. exists (q2, A2, 16400). split; [exact TIN2| cbn in Ra |- *; clear - Ra CAPR; lia]. }
    assert (WX : Forall (fun iv : Z * Z => (forall a, fst iv <= a < snd iv -> lupX (ac_lo F) (ac_sp F) XL a) \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F))
                   (strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + cap)])).
    { apply Forall_app. split.
      - unfold strm_ivls. constructor.
        + left. intros a Ra. right. left. unfold fp_strm. unfold ZSTRM_SIZE in Ra. change (Z.of_N SIZEOF_z_stream) with 112. cbn [fst snd] in Ra. clear - Ra. lia.
        + apply PA_refileOG.blk_ivls_forallG. intros b blk Hb E. left. intros a Ra. right. right. left. exists b, blk.
          split; [exact Hb| split; [exact E| cbn [fst snd] in Ra; clear - Ra; lia]].
      - apply Forall_forall. intros iv Hiv. left. intros a Ra. right. right. right. exists iv. split; [exact Hiv| exact Ra]. }
    assert (PR : rpres (ac_lb F ++ LA ++ LBL) (ac_sp F) (lupX (ac_lo F) (ac_sp F) XL) m m6).
    { eapply (rpres_of_munch st _ (ac_sp F) (ac_lo F) _ _ m m6 HP MU6 WM6); [| exact CE| clear - AL CE LOSP; lia].
      apply Forall_app. split; [exact WX| constructor; [right; cbn [fst snd]; clear; lia| constructor]]. }
    assert (CH6 : arena_chain psegs m6 (mv_arena c) (d_arena d) LA).
    { eapply (arena_chain_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR); [exact CH| intros b Hb; exact Hb]. }
    assert (AEF6 : aef_cells psegs PAEF_BLOCK PAEF_EXT m6 d).
    { eapply (aef_cells_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR); [exact AEF| reflexivity| reflexivity| reflexivity]. }
    assert (SO6 : stdout_file m6 (ps_so st)).
    { eapply (stdout_file_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR). exact SO. }
    assert (PAY6 : bytes_at psegs m6 (ac_pay F) (to_bytes (d_prog d))).
    { eapply (bytes_at_LBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR (ac_buf F));
        [exact INB0| clear - IB1 IB2 IB3; unfold zlength in *; lia| clear - IB1 IB2 IB3; unfold zlength in *; rewrite to_bytes_length; lia| exact PAY]. }
    assert (CFG6 : bytes_at psegs m6 (ac_cfg F) (to_bytes (d_cfg d))).
    { eapply (bytes_at_LBS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR (ac_buf F));
        [exact INB0| exact IB1| clear - IB1 IB2 IB3; unfold zlength in *; rewrite to_bytes_length; lia| exact CFG]. }
    assert (UP6 : stdout_ptr_cells m6).
    { eapply (stdout_ptr_cells_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR). exact UP. }
    assert (UR6 : prelro_cells0 m6).
    { eapply (prelro_cells0_LS (ac_lo F) (ac_sp F) XL st (ac_lb F) LA LBL m m6 HP XDOM CE LOSP PR). exact UR. }
    (* ---- the scratch layer at m6 (11-15 l.852-910) ---- *)
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (SCRapart : forall bt, In bt (scr_tail LA) ->
              Forall (fun iv : Z * Z => blk_addr bt + blk_size bt <= fst iv \/ snd iv <= blk_addr bt) (strm_ivls L pv ds)).
    { intros bt Hbt. unfold strm_ivls. constructor.
      - cbn [fst snd]. unfold ZSTRM_SIZE. pose proof (arena_tail_sepO st (ac_lb F) LA LBL m sblk bt HP INsblk Hbt) as X. clear - X SB1 SB2. lia.
      - apply PA_refileOG.blk_ivls_forallG. intros b0' blk0 Hb0 Hblk0. cbn [fst snd].
        assert (H1 : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; eapply bmap_In; exact Hblk0).
        assert (H2 : In bt (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
        destruct (bptr_eq_dec (blk_id blk0) (blk_id bt)) as [E|NE].
        + pose proof (nodup_map_inj blk_id _ blk0 bt ND H1 H2 E) as <-. exfalso.
          exact (lbl_not_tail st (ac_lb F) LA LBL m blk0 HP ltac:(eapply bmap_In; exact Hblk0) Hbt).
        + pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NE) as X. clear - X. lia. }
    assert (TR56 : forall bt A cs, In bt (scr_tail LA) -> blk_addr bt <= A -> A + Z.of_nat (cells_size cs) <= blk_addr bt + blk_size bt ->
                    (A + Z.of_nat (cells_size cs) <= A2 + 16 \/ A2 + 16 + cap <= A) ->
                    rw_cells psegs m A cs -> rw_cells psegs m6 A cs).
    { intros bt A cs Hbt HX1 HX2 HO H.
      assert (H2 : In bt (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP H2) as (G1' & _ & _ & G4' & _).
      eapply rw_cells_transport; [exact H| exact MU6| exact WM6|]. apply PA_refileOG.disjoint_of_forallG.
      apply Forall_app. split; [apply Forall_app; split|].
      - eapply Forall_impl; [| exact (SCRapart bt Hbt)]. intros [l h] X. cbn [fst snd] in *. clear - X HX1 HX2. lia.
      - constructor; [cbn [fst snd]; clear - HO; lia| constructor].
      - constructor; [cbn [fst snd]; clear - HX2 G4' CE; lia| constructor]. }
    assert (TRS6 : forall A cs, rw_cells psegs m A cs -> AddrP.img_lo <= A -> A + Z.of_nat (cells_size cs) <= AddrP.img_hi -> rw_cells psegs m6 A cs).
    { intros A cs H HX1 HX2.
      eapply rw_cells_transport; [exact H| exact MU6| exact WM6|]. apply PA_refileOG.disjoint_of_forallG.
      eapply Forall_impl; [| exact WD]. intros [l h] X. cbn [fst snd] in *. clear - X HX1 HX2 CE AL AH. lia. }
    assert (SCC6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]).
    { apply TRS6; [exact SCC| unfold PDSL_STATICS; clear; lia| cbn [cells_size csize Nat.add]; unfold PDSL_STATICS; clear; lia]. }
    assert (SCI6 : rw_cells psegs m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { apply TRS6; [exact SCI| unfold PDSL_STATICS; clear; lia| cbn [cells_size csize Nat.add]; unfold PDSL_STATICS; clear; lia]. }
    assert (SCO6 : rw_cells psegs m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { apply TRS6; [exact SCO| unfold PDSL_STATICS; clear; lia| cbn [cells_size csize Nat.add]; unfold PDSL_STATICS; clear; lia]. }
    assert (K16 : rw_cells psegs m6 (A1 + 16) [CB 8192 k1]).
    { eapply (TR56 (q1, A1, 8208)); [exact TIN1| ncbnD; clear; lia| ncbnD; clear; lia| ncbnD; clear - SEP21 CAPR; lia| exact K1]. }
    assert (K36 : rw_cells psegs m6 (B3 + 16) [CB 32768 k3]).
    { eapply (TR56 (q3, B3, 32784)); [exact TIN3| ncbnD; clear; lia| ncbnD; clear; lia| ncbnD; clear - SEP32 CAPR; lia| exact K3]. }
    assert (KB6 : rw_cells psegs m6 (A2 + 16 + cap) [CB (16384 - Z.to_nat cap) kb]).
    { eapply (TR56 (q2, A2, 16400)); [exact TIN2| ncbnD; clear - CAPR; lia| ncbnD; clear - CAPR; lia| right; clear; lia| exact KB]. }
    assert (K26 : exists k2', rw_cells psegs m6 (A2 + 16) [CB 16384 k2']).
    { assert (X : rw_cells psegs m6 (A2 + 16)
                    ([CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (cap - zlength (zr_output zr))) junk']
                     ++ [CB (16384 - Z.to_nat cap) kb])).
      { apply (proj2 (rw_cells_app psegs m6 (A2 + 16) _ _)). split; [exact OUT6|].
        cbn [cells_size csize Nat.add]. replace (A2 + 16 + Z.of_nat (length (zr_output zr) + (Z.to_nat (cap - zlength (zr_output zr)) + 0)))
          with (A2 + 16 + cap) by (clear - OUTR CAPR; zlenD; lia). exact KB6. }
      pose proof (rw_cells_merge psegs m6 (A2 + 16) []
                    [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (cap - zlength (zr_output zr))) junk';
                     CB (16384 - Z.to_nat cap) kb] [] X) as Y. cbn [app cells_size csize cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in Y. rewrite !app_nil_r in Y.
      replace (length (zr_output zr) + (Z.to_nat (cap - zlength (zr_output zr)) + (16384 - Z.to_nat cap + 0)))%nat with 16384%nat in Y
        by (first [apply out_split16384O | symmetry; apply out_split16384O]; [exact OUTR | exact CAPR]).
      eexists; exact Y. }
    destruct K26 as (k2' & K26).
    assert (SCR6 : scratch_ok m6 d LA).
    { unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, q1, q2, q3, q4, A1, A2, B3, B4, k1, k2', k3. split; [exact ELA|].
      split; [exact SCC6|]. split; [exact K16|]. split; [exact K26| exact K36]. }
    (* ==== the slot re-filed with deflate's (z', ds') at hn | DEF_USED (PA_refileOG.refile_def_out_nG; 11-15 l.911-940) ==== *)
    assert (OSC : Forall (fun iv : Z * Z => exists bx, In bx (scr_tail LA) /\ blk_addr bx + 16 <= fst iv /\ snd iv <= blk_addr bx + blk_size bx)
                    [(A2 + 16, A2 + 16 + cap)]).
    { constructor; [exists (q2, A2, 16400); split; [exact TIN2| cbn; clear - CAPR; lia]| constructor]. }
    assert (EGZ : ds_gzhead ds' = ds_gzhead ds) by exact (ZtKeepD.dgm_gzhead _ _ _ _ _ _ ECALL).
    assert (EBLKd : def_blks ds' = def_blks ds) by exact (deflate_gm_blksO _ _ _ _ _ _ ECALL).
    assert (DSTEP : ZtInvU.def_hdr_ok (d_t d) hn ds -> ZtInvU.def_hdr_ok (d_t d) (Z.lor hn DEF_USED) ds').
    { intros D.
      assert (WR : Z.abs (ds_wrap ds') = Z.abs (ds_wrap ds)).
      { lazymatch type of ECALL with DeflateGz.deflate_gm ?g ?s ?cl ?f = _ => pose proof (ZdHdrpApiU.wr_deflate_gm g s cl f) as WR0 end.
        rewrite ECALL in WR0. exact WR0. }
      unfold ZtInvU.def_hdr_ok in D |- *. rewrite EGZ.
      exact (ZdHdrpApiU.DEFF_used_of hn _ ds ds' D HDRP6 WR). }
    assert (NTHn : h_p (nth (N.to_nat slot) (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite <- nthN_nth, NTH; reflexivity).
    assert (BLK' : ZdRdiBlkDefU.dsk_blk ds').
    { lazymatch type of ECALL with DeflateGz.deflate_gm ?g ?s ?cl ?f = _ =>
        pose proof (blk_deflate_gm_r2 g s z cl f ltac:(clear - FLR; lia) RDI
                      (LibRepP.lux_slot_blk LRX (N.to_nat slot) z ds ltac:(clear - SLT; lia) NTHn)) as X end.
      rewrite ECALL in X. cbn [fst] in X. exact X. }
    assert (NIL : rw_cells psegs m (ac_sp F) []) by (apply P_infO_lib.rw_cells_nil17; clear - SPR; lia).
    pose proof (PA_refileOG.refile_def_out_nG srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp
                  F d st m m6 c LA LBL HA errv slot z (zr_strm zr) ds ds' hn (Z.lor hn DEF_USED) pv
                  (strm_ivls L pv ds ++ [(A2 + 16, A2 + 16 + cap)]) [(A2 + 16, A2 + 16 + cap)] (ac_sp F) []
                  AOK V REL WF CH SCR HP LRX AEF SO PAY CFG IB1 IB2 IB3 ERR UP UR AUX DI SLT NTH PWSL
                  (incl_refl _) OSC LOSP NIL ltac:(cbn; clear; lia) MU6 WM6 MI6 ST6 SREP6 EBLKd EGZ DSTEP SCR6 BAND BLK') as RF6.
    cbv zeta in RF6. destruct RF6 as (_ & _ & _ & _ & LRX6).
    (* ==== the continuation ==== *)
    cbv beta iota in K.   (* the destruct ... eqn:ECALL above already put (ds', zr) into K *)
    apply (K m6 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' fc6).
    - exact FRM6.
    - exact RCR.
    - exact CONR.
    - split; [clear; unfold zlength; lia| exact OUTR].
    - exact OUTB.
    - unfold MemInvPcNL. split; [exact V6|]. split; [exact REL|]. split; [exact WF|]. split; [exact BAND6|]. split; [exact CH6|].
      split; [exact SCR6|]. split; [exact HP6|]. split; [exact AEF6|]. split; [exact SO6|]. split; [exact PAY6|]. split; [exact CFG6|].
      split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|]. split; [exact ERR6|]. split; [exact UP6|]. split; [exact UR6|].
      split; [exact MI6|]. split; [exact ST6| exact AUX6].
    - exists HA. exact LRX6.
    - exact CUR6.
    - assert (X : rw_cells psegs m6 (A2 + 16) [CB (length (zr_output zr)) (to_bytes (zr_output zr))])
        by exact (proj1 (proj1 (rw_cells_app psegs m6 (A2 + 16) [CB (length (zr_output zr)) (to_bytes (zr_output zr))] _) OUT6)).
      pose proof (rw_cells_bytes_at _ _ _ _ X) as Xb. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes app] in Xb.
      rewrite app_nil_r in Xb. exact Xb.
    - exact SCI6.
    - exact SCO6.
    - exact (presP_none_supdS F st LA LBL XL m m6 _ HP AOK PR XDOM MU6 WM6 WB).
  Qed.
End DPushSiteProof.
