(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrImageAU DriverAstrSerializationFrameAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2 InflateCarDef.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState FP SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_u32 A_zallocA ASpPresSAU A_hsiteS ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt A_igdwStmt ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateGetDictionary_siteOSAU_proof deflateBound_siteOSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import inflateGetDictionary_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Module ZP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.
Module IG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_igdwStmt.
Module AB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module AMI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module AFI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module PSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.



Lemma img_cellsS : RSTDOUT + 232 <= AddrAUS.img_hi /\ RSTDOUT_BUF + 1024 <= AddrAUS.img_hi
  /\ AddrAUS.img_lo <= RSTDOUT /\ AddrAUS.img_lo <= RSTDOUT_BUF
  /\ AddrAUS.img_lo <= AddrAUS.d_sc_dict /\ AddrAUS.d_sc_dict + 8 <= AddrAUS.img_hi /\ 0 <= AddrAUS.img_lo
  /\ AB.AIMG_HI = AddrAUS.img_hi.
Proof. vm_compute. repeat split; discriminate. Qed.

 
Lemma blk_ivlsS : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ab3_addr blk, ab3_addr blk + ab3_size blk)) ->
  Forall P (ZP.blk_ivlsIA L ids).
Proof.
  intros L ids P. unfold ZP.blk_ivlsIA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

 
Lemma ztinv_carS : forall (d : DS) i z st, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d ->
  (i < length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d))%nat ->
  h_p (nth i (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) h_empty) = Some (DslZlibS.ZO_inf z st) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR st.
Proof.
  intros d i z st H Hi E. pose proof H as (_ & _ & _ & _ & _ & _ & _ & _ & IC & _).
  pose proof (nth_In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) h_empty Hi) as IN.
  exact (cars_car _ (IC _ z st IN E)).
Qed.


Lemma dlen_sliceS {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT} : forall (RNG : EF.footprint) (m : mem) (FB AF : Z),
  FB mod 32 = 0 -> AB.ablk FB (FB + 1024) -> AF <= FB -> FB + 1024 <= AF + AFI.FAKESZ ->
  EF.rng RNG AF AFI.FAKESZ ->
  EF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad AF) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen AFI.FAKESZ) ->
  rw_cells psegsAUS m (shadow_of FB + SAU_IGD_DLEN_SHB) [C1 (Z_to_bv 8 4)] ->
  ShadowWrA.shw psegsAUS m (FB + SAU_DS_LOC) (Z.of_nat SAU_DS_LOCSZ) ->
  ZP.slice_okIA RNG m (FB + SAU_IGD_DLEN_OFF) 4.
Proof.
  intros RNG m FB AF FB32 FKB ZL ZH RF RFS SH4 SHW.
  assert (U66 : u8ro psegsAUS m (shadow_of FB + SAU_IGD_DLEN_SHB) [Z_to_bv 8 4]).
  { pose proof SH4 as [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
  unfold AB.ablk, AB.AIMG_HI, AB.KLS in FKB.
  pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
  unfold SAU_IGD_DLEN_OFF, SAU_IGD_DLEN_SHB, SAU_DS_LOC, SAU_DS_LOCSZ in *.
  unfold ZP.slice_okIA. intros P n H1 H2 H3.
  assert (SP : shadow_of P = shadow_of FB + 66)
    by (rewrite !ShzArithA.shadow_of_div; clear - H1 H2 H3 FB32; Z.div_mod_to_equations; lia).
  split; [| split; [| split]].
  - exists 4. split.
    + unfold shz_last_ok. right. split; [lia|]. clear - H1 H2 H3 FB32. Z.div_mod_to_equations. lia.
    + unfold shz_bytes.
      assert (NS : nshz P n = 1%nat).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 FB32; Z.div_mod_to_equations; lia).
        rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
      rewrite NS. cbn [Nat.pred repeat app]. rewrite SP. exact U66.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
    split; [unfold amem_rng, HIGHMEM_LO, SHB in *; clear - H1 H2 H3 FKB AH; lia|]. split; [lia|].
    exists (64 * (P / 64)), (64 * (P / 64) + 64).
    split; [rewrite Z.mul_comm; apply Z_mod_mult|].
    split; [replace (64 * (P / 64) + 64) with ((P / 64 + 1) * 64) by ring; apply Z_mod_mult|].
    split; [clear - H1 H2 H3; Z.div_mod_to_equations; lia|].
    split; [clear - H1 H2 H3 FB32; Z.div_mod_to_equations; lia|].
    replace (64 * (P / 64) + 64 - 64 * (P / 64)) with 64 by ring.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
    eapply ShadowKitA.shw_sub; [| | | | | exact SHW]; clear - H1 H2 H3 FB32 FKB AH; Z.div_mod_to_equations; lia.
  - eapply EF.rng_sub; [exact RF| unfold AFI.FAKESZ in *; lia| unfold AFI.FAKESZ in *; lia].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
    eapply EF.rng_sub; [exact RFS| |];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, AFI.FAKESZ in *;
      rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      clear - H1 H2 H3 FB32 ZL ZH FKB; Z.div_mod_to_equations; lia.
Qed.

Section IgdSiteSAUProof.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable trepA : mem -> DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : DslZlibS.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state -> Prop.
  Variable gz_rhinvA : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable AI : AMI.AMallocIface.
  #[local] Abbreviation AHEAPa := (AMI.AHEAP AI).
  #[local] Abbreviation CI := (AMI.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA ZiRepA.srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).

  Hypothesis IGDW : IG.inflateGetDictionary_stmtA.
   
  Hypothesis LAWS : lib_lawsA LIB hp.
   
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, AB.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Lemma callpreS : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ist hn pv lo sp STK (ra : word) (fc : bv 32),
    actx_siteA F -> fpA F RNG -> MemInvAo LIB hp AI F RNG d s m c LA LBL errv ->
    librepAx srep_defA ZiRepA.srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA m d (pws c) LA LBL HA ->
    (slot < 16)%N ->
    nthN slot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_h d) h_empty
      = {| h_kind := DslZlib.K_INF; h_p := Some (DslZlibS.ZO_inf z ist); h_n := hn |} ->
    nthN slot (pws c) 0 = pv ->
    ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> ac_sp F - ARM_STACK_A + STK <= sp -> sp + 32 <= ac_sp F ->
    sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> FP.frm0 fc ->
    ZiRepA.srep_infA m (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv z ist
    /\ ZP.zi_preA m lo (wz sp) ra fc STK
    /\ ZP.zi_apartA (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist lo (wz sp)
    /\ ZP.zi_fpA RNG m (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist (wz sp) STK
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR ist
    /\ (exists bi, In bi (A_hsiteS.pay_arenaA LA) /\ pv = ab3_addr bi + 16 /\ 16 + 112 <= ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ist hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & _).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _ & _ & _ & _ & H16 & _ & _ & ZI & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    assert (CARi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR ist).
    { apply (ztinv_carS d (N.to_nat slot) z ist ZI ltac:(rewrite H16; exact HI)).
      rewrite <- nthN_nth, NTH. reflexivity. }
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRI).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply deflateBound_siteOSAU_proof.pay_arena_InSAU; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (inf_blksA ist) -> bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (deflateBound_siteOSAU_proof.bmapA_InSAU _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegsAUS m P n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n
                  /\ EF.rng RNG P n
                  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (deflateBound_siteOSAU_proof.blk_factsSAU AI _ _ _ _ m pb Ab kb P n HP (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact SRI|].
    split.
    { unfold ZP.zi_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegsAUS m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAUS m (ac_sp F - 131072) 131072);
        [lia| lia| lia| lia| lia| exact SZS]. }
    split.
    { unfold ZP.zi_apartA, ZP.strm_ivlsIA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsS. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold ZP.zi_fpA. rewrite unsigned_lit by lia.
      split; [exact FIMG|].
      split; [exact FIMGS|].
      split; [eapply EF.rng_sub; [exact FSTK| lia| lia]|].
      unfold ZP.zi_strm_fpA.
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    split; [exact CARi|].
    exact ILA.
  Qed.
  

  Lemma presS : forall L RNG st F LA LBL (m m' : mem) p3 A3 FB lo sp (X : Z -> Prop),
    AHEAPa L RNG st (LBa F LA LBL) m -> actx_siteA F -> scr_ivsA LA [(A3 + 16, A3 + 16 + 32768)] ->
    In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL) -> In (ds_fkblkA FB) (ac_fk F) ->
    (forall a, FB + SAU_IGD_DLEN_OFF <= a < FB + SAU_IGD_DLEN_OFF + 4 -> X a) ->
    ac_lo F + 4096 <= lo -> sp <= ac_sp F ->
    munch [(A3 + 16, A3 + 16 + 32768); (FB + SAU_IGD_DLEN_OFF, FB + SAU_IGD_DLEN_OFF + 4); (lo, sp)] m m' ->
    wmono psegsAUS m m' -> presFA AI F X m m'.
  Proof.
    intros L RNG st F LA LBL m m' p3 A3 FB lo sp X HP AOK SIV IN3 FBI XD LO SP MU WM a Ha HC.
    split; [| intros Y; apply WM; exact Y].
    apply MU. rewrite Mem.wa_unsigned by lia.
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m _ HP SIV) as [_ SFB _ SFK].
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    pose proof (FKA _ FBI) as FKB. unfold ds_fkblkA in FKB. cbn [AB.ab_addr AB.ab_size] in FKB.
    change (AFI.fk_fsize SAU_DS_FKC) with 1024 in FKB.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3) as (B3a & _ & B3c).
    unfold ab3_addr, ab3_size in B3a, B3c. cbn [fst snd] in B3a, B3c.
    unfold ARM_STACK_A, SAU_IGD_DLEN_OFF in *.
    unfold AB.ablk, AB.AIMG_HI, AB.KLS in B3a, FKB.
    cbn [outside]. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
    -  
      refine (conj _ (conj (fun D => H2 (XD a D)) (conj _ I))); clear - H1 ALO ALS B3c SP; lia.
    -  
      assert (HbL : In b (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (SFB _ b (or_introl eq_refl) HbL) as D1. cbn [fst snd] in D1.
      assert (NE : to_ablock b <> ds_fkblkA FB) by (unfold ds_fkblkA; destruct b as [[p A] n]; discriminate).
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ HbA) (In_LBa_fk _ _ _ _ FBI) NE) as D2.
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP HbA) as (_ & _ & D3).
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size, ds_fkblkA, to_ablock in *. cbn [fst snd AB.ab_addr AB.ab_size] in *.
      change (AFI.fk_fsize SAU_DS_FKC) with 1024 in D2.
      refine (conj _ (conj _ (conj _ I))); clear - Hr D1 D2 D3 ALO LO; lia.
    -  
      pose proof (SFK _ b (or_introl eq_refl) Hb) as D1. cbn [fst snd] in D1.
      pose proof (FKA _ Hb) as FK. unfold AB.ablk, AB.AIMG_HI, AB.KLS in FK.
      refine (conj _ (conj (fun D => NX (XD a D)) (conj _ I))); clear - Hr D1 FK AL ALO LO; lia.
    -  
      pose proof (AMI.AI_aci_img AI iv Hiv) as HI1. unfold AB.AIMG_HI in HI1.
      refine (conj _ (conj _ (conj _ I))); clear - Hr HI1 B3a FKB AL ALO LO; lia.
    -  
      assert (A'0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [clear - H1 ALS ALO AL; lia|].
        pose proof (FKA _ Hb) as FK. unfold AB.ablk, AB.AIMG_HI, AB.KLS in FK.
        clear - Hr FK AL AH. lia. }
      rewrite ShzArithA.shadow_of_div. unfold SHB.
      assert (DV : 0 <= a' / 8 < 2 ^ 44) by (clear - A'0; Z.div_mod_to_equations; lia).
      refine (conj _ (conj _ (conj _ I))); clear - DV B3a FKB AL ALO LO; lia.
  Qed.

  Lemma cb_szS : forall n bs, Z.of_nat (cells_size [CB n bs]) = Z.of_nat n.
  Proof. intros n bs. cbn [cells_size csize]. lia. Qed.

  Theorem inflateGetDictionary_siteOSAU_proof : inflateGetDictionary_siteOSAU_stmt (DriverAstrSerializationFrameAU.with_string LIB) hp AI.
  Proof.
    intros F FB RNG d s m c slot z ist hnv sdict sp frame jl x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
           x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc AOK FP MC FBI FB32 FBN SLT NTH SDC SDR JL SH4 SHW FRM FRMB SP16 SPF
           DEP RA FC.
    apply DriverAstrStreamLawsAU.closed in MC as [MC buffer].
    destruct (proj1 (MemInvAc_iff LIB hp AI F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & (RF1 & RF2 & RF3) & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof img_cellsS as (IC1 & IC2 & IC3 & IC4 & IC5 & IC6 & IC7 & IC8).
     
    pose proof (FKA _ FBI) as FKB0. unfold ds_fkblkA in FKB0. cbn [AB.ab_addr AB.ab_size] in FKB0.
    change (AFI.fk_fsize SAU_DS_FKC) with 1024 in FKB0.
    pose proof FKB0 as FKB. unfold AB.ablk, AB.AIMG_HI, AB.KLS in FKB.
    destruct (AMI.AI_zone AI _ _ _ _ _ HP) as (_ & ZN).
    destruct (ZN SAU_DS_FKC FB (AFI.fk_fsize SAU_DS_FKC) (In_LBa_fk F LA LBL _ FBI)) as (ZL & ZH & _).
    change (AFI.fk_fsize SAU_DS_FKC) with 1024 in ZL, ZH.
     
    destruct VLOC0 as (cf & INF & VSZ).
    pose proof (FKA _ INF) as FKF. cbn [AB.ab_addr AB.ab_size] in FKF. unfold AB.ablk, AB.AIMG_HI, AB.KLS in FKF.
    assert (FS : 1024 <= AFI.fk_fsize cf) by (apply fk_fsize_1024; unfold SAU_V_OFF, SAU_V_SIZE in VSZ; lia).
    assert (DFV : ac_fr F + AFI.fk_fsize cf <= FB \/ FB + 1024 <= ac_fr F).
    { assert (NE : AB.mkABlock (AB.ABFake cf) (ac_fr F) (AFI.fk_fsize cf) <> ds_fkblkA FB).
      { unfold ds_fkblkA. intros E. apply FBN. injection E. intros _ E2 _. symmetry. exact E2. }
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_fk _ _ _ _ INF) (In_LBa_fk _ _ _ _ FBI) NE) as D.
      unfold ds_fkblkA in D. cbn [AB.ab_addr AB.ab_size] in D. change (AFI.fk_fsize SAU_DS_FKC) with 1024 in D. lia. }
    set (pv := nthN slot (pws c) 0).
    assert (SPA : sp + 32 <= ac_sp F) by (unfold SAU_DS_FRAME in SPF; lia).
    destruct (callpreS F RNG d s m c LA LBL errv HA slot z ist hnv pv (ac_lo F + 4096) sp IG.IGDW_STACK_A x1 fc
                AOK FP MO LX SLT NTH eq_refl)
      as (SR & ZP0 & SA & ZF & CARi & (bi & Hbi & Epv & Hni));
      [ lia | unfold IG.IGDW_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia
      | unfold IGD_DEPTH_SAU, IG.IGDW_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, ARM_STACK_A in *; lia
      | unfold IGD_DEPTH_SAU, IG.IGDW_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, ARM_STACK_A in *; lia
      | exact SPA | exact SP16 | exact RA | exact FC | ].
     
    pose proof SCR as (ZI & ZO & ZD & ZW & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3
                       & ELA & SCI & SCO & SCD & SCW & SJ1 & SJ2 & SJ3).
    assert (IN3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity).
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3) as (B3a & B3b & B3c).
    unfold ab3_addr, ab3_size in B3a, B3b, B3c. cbn [fst snd] in B3a, B3b, B3c.
    unfold AB.ablk, AB.AIMG_HI, AB.KLS in B3a.
    assert (ESD : sdict = A3 + 16).
    { pose proof (deflateGetDictionary_siteOSAU_proof.rw_cells_C8_eqG _ _ _ _ SDC SCD) as E. apply (f_equal bv_unsigned) in E.
      rewrite (unsigned_lit sdict) in E by lia. rewrite (unsigned_lit (A3 + 16)) in E by lia. exact E. }
    subst sdict.
    assert (IN3T : In (p3, A3, 32784) (scr_tailA LA)).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (S (length LA0)) by lia.
      rewrite skipn_app, (skipn_all2 LA0) by lia. replace (S (length LA0) - length LA0)%nat with 1%nat by lia.
      cbn [app skipn]. left. reflexivity. }
    assert (SIV : scr_ivsA LA [(A3 + 16, A3 + 16 + 32768)]).
    { intros iv [<- | []]. exists (p3, A3, 32784). unfold ab3_addr, ab3_size. cbn [fst snd].
      split; [exact IN3T|]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m _ HP SIV) as SF.
    pose proof SF as [_ SFB _ SFK].
    pose proof (SFK _ _ (or_introl eq_refl) FBI) as DFB. unfold ds_fkblkA in DFB.
    cbn [fst snd AB.ab_addr AB.ab_size] in DFB. change (AFI.fk_fsize SAU_DS_FKC) with 1024 in DFB.
    pose proof (SFK _ _ (or_introl eq_refl) INF) as DFR. cbn [fst snd AB.ab_addr AB.ab_size] in DFR.
     
    assert (FBH : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b).
    { intros b Hb.
      assert (NE : to_ablock b <> ds_fkblkA FB) by (unfold ds_fkblkA; destruct b as [[p A] n]; discriminate).
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ Hb) (In_LBa_fk _ _ _ _ FBI) NE) as D.
      destruct b as [[p A] n]. unfold ab3_addr, ab3_size, ds_fkblkA, to_ablock in *.
      cbn [fst snd AB.ab_addr AB.ab_size] in *. change (AFI.fk_fsize SAU_DS_FKC) with 1024 in D. lia. }
     
    eapply EF.evtF_mono.
    { eapply (IGDW RNG m (bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA FR fc)
        with (lo := ac_lo F + 4096) (pv := pv) (z := z) (ist := ist)
             (dp := A3 + 16) (lp := FB + SAU_IGD_DLEN_OFF) (dcap := 32768) (junk := j3) (jl := jl).
      1: exact SR. 1: exact ZP0. 1: exact SA. 1: exact ZF. 1: exact CARi. 1: exact SJ3. 1: lia. 1: lia. 1: exact JL.
      1: unfold SAU_IGD_DLEN_OFF; clear - FB32; Z.div_mod_to_equations; lia.
      1: lia. 1: unfold SAU_IGD_DLEN_OFF; lia.
      1: left; unfold ARM_STACK_A in *; lia.
      1: left; unfold SAU_IGD_DLEN_OFF; lia.
       
      1: { assert (HbL : In bi (ac_lb F ++ lib_arenaA LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left; exact (LibRepAP.pay_arenaA_sub LA bi Hbi)).
           assert (HbA : In bi (ac_lb F ++ LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left; apply deflateBound_siteOSAU_proof.pay_arena_InSAU; exact Hbi).
           intros a Ha. unfold SAU_IGD_DLEN_OFF in Ha. split.
           - unfold fp_strmA. intros Pa.
             pose proof (SFB _ bi (or_introl eq_refl) HbL) as D1. pose proof (FBH bi HbA) as D2. cbn [fst snd] in D1.
             unfold ab3_addr, ab3_size in *. clear - Pa Ha D1 D2 Epv Hni. lia.
           - intros (b & blk & Hb & E & Pa).
             pose proof (deflateBound_siteOSAU_proof.bmapA_InSAU _ _ _ _ E) as INL.
             assert (HbL2 : In blk (ac_lb F ++ lib_arenaA LA ++ LBL))
               by (apply in_or_app; right; apply in_or_app; right; exact INL).
             assert (HbA2 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INL).
             pose proof (SFB _ blk (or_introl eq_refl) HbL2) as D1. pose proof (FBH blk HbA2) as D2. cbn [fst snd] in D1.
             clear - Pa Ha D1 D2. lia. }
      1: { unfold SAU_IGD_DLEN_OFF. cbn [fst snd] in DFB. clear - DFB. lia. }
      1: { unfold ZP.slice_okIA. intros P n X1 X2 X3.
           apply (deflateBound_siteOSAU_proof.blk_factsSAU AI _ _ _ _ m p3 A3 32784 P n HP (In_LBa_l _ _ _ _ IN3));
             [clear - X1; lia| clear - X2; lia| exact X3]. }
      1: exact (dlen_sliceS RNG m FB (AB.al_fake (ac_L F)) FB32 FKB0 ZL ZH RF1 RF2 SH4 SHW).
    }
     
    intros ms'. unfold igd_postOSAU.
    destruct (InflateApi2.inflateGetDictionary_m ist) as [rcv dd] eqn:EGD.
    intros POST. cbv beta iota in POST |- *.
    unfold ZP.zi_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & STK' & SZ' & SR' & DL' & ZL' & FB' & junk' & DJ').
    unfold SAU_IGD_DLEN_OFF in *.
    unfold ARM_STACK_A, IGD_DEPTH_SAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SAU_DS_FRAME in *.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    rewrite USP in MU, STK', SZ'. cbn [app] in MU.
     
    assert (STK2 : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsAUS m (ac_lo F) (ac_lo F + 4096) (ac_sp F) STK0 ltac:(lia)) as [SB SR0].
      destruct (stk_split psegsAUS m (ac_lo F + 4096) sp (ac_sp F) SR0 ltac:(lia)) as [_ ST3].
      apply (stk_merge psegsAUS m' (ac_lo F) (ac_lo F + 4096) (ac_sp F)); [| | lia].
      - eapply stk_transport_disjoint; [exact SB| exact MU| exact WM|]. cbn [disjoint_from].
        refine (conj _ (conj _ (conj _ I))); clear - B3a FKB AL ALO; lia.
      - apply (stk_merge psegsAUS m' (ac_lo F + 4096) sp (ac_sp F)); [exact STK'| | lia].
        eapply stk_transport_disjoint; [exact ST3| exact MU| exact WM|]. cbn [disjoint_from].
        refine (conj _ (conj _ (conj _ I))); clear - B3c FKB ZH AL ALO ALS DEP; lia. }
     
    assert (DIMG : disjoint_from [(A3 + 16, A3 + 16 + 32768); (FB + 528, FB + 528 + 4); (ac_lo F + 4096, sp)]
                     AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)).
    { cbn [disjoint_from]. refine (conj _ (conj _ (conj _ I))); clear - B3a FKB AL ALO IC7; lia. }
    assert (SO2 : stdout_file m' (psa_so s)).
    { eapply PSP.stdout_file_munchA; [exact SO| exact MU| |]; cbn [disjoint_from];
        refine (conj _ (conj _ (conj _ I))); clear - B3a FKB AL ALO; lia. }
    assert (SZ2 : stk_shz0 psegsAUS m' (ac_sp F) 131072).
    { unfold stk_shz0 in *.
      eapply (A_u32.shz0_munch psegsAUS _ m m'); [| | | | exact SZS| exact MU].
      - clear - ALS ALO AL; lia.
      - clear - AAB AB47; lia.
      - lia.
      - intros x Hx. unfold SHB, HIGHMEM_LO in Hx.
        cbn [outside]. refine (conj _ (conj _ (conj _ I))); clear - Hx B3a FKB ALO AL; lia. }
    assert (V2 : VAT psegsAUS m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      cbn [disjoint_from]. unfold V_A, SAU_V_OFF, VSIZE.
      refine (conj _ (conj _ (conj _ I))); clear - DFR DFV FKF FS ALO AL; lia. }
    assert (SCR2 : scratch_okA m' d LA).
    { assert (IN1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
      assert (IN2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN1) as (B1a & _ & B1c).
      pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN2) as (B2a & _ & B2c).
      unfold ab3_addr, ab3_size in B1a, B1c, B2a, B2c. cbn [fst snd] in B1a, B1c, B2a, B2c.
      pose proof (FBH _ IN1) as F1. pose proof (FBH _ IN2) as F2.
      unfold ab3_addr, ab3_size in F1, F2. cbn [fst snd] in F1, F2.
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ IN1) (In_LBa_l _ _ _ _ IN3) ltac:(unfold to_ablock; discriminate)) as D13.
      pose proof (blkA_disjoint AI _ _ _ _ _ _ _ _ _ HP (In_LBa_l _ _ _ _ IN2) (In_LBa_l _ _ _ _ IN3) ltac:(unfold to_ablock; discriminate)) as D23.
      unfold to_ablock in D13, D23. cbn [fst snd AB.ab_addr AB.ab_size] in D13, D23.
      assert (E32 : (length dd + Z.to_nat (32768 - ZIface.zlength dd))%nat = 32768%nat).
      { apply Nat2Z.inj. rewrite Nat2Z.inj_add, Z2Nat.id by (clear - ZL'; lia).
        unfold ZIface.zlength. change (Z.of_nat 32768) with 32768. ring. }
      pose proof (deflateGetDictionary_siteOSAU_proof.rw_cells_CB2G _ _ _ _ _ _ DJ') as DJ2. rewrite E32 in DJ2.
      split; [exact ZI|]. split; [exact ZO|]. split; [exact ZD|]. split; [exact ZW|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, (to_bytes dd ++ junk'). split; [exact ELA|].
      split; [eapply rw_cells_transport; [exact SCI| exact MU| exact WM|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ (conj _ I))); clear - B3a FKB ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SCO| exact MU| exact WM|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ (conj _ I))); clear - B3a FKB ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SCD| exact MU| exact WM|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ (conj _ I))); clear - B3a FKB ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SCW| exact MU| exact WM|]; cbn [disjoint_from cells_size csize Nat.add];
              refine (conj _ (conj _ (conj _ I))); clear - B3a FKB ALO AL; lia|].
      split; [eapply rw_cells_transport; [exact SJ1| exact MU| exact WM|]; rewrite cb_szS; change (Z.of_nat 8192) with 8192;
              cbn [disjoint_from]; refine (conj _ (conj _ (conj _ I))); clear - D13 F1 B1c ALO; lia|].
      split; [eapply rw_cells_transport; [exact SJ2| exact MU| exact WM|]; rewrite cb_szS; change (Z.of_nat 16384) with 16384;
              cbn [disjoint_from]; refine (conj _ (conj _ (conj _ I))); clear - D23 F2 B2c ALO; lia|].
      exact DJ2. }
    assert (SYS2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_t d)))
      by (eapply PSP.sys_cells_imgSAU; [exact SYS| exact MU| exact DIMG]).
    assert (SBUF2 : sbufs_cellsA m') by (eapply PSP.sbufs_cellsA_img; [exact SBUF| exact MU| exact DIMG]).
    assert (WARM : warmLA F FB [(A3 + 16, A3 + 16 + 32768); (FB + 528, FB + 528 + 4); (ac_lo F + 4096, sp)]
                     [(A3 + 16, A3 + 16 + 32768)]).
    { apply warmLA_cons_scr; [left; reflexivity|].
      apply warmLA_cons_loc; [unfold SAU_DS_LOC; lia| unfold SAU_DS_FKN; lia|].
      apply warmLA_cons_stk; [lia| lia| apply warmLA_nil]. }
    assert (MC' : MemInvAc LIB hp AI F RNG d s m' c).
    { exact (minvc_close_armLA LIB hp AI (ll_frameA _ _ LAWS) (ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
               F FB RNG d d s s m m' _ _ c c LA LBL errv MO AOK FBI FB32 FBN MU WM WARM SIV MI' STK2 SO2 eq_refl SZ2
               SCR2 V2 REL WF eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
               SYS2 SBUF2 GZ). }
     
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|]. split.
    { apply DriverAstrStreamLawsAU.closed. split;[exact MC'|].
      eapply DriverAstrImageAU.preserved;[exact MU|exact WM|exact DIMG|exact buffer]. }
    split; [exact DL'|].
    split.
    {  
      eapply rw_cells_transport; [exact SH4| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
      rewrite ShzArithA.shadow_of_div. unfold SHB, SAU_IGD_DLEN_SHB.
      assert (DV : 0 <= FB / 8 < 2 ^ 44 - 2 ^ 20) by (clear - FKB AH; Z.div_mod_to_equations; lia).
      refine (conj _ (conj _ (conj _ I))); clear - DV B3a FKB ALO AL; lia. }
    split; [exact ZL'|]. split; [exact FB'|].
    split.
    { eapply rw_cells_transport; [exact SCD| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add].
      refine (conj _ (conj _ (conj _ I))); clear - B3a FKB ALO AL; lia. }
    split.
    { destruct DJ' as [[_ (BA0 & BA1 & BA)] _]. cbn [cells_bytes cbytes] in BA1, BA.
      split; [exact BA0|]. split; [rewrite !length_app in BA1; clear - BA1; lia|].
      intros i Hi. rewrite (BA i ltac:(rewrite !length_app; clear - Hi; lia)). rewrite nth_error_app1 by exact Hi. reflexivity. }
    split.
    { eapply rw_cells_transport; [exact FRM| exact MU| exact WM|]. cbn [disjoint_from].
      refine (conj _ (conj _ (conj _ I))); clear - B3c FKB ZH AL ALO ALS DEP; lia. }
    exact (presS _ _ _ F LA LBL m m' p3 A3 FB (ac_lo F + 4096) sp
             (fun a => FB + 528 <= a < FB + 528 + 4) HP AOK SIV IN3 FBI (fun a Ha => Ha) ltac:(lia) ltac:(lia) MU WM).
  Qed.
End IgdSiteSAUProof.
