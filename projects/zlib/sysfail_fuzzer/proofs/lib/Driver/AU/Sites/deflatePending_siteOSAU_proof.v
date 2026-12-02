(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState PropExec FP Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg RTlsA StdioFilesA ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA ShadowKitA A_u32 ASpKitSAU ASpPresSAU ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateBound_siteOSAU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import deflatePending_siteOSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation FAKESZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ.



Lemma cell_sliceSAU : forall RNG (m : mem) (al FB p : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG al FAKESZ ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad al)
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen FAKESZ) ->
  0 <= al -> al <= FB -> FB + 1024 <= al + FAKESZ -> FB mod 32 = 0 ->
  ((0 <= FB /\ FB + 1024 <= SHB) \/ (HIGHMEM_LO <= FB /\ FB + 1024 <= 2 ^ 47)) ->
  FB + SAU_DS_LOC <= p -> p + 4 <= FB + SAU_DS_FKN - 32 -> p mod 4 = 0 ->
  shz psegsAUS m p 4 -> shw psegsAUS m FB SAU_DS_FKN ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA RNG m p 4.
Proof.
  intros RNG m al FB p RF RFS A0 AL AH F32 AM L1 L2 P4 SZ SHW.
  unfold SAU_DS_LOC, SAU_DS_FKN, FAKESZ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
  destruct SZ as (r & RL & RB).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.slice_okA. intros P n H1 H2 H3.
  assert (SP : shadow_of P = shadow_of p)
    by (rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
  assert (N1 : nshz P n = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (E8 : (P + n - 1) / 8 = P / 8) by (clear - H1 H2 H3 P4; Z.div_mod_to_equations; lia).
    rewrite E8. replace (P / 8 - P / 8 + 1) with 1 by lia. reflexivity. }
  assert (N2 : nshz p 4 = 1%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    assert (E8 : (p + 4 - 1) / 8 = p / 8) by (clear - P4; Z.div_mod_to_equations; lia).
    rewrite E8. replace (p / 8 - p / 8 + 1) with 1 by lia. reflexivity. }
  assert (WL : FB <= 64 * (P / 64) /\ 64 * (P / 64) + 64 <= FB + 864)
    by (clear - H1 H2 H3 F32 L1 L2 P4; Z.div_mod_to_equations; lia).
  split; [| split; [| split]].
  - exists r. split.
    + unfold shz_last_ok in RL |- *. destruct RL as [R0|(R1 & R2)]; [left; exact R0|].
      right. split; [exact R1|]. clear - H1 H2 H3 P4 R2. Z.div_mod_to_equations. lia.
    + unfold shz_bytes in RB |- *. rewrite N1, SP. rewrite N2 in RB. exact RB.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
    split; [unfold amem_rng; clear - H1 H2 H3 L1 L2 AM; unfold SHB, HIGHMEM_LO in *; lia|]. split; [lia|].
    exists (64 * (P / 64)), (64 * (P / 64) + 64).
    split; [rewrite Z.mul_comm; apply Z_mod_mult|].
    split; [replace (64 * (P / 64) + 64) with ((P / 64 + 1) * 64) by ring; apply Z_mod_mult|].
    split; [clear - H1 H2 H3; Z.div_mod_to_equations; lia|].
    split; [clear - H1 H2 H3 P4 L1 L2; Z.div_mod_to_equations; lia|].
    replace (64 * (P / 64) + 64 - 64 * (P / 64)) with 64 by ring.
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub; [| | | | | exact SHW];
      clear - WL AM; unfold SHB, HIGHMEM_LO in AM; lia.
  - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RF| |]; clear - H1 H2 H3 AL AH L1 L2; lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RFS| |];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
      rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      clear - H1 H2 H3 A0 AL AH F32 L1 L2 P4 WL; Z.div_mod_to_equations; lia.
Qed.

Section DPendSiteSAUProof.
  Context {rc : runConstT}.
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable gz_defrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrepA : mem -> (N -> option ablk3) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinvA : mem -> (N -> option ablk3) -> Z -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.librepA srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA).
  #[local] Abbreviation LBa := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.LBa.

   
  Hypothesis PEND : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmt2A.deflatePending_stmtA.
  Hypothesis SREP_DA : forall m L HA pv z ds,
    srep_defA m L HA pv z ds <-> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA m L HA pv z ds.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lib_lawsA LIB hp.
  Hypothesis GS_FRAME : forall m m', glob_shzSAU m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges CI a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAUS m (Mem.wa (shadow_of a)) <> None -> wview psegsAUS m' (Mem.wa (shadow_of a)) <> None)) ->
    glob_shzSAU m'.
  Hypothesis ACI_FILE : exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.

   
  Lemma fbk_apartSAU : forall L RNG st F LA LBL m FB b,
    AHEAPa L RNG st (LBa F LA LBL) m -> In (ds_fkblkA FB) (ac_fk F) -> In b (ac_lb F ++ LA ++ LBL) ->
    ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b.
  Proof.
    intros L RNG st F LA LBL m FB b HP INF Hb.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_l _ _ _ _ Hb)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_fk F LA LBL _ INF)
                ltac:(unfold to_ablock, ds_fkblkA; discriminate)) as [D|D];
      unfold to_ablock, ds_fkblkA in D;
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D;
      unfold ab3_addr, ab3_size; change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in D; lia.
  Qed.

  

  Lemma fb_factsSAU : forall F RNG st LA LBL m FB,
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F -> In (ds_fkblkA FB) (ac_fk F) -> FB <> ac_fr F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F) <= FB
    /\ FB + 1024 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F) + FAKESZ
    /\ AddrAUS.img_hi <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ac_L F)
    /\ FB + 1024 <= ATOP
    /\ ((0 <= FB /\ FB + 1024 <= SHB) \/ (HIGHMEM_LO <= FB /\ FB + 1024 <= 2 ^ 47))
    /\ (V_A F + SAU_V_SIZE <= FB \/ FB + 1024 <= V_A F).
  Proof.
    intros F RNG st LA LBL m FB HP AOK INF NE.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INC & VS) & _).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_fk F LA LBL _ INF) as INL.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_zone AI _ _ _ _ _ HP) as (_ & ZN).
    pose proof (ZN _ _ _ INL) as (Z1 & Z2 & Z3).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & _ & _ & _ & _ & LY1 & LY2).
    pose proof (FKA _ INF) as FK. unfold ds_fkblkA in FK.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in FK.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in Z2, FK.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (DV : V_A F + SAU_V_SIZE <= FB \/ FB + 1024 <= V_A F).
    { assert (NEB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake cf) (ac_fr F)
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize cf) <> ds_fkblkA FB)
        by (unfold ds_fkblkA; intros E; injection E; intros; apply NE; symmetry; assumption).
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.In_LBa_fk F LA LBL _ INC) INL NEB) as [D|D];
        unfold ds_fkblkA in D;
        cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size] in D;
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize SAU_DS_FKC) with 1024 in D;
        unfold V_A, SAU_V_OFF, SAU_V_SIZE in *; lia. }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in FK, LY1.
    unfold FAKESZ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *.
    unfold SHB, HIGHMEM_LO.
    refine (conj Z1 (conj Z2 (conj LY1 (conj _ (conj _ DV))))); lia.
  Qed.

   
  Lemma pres_dpdSAU : forall RNG st F LA LBL m m' FB pp pb lo sp (X : Z -> Prop),
    AHEAPa (ac_L F) RNG st (LBa F LA LBL) m -> actx_siteA F -> In (ds_fkblkA FB) (ac_fk F) -> FB <> ac_fr F ->
    FB <= pp -> pp + 4 <= FB + 1024 -> FB <= pb -> pb + 4 <= FB + 1024 ->
    ac_lo F + 4096 <= lo -> sp <= ac_sp F ->
    (forall a, pp <= a < pp + 4 -> X a) -> (forall a, pb <= a < pb + 4 -> X a) ->
    munch ([(pp, pp + 4); (pb, pb + 4)] ++ [(lo, sp)]) m m' ->
    wmono psegsAUS m m' -> presFA AI F X m m'.
  Proof.
    intros RNG st F LA LBL m m' FB pp pb lo sp X HP AOK INF NE L1 L2 L3 L4 LO SP XD1 XD2 MU WM a Ha HC.
    split; [| intros Y; apply WM; exact Y].
    apply MU. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & _).
    destruct (fb_factsSAU F RNG st LA LBL m FB HP AOK INF NE) as (FZ1 & _ & IH & FT & AM & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_A in *.
    cbn [outside app]. unfold aclientA in HC.
    destruct HC as [[H1 H2]|[(b & Hb & Hr)|[(b & Hb & Hr & NX)|[[(iv & Hiv & Hr) _]|(a' & Ha' & NX & ->)]]]].
    - refine (conj (fun D => H2 (XD1 a D)) (conj (fun D => H2 (XD2 a D)) (conj _ I))); clear - H1 ALO ALS SP; lia.
    - assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
      pose proof (fbk_apartSAU _ _ _ F LA LBL m FB b HP INF HbA) as D2.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m _ HP HbA) as (_ & _ & D3).
      clear - Hr D2 D3 ALO LO L1 L2 L3 L4. refine (conj _ (conj _ (conj _ I))); lia.
    - pose proof (FKA _ Hb) as FK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FK.
      refine (conj (fun D => NX (XD1 a D)) (conj (fun D => NX (XD2 a D)) (conj _ I))); clear - Hr FK AL ALO LO; lia.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in HI1.
      refine (conj _ (conj _ (conj _ I))); clear - Hr HI1 IH FZ1 AL ALO LO L1 L3 FT; lia.
    - assert (A'0 : 0 <= a' < 2 ^ 47).
      { destruct Ha' as [H1|(b & Hb & Hr)]; [clear - H1 ALS ALO AL; lia|].
        pose proof (FKA _ Hb) as FK.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FK.
        clear - Hr FK AL AH. lia. }
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div. unfold SHB in *.
      assert (DV : 0 <= a' / 8 < 2 ^ 44) by (clear - A'0; Z.div_mod_to_equations; lia).
      unfold HIGHMEM_LO in *.
      refine (conj _ (conj _ (conj _ I))); clear - DV AM AL ALO LO L1 L2 L3 L4; unfold SHB, HIGHMEM_LO in *; lia.
  Qed.

  Theorem deflatePending_siteOSAU_proof : deflatePending_siteOSAU_stmt LIB hp AI.
  Proof.
    intros F FB RNG d s m c frame slot z ds hnv pp pb jp jb
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK ES1 FP MC FBI FB32 FBN FRM FSZ SLT NTH L1 L2 L3 L4 P4 Q4 APT CP CB SZp SZb SHW RA FC.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff LIB hp AI F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LRp & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN & ERRV & SYS & SBUF & GZ).
    fold (LBa F LA LBL) in HP.
    destruct LRp as (HA & LX).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC & _).
    pose proof FP as (_ & _ & _ & _ & (RFK & RFKS & _) & _).
    destruct (fb_factsSAU F RNG (psa_m s) LA LBL m FB HP AOK FBI FBN) as (FZ1 & FZ2 & IMGF & FTOP & FAM & FV).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (pv := nthN slot (pws c) 0).
    set (sp := ac_s1 F).
    assert (ESP : ac_sp F = sp + SAU_DS_FRAME) by exact ES1.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateBound_siteOSAU_proof.callpreSAU srep_defA srep_infA trepA tfpA gz_defrepA gz_infrepA gz_rhinvA hp AI SREP_DA
                F RNG d s m c LA LBL errv HA slot z ds hnv pv (ac_lo F + 4096) sp x1 fc AOK FP MO LX SLT NTH eq_refl
                eq_refl ESP RA FC) as (SR & ZP & SA & ZF).
    unfold SAU_DS_LOC, SAU_DS_FKN in L1, L2, L3, L4.
    assert (DFB : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= FB \/ FB + 1024 <= ab3_addr b)
      by (intros b Hb; exact (fbk_apartSAU _ _ _ F LA LBL m FB b HP FBI Hb)).
    unfold ARM_STACK_A, SAU_DS_FRAME in *.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { eapply (PEND RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (d_blocks d) LBL) HA m FR fc)
        with (lo := ac_lo F + 4096) (pv := pv) (z := z) (ds := ds) (pendc := pp) (bitsc := pb) (jp := jp) (jb := jb).
      1: exact SR. 1: exact ZP. 1: exact SA. 1: exact ZF. 1: exact CP. 1: exact CB. 1: exact P4. 1: exact Q4.
      1: clear - IMGF FZ1 L1; lia. 1: clear - IMGF FZ1 L3; lia.
      1: left; clear - L2 FTOP ALO; lia. 1: left; clear - L4 FTOP ALO; lia.
      1: exact APT.
      1: { pose proof LX as (_ & (_ & SLOTS) & _).
           assert (HI : (N.to_nat slot < 16)%nat) by lia.
           pose proof (SLOTS (N.to_nat slot) HI) as SRL. rewrite <- !nthN_nth, NTH in SRL. fold pv in SRL.
           unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in SRL.
           cbn [h_kind h_p h_n OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.kind_ofA] in SRL.
           destruct SRL as (_ & _ & (bi & Hbi & Epv & Hni) & _).
           assert (HbiA : In bi (ac_lb F ++ LA ++ LBL))
             by (apply in_or_app; right; apply in_or_app; left;
                 apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateBound_siteOSAU_proof.pay_arena_InSAU; exact Hbi).
           intros a Ha. split.
           - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA. intros Pa.
             pose proof (DFB bi HbiA) as D2. clear - Pa Ha D2 Epv Hni L1 L2 L3 L4. lia.
           - intros (b & blk & Hb & E & Pa).
             pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.deflateBound_siteOSAU_proof.bmapA_InSAU _ _ _ _ E) as INL.
             assert (HbA2 : In blk (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact INL).
             pose proof (DFB blk HbA2) as D2. clear - Pa Ha D2 L1 L2 L3 L4. lia. }
      1: { eapply cell_sliceSAU; [exact RFK| exact RFKS| | exact FZ1| exact FZ2| exact FB32| exact FAM
                                 | unfold SAU_DS_LOC; lia| unfold SAU_DS_FKN; lia| exact P4| exact SZp| exact SHW].
           clear - IMGF. lia. }
      1: { eapply cell_sliceSAU; [exact RFK| exact RFKS| | exact FZ1| exact FZ2| exact FB32| exact FAM
                                 | unfold SAU_DS_LOC; lia| unfold SAU_DS_FKN; lia| exact Q4| exact SZb| exact SHW].
           clear - IMGF. lia. } }
    intros ms'. unfold dpd_postSAU.
    destruct (deflatePending14_m ds) as [[rcv pending] bits] eqn:EPD.
    intros POST. cbv beta iota in POST |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdStmtA.zd_retA in POST.
    destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc' & m' & EMS & FC' & RCV
                      & MU & WM & MI' & RT' & ST' & SZ' & SR' & PND & BTS & CP' & CB').
    assert (USP : bv_unsigned (wz sp) = sp)
      by (apply unsigned_lit; clear - ALO ALS AAB AB47 AL ESP; unfold sp in *; lia).
    rewrite USP in MU, ST', SZ'.
    assert (DJ : forall A n, 0 <= n -> A + n <= FB \/ FB + 1024 <= A -> A + n <= ac_lo F + 4096 \/ sp <= A ->
                 disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(ac_lo F + 4096, sp)]) A n).
    { clear - L1 L2 L3 L4 ALO ALS ESP. intros A n N0 H1 H2. cbn [disjoint_from app].
      refine (conj _ (conj _ (conj _ I))); lia. }
    assert (IMG : forall A n, 0 <= n -> A + n <= AddrAUS.img_hi ->
                  disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(ac_lo F + 4096, sp)]) A n)
      by (clear - DJ IMGF FZ1 ALO AL; intros A n N0 H; apply DJ; [exact N0| left; lia| left; lia]).
    assert (STK' : stk psegsAUS m' (ac_lo F) (ac_sp F)).
    { assert (B1 : ac_lo F <= sp <= ac_sp F) by (clear - ALO ALS ESP; lia).
      assert (B2 : ac_lo F <= ac_lo F + 4096 <= sp) by (clear - ALO ALS ESP; lia).
      assert (B3 : FB + 1024 <= ac_lo F) by (clear - FTOP ALO; lia).
      destruct (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) STK0 ltac:(clear - B1; lia)) as [SB SU].
      destruct (stk_split psegsAUS m (ac_lo F) (ac_lo F + 4096) sp SB ltac:(clear - B2; lia)) as [SB0 _].
      apply (stk_merge psegsAUS m' (ac_lo F) sp (ac_sp F)); [| | clear - B1; lia].
      - apply (stk_merge psegsAUS m' (ac_lo F) (ac_lo F + 4096) sp); [| exact ST' | clear - B2; lia].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SB0| exact MU| exact WM|].
        apply DJ; clear - B2 B3; lia.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stk_munchA; [exact SU| exact MU| exact WM|].
        apply DJ; clear - B1 B3; lia. }
    assert (SO' : stdout_file m' (psa_so s)).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.stdout_file_munchA; [exact SO| exact MU| |];
        apply IMG; [lia| | lia| ]; (intro X; vm_compute in X; discriminate X). }
    assert (SZS' : stk_shz0 psegsAUS m' (ac_sp F) 131072).
    { unfold stk_shz0 in *.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m m'); [| | | | exact SZS| exact MU].
      - lia.
      - lia.
      - lia.
      - intros x Hx. unfold SHB, HIGHMEM_LO in *.
        cbn [outside app]. refine (conj _ (conj _ (conj _ I))); lia. }
    assert (V' : VAT psegsAUS m' (V_A F) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. rewrite vcells_size.
      destruct VLOC as (cf & INF & FS). pose proof (FKA _ INF) as FBK. cbn in FBK.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in FBK.
      apply DJ; unfold V_A, SAU_V_OFF, SAU_V_SIZE, VSIZE in *; lia. }
    assert (BLKD : forall b, In b LA -> disjoint_from ([(pp, pp + 4); (pb, pb + 4)] ++ [(ac_lo F + 4096, sp)]) (ab3_addr b) (ab3_size b)).
    { intros b Hb.
      assert (HbA : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ F LA LBL m b HP HbA) as (_ & B1 & BB).
      apply DJ; [lia| exact (DFB b HbA)| lia]. }
    assert (SCR' : scratch_okA m' d LA).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpKitSAU.scratch_okA_munchD _ m m' d d LA SCR eq_refl MU);
        [apply IMG; [lia| intro X; vm_compute in X; discriminate X] .. | exact BLKD]. }
    assert (SYS' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.TrampSysStmtSAU.sys_cells m' (zt_sys (d_t d))).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sys_cells_imgSAU; [exact SYS| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (SBUF' : sbufs_cellsA m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.sbufs_cellsA_img; [exact SBUF| exact MU|].
      apply IMG; [intro X; vm_compute in X; discriminate X| lia]. }
    assert (MC' : MemInvAc LIB hp AI F RNG d s m' c).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.minvc_close_armLA LIB hp AI
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_frameA _ _ LAWS)
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.ll_vmA _ _ LAWS) GS_FRAME ACI_FILE ACI_BUF
                F FB RNG d d s s m m' _ [] c c LA LBL errv);
        [exact MO| exact AOK| exact FBI| exact FB32| exact FBN| exact MU| exact WM| | | exact MI'| exact STK'| exact SO'
        | reflexivity| exact SZS'| exact SCR'| exact V'| exact REL| exact WF| reflexivity .. | exact SYS'| exact SBUF'| exact GZ].
      - cbn [app].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_loc; [unfold SAU_DS_LOC; lia| unfold SAU_DS_FKN; lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_loc; [unfold SAU_DS_LOC; lia| unfold SAU_DS_FKN; lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_cons_stk; [lia| lia|].
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.warmLA_nil.
      - intros iv []. }
    assert (FRK : rw_cells psegsAUS m' sp frame).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.rw_cells_munchD; [exact FRM| exact MU| apply DJ; lia]. }
    exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, fc', m'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact RCV|]. split; [exact PND|]. split; [exact BTS|].
    split; [exact MC'|]. split; [exact CP'|]. split; [exact CB'|].
    split.
    { exact (pres_dpdSAU RNG (psa_m s) F LA LBL m m' FB pp pb (ac_lo F + 4096) sp
               (fun a => pp <= a < pp + 4 \/ pb <= a < pb + 4)
               HP AOK FBI FBN ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
               (fun a Ha => or_introl Ha) (fun a Ha => or_intror Ha) MU WM). }
    split.
    { eapply munch_weaken; [| exact MU]. intros x Hx. cbn [outside app] in Hx |- *.
      destruct Hx as (X1 & X2 & X3 & _). refine (conj X1 (conj X2 (conj _ I))). clear - X3. lia. }
    split; [exact WM| exact FRK].
  Qed.
End DPendSiteSAUProof.
