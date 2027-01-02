(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateCarDef InflAdlerCk.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require CkModel CkMathCrc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAShadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require CkLayerA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepLawsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_pureA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wKitA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_isdF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_isdKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiSetdictU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation ZA0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA).
Local Notation ZF0 := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.HKA_FA).

 
Lemma isd_bpre_ofA : forall (m m1 : mem) lo sp pv S zah zfh mode last wrap hd fl dm ck rqw ipad junk
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isdF.isdA_post m m1 lo sp pv S zah zfh mode last wrap hd fl dm ck rqw ipad junk x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isdF.isdA_pre m lo sp pv S zah zfh mode last wrap hd fl dm ck rqw ipad -> wrap < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isdF.isdA_bpre m1 lo sp pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad.
Proof.
  intros m m1 lo sp pv S zah zfh mode last wrap hd fl dm ck rqw ipad junk x1 x8 x9 x18 x19 x20 x21 x22 x23
    (_ & _ & MI & RT & ST & FR & _ & HC & _ & SZS) (_ & _ & _ & _ & _ & _ & _ & _ & _ & MR & WR & LR & HR & FLR & DMR & CKR) W31.
  unfold isdA_bpre. repeat (split; [eassumption|]). split; [lia|].
  exact (conj LR (conj HR (conj FLR (conj DMR CKR)))).
Qed.

 
Lemma ck_buf_ofI : forall RNG (m : mem) A bs,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAShadow.zb bs) -> Forall (fun b => 0 <= b < 256) bs -> 1 <= A -> A + Z.of_nat (length bs) <= 2^47 ->
  (1 <= Z.of_nat (length bs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m A (Z.of_nat (length bs))) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG A (Z.of_nat (length bs)) ->
  (1 <= Z.of_nat (length bs) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG A (Z.of_nat (length bs))) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAShadow.ck_buf RNG m A bs.
Proof.
  intros RNG m A bs B F A1 AT SZ R WS.
  split; [exact B|]. split; [exact F|].
  destruct (Z.lt_ge_cases 0 (Z.of_nat (length bs))) as [Lp|L0].
  - split; [apply CkLayerA.unpoisoned_of_shz; [lia| lia| lia| apply SZ; lia]|]. split; [exact R|].
    intros Hlt. pose proof (WS ltac:(lia)) as W. unfold CalleeF6a.win_shad_rng in W.
    eapply rng_sub; [exact W| |];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
      rewrite ?Z.shiftr_div_pow2 by (Z.div_mod_to_equations; lia); change (2 ^ 3) with 8; Z.div_mod_to_equations; lia.
  - split; [split; [lia| split; [lia| intros G Hlt; lia]]|]. split; [exact R| intros Hlt; lia].
Qed.

 
Local Transparent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iadler32_upd.
Lemma isd_adlerA : forall dc, Forall (fun b => 0 <= b < 256) dc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks.CkModel.adler32_z_model 1 dc = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iadler32_upd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iadler32_init dc.
Proof. intros dc BR. unfold iadler32_init. apply InflAdlerCk.adler32_z_model_exact; [lia| exact BR]. Qed.

 
Lemma shz_keep_allA : forall (m m' : mem) P len, 0 <= P -> 0 < len -> P + len <= 2^47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m P len ->
  (forall a, 0 <= a < 2^47 -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' P len.
Proof.
  intros m m' P len HP Hl HT (r & Hr & H) AG. exists r. split; [exact Hr|]. unfold u8ro in *.
  eapply ZiRepLawsA.bytes_keepK; [exact H|].
  assert (LEN : length (shz_bytes P len r) = nshz P len).
  { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
    pose proof (nshz_pos P len HP Hl). lia. }
  intros x Hx. rewrite LEN in Hx. unfold nshz, shadow_of in Hx.
  rewrite !Z.shiftr_div_pow2 in Hx by lia. change (2 ^ 3) with 8 in Hx.
  rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
  assert (E : shadow_of (8 * (x - SHB)) = x).
  { unfold shadow_of. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z.mul_comm, Z.div_mul by lia. lia. }
  rewrite <- E. apply AG. unfold SHB in *. Z.div_mod_to_equations. lia.
Qed.

Section IsdCase.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Variables (L : alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock)
            (HA : Z -> option Z) (m : mem)
            (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (FR : bvmap 5 word) (fc : bv 32) (lo pv dp : Z) (dc : list Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (ist : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state).
  Hypothesis PRE : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.ISDW_STACK_A.
  Hypothesis SR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv z ist.
  Hypothesis APT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist lo sp.
  Hypothesis FPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_strm_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist.
  Hypothesis BY : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m dp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes dc).
  Hypothesis BR : Forall (fun b => 0 <= b < 256) dc.
  Hypothesis DL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength dc < 2^31.
  Hypothesis DP0 : 0 < dp.
  Hypothesis DBLK : exists b, In b (LB ++ LBL) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b <= dp /\ dp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength dc <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size b.
  Hypothesis DAP : dp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength dc <= lo \/ bv_unsigned sp <= dp.
  Hypothesis SLD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.slice_okIA RNG m dp (Z.max 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength dc)).
  Hypothesis CAR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR ist.

   
  Definition isd_goalA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_fa OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0 (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.inflateSetDictionary_m hk ist (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall [] 0 z) dc) d) s
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.isdw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv ist m)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz dp) (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength dc)) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.A_INFLATESETDICTIONARY) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

   
  Lemma isd_chkA : forall s' S W h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi.ZiSeqR.SEQr ist s' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_at_hz ZA0 ZF0 32 m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv z s' S W h ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Inflate.inflateStateCheck ist = false.
  Proof.
    intros s' S W h SQ SAt. pose proof (seq_coreA _ _ (ZiSeqR.seqr_seq _ _ SQ)) as (EM & _).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & RG & _). destruct RG as (MR & _).
    unfold Inflate.inflateStateCheck. rewrite <- EM.
    apply orb_false_iff. split; apply Z.ltb_ge; lia.
  Qed.

   
  Lemma isd_ckbufA : forall (m1 : mem),
    (forall x, dp <= x < dp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength dc -> m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)) ->
    (forall a, 0 <= a < 2^47 -> m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA.CkAShadow.ck_buf RNG m1 dp dc.
  Proof.
    intros m1 AGD AGS.
    destruct PRE as (HP & _).
    destruct DBLK as (b & INb & B1 & B2).
    pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock b) HP
                  ltac:(apply in_or_app; left; apply in_map; exact INb)) as (BB1 & BB2 & BB3).
    destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in B1, B2. cbn in BB1, BB2, BB3.
    cbn [fst snd] in B1, B2. unfold zlength in *.
    apply ck_buf_ofI; [| exact BR| lia| lia| | |].
    - eapply ZiRepLawsA.bytes_keepK; [exact BY|]. intros x Hx. unfold Stdio.to_bytes in Hx.
      rewrite length_map in Hx. apply AGD. lia.
    - intros Hn. destruct (SLD dp (Z.of_nat (length dc)) ltac:(lia) ltac:(lia) ltac:(lia)) as (SZ & _).
      eapply shz_keep_allA; [lia| lia| lia| exact SZ| exact AGS].
    - destruct (Z.lt_ge_cases 0 (Z.of_nat (length dc))) as [Lp|L0].
      + destruct (SLD dp (Z.of_nat (length dc)) ltac:(lia) ltac:(lia) Lp) as (_ & _ & RG & _). exact RG.
      + replace (Z.of_nat (length dc)) with 0 by lia.
        destruct (SLD dp 1 ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & RG & _). eapply rng_sub; [exact RG| lia| lia].
    - intros Hn. destruct (SLD dp (Z.of_nat (length dc)) ltac:(lia) ltac:(lia) ltac:(lia)) as (_ & _ & _ & WS). exact WS.
  Qed.

   
  Lemma isd_dpA : 0 < dp < 2 ^ 64.
  Proof.
    destruct PRE as (HP & _).
    destruct DBLK as (b & INb & B1 & B2).
    pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock b) HP
                  ltac:(apply in_or_app; left; apply in_map; exact INb)) as (BB1 & BB2 & BB3).
    destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in B1, B2. cbn in BB1, BB2, BB3.
    cbn [fst snd] in B1, B2. unfold zlength in *. lia.
  Qed.

   
  Lemma isd_stk_keepA : forall (m1 : mem) SP S, SP = bv_unsigned sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_isdF.isdA_geo SP lo pv S ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(SP - 256, SP)] m m1 ->
    (forall x, dp <= x < dp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength dc -> m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x))
    /\ (forall a, 0 <= a < 2^47 -> m1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a))).
  Proof.
    intros m1 SP S ESP GEO MU.
    destruct GEO as (LO & _ & SPH & SPL & _).
    destruct PRE as (HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LOH & _).
    destruct DBLK as (b & INb & B1 & B2).
    pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock b) HP
                  ltac:(apply in_or_app; left; apply in_map; exact INb)) as (BB1 & BB2 & BB3).
    destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in B1, B2. cbn in BB1, BB2, BB3. cbn [fst snd] in B1, B2.
    unfold HIGHMEM_LO in *. subst SP. unfold zlength in *.
    split.
    - intros x Hx. apply (A_pureA.munch_atP _ m m1 x MU); [lia| cbn [outside]; split; [lia| exact I]].
    - intros a Ha. pose proof (A_pureA.shadow_belowP a Ha) as SB. unfold HIGHMEM_LO in SB.
      apply (A_pureA.munch_atP _ m m1 _ MU); [lia| cbn [outside]; split; [lia| exact I]].
  Qed.

   
  Lemma isd_case_seA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap ist <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode ist <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DICT -> isd_goalA.
  Proof.
    intros WNZ MND. unfold isd_goalA.
    destruct (isd_openA AI RESV L RNG d s LB LBL FK HA m ra sp tp fc lo pv z ist PRE SR APT FPS CAR)
      as (s' & S & W & h & AS & nS & ipad & SQ & SAt & GEO & FP & IPRE & WAP & INS & AS1 & AS2).
    pose proof (seq_coreA _ _ (ZiSeqR.seqr_seq _ _ SQ)) as (EM & EW & _).
    pose proof (car_factsA _ CAR) as (WR & _).
    pose proof (isd_chkA s' S W h SQ SAt) as CHK.
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 _ d _ _ RNG s _ _
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiSetdictU.isd_run_se req_fa G0 ist (mkZCall [] 0 z) dc _ CHK WNZ MND))).
    cbn [zg_log zg_tick rev].
    apply A_zallocA.implMDA_prefix.
    rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
    unfold A_irwStmt.A_INFLATESETDICTIONARY. change AddrAUS.f_inflateSetDictionary with A_ISD.
    eapply (isdA_checks RNG FR fc SP lo pv S _ m dp (zlength dc) ZA0 ZF0 (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad);
      [exact GEO| exact FP| exact IPRE| exact isd_dpA|].
    intros m1 junk y14 y15 y16 y17 POST1.
    pose proof POST1 as (MU1 & WM1 & MI1 & _).
    eapply isdA_body_se;
      [exact GEO| exact FP| eapply isd_bpre_ofA; [exact POST1| exact IPRE| rewrite EW; lia]
      | rewrite EW; exact WNZ| unfold ISD_DICT; rewrite EM; exact MND|].
    intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' ST2.
    apply (A_i2wKitA.implMDA_nolog_retA RESV). apply evtF_done.
    subst SP. rewrite Z_to_bv_bv_unsigned.
    eapply (isd_post_keepA AI RESV); [exact PRE| exact SQ| exact SAt| exact GEO| exact WAP| exact MU1| exact WM1| exact MI1
                                     | exact ST2| cbv [Z_STREAM_ERROR]; lia].
  Qed.

   
  Lemma isd_case_badA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode ist = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DICT -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iadler32_upd OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iadler32_init dc <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_check ist -> isd_goalA.
  Proof.
    intros MD NE. unfold isd_goalA.
    destruct (isd_openA AI RESV L RNG d s LB LBL FK HA m ra sp tp fc lo pv z ist PRE SR APT FPS CAR)
      as (s' & S & W & h & AS & nS & ipad & SQ & SAt & GEO & FP & IPRE & WAP & INS & AS1 & AS2).
    pose proof (seq_coreA _ _ (ZiSeqR.seqr_seq _ _ SQ)) as (EM & EW & _).
    pose proof (car_factsA _ CAR) as (WR & _).
    pose proof (isd_chkA s' S W h SQ SAt) as CHK.
    pose proof (InflateIeq.SEQ_dict_check _ _ (ZiSeqR.seqr_seq _ _ SQ) MD) as ECK.
    pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LOA & LOH & LOS & SPT & _ & _ & _ & _ & _
                       & FSTK & _).
    apply (proj2 (ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0 _ d _ _ RNG s _ _
                    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiSetdictU.isd_run_bad req_fa G0 ist (mkZCall [] 0 z) dc _ CHK MD NE))).
    cbn [zg_log zg_tick rev].
    apply A_zallocA.implMDA_prefix.
    rewrite <- (Z_to_bv_bv_unsigned sp). set (SP := bv_unsigned sp) in *.
    unfold A_irwStmt.A_INFLATESETDICTIONARY. change AddrAUS.f_inflateSetDictionary with A_ISD.
    eapply (isdA_checks RNG FR fc SP lo pv S _ m dp (zlength dc) ZA0 ZF0 (is_mode s') (is_last s' mod 2^32) (is_wrap s')
              (is_havedict s' mod 2^32) (is_flags s' mod 2^32) (is_dmax s') (is_check s') (is_reqwrap s') ipad);
      [exact GEO| exact FP| exact IPRE| exact isd_dpA|].
    intros m1 junk y14 y15 y16 y17 POST1.
    pose proof POST1 as (MU1 & WM1 & MI1 & _).
    destruct (isd_stk_keepA m1 SP S eq_refl GEO MU1) as (AGD1 & AGS1).
    pose proof GEO as (GLO & _ & GSPH & GSPL & _).
    pose proof (@ATOP_hi rc) as AH.
    unfold A_irwStmt.ISDW_STACK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK
      in LOS.
    pose proof DBLK as (b & INb & B1 & B2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ (to_ablock b) HP
                  ltac:(apply in_or_app; left; apply in_map; exact INb)) as (BB1 & BB2 & BB3).
    destruct b as [[pb Ab] nb]. unfold ab3_addr, ab3_size in B1, B2. cbn in BB1, BB2, BB3. cbn [fst snd] in B1, B2.
    eapply (isdA_body_dict RNG FR fc SP lo pv S _ m1 junk dp dc (is_mode s'));
      [ exact GEO| exact FP| eapply isd_bpre_ofA; [exact POST1| exact IPRE| rewrite EW; lia]
      | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH; unfold HIGHMEM_LO in LOH; lia
      | eapply rng_sub; [exact FSTK| lia| lia]
      | lia| unfold zlength in DL; lia| unfold zlength in *; lia| unfold zlength in DAP; lia
      | exact (isd_ckbufA m1 AGD1 AGS1)| unfold ISD_DICT; rewrite EM; exact MD| |].
    -  
      intros _ m2 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' MU2 WM2 MI2 ST2 _ _.
      apply (A_i2wKitA.implMDA_nolog_retA RESV). apply evtF_done.
      subst SP. rewrite Z_to_bv_bv_unsigned.
      eapply (isd_post_keepA AI RESV); [exact PRE| exact SQ| exact SAt| exact GEO| exact WAP| | eapply wmono_trans; eassumption
                                       | exact MI2| exact ST2| cbv [Z_DATA_ERROR]; lia].
      eapply munch_trans; [exact MU1| eapply munch_weaken; [| exact MU2]].
      unfold sub_fp. intros x Hx. cbn [outside] in *. split; [lia| exact I].
    -  
      intros EQ. exfalso. apply NE. rewrite <- (isd_adlerA dc BR), EQ. exact ECK.
  Qed.
End IsdCase.
