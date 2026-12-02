(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MState Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA RtCellsA FrameA FrameOccA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslPrimD DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SegBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePureSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA ShzArithA ASpPresSAU A_hclearA A_zallocA PenvKeepSAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import SAU_T_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require Import setshA_spec_r2 setshA_spec_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_S01_T_alloc SAU_S01_T_fr25 SAU_S01_T_aecall SAU_S01_T_post2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T0_walk SAU_S01_T1_walk SAU_S01_T_chain1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_S01_T5z_walk SAU_S01_T6_walk SAU_S01_T_slots SAU_S01_T_chain25.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require PenvA ShzHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require RDriverBaseSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RDriver_ifaceSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S01_T.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require SAU_S01_TK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU Odr4KeepSAU ImgShKeepSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

Local Notation FKBo c F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) F
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize c)).

Local Tactic Notation "chk" string(tag) tactic(t) := t.

Local Tactic Notation "chkL" string(tag) tactic(t) := t.

 
 
 
Lemma outside_app_lT : forall W1 W2 x, outside (W1 ++ W2) x -> outside W1 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; cbn; [intros; exact I|].
  intros W2 x [H1 H2]. split; [exact H1| exact (IH W2 x H2)].
Qed.

Lemma outside_app_rT : forall W1 W2 x, outside (W1 ++ W2) x -> outside W2 x.
Proof.
  induction W1 as [|[lo hi] W1 IH]; cbn; [intros W2 x H; exact H|].
  intros W2 x [_ H2]. exact (IH W2 x H2).
Qed.

Lemma munch_catT : forall W1 W2 (m1 m2 m3 : word -> option byte),
  munch W1 m1 m2 -> munch W2 m2 m3 -> munch (W1 ++ W2) m1 m3.
Proof.
  intros W1 W2 m1 m2 m3 H1 H2 x Hx. rewrite (H2 x (outside_app_rT W1 W2 _ Hx)). exact (H1 x (outside_app_lT W1 W2 _ Hx)).
Qed.

Lemma disjoint_from_appT : forall W1 W2 A n, disjoint_from W1 A n -> disjoint_from W2 A n -> disjoint_from (W1 ++ W2) A n.
Proof.
  induction W1 as [|[lo hi] W1 IH]; cbn; [intros W2 A n _ H; exact H|].
  intros W2 A n [H1 H2] H3. split; [exact H1| exact (IH W2 A n H2 H3)].
Qed.

 
Lemma disjoint_aboveT : forall W A n, Forall (fun iv => AddrAUS.img_hi <= fst iv) W -> A + n <= AddrAUS.img_hi ->
  disjoint_from W A n.
Proof.
  induction W as [|[lo hi] W IH]; cbn; [intros; exact I|].
  intros A n F H. inversion F as [|? ? F1 F2]; subst. cbn in F1. split; [lia| exact (IH A n F2 H)].
Qed.

 
Lemma disjoint_of_ForallT : forall W A n, Forall (fun iv => A + n <= fst iv \/ snd iv <= A) W -> disjoint_from W A n.
Proof.
  induction W as [|[lo hi] W IH]; cbn; [intros; exact I|].
  intros A n F. inversion F as [|? ? F1 F2]; subst. cbn in F1. split; [lia| exact (IH A n F2)].
Qed.

 
Lemma div8_boundsT : forall x, 8 * (x / 8) <= x < 8 * (x / 8) + 8.
Proof. intros x. pose proof (Z.div_mod x 8 ltac:(lia)). pose proof (Z.mod_pos_bound x 8 ltac:(lia)). lia. Qed.



Local Ltac div8_gen :=
  repeat match goal with
  | |- context [?x / 8] =>
      let Hq := fresh "Hq" in
      pose proof (div8_boundsT x) as Hq; revert Hq; generalize (x / 8); intros ? Hq
  end.



Lemma nshz_val_anyT : forall P len, 0 < len -> Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

 
 
 
Lemma slots33SAU : forall (m : word -> option byte) lo hi S w64 w144 w152 w160 w176,
  stk psegsAUS m lo hi -> lo <= S + 24 -> S + 288 <= hi ->
  rw_cells psegsAUS m (S + 64) [C8 w64] -> rw_cells psegsAUS m (S + 144) [C8 w144; C8 w152] ->
  rw_cells psegsAUS m (S + 160) [C8 w160] -> rw_cells psegsAUS m (S + 176) [C8 w176] ->
  exists q24 q32 q40 q48 q56 q72 q80 q88 q96 q104 q112 q120 q128 q136 q168 q184 q192 q200 q208 q216 q224 q232
         q240 q248 q256 q264 q272 q280 : word,
    rw_cells psegsAUS m (S + 24)
      [C8 q24; C8 q32; C8 q40; C8 q48; C8 q56; C8 w64; C8 q72; C8 q80; C8 q88; C8 q96; C8 q104; C8 q112; C8 q120;
       C8 q128; C8 q136; C8 w144; C8 w152; C8 w160; C8 q168; C8 w176; C8 q184; C8 q192; C8 q200;
       C8 q208; C8 q216; C8 q224; C8 q232; C8 q240; C8 q248; C8 q256; C8 q264; C8 q272; C8 q280].
Proof.
  intros m lo hi S w64 w144 w152 w160 w176 ST L H C64 C144 C160 C176.
  destruct (stk_wordsSAU 4 m lo hi (S + 24) ST ltac:(lia) ltac:(lia)) as (ws1 & LW1 & W1).
  destruct (stk_wordsSAU 8 m lo hi (S + 72) ST ltac:(lia) ltac:(lia)) as (ws2 & LW2 & W2).
  destruct (stk_wordSAU m lo hi (S + 168) ST ltac:(lia) ltac:(lia)) as (q168 & W3).
  destruct (stk_wordsSAU 12 m lo hi (S + 184) ST ltac:(lia) ltac:(lia)) as (ws4 & LW4 & W4).
  destruct ws1 as [|q24 [|q32 [|q40 [|q48 [|q56 [|? ?]]]]]]; cbn in LW1; try lia.
  destruct ws2 as [|q72 [|q80 [|q88 [|q96 [|q104 [|q112 [|q120 [|q128 [|q136 [|? ?]]]]]]]]]]; cbn in LW2; try lia.
  destruct ws4 as [|q184 [|q192 [|q200 [|q208 [|q216 [|q224 [|q232 [|q240 [|q248 [|q256 [|q264 [|q272 [|q280 [|? ?]]]]]]]]]]]]]];
    cbn in LW4; try lia.
  exists q24, q32, q40, q48, q56, q72, q80, q88, q96, q104, q112, q120, q128, q136, q168, q184, q192, q200, q208, q216,
    q224, q232, q240, q248, q256, q264, q272, q280.
  change [C8 q24; C8 q32; C8 q40; C8 q48; C8 q56; C8 w64; C8 q72; C8 q80; C8 q88; C8 q96; C8 q104; C8 q112; C8 q120;
          C8 q128; C8 q136; C8 w144; C8 w152; C8 w160; C8 q168; C8 w176; C8 q184; C8 q192; C8 q200;
          C8 q208; C8 q216; C8 q224; C8 q232; C8 q240; C8 q248; C8 q256; C8 q264; C8 q272; C8 q280]
    with (map C8 [q24; q32; q40; q48; q56] ++ ([C8 w64] ++ (map C8 [q72; q80; q88; q96; q104; q112; q120; q128; q136]
          ++ ([C8 w144; C8 w152] ++ ([C8 w160] ++ ([C8 q168] ++ ([C8 w176]
          ++ map C8 [q184; q192; q200; q208; q216; q224; q232; q240; q248; q256; q264; q272; q280]))))))).
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m _ _ _)). split; [exact W1|].
  change (Z.of_nat (cells_size (map C8 [q24; q32; q40; q48; q56]))) with 40. replace (S + 24 + 40) with (S + 64) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m _ _ _)). split; [exact C64|].
  change (Z.of_nat (cells_size [C8 w64])) with 8. replace (S + 64 + 8) with (S + 72) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m _ _ _)). split; [exact W2|].
  change (Z.of_nat (cells_size (map C8 [q72; q80; q88; q96; q104; q112; q120; q128; q136]))) with 72.
  replace (S + 72 + 72) with (S + 144) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m _ _ _)). split; [exact C144|].
  change (Z.of_nat (cells_size [C8 w144; C8 w152])) with 16. replace (S + 144 + 16) with (S + 160) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m _ _ _)). split; [exact C160|].
  change (Z.of_nat (cells_size [C8 w160])) with 8. replace (S + 160 + 8) with (S + 168) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m _ _ _)). split; [exact W3|].
  change (Z.of_nat (cells_size [C8 q168])) with 8. replace (S + 168 + 8) with (S + 176) by lia.
  apply (proj2 (Startup_kit.rw_cells_app psegsAUS m _ _ _)). split; [exact C176|].
  change (Z.of_nat (cells_size [C8 w176])) with 8. replace (S + 176 + 8) with (S + 184) by lia.
  exact W4.
Qed.

 
Lemma fk_piecesSAU : forall (m : word -> option byte) Fr j0 j1 j2 (junk : list byte) flag,
  rw_cells psegsAUS m Fr [C8 j0; C8 j1; C8 j2; CB 2016 junk; C8 flag] ->
  (exists v, rw_cells psegsAUS m (Fr + 32) [CB 648 v]) /\ (exists v, rw_cells psegsAUS m (Fr + 680) [CB 136 v])
  /\ (exists v, rw_cells psegsAUS m (Fr + 816) [CB 240 v]) /\ (exists v, rw_cells psegsAUS m (Fr + 1056) [CB 984 v])
  /\ rw_cells psegsAUS m (Fr + 2040) [C8 flag].
Proof.
  intros m Fr j0 j1 j2 junk flag RW. chk "FKPIECES" (
  pose proof (rw_cells_split_CB psegsAUS m Fr [C8 j0; C8 j1; C8 j2] 2016 junk [C8 flag] [8; 648; 136; 240; 984]%nat RW
                eq_refl) as RWS;
  cbn [mk_CB_cells app] in RWS;
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m Fr [C8 j0; C8 j1; C8 j2; CB 8 _] _) RWS) as [_ R1];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R1;
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m _ [CB 648 _] _) R1) as [P2 R2];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R2;
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m _ [CB 136 _] _) R2) as [P3 R3];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R3;
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m _ [CB 240 _] _) R3) as [P4 R4];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R4;
  destruct (proj1 (Startup_kit.rw_cells_app psegsAUS m _ [CB 984 _] _) R4) as [P5 R5];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in R5;
  split; [eexists; exact P2|];
  split; [eexists; replace (Fr + 680) with (Fr + 32 + 648) by lia; exact P3|];
  split; [eexists; replace (Fr + 816) with (Fr + 32 + 648 + 136) by lia; exact P4|];
  split; [eexists; replace (Fr + 1056) with (Fr + 32 + 648 + 136 + 240) by lia; exact P5|];
  replace (Fr + 2040) with (Fr + 32 + 648 + 136 + 240 + 984) by lia; exact R5).
Qed.

 
Definition hideT (P : Prop) : Prop := P.

 
Local Ltac djt0 :=
  rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
  rewrite ?nshz_val_anyT by lia;
  unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK, PAEF_EXT, PAEF_BLOCK,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    A_GOT_STDOUT, A_STDOUT_CONST, RERRNO_A, RATP_A, RAUXV_CELL in *;
  

  div8_gen;
  first [ lia
        | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in *; lia)
        | (Z.div_mod_to_equations; lia)
        | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS in *; Z.div_mod_to_equations; lia) ].

Definition coreT (P : Prop) : Prop := P.



Definition stowT (P : Prop) : Prop := P.
Local Ltac stow :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with
             | Prop =>
                 lazymatch T with
                 | stowT _ => fail
                 | coreT _ => fail
                 | Z.le _ _ /\ Z.lt _ _ => fail
                 | Z.le _ _ /\ Z.le _ _ => fail
                 | Z.lt _ _ /\ Z.le _ _ => fail
                 | Z.lt _ _ /\ Z.lt _ _ => fail
                 | _ /\ _ => change (stowT T) in H
                 | _ \/ _ => change (stowT T) in H
                 | ~ _ => change (stowT T) in H
                 | ex _ => change (stowT T) in H
                 end
             end
         end.
Local Ltac unstowed := repeat match goal with H : stowT _ |- _ => clear H end.

Local Ltac mark H :=
  let T0 := type of H in let T := eval unfold stowT in T0 in let C := fresh "CORE" in assert (C : coreT T) by exact H.
Local Ltac djslim :=
  repeat match goal with C : coreT _ |- _ => revert C end;
  let anchor := fresh "anchor" in pose proof I as anchor; clear -anchor; clear anchor; intros; unfold coreT in *.
Local Ltac djt := first [ (djslim; djt0) | (unstowed; djt0) ].



Local Ltac frame_disjoint :=
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ,
    SHB in *;
  cbn [outside disjoint_from fst snd]; repeat split; try exact I; try assumption;
  rewrite ?ShzArithA.shadow_of_div, ?nshz_val_anyT by lia;
  unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK,
    PAEF_EXT, PAEF_BLOCK in *;
  Z.div_mod_to_equations; lia.

 
Local Ltac slia := first [ (djslim; lia) | lia ].

Local Ltac ulia :=
  first [ (djslim; lia)
        | lia
        | (unfold stowT in *; lia) ].

Local Ltac hasvar G := match G with context [?x] => is_var x end.
Local Ltac vmle := lazymatch goal with |- ?G => tryif hasvar G then fail else (apply Z.leb_le; vm_compute; reflexivity) end.
 
Local Ltac tz := first [ (lazymatch goal with |- ?G => tryif hasvar G then fail else (vm_compute; congruence) end) | lia ].
 
Local Ltac nolistevar := lazymatch goal with |- Forall _ ?E => tryif is_evar E then (idtac "DJ EVAR LIST"; fail) else idtac | _ => idtac end.
Local Ltac djone0 :=
  first [ (left; vmle) | (right; vmle) | (left; apply (Z.le_trans _ AddrAUS.img_hi); [vmle| djt0]) | djt0 ].
Local Ltac djone :=
  first [ (left; vmle) | (right; vmle) | (left; apply (Z.le_trans _ AddrAUS.img_hi); [vmle| djt]) | djt ].

 
Local Definition image_writesT : list (Z * Z) :=
  [(PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24);
   (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1); (AddrAUS.d_fa_ready, AddrAUS.d_fa_ready + 1)].

Local Definition image_frameT W := forall A n, A + n <= AddrAUS.img_hi ->
  disjoint_from image_writesT A n -> disjoint_from W A n.

Local Ltac image_disjoint :=
  lazymatch goal with
  | H : image_frameT ?W |- disjoint_from ?W _ _ =>
      apply H; [vmle|];
      unfold image_writesT; cbn [disjoint_from];
      repeat split; try exact I; first [left; vmle | right; vmle]
  end.

 
Local Ltac djl :=
  first [ image_disjoint
        | apply disjoint_of_ForallT; nolistevar;
          first [ (djslim; repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; djone0)
                | (repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd]; djone) ] ].

Local Ltac sizes :=
  repeat match goal with
         | |- context [Z.of_nat (cells_size ?cs)] =>
             let v := eval vm_compute in (Z.of_nat (cells_size cs)) in change (Z.of_nat (cells_size cs)) with v
         end.
Local Ltac rwtr H MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| sizes; djl].

 
Lemma img_hi8T : AddrAUS.img_hi mod 8 = 0. Proof. vm_compute. reflexivity. Qed.

Local Ltac imgb := first [ lia | (let X := fresh "X" in intro X; vm_compute in X; discriminate X)
                         | (vm_compute; reflexivity)
                         | (unfold PAEF_EXT, PAEF_BLOCK, PAEF_EXT_MAX, RERRNO_A in *; lia) ].

Lemma glob_keepSAU : forall {rc : runConstT} W (m m' : word -> option byte),
  glob_shzSAU m -> munch W m m' -> wmono psegsAUS m m' ->
  (forall x, SHB <= x < SHB + AddrAUS.img_hi / 8 -> outside W x) ->
  glob_shzSAU m'.
Proof.
  intros rc W m m' G MU WM OUT.
  pose proof img_hi8T as I8.
  assert (HU : forall A0 bs, u8ro psegsAUS m A0 bs -> SHB <= A0 -> A0 + Z.of_nat (length bs) <= SHB + AddrAUS.img_hi / 8 ->
                 u8ro psegsAUS m' A0 bs).
  { intros A0 bs U H1 H2. chk "G-HU" (unfold u8ro in *;
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact U| exact MU|];
    intros i Hi; apply OUT; lia). }
  assert (HZ : forall P len, 0 <= P -> P < AddrAUS.img_hi -> P + len <= AddrAUS.img_hi ->
                 shz psegsAUS m P len -> shz psegsAUS m' P len).
  { intros P len P0 P1 P2 (r & SL & U). exists r. split; [exact SL|]. chk "G-HZ" (
    apply HU; [exact U| unfold shadow_of; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                         Z.div_mod_to_equations; lia|];
    unfold shz_bytes, nshz; rewrite length_app, repeat_length; cbn [length];
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
    rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
    destruct (Z_lt_le_dec len 1) as [LT|GE];
    [ assert (E : (Z.to_nat ((P + len - 1) / 8 - P / 8 + 1)) = 0%nat \/ (Z.to_nat ((P + len - 1) / 8 - P / 8 + 1)) = 1%nat)
        by (Z.div_mod_to_equations; lia);
      destruct E as [E|E]; rewrite E; cbn [Nat.pred]; Z.div_mod_to_equations; lia
    | Z.div_mod_to_equations; lia ]). }
  assert (HZ0 : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAUS.img_hi ->
                  shz0 psegsAUS m P len -> shz0 psegsAUS m' P len).
  { intros P len P0 P1 P2 U. unfold shz0 in *. chk "G-HZ0" (apply HU; [exact U| | ];
    [ rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia
    | rewrite repeat_length, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by lia;
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; Z.div_mod_to_equations; lia ]). }
  assert (HW : forall P len, shw psegsAUS m P len -> shw psegsAUS m' P len).
  { intros P len H. chk "G-HW" (unfold shw in *; eapply wr_at_transport; [exact H| exact WM]). }
  unfold glob_shzSAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.glob_shz_tabA, glob_stat_shzSAU in *.
  destruct G as ((GT & GW1) & GS & GW).
  split; [split|].
  - chk "G-TAB" (
      assert (POS : forallb (fun g => 0 <? snd g) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.ASAN_GLOBALS_A = true)
        by (vm_compute; reflexivity);
      rewrite forallb_forall in POS;
      apply Forall_forall; intros g Hg;
      pose proof (POS g Hg) as Pg; apply Z.ltb_lt in Pg;
      destruct (proj1 (Forall_forall _ _) GT g Hg) as [R|S]; [left; exact R|];
      destruct (proj1 (Forall_forall _ _) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.GlobShzA.asan_globals_whereA g Hg)
        as [B|[B|B]]; [| | left; exact B]; right; apply HZ; try exact S; destruct B as [B1 B2];
        first [ lia | (assert (Q : AddrAUS.seg0_hi + 0x1000 <= AddrAUS.img_hi) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X);
                       assert (Q' : AddrAUS.img_lo <= AddrAUS.seg0_lo) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X); lia)
                    | (assert (Q : AddrAUS.d_sc_astr + 50048 <= AddrAUS.img_hi) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X);
                       assert (Q' : 0 <= AddrAUS.d_fa_n - 32) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X); lia) ]).
  - chk "G-TABW" (repeat match goal with H : _ /\ _ |- _ => destruct H end;
      repeat match goal with |- _ /\ _ => split end; apply HW; assumption).
  - split; [| apply HW; exact GW].
    chk "G-STAT" (repeat match goal with H : _ /\ _ |- _ => destruct H end;
      repeat match goal with |- _ /\ _ => split end;
      first [ eapply HZ; [imgb| imgb| imgb| eassumption] | eapply HZ0; [imgb| imgb| imgb| eassumption] ]).
Qed.

Local Ltac pe_dj := cbn [disjoint_from]; unfold PAEF_EXT, PAEF_BLOCK in *; repeat split; lia.
Lemma penvA_m_munch2SAU : forall {rc : runConstT} (W : list (Z * Z)) (m m' : word -> option byte),
  (forall A n, AddrAUS.img_lo <= A -> A + n <= AddrAUS.img_hi -> 0 <= n ->
     disjoint_from [(PAEF_EXT, PAEF_EXT + 4096); (PAEF_BLOCK + 16, PAEF_BLOCK + 24);
                    (AddrAUS.d_dsl_alloc_armed, AddrAUS.d_dsl_alloc_armed + 1); (AddrAUS.d_fa_ready, AddrAUS.d_fa_ready + 1)] A n ->
     disjoint_from W A n) ->
  (forall A n, SHB <= A -> A + n <= SHB + AddrAUS.img_hi / 8 -> 0 <= n -> disjoint_from W A n) ->
  munch W m m' -> wmono psegsAUS m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m m'.
Proof.
  intros rc W m m' DI DL MU WM.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA_m.
  intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
  split; [| split; [| split]].
  - chk "PE-ASH" (
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.ashsafe;
      repeat split; apply DI; try lia; pe_dj).
  - exists can. chk "PE-SSP" (
      split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
        cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.got_ssp
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.F_syscalls.ssp_guard];
        apply DI; try lia; pe_dj).
  - split; [| exact LT]. chk "PE-RCL" (
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT];
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
        with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v);
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout))
        with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.RBstdout)) in exact v);
      apply DL; unfold SHB; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.div8_bounds AddrAUS.img_hi); lia).
  - chk "PE-STR" (
      eapply Forall_impl; [| exact STRS]; intros [a str] (B & FBz & A1 & A2 & U & AW); cbn [fst snd] in *;
      split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]];
      [ eapply bytes_at_transport; [exact B| exact MU|];
        rewrite length_app; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb; rewrite length_map;
        cbn [length]; unfold zlength in *; apply DI; try lia;
        assert (TX : AddrAUS.sec_text_lo <= AddrAUS.d_dsl_alloc_armed) by (let X := fresh "X" in intro X; vm_compute in X; discriminate X); pe_dj
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        apply DL; unfold SHB, zlength in *; Z.div_mod_to_equations; lia
      | destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW); split; [exact AR|]; split; [exact AN|];
        exists RLO, RHI; repeat (split; [assumption|]); unfold shw in *; eapply wr_at_transport; [exact SW| exact WM] ]).
Qed.

 
Lemma xc0_lemSAU : forall (content : list Z) Lc, (6 <= length content)%nat -> 0 <= Lc ->
  Forall (fun c => 0 <= c < 256) content ->
  (if Lc =? 0 then 0 else bv_unsigned (Z_to_bv 8 (nth 2 content 0)))
  = nth 0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0.
Proof.
  intros content Lc LEN L0 FBC.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config.
  destruct content as [|x0 [|x1 [|x2 rest]]]; cbn [length] in LEN; try lia.
  pose proof (proj1 (Forall_forall _ _) FBC x2 ltac:(right; right; left; reflexivity)) as R2. cbn beta in R2.
  destruct (Z.eqb_spec Lc 0) as [E|E].
  - subst Lc. reflexivity.
  - replace (Z.to_nat Lc) with (S (Z.to_nat (Lc - 1))) by lia. cbn [skipn firstn nth].
    rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. apply Z.mod_small. lia.
Qed.

 
Lemma seed_lemSAU : forall (content : list Z) Lc, (6 <= length content)%nat -> 0 <= Lc ->
  Forall (fun c => 0 <= c < 256) content ->
  (if Lc <? 2 then SAU_RNG_XOR else Z.lxor (bv_unsigned (Z_to_bv 8 (nth 3 content 0))) SAU_RNG_XOR)
  = seed_ofSAU (nth 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) 0).
Proof.
  intros content Lc LEN L0 FBC.
  unfold seed_ofSAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config.
  destruct content as [|x0 [|x1 [|x2 [|x3 rest]]]]; cbn [length] in LEN; try lia.
  pose proof (proj1 (Forall_forall _ _) FBC x3 ltac:(right; right; right; left; reflexivity)) as R3. cbn beta in R3.
  destruct (Z.ltb_spec Lc 2) as [LT|GE].
  - assert (E : Z.to_nat Lc = 0%nat \/ Z.to_nat Lc = 1%nat) by lia.
    destruct E as [E|E]; rewrite E; cbn [skipn firstn nth]; rewrite Z.lxor_0_r; reflexivity.
  - replace (Z.to_nat Lc) with (S (S (Z.to_nat (Lc - 2)))) by lia. cbn [skipn firstn nth].
    rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
    apply Z.lxor_comm.
Qed.

 
Lemma cfg2_bytesSAU : forall (m : word -> option byte) A (content : list Z),
  (6 <= length content)%nat -> bytes_at psegsAUS m A (map (Z_to_bv 8) content) ->
  bytes_at psegsAUS m (A + 2) [Z_to_bv 8 (nth 2 content 0); Z_to_bv 8 (nth 3 content 0)].
Proof.
  intros m A content LC BA.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.bytes_at_skipnAE m A _ 2 BA
                ltac:(rewrite length_map; lia)) as B2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.bytes_at_firstnAE m _ _ 2 B2) as B3.
  change (Z.of_nat 2) with 2 in B3.
  destruct content as [|x0 [|x1 [|x2 [|x3 rest]]]]; cbn in LC; try lia. exact B3.
Qed.

 
 
 
Section FragTKProofSAU.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepS    : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PStateA aptrA zt zobj unit.
  Variable zser_def  : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : zt -> Z -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Hypothesis SMALLOC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.stack_malloc_occ6a (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI) SAU_TR_FKC.
  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.
  Hypothesis RTMS : forall L RNG st LB m, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.rt_real_memset m.

  Lemma frag_T_keep_proofSAU : SAU_S01_TK.frag_T_keep_stmtSAU RESV zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd AI.
  Proof.
    unfold SAU_S01_TK.frag_T_keep_stmtSAU.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc m st LB LF p A cap Lc content AB lo errv bitmap.
    intros HP INB LFB FKR SMF SMD SM0 SM2 ATR NDS RSV BA FBC ZLC CAP L0 L6 CAP8 EBM TC1 SYZ SBF AUX SAB AB47
      ST LOA LO SP0 ERR E0K MI FRM SO RTC SZS SWS GSZ PENV RLO RLOS0 RLOSH RIMG RIMGSH RFAKE RA4 RAM RAF CST UNWF UNWZ UNWM
      ETP SP16 EA0 EA1 EA2 EA3.
    cbv zeta.
    subst tp a0 a1 a2 a3.
    set (SPE := bv_unsigned sp) in *.
    set (config := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config Lc content) in *.
    set (payload := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload Lc content) in *.
    rewrite <- (MState.Z_to_bv_bv_unsigned sp). fold SPE.
    change (wz ptarget_run_entry) with (Z_to_bv 64 SAU_T_ENTRY).
    pose proof (@ATOP_range rc) as [AL AH]. unfold ATOP_MIN, ATOP_MAX in AL, AH.
    assert (RAMF : hideT (bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC
                          /\ bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC))
      by (split; assumption).
    clear RAM RAF.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (LY1 & LY2 & LY3 & LY4 & LY5 & LY6 & LY7 & LY8).
    assert (LEN : (6 <= length content)%nat) by (unfold zlength in L6; ulia).
    assert (TOPB : SPE - 32 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L).
    { chk "TOPB" (clear - SP0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top, page_round_up_Z;
                   rewrite <- SP0; unfold SAU_START_OFF, page_size; Z.div_mod_to_equations; lia). }
    assert (PRS : PTARGET_RUN_STACK_SAU = 448 + 131072 + 16) by reflexivity.
    assert (SPA : 448 <= SPE) by (rewrite PRS in LO; ulia).
    assert (B : SPE - 464 <= sau_tr_s1 SPE <= SPE - 448)
      by (destruct (sau_tr_s1_cases SPE SPA SP16) as ([E|E] & _); ulia).
    assert (S1A : sau_tr_s1 SPE mod 32 = 0) by exact (proj2 (sau_tr_s1_cases SPE SPA SP16)).

    assert (RLOS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (SPE - lo)) by exact RLOS0.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_alloc.frT_allocSAU AI SMALLOC L RNG _ (psa_m st)
              (map to_ablock LB ++ LF) SPE lo AB m FR fc ra gp t0 t1 t2 s0 s1 (wz (A + 2)) (wz Lc) (wz (A + 6 + Lc))
              (wz (zlength content - 6 - Lc)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6).
    1: exact HP.
    1: exact SMF.
    1: exact ST.
    1: exact LOA.
    1: exact LO.
    1: chk "SP0" exact SP0.
    1: exact SAB.
    1: exact AB47.
    1: exact SP16.
    1: exact RTC.
    1: exact MI.
    1: exact SZS.
    1: exact RLO.
    1: exact RLOS.
    1: exact RIMG.
    1: exact RFAKE.
    intros Fr m1 m2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 C0 SAV SL1 SL2 MU1 WM1 MU2 WM2 MI2 FKK SZK2
      F0 F64 FAB FLO FHI HP2 SZF SWF RW.
    destruct RW as (j0 & j1 & j2 & junk & RW).
    assert (ST2 : stk psegsAUS m2 lo SPE).
    { chk "ST2" (eapply stk_wmonoSAU; [exact ST| ulia| exact (wmono_trans psegsAUS _ _ _ WM1 WM2)]). }
    assert (INB2 : In (to_ablock (p, A, cap)) (map to_ablock LB ++ LF)).
    { apply in_or_app. left. exact (in_map to_ablock LB (p, A, cap) INB). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP INB2)
      as (AB0 & AB1 & AB2). cbn [to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size fst snd] in AB0, AB1, AB2.
     
    mark AL. mark AH. mark LOA. mark LO. mark PRS. mark SAB. mark AB47. mark SP16. mark SPA. mark B. mark S1A. mark TOPB.
    mark LY1. mark LY2. mark LY3. mark LY4. mark LY5. mark LY6. mark LY7. mark LY8.
    mark F0. mark F64. mark FAB. mark FLO. mark FHI. mark FKR.
    mark AB0. mark AB1. mark AB2. mark ZLC. mark CAP. mark L0. mark L6. mark CAP8. mark LEN.
     
    assert (FSH : shadow_of Fr + 140 <= 2^47).
    { chk "FSH" (first [ (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB;
                          clear - FHI LY8 AH F0; Z.div_mod_to_equations; lia)
                       | djt ]). }
    assert (FSL : 0 <= shadow_of Fr).
    { chk "FSL" (first [ (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div; unfold SHB;
                          clear - F0; Z.div_mod_to_equations; lia)
                       | djt ]). }
    mark FSH. mark FSL.
     
    stow.
    assert (CFG2 : bytes_at psegsAUS m2 (A + 2) [Z_to_bv 8 (nth 2 content 0); Z_to_bv 8 (nth 3 content 0)]).
    { chk "CFG2" (
        pose proof (cfg2_bytesSAU m A content LEN BA) as C2;
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_fr25.bytes_at_fk_keepSAU (map to_ablock LB ++ LF) m1 m2);
        [ eapply bytes_at_transport; [exact C2| exact MU1| unfold t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES;
                                       cbn [disjoint_from length Z.of_nat Pos.of_succ_nat Pos.succ]; repeat split; ulia]
        | exact FKK
        | intros i Hi; cbn [length] in Hi; exists (to_ablock (p, A, cap)); split; [exact INB2|];
          cbn [to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size fst snd]; unfold zlength in *; ulia ]). }
    assert (LC2 : rw_cells psegsAUS m2 (sau_tr_s1 SPE + 176) [C8 (Z_to_bv 64 Lc)]).
    { chk "LC2" (eapply rw_cells_transport; [exact SL2| exact MU2| exact WM2|];
                  rewrite ?ShzArithA.nshz_val by ulia; rewrite ?ShzArithA.shadow_of_div;
                  cbn [disjoint_from cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ, SHB in *;
                  repeat split; Z.div_mod_to_equations; lia). }
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_fr25.frT_t25SAU AI RTMS setshA_spec_r2_proof setshA_00_r2_proof
              L RNG _ (psa_m st) (map to_ablock LB ++ LF) p A cap Lc SPE lo AB Fr
              (Z_to_bv 8 (nth 2 content 0)) (Z_to_bv 8 (nth 3 content 0)) j0 j1 j2
              (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fflag L 5 Fr)) junk m2 FR fc
              (Z_to_bv 64 SAU_T_SM_RA) gp (Z_to_bv 64 RATP_A) u0 u1 u2 (Z_to_bv 64 SPE) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4
              s7 s8 s9 s10 s11 u3 u4 u5 u6).
    1: exact HP2.
    1: exact INB2.
    1: exact L0.
    1: unfold zlength in *; ulia.
    1: exact CAP.
    1: exact CAP8.
    1: exact ST2.
    1: exact LOA.
    1: exact LO.
    1: exact SAB.
    1: exact AB47.
    1: exact SP16.
    1: exact MI2.
    1: exact F0.
    1: exact F64.
    1: exact FAB.
    1: exact FLO.
    1: exact FHI.
    1: exact SZF.
    1: exact SWF.
    1: exact RW.
    1: exact CFG2.
    1: exact LC2.
    1: exact RLOS.
    1: exact RIMG.
    1: exact RFAKE.
    intros m3 v0 v1 v2 c2 c3 c4 c5 c6 c7 v3 v4 v5 v6 v160 FR312 HDR SHL SHT FIL S64 S160 S176 EV160 MU3 WM3 MI3 HP3.
     
    assert (CLEN : length config = Z.to_nat Lc).
    { chk "CLEN" (unfold config, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config;
                   rewrite length_firstn, length_skipn; unfold zlength in L6; ulia). }
    try unfold stowT in TC1.
    destruct TC1 as (AEF0 & DSL0 & UPC & SYC).
    destruct AEF0 as (AEFa & AEFb & (el & AEFc) & (ext & LEXT & AEFd)).
    pose proof (munch_catT _ _ _ _ _ MU1 (munch_catT _ _ _ _ _ MU2 MU3)) as MU03.
    pose proof (wmono_trans psegsAUS _ _ _ WM1 (wmono_trans psegsAUS _ _ _ WM2 WM3)) as WM03.
    unfold t01_wrSAU, t25_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES in MU03. cbn [app] in MU03.
    assert (DJF3 : Fr + 2048 <= A \/ A + cap <= Fr).
    { chk "DJF3" (
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                      (or_introl eq_refl) (or_intror INB2) ltac:(discriminate)) as D;
        cbn [to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size fst snd] in D;
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_fsize 5) with 2048 in D; ulia). }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_block AI L RNG (psa_m st) _ m3 p A cap HP3
                  (or_intror INB2))
      as (_ & (ABK3 & ABN3 & ABT3 & ABM3) & ARNG3 & _ & ASH3 & _ & _ & (RLO0 & RHI0 & RL1 & RL2 & RL3 & RL4 & RL5 & RL6)).
    mark DJF3. mark ABK3. mark ABN3. mark ABT3. mark ABM3. mark RL1. mark RL2. mark RL3. mark RL4. mark CLEN.
    stow.
    assert (BAM3 : forall A0 bs, bytes_at psegsAUS m A0 bs -> A <= A0 -> A0 + Z.of_nat (length bs) <= A + cap ->
                     bytes_at psegsAUS m3 A0 bs).
    { intros A0 bs H0 H1 H2. mark H1. mark H2. chk "BAM3" (
        eapply bytes_at_transport; [| exact MU3| unfold t25_wrSAU; djl];
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_fr25.bytes_at_fk_keepSAU (map to_ablock LB ++ LF) m1 m2);
        [ eapply bytes_at_transport; [exact H0| exact MU1| unfold t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES; djl]
        | exact FKK
        | intros i Hi; exists (to_ablock (p, A, cap)); split; [exact INB2|];
          cbn [to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size fst snd]; ulia ]). }
    assert (G3 : glob_shzSAU m3).
    { chk "G3" (eapply glob_keepSAU; [exact GSZ| exact MU03| exact WM03|];
                 intros x Hx; clear - Hx AL LOA LO PRS B FAB FKR; frame_disjoint). }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_cut.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.SAU_tr_AEspec RNG gp (Z_to_bv 64 RATP_A) v0 v1 v2
                (Z_to_bv 64 SPE) (Z_to_bv 64 (sau_tr_s1 SPE)) c2 c3 c4 c5 c6 c7
                (Z_to_bv 64 (if Lc =? 0 then 0 else bv_unsigned (Z_to_bv 8 (nth 2 content 0)))) (Z_to_bv 64 Fr) (Z_to_bv 64 Fr)
                (Z_to_bv 64 SHB) (Z_to_bv 64 (A + 2)) (Z_to_bv 64 (shadow_of Fr)) (Z_to_bv 64 (shadow_of Fr + 4)) s9 s10 s11
                v3 v4 v5 v6 FR fc m3 (sau_tr_s1 SPE) lo (A + 2) Lc config el ext).
      1: exact L0.
      1: exact CLEN.
      1: exact LEXT.
      1: ulia.
      1: chk "AE-stk" (exact (proj1 (stk_split psegsAUS m3 lo (sau_tr_s1 SPE) SPE
                                      (stk_wmonoSAU m m3 lo SPE ST ltac:(ulia) WM03) ltac:(ulia)))).
      1: rewrite PRS in LO; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK; ulia.
      1: ulia.
      1: chk "AE-el" (rwtr AEFc MU03 WM03).
      1: chk "AE-ext" (rwtr AEFd MU03 WM03).
      1: exact MI3.
      1: unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK.
      1: assert (ZS1 : shz0 psegsAUS m3 (sau_tr_s1 SPE - (16 + 4096)) 16).
      { chk "AE-ZS1" (
          eapply ASpPresSAU.shz0_munchA; [| exact MU03| djl];
          unfold stk_shz0 in SZS; rewrite PRS in SZS;
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZS]; ulia). }
      1: assert (ZS2 : shz0 psegsAUS m3 (sau_tr_s1 SPE - (16 + 4096) + 16) 4096).
      { chk "AE-ZS2" (
          eapply ASpPresSAU.shz0_munchA; [| exact MU3| unfold t25_wrSAU; djl];
          unfold stk_shz0 in SZK2; replace (sau_tr_s1 SPE - (16 + 4096) + 16) with (sau_tr_s1 SPE - 4096) by ulia;
          exact SZK2). }
      1: chk "AE-ZS" (
           exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS m3 (sau_tr_s1 SPE - (16 + 4096)) 16 4096
                    ltac:(ulia) ltac:(ulia) ltac:(ulia)
                    ltac:(clear - S1A; Z.div_mod_to_equations; lia) ltac:(clear - S1A; Z.div_mod_to_equations; lia)
                    ltac:(ulia) ZS1 ZS2)).
      1: chk "AE-shs" (rewrite ShzArithA.shadow_of_div;
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK, SHB; Z.div_mod_to_equations; lia).
      1: chk "AE-rstk" (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RLOS| ulia| ulia]).
      1: exact RIMG.
      1: chk "AE-cfg" (
           apply BAM3; [| ulia| rewrite length_map, CLEN; unfold zlength in *; ulia];
           pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.bytes_at_skipnAE m A _ 2 BA
                         ltac:(rewrite length_map; ulia)) as BC;
           pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.bytes_at_firstnAE m _ _ (Z.to_nat Lc) BC) as BC2;
           change (Z.of_nat 2) with 2 in BC2; rewrite skipn_map, firstn_map in BC2;
           unfold config, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config; exact BC2).
      1: intros GE3.
         assert (LCM : Z.min (Lc - 2) 4096 <= Lc - 2) by ulia.
         assert (LC0 : 0 < Z.min (Lc - 2) 4096) by ulia.
         split; [chk "AG-HM" (unfold HIGHMEM_LO; ulia)|].
         split; [chk "AG-16" (unstowed; Z.div_mod_to_equations; lia)|].
         split; [chk "AG-IMG" (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *; ulia)|].
         split; [chk "AG-LO" ulia|].
         split; [chk "AG-SH" djt|].
         split.
         { chk "AG-RTC" (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch;
                         [exact RTC| exact MU03| exact WM03|];
                         intros x Hx; clear - Hx AL LOA LO PRS B FAB FKR; frame_disjoint). }
         split.
         { chk "AG-IMEM" (destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_rtcells AI _ _ _ _ _ HP3)
                            as (_ & _ & R3 & R4 & _ & _ & R7 & _);
                          split; [exact R3| split; [exact R7| exact R4]]). }
         split.
         { chk "AG-SHZC" (
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShzHeapA.shz_of_ablock_any;
             [ exact ASH3
             | unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *; ulia
             | ulia
             | clear - ABM3; Z.div_mod_to_equations; lia
             | ulia | ulia | ulia ]). }
         split.
         { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
           split; [chk "WC-AM" (unfold amem_rng, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk,
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS,
                                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, SHB in *; ulia)|].
           split; [chk "WC-40" ulia|].
           exists RLO0, RHI0.
           split; [chk "WC-M1" (clear - RL1; Z.div_mod_to_equations; lia)|].
           split; [chk "WC-M2" (clear - RL2; Z.div_mod_to_equations; lia)|].
           split; [chk "WC-L" ulia|]. split; [chk "WC-H" ulia|].
           assert (WSH : shadow_of RLO0 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad RLO0).
           { chk "WC-SH" (
               clear - RL1; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
               rewrite Z.shiftr_div_pow2 by ulia; change (2 ^ 3) with 8; unfold SHB; ulia). }
           assert (WLN : Z.of_nat (nshz RLO0 (RHI0 - RLO0)) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (RHI0 - RLO0)).
           { chk "WC-LN" (
               rewrite nshz_val_anyT by (clear - RL3 RL4 ABN3; lia);
               unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen; rewrite Z.shiftr_div_pow2 by ulia;
               change (2 ^ 3) with 8; clear - RL1 RL2 RL3 RL4 ABN3; Z.div_mod_to_equations; lia). }
           chk "WC-SHW" (unfold shw; rewrite WSH, WLN; exact RL6). }
         assert (PX3 : shz0 psegsAUS m3 PAEF_EXT PAEF_EXT_MAX).
         { chk "PX3" (destruct G3 as (_ & GS3 & _); unfold glob_stat_shzSAU in GS3; tauto). }
         split.
         { chk "AG-SHZX" (apply (shz0_shz psegsAUS); [unfold PAEF_EXT; ulia| ulia|];
                          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact PX3];
                          unfold PAEF_EXT, PAEF_EXT_MAX in *; ulia). }
         split.
         { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
           split; [chk "WX-AM" (unfold amem_rng, PAEF_EXT, SHB; ulia)|].
           split; [chk "WX-40" ulia|].
            
           exists (64 * (PAEF_EXT / 64)), (64 * (PAEF_EXT / 64) + 4160).
           split; [chk "WX-M1" reflexivity|]. split; [chk "WX-M2" reflexivity|].
           split; [chk "WX-L" (first [ (apply Z.leb_le; vm_compute; reflexivity)
                                     | (unfold PAEF_EXT; Z.div_mod_to_equations; lia) ])|].

split; [chk "WX-H" (
                     assert (CL : PAEF_EXT + 4096 <= 64 * (PAEF_EXT / 64) + 4160) by vmle;
                     pose proof (Z.le_min_r (Lc - 2) 4096) as MN;
                     revert CL MN; generalize (Z.min (Lc - 2) 4096) as zmn;
                     generalize (64 * (PAEF_EXT / 64)) as wlo; generalize PAEF_EXT as pex;
                     intros pex wlo zmn CLc MNc; clear - CLc MNc; lia)|].
           chk "WX-SHW" (
             destruct G3 as (_ & _ & GW3);
             change (shw psegsAUS m3 (64 * (PAEF_EXT / 64)) (64 * (PAEF_EXT / 64) + 4160 - 64 * (PAEF_EXT / 64)));
             exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub psegsAUS m3 A_DSLC_LO (A_DSLC_HI - A_DSLC_LO)
                      (64 * (PAEF_EXT / 64)) (64 * (PAEF_EXT / 64) + 4160 - 64 * (PAEF_EXT / 64))
                      ltac:(apply Z.leb_le; vm_compute; reflexivity) ltac:(apply Z.leb_le; vm_compute; reflexivity)
                      ltac:(apply Z.ltb_lt; vm_compute; reflexivity)
                      ltac:(apply Z.leb_le; vm_compute; reflexivity) ltac:(apply Z.leb_le; vm_compute; reflexivity) GW3)). }
         split; [chk "AG-64" (unfold zlength in *; ulia)|].
         split; [chk "AG-RNGC" (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact ARNG3| ulia| ulia])|].
         split.
         { chk "AG-WSRC" (
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RL5| |];
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
             rewrite !Z.shiftr_div_pow2 by ulia; change (2 ^ 3) with 8;
             unstowed; Z.div_mod_to_equations; lia). }
         { chk "AG-WSRX" (
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng;
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RIMGSH| |];
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, PAEF_EXT;
             rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
             rewrite !Z.shiftr_div_pow2 by ulia; change (2 ^ 3) with 8; unfold SHB;
             unstowed; Z.div_mod_to_equations; lia). } }
    intros ms (w0 & w1 & w2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & m4 & -> & MU4 & WM4 & MI4 & ST4
               & SZ4 & LC4 & (rest & LR4 & EX4)).
     
    assert (ST4E : stk psegsAUS m4 lo SPE).
    { chk "ST4E" (eapply stk_wmonoSAU; [exact ST2| ulia|
                    exact (wmono_trans psegsAUS _ _ _ WM3 WM4)]). }
    assert (SLOTS : exists q24 q32 q40 q48 q56 q72 q80 q88 q96 q104 q112 q120 q128 q136 q168 q184 q192 q200 q208 q216 q224
                           q232 q240 q248 q256 q264 q272 q280 : word,
               rw_cells psegsAUS m4 (sau_tr_s1 SPE + 24)
                 [C8 q24; C8 q32; C8 q40; C8 q48; C8 q56; C8 (Z_to_bv 64 (shadow_of Fr + 4)); C8 q72; C8 q80; C8 q88; C8 q96;
                  C8 q104; C8 q112; C8 q120; C8 q128; C8 q136; C8 (Z_to_bv 64 (A + 6 + Lc));
                  C8 (Z_to_bv 64 (zlength content - 6 - Lc)); C8 v160; C8 q168; C8 (Z_to_bv 64 Lc); C8 q184; C8 q192; C8 q200;
                  C8 q208; C8 q216; C8 q224; C8 q232; C8 q240; C8 q248; C8 q256; C8 q264; C8 q272; C8 q280]).
    { chk "SLOTS" (
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.ae_wrSAU in MU4;
        pose proof (munch_catT _ _ _ _ _ MU2 (munch_catT _ _ _ _ _ MU3 MU4)) as MU14;
        pose proof (wmono_trans psegsAUS _ _ _ WM2 (wmono_trans psegsAUS _ _ _ WM3 WM4)) as WM14;
        unfold t25_wrSAU in MU14; cbn [app] in MU14;
        apply (slots33SAU m4 lo SPE (sau_tr_s1 SPE)); [exact ST4E| ulia| ulia| rwtr S64 MU4 WM4| rwtr SL1 MU14 WM14
                                                     | rwtr S160 MU4 WM4| rwtr S176 MU4 WM4]). }
    destruct SLOTS as (q24 & q32 & q40 & q48 & q56 & q72 & q80 & q88 & q96 & q104 & q112 & q120 & q128 & q136 & q168 & q184
                       & q192 & q200 & q208 & q216 & q224 & q232 & q240 & q248 & q256 & q264 & q272 & q280 & SLOTS).
    assert (ARM4 : rw_cells psegsAUS m4 AddrAUS.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]).
    { chk "ARM4" (
        destruct DSL0 as (DA & _);
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.ae_wrSAU in MU4;
        pose proof (munch_catT _ _ _ _ _ MU03 MU4) as MU04; pose proof (wmono_trans psegsAUS _ _ _ WM03 WM4) as WM04;
        cbn [app] in MU04; rwtr DA MU04 WM04). }
    assert (FAR4 : rw_cells psegsAUS m4 AddrAUS.d_fa_ready [C1 (Z_to_bv 8 0)]).
    { chk "FAR4" (
        destruct DSL0 as (_ & DF & _);
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.ae_wrSAU in MU4;
        pose proof (munch_catT _ _ _ _ _ MU03 MU4) as MU04; pose proof (wmono_trans psegsAUS _ _ _ WM03 WM4) as WM04;
        cbn [app] in MU04; rwtr DF MU04 WM04). }
    assert (X0 : 0 <= (if Lc =? 0 then 0 else bv_unsigned (Z_to_bv 8 (nth 2 content 0))) < 256).
    { chk "X0" (destruct (Lc =? 0); [ulia|]; pose proof (bv_unsigned_in_range 8 (Z_to_bv 8 (nth 2 content 0))) as R;
                 unfold bv_modulus in R; cbn in R; ulia). }
    mark X0.
    eapply (SAU_tr_T6 RNG _ (sau_tr_s1 SPE) Fr (if Lc =? 0 then 0 else bv_unsigned (Z_to_bv 8 (nth 2 content 0)))
              q24 q32 q40 q48 q56 (Z_to_bv 64 (shadow_of Fr + 4)) q72 q80 q88 q96 q104 q112 q120 q128 q136
              (Z_to_bv 64 (A + 6 + Lc)) (Z_to_bv 64 (zlength content - 6 - Lc)) v160 q168 (Z_to_bv 64 Lc)
              q184 q192 q200 q208 q216 q224 q232 q240 q248 q256 q264 q272 q280 m4 FR fc
              (Z_to_bv 64 SAU_T_AE_RA) gp (Z_to_bv 64 RATP_A) w0 w1 w2 (Z_to_bv 64 SPE) e0 e1 e2 e3 e4 e5 e6 e7
              (Z_to_bv 64 Fr) (Z_to_bv 64 SHB) (Z_to_bv 64 (A + 2)) (Z_to_bv 64 (shadow_of Fr)) (Z_to_bv 64 (shadow_of Fr + 4))
              s9 s10 s11 w3 w4 w5 w6 (Z_to_bv 8 1) (Z_to_bv 8 0)).
    1: exact X0.
    1: ulia.
    1: ulia.
    1: chk "T6-rng" (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RLOS| ulia| ulia]).
    1: exact SLOTS.
    1: exact ARM4.
    1: exact FAR4.
    1: exact MI4.
    1: exact RIMG.
    intros m5 d1 d2 d3 d4 d5 d6 SLOTS5 ARM5 FAR5 MU5 WM5 MI5.
     
    pose proof (munch_catT _ _ _ _ _ MU4 MU5) as MU45.
    pose proof (wmono_trans psegsAUS _ _ _ WM4 WM5) as WM45.
    pose proof (munch_catT _ _ _ _ _ MU3 MU45) as MU35.
    pose proof (wmono_trans psegsAUS _ _ _ WM3 WM45) as WM35.
    pose proof (munch_catT _ _ _ _ _ MU2 MU35) as MU25.
    pose proof (wmono_trans psegsAUS _ _ _ WM2 WM35) as WM25.
    pose proof (munch_catT _ _ _ _ _ MU1 MU25) as MUA.
    pose proof (wmono_trans psegsAUS _ _ _ WM1 WM25) as WMA.
    pose proof (munch_catT _ _ _ _ _ MU1 (munch_catT _ _ _ _ _ MU2 MU3)) as MU13.
    pose proof (wmono_trans psegsAUS _ _ _ WM1 (wmono_trans psegsAUS _ _ _ WM2 WM3)) as WM13.
    unfold t01_wrSAU, t25_wrSAU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.ae_wrSAU, t6_wrSAU,
      SAU_TR_FRAME, SAU_TR_SAVES in MUA, MU25, MU35, MU45, MU13.
    cbn [app] in MUA, MU25, MU35, MU45, MU13.
    stow.
    

    let W := lazymatch type of MUA with munch ?W _ _ => W end in
    assert (IMAGE_FRAME : image_frameT W).
    { clear - AL LOA LO PRS B LY7 FLO.
      unfold image_frameT. intros a n bound exceptions.
      cbn [image_writesT disjoint_from] in exceptions |- *.
      destruct exceptions as (ext & count & armed & ready & _).
      repeat split; try exact I;
        first [ exact ext | exact count | exact armed | exact ready |
                left; eapply Z.le_trans; [exact bound|];
                rewrite ?ShzArithA.shadow_of_div;
                unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK in *;
                Z.div_mod_to_equations; lia ]. }

    assert (ST5 : stk psegsAUS m5 lo SPE).
    { chk "ST5" (eapply stk_wmonoSAU; [exact ST| ulia| exact WMA]). }
     
    assert (BAM5 : forall A0 bs, bytes_at psegsAUS m A0 bs -> A <= A0 -> A0 + Z.of_nat (length bs) <= A + cap ->
                     bytes_at psegsAUS m5 A0 bs).
    { intros A0 bs H0 H1 H2. mark H1. mark H2. chk "BAM5" (
        eapply bytes_at_transport; [| exact MU35| djl];
        eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_fr25.bytes_at_fk_keepSAU (map to_ablock LB ++ LF) m1 m2);
        [ eapply bytes_at_transport; [exact H0| exact MU1| unfold t01_wrSAU, SAU_TR_FRAME, SAU_TR_SAVES; djl]
        | exact FKK
        | intros i Hi; exists (to_ablock (p, A, cap)); split; [exact INB2|];
          cbn [to_ablock OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size fst snd]; ulia ]). }
     
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done. cbv beta.
    set (X := if Lc =? 0 then 0 else bv_unsigned (Z_to_bv 8 (nth 2 content 0))) in *.
    assert (XC0 : X = nth 0 config 0).
    { chk "XC0" (exact (xc0_lemSAU content Lc LEN L0 FBC)). }
    exists Fr, (Z_to_bv 64 SAU_T_AE_RA), w0, w1, w2, d1, d2, d3, d4, d5, d6, e7, (Z_to_bv 64 Fr),
      (Z_to_bv 64 (shadow_of Fr + 4)), w3, w4, w5, w6, FR, fc, m5,
      (t6_recSAU Fr X Fr (shadow_of (Fr + 32)) (A + 2) (A + 6 + Lc) (zlength payload)
         (seed_ofSAU (nth 1 config 0)) (zlength config) (bv_unsigned q264)).
    cbv zeta.
    set (F := ACTXA _ _ _ _ _ _ _ _ _ _ _ _).
    split.
    { chk "REGS" (
        subst F; unfold hregsSAU, lregsSAU, V_A; cbn [ac_sp ac_gp ac_fr ac_cfg];
        rewrite (MState.Z_to_bv_bv_unsigned gp); unfold SAU_V_OFF;
        replace (Fr + 32 + 192) with (Fr + 224) by ulia; replace (Fr + 32 + 576) with (Fr + 608) by ulia; reflexivity). }
    split; [exact FRM|].
    pose proof (t6_slots_invSAU F
                  (SPCSAU payload config (1 + nth 0 config 0 mod 4) (Z.testbit (nth 0 config 0) 2)
                     (Z.shiftl 1024 (2 * ((nth 0 config 0 / 8) mod 4))))
                  Fr X (bv_unsigned q264)) as SIFS.
    assert (SIFS' : slots_invSAU F
                      (SPCSAU payload config (1 + nth 0 config 0 mod 4) (Z.testbit (nth 0 config 0) 2)
                         (Z.shiftl 1024 (2 * ((nth 0 config 0 / 8) mod 4))))
                      (t6_recSAU Fr X Fr (shadow_of (Fr + 32)) (A + 2) (A + 6 + Lc) (zlength payload)
                         (seed_ofSAU (nth 1 config 0)) (zlength config) (bv_unsigned q264))
                    /\ flags_slotsSAU
                         (t6_recSAU Fr X Fr (shadow_of (Fr + 32)) (A + 2) (A + 6 + Lc) (zlength payload)
                            (seed_ofSAU (nth 1 config 0)) (zlength config) (bv_unsigned q264)) false).
    { apply SIFS.
      1: exact X0.
      1: chk "SIFS-2" (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ in *; unstowed; ulia).
      1: chk "SIFS-3" reflexivity.
      1: chk "SIFS-4" reflexivity.
      1: chk "SIFS-5" (cbn [k_repeats]; rewrite XC0; reflexivity).
      1: chk "SIFS-6" (cbn [k_terse]; rewrite XC0; reflexivity).
      1: chk "SIFS-7" (cbn [k_step_max]; rewrite XC0; reflexivity). }
    destruct SIFS' as [SI FS]. clear SIFS.
    split.
    {  
      destruct (fk_piecesSAU m2 Fr j0 j1 j2 junk _ RW) as ((fv2 & P2) & (fv3 & P3) & (fv4 & P4) & (fv5 & P5) & P6).
      try unfold stowT in DSL0.
      destruct DSL0 as (DA & DF & DI & DS1 & DS2 & DS3 & DS4).
      unfold RepHeadSAU. subst F. unfold V_A. cbn [ac_fr ac_L ac_lb ac_fk ac_sp ac_lo ac_ab ac_pay ac_cfg ac_buf].
      unfold SAU_V_OFF.
      split.
      { chk "RH-V" (exists [CB 648 fv2]; split; [rwtr P2 MU35 WM35| reflexivity]). }
      split.
      { assert (E1 : shadow_of (Fr + 32) = shadow_of Fr + 4).
        { chk "VSH-E1" (rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
                        clear - F64; Z.div_mod_to_equations; lia). }
        assert (E2 : nshz (Fr + 32) 648 = 81%nat).
        { chk "VSH-E2" (apply Nat2Z.inj; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.nshz_val by ulia;
                        clear - F64 F0; Z.div_mod_to_equations; lia). }
        assert (VSH3 : shz0 psegsAUS m3 (Fr + 32) 648).
        { chk "VSH-3" (
            unfold shz0, u8ro; rewrite E1, E2;
            split; [chk "VSH-B1" (clear - FSL; lia)|];
            split; [chk "VSH-B2" (rewrite repeat_length; clear - FSH; lia)|];

            chk "VSH-FIL" (
              intros i Hi; rewrite repeat_length in Hi; rewrite nth_error_repeat by exact Hi; unfold Mem.mrd;
              rewrite FIL; [reflexivity|];
              rewrite Mem.wa_unsigned by (clear - FSH FSL Hi; lia); clear - Hi; lia)). }
        chk "RH-VSH" (unfold SAU_V_SIZE; eapply ASpPresSAU.shz0_munchA; [exact VSH3| exact MU45| djl]). }
      split.
      { chk "RH-STAT" (
          unfold statics0SAU;
          split; [exists 0; split; [ulia| exact ARM5]|];
          split; [exact FAR5|];
          split; [rwtr DI MUA WMA|]; split; [rwtr DS1 MUA WMA|]; split; [rwtr DS2 MUA WMA|];
          split; [rwtr DS3 MUA WMA| rwtr DS4 MUA WMA]). }
      split.
      { chk "RH-HEAP" (
          assert (HP3' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L RNG (psa_m st)
                           (map to_ablock LB ++ LF ++ [FKBo 5 Fr]) m3)
            by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_perm AI); [| exact HP3];
                rewrite app_assoc; apply Permutation.Permutation_cons_append);
          assert (CLW : forall lo0 hi0, ((ATOP + 4096 <= lo0 /\ hi0 <= 2^47)
                                         \/ (A_DSLC_LO <= lo0 /\ hi0 <= A_DSLC_HI)) ->
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_range
                      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI)
                      (map to_ablock LB ++ LF ++ [FKBo 5 Fr]) (ATOP + 4096) lo0 (hi0 - lo0));
          [ intros lo0 hi0 [[C1 C2]|[C1 C2]];
            [ left; left; split; clear - C1 C2; lia
            | left; right; left; destruct ACI_DSLC as (iv & IV & IV1 & IV2); exists iv;
              split; [exact IV| clear - C1 C2 IV1 IV2; lia] ]
          | ];
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [| exact MU5| exact WM5|];
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_frame AI); [exact HP3'| exact MU4| exact WM4|];
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.ae_wrSAU;
            repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
            [ apply CLW; left; split; clear - LOA LO PRS B SAB AB47;
              unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK; lia
            | right; right; left; split; clear - AL LOA LO PRS B SAB AB47;
              rewrite ?ShzArithA.shadow_of_div;
              unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK;
              Z.div_mod_to_equations; lia
            | apply CLW; right; split; vmle
            | apply CLW; right; split; vmle ]
          | unfold t6_wrSAU; repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
            [ apply CLW; left; split; clear - LOA LO PRS B SAB AB47; lia
            | apply CLW; right; split; vmle
            | apply CLW; right; split; vmle ] ]). }
      split.
      { unfold BaseSAU. exists errv.
         
        cbn [ac_fr ac_L ac_lb ac_fk ac_sp ac_lo ac_ab ac_pay ac_cfg ac_buf ab3_addr ab3_size fst snd].
        repeat match goal with |- context [d_cfg ?d] => change (d_cfg d) with config end.
        repeat match goal with |- context [d_prog ?d] => change (d_prog d) with payload end.
        split.
        { chk "B-AEF" (
            unfold aef_cells; split; [rwtr AEFa MUA WMA|];
            split; [rwtr AEFb MUA WMA|];
            split; [rwtr LC4 MU5 WM5| exists rest; split; [exact LR4| rwtr EX4 MU5 WM5]]). }
        split.
        { chk "B-SO" (eapply ASpPresSAU.stdout_file_munchA; [exact SO| exact MUA| djl| djl]). }
        split.
        {
          chk "B-PAY" (
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.bytes_at_skipnAE m A _
                          (Z.to_nat (6 + Lc)) BA ltac:(rewrite length_map; unfold zlength in *; ulia)) as BP;
            rewrite skipn_map in BP;
            replace (A + Z.of_nat (Z.to_nat (6 + Lc))) with (A + 6 + Lc) in BP by ulia;
            apply BAM5;
            [ chk "PAY-BP" (unfold payload, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload, to_bytes;
                            match goal with
                            | |- bytes_at _ _ _ (map _ (skipn ?k _)) => replace k with (Z.to_nat (6 + Lc)) by ulia
                            end;
                            exact BP)
            | ulia
            | chk "PAY-LEN" (unfold payload, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload in *;
                             unfold to_bytes; rewrite length_map, length_skipn; unfold zlength in *; ulia) ]). }
        split.
        { chk "B-CFG" (
            apply BAM5; [| ulia| unfold to_bytes; rewrite length_map, CLEN; unfold zlength in *; ulia];
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.bytes_at_skipnAE m A _ 2 BA
                          ltac:(rewrite length_map; ulia)) as BC;
            pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_aecall.bytes_at_firstnAE m _ _ (Z.to_nat Lc) BC) as BC2;
            change (Z.of_nat 2) with 2 in BC2; rewrite skipn_map, firstn_map in BC2;
            unfold config, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_config, to_bytes; exact BC2). }
        split; [cbn [ab3_addr fst snd]; slia|].
        split; [chk "B-LE1" (unfold zlength at 1; rewrite CLEN; slia)|].
        split; [chk "B-LE2" (cbn [ab3_addr ab3_size fst snd];
                             unfold payload, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload, zlength;
                             rewrite length_skipn;
                             first [ (djslim; unfold zlength in *; ulia) | (unfold zlength in *; ulia) ])|].
        split; [chk "B-ERR" (rwtr ERR MUA WMA)|].
        split; [chk "B-UPC" (destruct UPC as [U1 U2]; split; [rwtr U1 MUA WMA| rwtr U2 MUA WMA])|].
        split; [exact MI5|].
        split; [chk "B-STK" (exact (proj1 (stk_split psegsAUS m5 lo (sau_tr_s1 SPE) SPE ST5 ltac:(slia))))|].
        split.
        { chk "B-AUX" (
            destruct AUX as (av & vs & r & rnd & X1 & X2 & X3 & X4); mark X4;
            exists av, vs, r, rnd; split; [rwtr X1 MUA WMA|];
            split; [eapply bytes_at_transport; [exact X2| exact MUA| djl]|];
            split; [eapply bytes_at_transport; [exact X3| exact MUA| djl]| exact X4]). }
        split.
        { chk "B-RTC" (
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RTC| exact MUA| exact WMA|];
            intros x Hx; clear - Hx AL LOA LO PRS B FAB FKR; frame_disjoint). }
        split.
        {
          chk "B-SHZ" (
            unfold stk_shz0, ARM_STACK_A;
            replace 131072 with ((131072 - 4112) + 4112) at 2 by ulia;
            apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app;
            [ chk "SHZ-P0" ulia
            | ulia
            | ulia
            | chk "SHZ-M1" (clear - S1A; Z.div_mod_to_equations; lia)
            | chk "SHZ-M2" (clear - S1A; Z.div_mod_to_equations; lia)
            | chk "SHZ-TOP" ulia
            | chk "SHZ-LO" (eapply ASpPresSAU.shz0_munchA; [| exact MUA| djl];
                            unfold stk_shz0 in SZS; rewrite PRS in SZS;
                            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZS]; ulia)
            | chk "SHZ-HI" (eapply ASpPresSAU.shz0_munchA; [| exact MU5| djl];
                            unfold stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.AEF_EXT_STK in SZ4;
                            replace (sau_tr_s1 SPE - 131072 + (131072 - 4112)) with (sau_tr_s1 SPE - (16 + 4096)) by ulia;
                            exact SZ4) ]). }
        split.
        {
          chk "B-SHW" (
            unfold stk_shw, ARM_STACK_A; unfold stk_shw in SWS; rewrite PRS in SWS;
            match type of SWS with
            | shw _ _ ?P ?len =>
                pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub psegsAUS m P len
                              (sau_tr_s1 SPE - 131072) 131072
                              ltac:(ulia) ltac:(ulia) ltac:(ulia) ltac:(ulia) ltac:(ulia) SWS) as W0
            end;
            unfold shw in W0 |- *; eapply wr_at_transport; [exact W0| exact WMA]). }
        split.
        { chk "B-GLOB" (eapply glob_keepSAU; [exact GSZ| exact MUA| exact WMA|];
                         intros x Hx; clear - Hx AL LOA LO PRS B FAB FKR; frame_disjoint). }
        split.
        { split.
          {
            chkL "B-PENVM" (
              eapply penvA_m_munch2SAU; [| | exact MU45| exact WM45|

                eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.PenvKeepSAU.penvA_m_munchSAU;
                [ | | exact MU13| exact WM13| exact PENV ];
                [ intros A0 n0 H1 H2 _; chk "PENVM-K1"
                    (clear - H1 H2 AL LOA LO PRS B FAB FKR; frame_disjoint)
                | intros A0 n0 H1 H2 _; chk "PENVM-K2"
                    (clear - H1 H2 AL LOA LO PRS B FAB FKR; frame_disjoint) ] ];
              [ intros A0 n0 _ H2 _ H4; cbn [disjoint_from] in H4;
                destruct H4 as (X1 & X2 & X3 & X4 & _);
                chk "PENVM-D1" (clear - X1 X2 X3 X4 H2 AL LOA LO PRS B FAB FKR; frame_disjoint)
              | intros A0 n0 H1 H2 _; chk "PENVM-D2"
                  (clear - H1 H2 AL LOA LO PRS B FAB FKR; frame_disjoint) ]). }
          { chk "B-PENVR" (
              destruct PENV as (_ & _ & _ & STRS);
              split;
              [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.Stdio_kit.rrng;
                eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RIMGSH| |];
                (let XX := fresh "XX" in intro XX; vm_compute in XX; discriminate XX)
              | pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.penvA_strs_low as LOW;
                rewrite forallb_forall in LOW; rewrite Forall_forall in STRS |- *; intros pp IN;
                specialize (LOW pp IN); apply Z.leb_le in LOW;
                destruct (STRS pp IN) as (_ & _ & A1 & A2 & _);
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng;
                eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RIMGSH| |];
                clear - LOW A1 A2;
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF,
                  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *;
                rewrite ?OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
                rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *; unfold SHB, zlength in *;
                assert (IL : AddrAUS.img_lo mod 64 = 0) by (vm_compute; reflexivity);
                Z.div_mod_to_equations; lia ]). } }
        split.
        { chk "B-ERRV" (rewrite <- (MState.Z_to_bv_bv_unsigned errv) at 1; reflexivity). }
        split.
        { chk "B-SYS" (eapply ASpPresSAU.sys_cells_munchSAU; [exact SYZ| exact MUA| djl]). }
        { chk "B-SBUF" (eapply ASpPresSAU.sbufs_cellsA_munch; [exact SBF| exact MUA| djl| djl| djl| djl]). } }
      {
        chkL "RH-VHULL" (
          unfold vhull_okA, vhullA_lo, vhullA_hi; split;
          [
            chk "VHULL-W" (
            first [ assert (FBV : Fr + 2048 <= 2 ^ 60)
                      by first [ (clear - FSH; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div in FSH;
                                  unfold SHB in FSH; Z.div_mod_to_equations; lia)
                               | ulia ]
                  | (idtac "VHULL-W AT FBV"; fail) ];
            first [ pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub psegsAUS m2 Fr 2048
                          (64 * ((Fr + 32) / 64)) (64 * ((Fr + 32 + VSIZE + 63) / 64) - 64 * ((Fr + 32) / 64))
                          ltac:(clear - F0; lia) ltac:(clear - F64; Z.div_mod_to_equations; lia)
                          ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE; clear - F64; Z.div_mod_to_equations; lia)
                          ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE; clear - F64; Z.div_mod_to_equations; lia)
                          FBV SWF) as W0
                  | (idtac "VHULL-W AT shw_sub"; fail) ];
            first [ (unfold shw in W0 |- *; eapply wr_at_transport; [exact W0| exact WM35])
                  | (lazymatch goal with |- ?G => idtac "VHULL-W GOAL" G end;
                     lazymatch type of W0 with ?T => idtac "VHULL-W HAVE" T end; fail) ])
          | chk "VHULL-R" (
            destruct RFAKE as (_ & RFS & _);
            eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact RFS| |];
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ,
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.VSIZE in *;
            rewrite ?Z.shiftr_div_pow2 by tz; change (2 ^ 3) with 8;
            unstowed; Z.div_mod_to_equations; lia) ]). } }
    split.
    {  
      destruct (fk_piecesSAU m2 Fr j0 j1 j2 junk _ RW) as ((fv2 & P2) & (fv3 & P3) & (fv4 & P4) & (fv5 & P5) & P6).
      assert (SEED : v160 = Z_to_bv 64 (seed_ofSAU (nth 1 config 0))).
      { chk "SEED" (rewrite EV160; f_equal; exact (seed_lemSAU content Lc LEN L0 FBC)). }
      unfold sprivSAU, fkprivSAU. subst F. cbn [ac_fr ac_L ac_sp].
      split.
      { chk "SP-SCR" (destruct (stk_cbSAU m5 lo SPE (sau_tr_s1 SPE) SAU_SCR_N ST5 ltac:(slia) ltac:(unfold SAU_SCR_N; slia))
                        as [j J]; exists j; exact J). }
      split.
      {
        chk "SP-SLOTS" (
          unfold SAU_SLOT_OFF;
          first [ rewrite <- t6_slots_cellsSAU | (idtac "SP-SLOTS AT rewrite t6_slots_cellsSAU"; fail) ];
          first [ replace (Z_to_bv 64 (shadow_of (Fr + 32))) with (Z_to_bv 64 (shadow_of Fr + 4))
                    by (f_equal; rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShzArithA.shadow_of_div;
                        clear - F64; Z.div_mod_to_equations; lia)
                | (idtac "SP-SLOTS AT replace shadow"; fail) ];
          first [ rewrite <- SEED | (idtac "SP-SLOTS AT rewrite SEED"; fail) ];
          first [ rewrite (MState.Z_to_bv_bv_unsigned q264) | (idtac "SP-SLOTS AT rewrite q264"; fail) ];
          first [ replace (zlength payload) with (zlength content - 6 - Lc)
                    by (unfold payload, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DriverD.hdr_payload, zlength;
                        rewrite length_skipn;
                        first [ (djslim; unfold zlength in *; lia) | (unfold zlength in *; lia) ])
                | (idtac "SP-SLOTS AT replace payload"; fail) ];
          first [ replace (zlength config) with Lc by (unfold zlength; rewrite CLEN; slia)
                | (idtac "SP-SLOTS AT replace config"; fail) ];
          first [ exact SLOTS5
                | (lazymatch goal with |- ?G => idtac "SP-SLOTS GOAL" G end;
                   lazymatch type of SLOTS5 with ?T => idtac "SP-SLOTS HAVE" T end; fail) ]). }
      split.
      { chk "SP-GAP" (destruct (stk_cbSAU m5 lo SPE (sau_tr_s1 SPE + SAU_GAP_OFF) SAU_GAP_N ST5
                                  ltac:(unfold SAU_GAP_OFF; slia) ltac:(unfold SAU_GAP_OFF, SAU_GAP_N; slia)) as [j J];
                        exists j; exact J). }
      split.
      { chk "SP-FR2" (unfold SAU_SLOT_FR2; rwtr FR312 MU45 WM45). }
      split.
      { chk "SP-SER" (destruct (stk_cbSAU m5 lo SPE (sau_tr_s1 SPE + SAU_S_OFF) 24 ST5
                                  ltac:(unfold SAU_S_OFF; slia) ltac:(unfold SAU_S_OFF; slia)) as [j J]; exists j; exact J). }
      split.
      { chk "SP-SAVES" (unfold SAU_TR_SAVES in SAV |- *; rwtr SAV MU25 WM25). }
      split.
      {  
        split; [chk "FK-HDR" (rwtr HDR MU45 WM45)|].
        split; [chk "FK-MID" (exists fv3; unfold SAU_TR_MID, SAU_TR_MID_N; rwtr P3 MU35 WM35)|].
        split; [chk "FK-LINE" (exists fv4; unfold SAU_TR_LINE, SAU_TR_LINE_N; rwtr P4 MU35 WM35)|].
        split; [chk "FK-RZ" (exists fv5; unfold SAU_TR_RZ; rwtr P5 MU35 WM35)|].
        split; [chk "FK-FLAG" (unfold SAU_TR_FLAGW; rwtr P6 MU35 WM35)|].
        split; [chk "FK-SHL" (rwtr SHL MU45 WM45)| chk "FK-SHT" (unfold SAU_TR_SH_TAIL_OFF; rwtr SHT MU45 WM45)]. }
      split.
      { chk "SP-SHZ" (
          eapply ASpPresSAU.shz0_munchA; [| exact MUA| djl];
          unfold stk_shz0 in SZS; rewrite PRS in SZS;
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub; [| | | | | exact SZS]; ulia). }
      split.
      { chk "SP-STK" (exact (proj2 (stk_split psegsAUS m5 lo (sau_tr_s1 SPE) SPE ST5 ltac:(slia)))). }
      { chk "SP-SHW" (
          unfold stk_shw in SWS; rewrite PRS in SWS;
          match type of SWS with
          | shw _ _ ?P ?len =>
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shw_sub psegsAUS m P len
                            (sau_tr_s1 SPE) (SPE - sau_tr_s1 SPE)
                            ltac:(ulia) ltac:(ulia) ltac:(ulia) ltac:(ulia) ltac:(ulia) SWS) as W0
          end;
          unfold shw in W0 |- *; eapply wr_at_transport; [exact W0| exact WMA]). } }
    split; [exact SI|]. split; [exact FS|].
    split.
    { chk "SPCTX" (
        subst F; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_post2.fragT_spctxSAU;
        [ exact INB| exact LFB| exact FKR| exact SMD| exact SM0| exact SM2| exact ATR| exact NDS| exact FBC| exact ZLC
        | exact CAP| exact L0| exact L6| exact CAP8| exact SAB| exact AB47| exact LOA| exact LO| exact SP0| exact UNWZ
        | exact UNWM| exact SP16| exact F64| exact FAB ]). }
    split.
    { chk "FPA" (
        subst F; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_post2.fragT_fpaSAU;
        [ exact RLO| exact RLOSH| exact RIMG| exact RIMGSH| exact RFAKE| exact F0| exact F64| exact FLO| exact FHI ]). }
    split.
    { chk "UNW" (
        subst F; unfold unw_okSAU; cbn [sv1 sv8 ac_L];
        change (Z_to_bv 64 SPE) with (Z_to_bv 64 (bv_unsigned sp)); rewrite (MState.Z_to_bv_bv_unsigned sp);
        unfold hideT in RAMF; destruct RAMF as [RAM RAF];
        split; [exact RA4|]; split; [exact RAM|]; split; [exact RAF|]; split; [exact CST|];
        split; [intros r Hr; unfold SAU_TR_MALLOC_RAS in Hr; destruct Hr| exact UNWF]). }
    split.
    { chk "PRES" (
        subst F; eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_S01_T_post2.fragT_presSAU;
        [ exact MU1| exact MU2| exact MU3| exact MU4| exact MU5| exact WM1| exact WM2| exact WM3| exact WM4| exact WM5
        | exact FKK| exact HP2| exact LOA| exact LO| exact SAB| exact AB47| exact SP16| exact F0| exact F64| exact FAB
        | exact FLO| exact FHI| exact FKR| exact LFB| exact HP ]). }
    split.
    { chk "K-ASTR" (
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.KeepDefsSAU.astr_okSAU;
        intros (sa & H & OK); exists sa; split; [| exact OK];
        eapply rw_cells_transport; [exact H| exact MUA| exact WMA|]; sizes; djl). }
    split.
    { chk "K-ODR4" (
        intros a Ha Hin; cbn [In] in Hin;
        destruct Hin as [<-|[<-|[<-|[<-|[]]]]];
        (split;
        [ apply MUA; rewrite Mem.wa_unsigned by exact Ha;
          match goal with |- outside _ ?x => apply (disjoint_outside _ x 1); [djl| lia] end
        | intros W0; apply WMA; exact W0 ])). }
    intros A0 n0 W0 _ _. eapply wr_at_transport; [exact W0| exact WMA].
  Qed.
End FragTKProofSAU.
