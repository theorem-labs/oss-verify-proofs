(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndStmtAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import FreeShadowLaw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.

 

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate.
Import -(notations) ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require HookStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_drkStmtS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_deStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_deFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_de2FS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA1S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA2S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA3S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA4S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA5S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA6S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdEndA7S. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdInitEndA1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Export ZdInitEndDefsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC.
#[local] Abbreviation AFREE_STACK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.




 

Lemma bremsA_app : forall F G (bl : list (N * (aptrA * Z))), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA (F ++ G) bl = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA G (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl).
Proof. induction F as [|b F IH]; intros G bl; [reflexivity| cbn [app bremsA]; apply IH]. Qed.

Lemma lremsA_app : forall F G bl LBL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (F ++ G) bl LBL = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA G (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL).
Proof. induction F as [|b F IH]; intros G bl LBL; [reflexivity| cbn [app bremsA lremsA]; apply IH]. Qed.

Lemma lbl_relA_rems : forall F bl LBL, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL).
Proof.
  induction F as [|b F IH]; intros bl LBL H; [exact H|].
  cbn [bremsA lremsA]. apply IH. apply LibRepAP.lremA_bremA_rel. exact H.
Qed.

Lemma NoDup_bremsA : forall F (bl : list (N * (aptrA * Z))), List.NoDup (map fst bl) -> List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl)).
Proof. induction F as [|b F IH]; intros bl H; [exact H| cbn [bremsA]; apply IH; apply LibRepAP.NoDup_bremA; exact H]. Qed.

Lemma lremsA_incl : forall F bl LBL x, In x (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL) -> In x LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL x H; [exact H|].
  cbn [lremsA] in H. apply IH in H. exact (lremA_incl _ _ _ _ H).
Qed.

Lemma oslot_rems : forall F bl LBL o, List.NoDup (map fst bl) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA bl LBL ->
  (forall i k, o = Some (i, k) -> ~ In i F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oslot bl LBL o -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL) o.
Proof.
  intros F bl LBL [[i k]|] ND LR NI OS; cbn [oslot] in *; [| exact I].
  rewrite LibRepAP.bmapA_rems; [exact OS| exact ND| exact (NI i k eq_refl)| exact LR].
Qed.

Lemma nodup_app_apartA : forall (A B : list N) x, List.NoDup (A ++ B) -> In x A -> In x B -> False.
Proof.
  induction A as [|a A IH]; intros B x ND IA IB; [destruct IA|].
  cbn [app] in ND. apply NoDup_cons_iff in ND as [NI ND].
  destruct IA as [<-|IA]; [apply NI; apply in_or_app; right; exact IB| exact (IH B x ND IA IB)].
Qed.

 
Lemma oslot_apartA : forall F o G, List.NoDup (F ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oids o ++ G) -> forall i k, o = Some (i, k) -> ~ In i F.
Proof.
  intros F o G ND i k E IF. subst o. cbn [oids app] in ND.
  exact (nodup_app_apartA F (i :: G) i ND IF (or_introl eq_refl)).
Qed.

Section Walk.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Context `{!FreeShadowLaw AI}.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation replay := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres CI).

   
  Lemma apres_stepsA : forall (LO : list ablk3) F G bl LBL (FK : list ablock) SP (m0 m1 m2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem),
    apres (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL) ++ FK) SP m0 m1 ->
    apres (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA G (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA F bl) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA F bl LBL)) ++ FK) SP m1 m2 ->
    apres (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (F ++ G) bl LBL) ++ FK) SP m0 m2.
  Proof.
    intros LO F G bl LBL FK SP m0 m1 m2 K1 K2. rewrite lremsA_app.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres_trans; [| exact K2].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aheap_pres_weaken; [exact K1| lia|].
    intros b Hb. apply in_app_iff in Hb as [Hb|Hb]; [| apply in_or_app; right; exact Hb].
    apply in_map_iff in Hb as (x & <- & Hx). apply in_or_app; left. apply in_map.
    apply in_app_iff in Hx as [Hx|Hx]; [apply in_or_app; left; exact Hx|].
    apply in_or_app; right. exact (lremsA_incl _ _ _ _ Hx).
  Qed.

   
  Lemma dend_owalkA : forall (Lay : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS)
      (st : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock) (m : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (sp lo pv opq stv : Z) (bz kS : ablk3) (iS : N) (oP oH oR oW : option (N * ablk3)),
    AHEAPa Lay RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL ->
    List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m lo sp -> rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.ATOP + 4096 <= lo -> lo + 64 + AFREE_STACK <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (al_top Lay - lo) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    Forall (fun r => In [AFREE_PC; r] (al_U Lay)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.ade_ras ++ [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.A_DE_RA_ST]) ->
    In bz LO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr bz + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size bz -> pv mod 8 = 0 -> 0 <= opq < 2 ^ 64 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL iS = Some kS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL oP -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL oH ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL oR -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL oW ->
    List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32 + 128 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size kS ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdEndStmtAS.ade_cellsA m pv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32) opq stv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oval oP) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oval oH) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oval oR) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.oval oW) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_drkStmtS.drk_status_ok stv ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (replay (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS)) d) st
      (fun (pr : unit * DS) (st' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (RNG' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (ms' : machine_state) =>
         snd pr = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d))
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk Lay RNG RNG' /\    
         exists (m1 m' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.mem) (u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
           ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.A_DE_RA_ST) (Z_to_bv 64 (sp - 64)) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) u5 u6 u7
                         (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (pv + 72)) u10 u11 u12 u13 u14 u15 u16 u17
                         (Z_to_bv 64 (pv + 80)) (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB) (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 56)))
                         (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (pv + 72))) (Z_to_bv 64 stv) s7
                         s8 s9 s10 s11 u28 u29 u30 u31)
                    FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.A_DE_RA_ST) fc None m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch [(sp - 64, sp)] m m1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m m1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.adeA_frame sp m1 ra s0 s1 s2 s3 s4 s5 s6
           /\ AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) m'
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so st /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' lo (sp - 64) /\ rt_cellsA m'
           /\ apres (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LO ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 64) m1 m'
           /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' (pv + 56) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr kS + 32))] /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m' pv 112)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A) t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_deStmtS.A_DE) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).
  Proof.
    intros Lay RNG d st LO LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc sp lo pv opq stv bz kS iS oP oH oR oW
      HA LR NDB MI ST RT LOA LOS SP16 STOP FSTK FIMG TRS INZ Z1 Z2 Z8 OPQ BS OP OH OR OW NDF SSZ CELLS STOK.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (proj1 ST) as LO0.
     
    rewrite Forall_forall in TRS.
    assert (T1 : In [AFREE_PC; A_DE_RA_PB] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T2 : In [AFREE_PC; AddrAUS.f_deflateEnd + 0x1b8] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T3 : In [AFREE_PC; AddrAUS.f_deflateEnd + 0x210] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T4 : In [AFREE_PC; AddrAUS.f_deflateEnd + 0x268] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    assert (T5 : In [AFREE_PC; A_DE_RA_ST] (al_U Lay))
      by (apply TRS; unfold ade_ras; cbn [app]; repeat (first [left; reflexivity| right])).
    clear TRS.
     
    unfold ofrees in NDF.
    pose proof (oslot_apartA [] oP (oids oH ++ oids oR ++ oids oW ++ [iS]) NDF) as AP1.
    assert (AP2 : forall i k, oH = Some (i, k) -> ~ In i (oids oP)).
    { apply (oslot_apartA (oids oP) oH (oids oR ++ oids oW ++ [iS])). exact NDF. }
    assert (AP3 : forall i k, oR = Some (i, k) -> ~ In i (oids oP ++ oids oH)).
    { apply (oslot_apartA (oids oP ++ oids oH) oR (oids oW ++ [iS])). rewrite <- app_assoc. exact NDF. }
    assert (AP4 : forall i k, oW = Some (i, k) -> ~ In i ((oids oP ++ oids oH) ++ oids oR)).
    { apply (oslot_apartA ((oids oP ++ oids oH) ++ oids oR) oW [iS]). rewrite <- !app_assoc. exact NDF. }
    assert (AP5 : ~ In iS (((oids oP ++ oids oH) ++ oids oR) ++ oids oW)).
    { intros IS. apply (nodup_app_apartA (((oids oP ++ oids oH) ++ oids oR) ++ oids oW) [iS] iS); [| exact IS| left; reflexivity].
      rewrite <- !app_assoc. exact NDF. }
    clear AP1.
     
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    destruct (ade_geo_fpA AI Lay RNG (psa_m st) LO LBL FK m bz kS sp lo pv HA INZ INS Z1 Z2 Z8 SSZ LOA LOS SP16 STOP FSTK
                FIMG) as (GEO & FP & PVL & BZ0 & BZT & KS0 & KST & KSL).
    pose proof GEO as (_ & _ & SPH & _).
    destruct (ade_shzA AI _ _ _ _ _ bz kS pv HA (In_LO_heapA LO LBL FK bz INZ) (In_LBL_heapA LO LBL FK kS INS) Z1 Z2 Z8 SSZ)
      as [SZP0 SZS0].
    replace (map ZF (ofrees oP oH oR oW iS))
      with (map ZF (oids oP) ++ map ZF (oids oH) ++ map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS])
      by (unfold ofrees; rewrite !map_app; reflexivity).
     
    eapply (ade_oentryA AI RESV Lay RNG d st LO LBL FK m sp lo pv (ab3_addr kS + 32) opq stv oP
              (map ZF (oids oH) ++ map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS]));
      [exact GEO| exact FP| exact HA| exact LR| exact OP| exact MI| exact ST| exact RT| exact LOA| exact LOS| exact STOP
      | exact PVL| exact FSTK| exact T1| exact (proj1 CELLS)| exact OPQ| exact (proj1 (proj2 CELLS))
      | exact (proj1 (proj2 (proj2 CELLS)))| exact SZP0| exact SZS0| exact STOK| ].
    intros RNG1 st1 m1 m2 r1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 MU1 WM1 FR1 LE1 HA2 SO2 MI2 ST2 KP2 IK2.
    assert (CELLS1 : ade_cellsA m1 pv (ab3_addr kS + 32) opq stv (oval oP) (oval oH) (oval oR) (oval oW))
      by (eapply ade_cells_munchA; [exact MU1| exact WM1| lia| lia| lia| lia| exact CELLS]).
    set (bl := d_blocks d) in *.
     
    pose proof (lbl_relA_rems (oids oP) bl LBL LR) as LR1.
    pose proof (NoDup_bremsA (oids oP) bl NDB) as ND1.
    assert (OH1 : oslot (bremsA (oids oP) bl) (lremsA (oids oP) bl LBL) oH) by (apply oslot_rems; assumption).
    assert (BS1 : bmapA (bremsA (oids oP) bl) (lremsA (oids oP) bl LBL) iS = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5.
      apply in_or_app; left. apply in_or_app; left. apply in_or_app; left. exact X. }
    change A_DE_RA_PB with (AddrAUS.f_deflateEnd + 0x160).   
    eapply (ade_ostepA AI RESV Lay RNG RNG1 _ st1 LO _ FK m1 m2 sp lo pv opq stv
              (AddrAUS.f_deflateEnd + 0x160) 120 (AddrAUS.f_deflateEnd + 0x1b8) oH iS bz kS
              (map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS]) (oval oP) (oval oH) (oval oR) (oval oW));
      [unfold ade_tab; left; reflexivity| exact GEO| exact FP| exact LE1| exact HA2
      | rewrite d_blocks_sdA; exact LR1| rewrite d_blocks_sdA; exact OH1| rewrite d_blocks_sdA; exact BS1
      | exact MI2| exact ST2| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T2
      | exact INZ| exact Z1| exact Z2| exact Z8| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
      | exact KP2| exact IK2| exact CELLS1| exact (proj2 (proj2 (proj2 (proj2 (proj2 CELLS1)))))| ].
    intros RNG2 st2 m3 r2 v5 v6 v7 v10 v11 v12 v13 v14 v15 v16 v17 v28 v29 v30 v31 LE2 HA3 SO3 MI3 ST3 KP3 IK3.
    rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA3.
    pose proof (apres_stepsA LO (oids oP) (oids oH) bl LBL FK (sp - 64) m1 m1 m3 (apres_reflA AI _ _ m1) KP3) as KP3'.
     
    pose proof (lbl_relA_rems (oids oP ++ oids oH) bl LBL LR) as LR2.
    pose proof (NoDup_bremsA (oids oP ++ oids oH) bl NDB) as ND2.
    assert (OR2 : oslot (bremsA (oids oP ++ oids oH) bl) (lremsA (oids oP ++ oids oH) bl LBL) oR)
      by (apply oslot_rems; assumption).
    assert (BS2 : bmapA (bremsA (oids oP ++ oids oH) bl) (lremsA (oids oP ++ oids oH) bl LBL) iS = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5.
      apply in_or_app; left. apply in_or_app; left. exact X. }
     
    eapply (ade_ostepA AI RESV Lay RNG RNG2 _ st2 LO _ FK m1 m3 sp lo pv opq stv
              (AddrAUS.f_deflateEnd + 0x1b8) 112 (AddrAUS.f_deflateEnd + 0x210) oR iS bz kS
              (map ZF (oids oW) ++ map ZF [iS]) (oval oP) (oval oH) (oval oR) (oval oW));
      [unfold ade_tab; right; left; reflexivity| exact GEO| exact FP| exact LE2| exact HA3
      | rewrite d_blocks_sdA; exact LR2| rewrite d_blocks_sdA; exact OR2| rewrite d_blocks_sdA; exact BS2
      | exact MI3| exact ST3| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T3
      | exact INZ| exact Z1| exact Z2| exact Z8| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
      | exact KP3'| exact IK3| exact CELLS1| exact (proj1 (proj2 (proj2 (proj2 (proj2 CELLS1)))))| ].
    intros RNG3 st3 m4 r3 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 LE3 HA4 SO4 MI4 ST4 KP4 IK4.
    rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA4.
    pose proof (apres_stepsA LO (oids oP ++ oids oH) (oids oR) bl LBL FK (sp - 64) m1 m1 m4 (apres_reflA AI _ _ m1) KP4)
      as KP4'.
     
    pose proof (lbl_relA_rems ((oids oP ++ oids oH) ++ oids oR) bl LBL LR) as LR3.
    pose proof (NoDup_bremsA ((oids oP ++ oids oH) ++ oids oR) bl NDB) as ND3.
    assert (OW3 : oslot (bremsA ((oids oP ++ oids oH) ++ oids oR) bl) (lremsA ((oids oP ++ oids oH) ++ oids oR) bl LBL) oW)
      by (apply oslot_rems; assumption).
    assert (BS3 : bmapA (bremsA ((oids oP ++ oids oH) ++ oids oR) bl) (lremsA ((oids oP ++ oids oH) ++ oids oR) bl LBL) iS
                  = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5. apply in_or_app; left. exact X. }
     
    eapply (ade_ostepA AI RESV Lay RNG RNG3 _ st3 LO _ FK m1 m4 sp lo pv opq stv
              (AddrAUS.f_deflateEnd + 0x210) 96 (AddrAUS.f_deflateEnd + 0x268) oW iS bz kS
              (map ZF [iS]) (oval oP) (oval oH) (oval oR) (oval oW));
      [unfold ade_tab; right; right; left; reflexivity| exact GEO| exact FP| exact LE3| exact HA4
      | rewrite d_blocks_sdA; exact LR3| rewrite d_blocks_sdA; exact OW3| rewrite d_blocks_sdA; exact BS3
      | exact MI4| exact ST4| exact LOA| exact LOS| exact STOP| exact PVL| exact FSTK| exact T4
      | exact INZ| exact Z1| exact Z2| exact Z8| exact BZ0| exact BZT| exact KS0| exact SSZ| exact KST| exact OPQ
      | exact KP4'| exact IK4| exact CELLS1| exact (proj1 (proj2 (proj2 (proj2 CELLS1))))| ].
    intros RNG4 st4 m5 r4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 LE4 HA5 SO5 MI5 ST5 KP5 IK5.
    rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA5.
    pose proof (apres_stepsA LO ((oids oP ++ oids oH) ++ oids oR) (oids oW) bl LBL FK (sp - 64) m1 m1 m5
                  (apres_reflA AI _ _ m1) KP5) as KP5'.
    set (F4 := ((oids oP ++ oids oH) ++ oids oR) ++ oids oW) in *.
     
    pose proof (lbl_relA_rems F4 bl LBL LR) as LR4.
    assert (BS4 : bmapA (bremsA F4 bl) (lremsA F4 bl LBL) iS = Some kS)
      by (rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| exact AP5| exact LR]).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS4) as INS4.
    pose proof (In_LO_heapA LO (lremsA F4 bl LBL) FK bz INZ) as IZ4.
    pose proof (In_LBL_heapA LO _ FK kS INS4) as IS4.
    pose proof (ade_cells_presA AI _ _ _ _ bz kS _ _ _ _ _ _ _ KP5' IZ4 IS4 BZ0 Z1 Z2 KS0 SSZ KST BZT CELLS1) as CELLS5.
    pose proof (shz_pvA AI _ _ _ _ _ bz pv HA5 IZ4 Z1 Z2 Z8) as SZP5.
    change (AddrAUS.f_deflateEnd + 0x268) with A_DE_L4.   
    cbn [map].
     
    pose proof (adeA_fp_fpkA AI Lay RNG RNG4 (psa_m st4) LO _ FK m5 bz kS sp lo pv LE4 HA5 INZ INS4 Z1 Z2 Z8 SSZ LOA LOS
                  SP16 STOP FSTK FIMG) as FP4.
    eapply (ade_stA AI RESV (@free_shadow _ AI _) Lay RNG4 _ st4 LO _ FK m5 sp lo pv (ab3_addr kS + 32) opq stv iS kS);
      [exact GEO| exact FP4| exact HA5| rewrite d_blocks_sdA; exact LR4
      | rewrite d_blocks_sdA; exact BS4| reflexivity| exact MI5| exact ST5| exact LOA| exact LOS| exact STOP| exact PVL
      | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk; [exact LE4| exact FSTK|];
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop; lia
      | exact T5| exact (proj1 CELLS5)| exact OPQ| exact SZP5| ].
    intros RNG5 st5 m6 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE5 HA6 SO6 MI6 ST6 KP6 _.
    rewrite ?d_blocks_sdA, ?sd_blocks_sdA in *.
    cbn [ZHooksD.replayD]. apply A_hsiteSA.implMDA_retD'. apply evtF_done.
    pose proof (apres_stepA AI LO iS (bremsA F4 bl) (lremsA F4 bl LBL) FK (sp - 64) m1 m5 m6 KP5' KP6) as KPF.
    assert (EF : ofrees oP oH oR oW iS = F4 ++ [iS]) by (unfold ofrees; subst F4; rewrite <- !app_assoc; reflexivity).
    assert (EB : bremsA (ofrees oP oH oR oW iS) bl = blk_remove iS (bremsA F4 bl))
      by (rewrite EF, bremsA_app, bremsA_one; reflexivity).
    assert (EL : lremsA (ofrees oP oH oR oW iS) bl LBL = lremA iS (bremsA F4 bl) (lremsA F4 bl LBL))
      by (rewrite EF, lremsA_app; reflexivity).
    pose proof (In_LO_heapA LO (lremA iS (bremsA F4 bl) (lremsA F4 bl LBL)) FK bz INZ) as IZ6.
    cbn [snd]. rewrite EB, EL.
    split; [reflexivity|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ LE4 LE5)|].
    exists m1, m6, t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
    split; [reflexivity|].
    split; [exact MU1|]. split; [exact WM1|]. split; [exact FR1|].
    split; [exact HA6|].
    split; [rewrite SO6, SO5, SO4, SO3, SO2; reflexivity|].
    split; [exact MI6|]. split; [exact ST6|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA6 RT)|].
    split; [exact KPF|].
    split.
    { apply (rw_cells_hdA _ _ _ _ [C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZALLOC); C8 (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_hookStmt.A_FA_ZFREE); C8 (Z_to_bv 64 opq)]).
      pose proof (proj1 CELLS1) as ZS1. unfold ade_strm in ZS1.
      eapply (rw_cells_pres_blkA AI); [exact KPF| exact ZS1| exact IZ6| ..]; cbn; unfold ab3_addr, ab3_size in *; lia. }
    exact (shz_pvA AI _ _ _ _ _ bz pv HA6 IZ6 Z1 Z2 Z8).
  Qed.
End Walk.
