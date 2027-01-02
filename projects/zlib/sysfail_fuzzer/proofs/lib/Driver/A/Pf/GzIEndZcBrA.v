(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StrErrorStmtSA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ITreeAU2 ExecF NodesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_iendStmtS ZiEndA1S ZiEndZcA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF ZliftSKitA GzCallA GzCallInstSA GzCloseCalleeSA GzFreeRouteKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzFreeInstA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation DSA := (dstate aptrA zt zobj).

 
 
 
Section GzIEndModelA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).

   
  Lemma zliftD_unfoldA : forall {A} RNG (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DSA) (a : A)
      (g : zghost) s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    (implMDA RNG (zliftD (amallocD RESV) afreeD req garb m d) s Q ms <->
     implMDA RNG (bindD (replayD (amallocD RESV) afreeD (rev (zg_log g)))
                   (fun _ => bindD (modifyD (fun d0 => sd_alloc_n d0 (zg_tick g))) (fun _ => retD a)) d) s Q ms).
  Proof.
    intros A RNG req garb m d a g s Q ms E. rewrite !ZliftSKitA.implMDA_is_implMF. unfold zliftD. split; intros H0.
    - apply ZliftSKitF.implMF_get_r in H0. cbv beta in H0. rewrite E in H0. exact H0.
    - apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E. exact H0.
  Qed.

   
  Lemma zliftD_unit_tailA : forall {A} RNG (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DSA) a g
      st (Q : unit * DSA -> PStateA -> footprint -> machine_state -> Prop) ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req garb m d) st (fun r st' RNG' ms' => Q (tt, snd r) st' RNG' ms') ms ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req garb (fun hk => sbind (m hk) (fun _ => sret tt)) d) st Q ms.
  Proof.
    intros A RNG req garb m d a g st Q ms E H.
    apply (proj1 (zliftD_unfoldA RNG req garb m d a g st _ ms E)) in H.
    apply (proj2 (zliftD_unfoldA RNG req garb (fun hk => sbind (m hk) (fun _ => sret tt)) d tt g st Q ms
                    ltac:(cbv beta; unfold sbind; cbv beta; rewrite E; reflexivity))).
    rewrite ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_bind_contP; [| exact H|].
    { eapply ZcLift.mleaves_mono; [apply ZcLift.replayD_leaves| intros; exact I]. }
    intros u d' s' RNG' ms' _ H'. apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l. exact H'.
  Qed.

   
  Lemma zliftZC_of_zliftDA : forall {A} RNG (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) (d : DSA) (a : A)
      (g : zghost) s Q ms,
    m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    has_deny (zg_log g) = false ->
    implMDA RNG (zliftD (amallocD RESV) afreeD req garb m d) s Q ms ->
    implMDA RNG (zliftZC (amallocD RESV) afreeD req garb m d) s Q ms.
  Proof.
    intros A RNG req garb m d a g s Q ms E ND H.
    apply (proj1 (zliftD_unfoldA RNG req garb m d a g s Q ms E)) in H.
    rewrite ZliftSKitA.implMDA_is_implMF. unfold zliftZC.
    apply ZliftSKitF.implMF_get_l. cbv beta. rewrite E. rewrite ND.
    eapply ZliftSKitF.implMF_bind_contP; [| exact H|].
    { eapply ZcLift.mleaves_mono; [apply ZcLift.replayD_leaves| intros; exact I]. }
    intros u d' s' RNG' ms' _ H'. apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l. exact H'.
  Qed.

   
  Lemma iend_modelA : forall RNG (d : DSA) (s : inflate_state) (z : zstrm) st Q ms,
    Inflate.inflateStateCheck s = false ->
    implMDA RNG (zliftD (amallocD RESV) afreeD ZHooksD.req_zc ZHooksD.G0
                   (fun hk => Inflate.inflateEnd_m hk s (mkZCall [] 0 z)) d) st
      (fun r st' RNG' ms' => Q (tt, snd r) st' RNG' ms') ms ->
    implMDA RNG (zliftS (amallocD RESV) afreeD ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzInf z s)) d) st Q ms.
  Proof.
    intros RNG d s z st Q ms ISC H.
    set (mz := fun (G : Type) (zh : zhooks G) =>
                 sbind (Inflate.inflateEnd_m zh s (mkZCall [] 0 z)) (fun _ => sret tt)).
    change (zliftS (amallocD RESV) afreeD ZHooksD.G0 (fun hk => GzCloseM.gzc_strm_end hk (GzInf z s)) d)
      with (zliftS (amallocD RESV) afreeD ZHooksD.G0 (fun hk => mz zgS (gh_z hk)) d).
    assert (RD : exists g, Inflate.inflateEnd_m (hooksD ZHooksD.req_zc ZHooksD.G0) s (mkZCall [] 0 z)
                             (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (zret0 z Z_OK, g)).
    { unfold Inflate.inflateEnd_m. rewrite ISC. destruct (is_window_blk s); eexists; reflexivity. }
    destruct RD as (g & RD).
    pose proof (zliftD_unit_tailA RNG ZHooksD.req_zc ZHooksD.G0 (fun hk => Inflate.inflateEnd_m hk s (mkZCall [] 0 z))
                  d _ g st Q ms RD H) as HZ.
    assert (RD2 : mz zghost (hooksD ZHooksD.req_zc ZHooksD.G0) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
                  = Prog.MRet (tt, g))
      by (unfold mz, sbind; cbv beta; rewrite RD; reflexivity).
    assert (NDG : has_deny (zg_log g) = false).
    { revert RD. unfold Inflate.inflateEnd_m. rewrite ISC.
      destruct (is_window_blk s); intros RD; inversion RD; subst; reflexivity. }
    pose proof (zliftZC_of_zliftDA RNG ZHooksD.req_zc ZHooksD.G0 (mz zghost) d tt g st Q ms RD2 NDG HZ) as HZC.
    destruct (is_window_blk s) as [bw|] eqn:EW.
    - eapply (ZliftSKitA.zliftS_of_zcA (amallocD RESV) afreeD RNG unit ZHooksD.G0 mz d tt).
      + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
      + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + exact HZC.
    - eapply (ZliftSKitA.zliftS_of_zcA (amallocD RESV) afreeD RNG unit ZHooksD.G0 mz d tt).
      + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
      + unfold mz, Inflate.inflateEnd_m. cbv beta. rewrite ISC, EW. reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + reflexivity.
      + exact HZC.
  Qed.
End GzIEndModelA.

 
 
 
Lemma ie_gz_inA : forall (s : inflate_state) b, In b (ZiEndA1S.ie_freesA s) <-> In b (gz_inf_blks s).
Proof. intros s b. unfold ZiEndA1S.ie_freesA, gz_inf_blks. destruct (is_window_blk s); simpl; tauto. Qed.

Lemma ie_gz_existsbA : forall (s : inflate_state) x,
  existsb (N.eqb x) (ZiEndA1S.ie_freesA s) = existsb (N.eqb x) (gz_inf_blks s).
Proof.
  intros s x. unfold ZiEndA1S.ie_freesA, gz_inf_blks. destruct (is_window_blk s) as [w|]; simpl; [| reflexivity].
  destruct (N.eqb x w), (N.eqb x (is_self_blk s)); reflexivity.
Qed.

Lemma lremA_orA : forall b (bl : list (N * (aptrA * Z))) (LBL : list ablk3) k,
  In k LBL -> In k (LibRepA.lremA b bl LBL) \/ LibRepA.bmapA bl LBL b = Some k.
Proof.
  induction bl as [|[i pq] bl IH]; intros [|blk LBL] k Hk.
  - left. exact Hk.
  - left. exact Hk.
  - destruct Hk.
  - cbn [LibRepA.lremA LibRepA.bmapA]. destruct (i =? b)%N.
    + destruct Hk as [<- | Hk]; [right; reflexivity | left; exact Hk].
    + destruct Hk as [<- | Hk]; [left; left; reflexivity|].
      destruct (IH LBL k Hk) as [H | H]; [left; right; exact H | right; exact H].
Qed.

Lemma lremsA_orA : forall F (bl : list (N * (aptrA * Z))) (LBL : list ablk3) k,
  List.NoDup (map fst bl) -> LibRepA.lbl_relA bl LBL -> In k LBL ->
  In k (LibRepA.lremsA F bl LBL) \/ exists b, In b F /\ LibRepA.bmapA bl LBL b = Some k.
Proof.
  induction F as [|b F IH]; intros bl LBL k ND Hr Hk; cbn [LibRepA.lremsA]; [left; exact Hk|].
  destruct (lremA_orA b bl LBL k Hk) as [K1 | K1].
  - destruct (IH (LibRepA.bremA b bl) (LibRepA.lremA b bl LBL) k (LibRepAP.NoDup_bremA b bl ND)
                 (LibRepAP.lremA_bremA_rel b bl LBL Hr) K1) as [K2 | (b' & Hb' & Hm)]; [left; exact K2|].
    right. exists b'. split; [right; exact Hb'|].
    rewrite LibRepAP.bremA_remove in Hm.
    destruct (N.eq_dec b' b) as [-> | NE].
    + rewrite (ZiEndZcA.bmapA_rem_selfA bl LBL b ND) in Hm. discriminate Hm.
    + rewrite LibRepAP.bmapA_rem in Hm by assumption. exact Hm.
  - right. exists b. split; [left; reflexivity | exact K1].
Qed.

Lemma gzi_NoDup_bremsA : forall F (bl : list (N * (aptrA * Z))),
  List.NoDup (map fst bl) -> List.NoDup (map fst (LibRepA.bremsA F bl)).
Proof.
  induction F as [|b F IH]; intros bl ND; cbn [LibRepA.bremsA]; [exact ND|].
  apply IH. apply LibRepAP.NoDup_bremA. exact ND.
Qed.

Lemma blk_remove_inclA : forall b (bl : list (N * (aptrA * Z))) x, In x (ZHooksD.blk_remove b bl) -> In x bl.
Proof.
  intros b bl x. induction bl as [| [i e] bl IH]; cbn [ZHooksD.blk_remove]; [tauto|].
  destruct (i =? b)%N; intros H; [right; exact H|].
  destruct H as [H | H]; [left; exact H | right; exact (IH H)].
Qed.

Lemma bremsA_inclA : forall F (bl : list (N * (aptrA * Z))) x, In x (LibRepA.bremsA F bl) -> In x bl.
Proof.
  induction F as [|b F IH]; intros bl x H; cbn [LibRepA.bremsA] in H; [exact H|].
  apply IH in H. rewrite LibRepAP.bremA_remove in H. exact (blk_remove_inclA b bl x H).
Qed.

Lemma bremsA_lookupA : forall F (bl : list (N * (aptrA * Z))) x, List.NoDup (map fst bl) ->
  ZHooksD.blk_lookup x (LibRepA.bremsA F bl) = if existsb (N.eqb x) F then None else ZHooksD.blk_lookup x bl.
Proof.
  induction F as [|b F IH]; intros bl x ND; cbn [LibRepA.bremsA existsb]; [reflexivity|].
  rewrite IH by (apply LibRepAP.NoDup_bremA; exact ND). rewrite LibRepAP.bremA_remove.
  destruct (N.eqb_spec x b) as [-> | NE]; cbn [orb].
  - destruct (existsb (N.eqb b) F); [reflexivity|]. exact (GzFreeRouteKitA.blk_lookup_remove_noneA b bl ND).
  - destruct (existsb (N.eqb x) F); [reflexivity|]. exact (GzFreeInstA.gzf_lookup_remove_neA x b bl NE).
Qed.

Section GzIEndClientA.
  Context {rc : runConstT}.

   
  Lemma gzi_aclient_dropA : forall (CI : list (Z * Z)) (LB LBL : list ablk3) (FK : list ablock) (F : list N)
      (bl : list (N * (aptrA * Z))) (sp a : Z),
    List.NoDup (map fst bl) -> LibRepA.lbl_relA bl LBL ->
    AMalloc_iface.aclient_addr CI (GzCallA.gz_blocksA LB LBL FK) sp a ->
    ~ GzStateBlkA.gz_blks_fpA (LibBlkMapA.bmapA bl LBL) F a ->
    AMalloc_iface.aclient_addr CI (GzCallA.gz_blocksA LB (LibRepA.lremsA F bl LBL) FK) sp a.
  Proof.
    intros CI LB LBL FK F bl sp a ND Hr HC NF.
    unfold AMalloc_iface.aclient_addr in *.
    destruct HC as [H1 | [H2 | [H3 | (a' & Ha' & Ea)]]].
    - left. exact H1.
    - right. left. exact H2.
    - right. right. left. destruct H3 as (b & Hb & Hab).
      unfold GzCallA.gz_blocksA in Hb. apply in_app_or in Hb. destruct Hb as [Hb | Hb].
      + apply in_map_iff in Hb. destruct Hb as (k & <- & Hk). apply in_app_or in Hk. destruct Hk as [Hk | Hk].
        * exists (GzCallA.to_ablockS k). split; [| exact Hab].
          unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. left. exact Hk.
        * destruct (lremsA_orA F bl LBL k ND Hr Hk) as [Hk' | (b0 & Hb0 & Hm)].
          -- exists (GzCallA.to_ablockS k). split; [| exact Hab].
             unfold GzCallA.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hk'.
          -- exfalso. apply NF. exists b0, k. split; [exact Hb0|]. split; [exact Hm | exact Hab].
      + exists b. split; [| exact Hab]. unfold GzCallA.gz_blocksA. apply in_or_app. right. exact Hb.
    - right. right. right. exists a'. split; [| exact Ea].
      destruct Ha' as [X | [X | X]]; [left; exact X | right; left; exact X | right; right].
      destruct X as (cls & A & n & Hin & Hr'). exists cls, A, n. split; [| exact Hr'].
      unfold GzCallA.gz_blocksA in Hin |- *. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
      + exfalso. apply in_map_iff in Hin. destruct Hin as (k & Ek & _). unfold GzCallA.to_ablockS in Ek. inversion Ek.
      + apply in_or_app. right. exact Hin.
  Qed.
End GzIEndClientA.

 
 
 
Section GzIEndZcBrA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  Variable RESV : list (Z * Z).
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

   
  Hypothesis gzc_aci_rauxvA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= DASImg.RAUXV_CELL /\ DASImg.RAUXV_CELL + 8 <= snd iv.
  Hypothesis gzc_aci_schedA :
    (exists iv, In iv (AMalloc_iface.aci AI) /\ fst iv <= DASImg.PAEF_BLOCK /\ DASImg.PAEF_BLOCK + 24 <= snd iv)
    /\ (exists iv, In iv (AMalloc_iface.aci AI)
          /\ fst iv <= DASImg.PAEF_EXT /\ DASImg.PAEF_EXT + 4096 <= snd iv).
  Hypothesis gzc_aci_sysA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= snd iv.
  Hypothesis gzc_aci_errnoA : exists iv, In iv (AMalloc_iface.aci AI)
    /\ fst iv <= GzCallInstSA.gzc_errno_addrA (Z_to_bv 64 GzCallInstSA.gzc_RATPA)
    /\ GzCallInstSA.gzc_errno_addrA (Z_to_bv 64 GzCallInstSA.gzc_RATPA) + 4 <= snd iv.
  

  Hypothesis gzc_aci_strerrA : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
    /\ fst iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d__ZN14__interception13real_strerrorE + 8 <= snd iv.
   
  Hypothesis gzc_aheap_tp16A : forall L RNG st LB m,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st LB m ->
    rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AImg.asegs m
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP + 16) [C4 (Z_to_bv 64 0)].
  Hypothesis gzc_glob_keepH : forall m m' : mem, GzCallInstSA.gzc_glob_shzA m ->
    (forall a, ABase.in_ranges (AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    GzCallInstSA.gzc_glob_shzA m'.

   
  Hypothesis H_CELLS : forall (m : mem) (L : N -> option ablk3) (pv : Z) (z : ZIface.zstrm) (s : InflateState.inflate_state),
    gz_infrep m L pv z s ->
    0 < pv /\ pv mod 8 = 0 /\ LayoutA.amem_rng pv 112 /\ AddrAS.img_hi <= pv
    /\ shz0 psegsAS m (pv + 56) 32
    /\ exists (kS : ablk3) (opq mode W : Z),
         L (InflateState.is_self_blk s) = Some kS
         /\ LibBlkMapA.ab3_addr kS + 96 <= LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS
         /\ LibBlkMapA.ab3_addr kS mod 8 = 0 /\ LayoutA.amem_rng (LibBlkMapA.ab3_addr kS) 96
         /\ AddrAS.img_hi <= LibBlkMapA.ab3_addr kS
         /\ (pv + 112 <= LibBlkMapA.ab3_addr kS \/ LibBlkMapA.ab3_addr kS + 96 <= pv)
         /\ shz0 psegsAS m (LibBlkMapA.ab3_addr kS) 96
         /\ match InflateState.is_window_blk s with
            | Some iW => exists kW, L iW = Some kW /\ W = LibBlkMapA.ab3_addr kW /\ iW <> InflateState.is_self_blk s
            | None => W = 0
            end
         /\ 0 <= opq < 2 ^ 64
         /\ rw_cells psegsAS m (pv + 56)
              (A_iendStmtS.aie_strm (LibBlkMapA.ab3_addr kS) AddrAS.f_zcalloc AddrAS.f_zcfree opq)
         /\ rw_cells psegsAS m (LibBlkMapA.ab3_addr kS) [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
         /\ rw_cells psegsAS m (LibBlkMapA.ab3_addr kS + 88) [C8 (Z_to_bv 64 W)]
         /\ A_iendStmtS.IE_HEAD <= mode <= A_iendStmtS.IE_SYNC.

   
  Hypothesis H_IE_ROWS : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; A_iendStmtS.A_IE_RA_W] (ABase.al_U L) /\ In [ABase.AFREE_PC; A_iendStmtS.A_IE_RA_S] (ABase.al_U L).

   
  Lemma gzi_apres_nilA : forall (LBs : list ablock) (sp pv : Z) (m m' : mem) (L : alayout) (RNG : footprint)
      (s0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB0 : list ablock) (m0 : mem) (kc : ablk3),
    AMalloc_iface.AHEAP AI L RNG s0 LB0 m0 -> In (GzCallA.to_ablockS kc) LB0 ->
    LibBlkMapA.ab3_addr kc <= pv + 56 -> pv + 64 <= LibBlkMapA.ab3_addr kc + LibBlkMapA.ab3_size kc ->
    AddrAS.img_hi <= pv -> pv + 64 <= sp ->
    (forall a, 0 <= a < 2 ^ 64 -> AMalloc_iface.aclient_addr (AMalloc_iface.aci AI) LBs sp a -> ~ (pv + 56 <= a < pv + 64) ->
       m' (wa a) = m (wa a) /\ (wview psegsAS m (wa a) <> None -> wview psegsAS m' (wa a) <> None)) ->
    GzCallInstSA.gzc_apresA AI [] sp (fun _ => False) m m'.
  Proof.
    intros LBs sp pv m m' L RNG s0 LB0 m0 kc HA IN K1 K2 PVI SPW KP.
    unfold GzCallInstSA.gzc_apresA. intros a Ha HC _.
    pose proof (@ATOP_range rc) as AR.
    apply KP; [exact Ha| |].
    - unfold AMalloc_iface.aclient_addr in HC |- *.
      destruct HC as [H1 | [H2 | [H3 | (a' & Ha' & Ea)]]].
      + left. exact H1.
      + right. left. exact H2.
      + destruct H3 as (b & Hb & _). destruct Hb.
      + right. right. right. exists a'. split; [| exact Ea].
        destruct Ha' as [X | [X | X]]; [left; exact X | right; left; exact X | destruct X as (cls & A & n & Hin & _); destruct Hin].
    - intros W. unfold AMalloc_iface.aclient_addr in HC.
      destruct HC as [H1 | [H2 | [H3 | (a' & Ha' & Ea)]]].
      + lia.
      + destruct H2 as (iv & Hiv & Hr). pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as AIMG.
        unfold ABase.AIMG_HI in AIMG. lia.
      + destruct H3 as (b & Hb & _). destruct Hb.
      + assert (A47 : 0 <= a' < 2 ^ 47).
        { destruct Ha' as [X | [X | X]].
          - unfold ATOP_MIN, ATOP_MAX in AR. lia.
          - destruct X as (iv & Hiv & Hr). pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as AIMG.
            pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv) as ALO. unfold ABase.AIMG_HI in AIMG. lia.
          - destruct X as (cls & A & n & Hin & _). destruct Hin. }
        apply (GzCallInstSA.gzc_aheap_off_shadowA AI L RNG s0 LB0 m0 kc a' HA IN A47).
        rewrite <- GzCallInstSA.gzc_shadow_of_shad in Ea. subst a. lia.
  Qed.

  Theorem gz_iend_zc_brA :
    @GzCloseCalleeSA.iend_gz_spec_zSA_stmt rc (GzCallInstSA.gzc_AHEAPA AI) (GzCallInstSA.gzc_apresA AI)
      GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA
      GzCallInstSA.gzc_errno_preA GzCallInstSA.gzc_sys_cellsA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA
      GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA atraces_okS aresv_okS RESV gz_infrep
      (64 + ABase.AFREE_STACK).
  Proof using gzc_aci_rauxvA gzc_aci_schedA gzc_aci_sysA gzc_aci_errnoA gzc_aci_strerrA gzc_aheap_tp16A gzc_glob_keepH H_CELLS H_IE_ROWS.
    unfold GzCloseCalleeSA.iend_gz_spec_zSA_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG m st d
      LB LBL FK pv z s lo B A0 IR ISC IL LOC CP.
    pose proof CP as CPx. unfold GzCloseCalleeSA.cpreA in CPx.
    destruct CPx as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                     (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14)].
    destruct (GzCallInstSA.gzc_sys_pre_lawA _ _ _ _ _ _ P6) as (SC0 & ST0 & LD).
    pose proof (GzCallInstSA.gzc_errno_cell_lawA _ _ _ _ _ P7) as EC0.
    pose proof P15 as P15x. destruct P15x as (FS0 & FS1 & FI0 & FI1).
    unfold GzCallA.GZA_PAGE in P9. unfold ABase.AFREE_STACK in LD.
    destruct (H_CELLS _ _ _ _ _ IR) as (PV0 & PV8 & PVA & PVI & SHP & kS & opq & mode & W & KS & KS96 & KS8 & KSA & KSI
                                        & APART & SHS & WIN & OPQ & CS & CM & CW & MODE).
    destruct LOC as (k & Ik & Kk1 & Kk2 & KNF).
    destruct k as [[pk ak] nk]. destruct kS as [[pS aS] nS].
    cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Kk1, Kk2, KS96, KS8, KSA, KSI, APART.
    pose proof (@ATOP_range rc) as AR.
    pose proof (@GzCallInstSA.gzc_img_below rc) as IB. unfold ABase.AIMG_HI in IB.
    assert (INk : In (GzCallA.to_ablockS (pk, ak, nk)) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Ik).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ KS) as IkS.
    assert (INkS : In (GzCallA.to_ablockS (pS, aS, nS)) (GzCallA.gz_blocksA LB LBL FK))
      by (unfold GzCallA.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
    destruct (GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ P1 INk) as (Bk0 & Bk1 & Bk2).
    destruct (GzCallInstSA.gzc_aheap_below_lawA AI _ _ _ _ _ _ P1 INkS) as (BS0 & BS1 & BS2).
    cbn [GzCallA.to_ablockS ABase.ab_addr ABase.ab_size fst snd] in Bk0, Bk1, Bk2, BS0, BS1, BS2.
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (HIGH : LayoutA.HIGHMEM_LO <= ATOP) by (unfold LayoutA.HIGHMEM_LO, ATOP_MIN, ATOP_MAX in *; lia).
     
    assert (GEO : A_iendStmtS.aieA_geo (bv_unsigned sp) lo pv aS).
    { unfold A_iendStmtS.aieA_geo.
      refine (conj _ (conj Y2 (conj _ (conj _ (conj PV0 (conj PV8 (conj PVA (conj _ (conj _ (conj KS8 (conj KSA
                (conj _ (conj _ (conj KSI (conj PVI _))))))))))))))); lia. }
     
    assert (FPA : A_iendStmtS.aieA_fp RNG (bv_unsigned sp) pv aS).
    { destruct (GzCallInstSA.gzc_aheap_fp_lawA AI _ _ _ _ _ (pk, ak, nk) P1 INk) as (Rk1 & Rk2).
      destruct (GzCallInstSA.gzc_aheap_fp_lawA AI _ _ _ _ _ (pS, aS, nS) P1 INkS) as (RS1 & RS2).
      cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Rk1, Rk2, RS1, RS2.
      unfold A_iendStmtS.aieA_fp. refine (conj FI0 (conj _ (conj _ (conj _ (conj _ _))))).
      - eapply ExecF.rng_sub; [exact FS0 | lia | lia].
      - eapply ExecF.rng_sub; [exact Rk1 | lia | lia].
      - eapply ExecF.rng_sub; [exact Rk2 | |].
        + unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
        + unfold shadow_of, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
      - eapply ExecF.rng_sub; [exact RS1 | lia | lia].
      - eapply ExecF.rng_sub; [exact RS2 | lia |].
        unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    destruct (H_IE_ROWS L Y13) as (RW & RS).
     
    pose proof (@ZiEndZcA.iend_walkZLA_ok rc AI RESV L RNG d st LB LBL FK m ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc (bv_unsigned sp) lo s z pv opq mode W
                  (GzCallA.to_ablockS (pk, ak, nk)) (pS, aS, nS)
                  P1 P2 P3 P10 ST0 (proj1 P11) P9 ltac:(unfold ABase.AFREE_STACK; lia) Y2 ltac:(lia) FS0 RW RS
                  (or_intror (ex_intro _ (pk, ak, nk)
                     (conj eq_refl (conj Ik (fun b Hb => KNF b (proj1 (ie_gz_inA s b) Hb))))))
                  ltac:(cbn; lia) ltac:(cbn; lia) PV8 OPQ GEO FPA SHP SHS ltac:(lia) KS KS96 WIN CS CM CW MODE ISC) as WK.
    rewrite Z_to_bv_bv_unsigned in WK.
    rewrite GzCallInstSA.gzc_RATPA_eq in Y1. subst tp.
    assert (EA0 : a0 = Z_to_bv 64 pv) by (rewrite <- A0; symmetry; apply Z_to_bv_bv_unsigned). subst a0.
     
    apply iend_modelA; [exact ISC|].
    eapply ImplAKit.implMDA_mono; [exact WK|].
    intros [zr d'] st' RNG' ms' POST. cbv beta in POST |- *. cbn [snd].
    destruct POST as (LE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                      & EMS & EZR & ED & HA' & SOE & MI' & ST' & RT' & ZS' & KP).
    cbn [snd] in ED. subst d' ms'.
     
    assert (EBk : forall (dd : DSA) X, d_blocks (sd_blocks dd X) = X) by (intros dd X; destruct dd; reflexivity).
    assert (ETk : forall (dd : DSA) X, d_t (sd_blocks dd X) = d_t dd) by (intros dd X; destruct dd; reflexivity).
    assert (EAk : forall (dd : DSA) X, d_alloc_n (sd_blocks dd X) = d_alloc_n dd) by (intros dd X; destruct dd; reflexivity).
    assert (APN : GzCallInstSA.gzc_apresA AI [] (bv_unsigned sp) (fun _ => False) m m').
    { apply (gzi_apres_nilA _ (bv_unsigned sp) pv m m' L RNG (psa_m st) (GzCallA.gz_blocksA LB LBL FK) m (pk, ak, nk) P1 INk
               ltac:(cbn; lia) ltac:(cbn; lia) PVI ltac:(lia) KP). }
    assert (K_RAUXV : GzCallA.GZA_RAUXV_KEEP (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_rauxv_okA)
      by (eapply GzCallInstSA.gzc_rauxv_keepA; eassumption).
    assert (K_SCHED : GzCallA.GZA_SCHED_KEEP (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sched_repA)
      by (eapply GzCallInstSA.gzc_sched_keepA; eassumption).
    assert (K_SYS : GzCallA.GZA_SYS_KEEP (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_sys_cellsA)
      by (eapply GzCallInstSA.gzc_sys_keepA; eassumption).
    assert (K_ERRNO : GzCallA.GZA_ERRNO_KEEP psegsAS (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_errno_addrA
                        GzCallInstSA.gzc_RATPA)
      by (eapply GzCallInstSA.gzc_errno_keepA; eassumption).
    assert (K_GLOB : GzCallA.GZA_GLOB_KEEP (GzCallInstSA.gzc_apresA AI) GzCallInstSA.gzc_glob_shzA)
      by (eapply GzCallInstSA.gzc_glob_keepA; eassumption).
    assert (K_STKSH : @GzCallA.GZA_STKSH_KEEP rc psegsAS (GzCallInstSA.gzc_apresA AI))
      by (eapply GzCallInstSA.gzc_stksh_keepA; eassumption).
    assert (S_BLOCKS : GzCallA.GZA_SCHED_BLOCKS GzCallInstSA.gzc_sched_repA)
      by (eapply GzCallInstSA.gzc_sched_blocksA; eassumption).
    hnf.
    exists t0', t1', t2', (Z_to_bv 64 Z_OK), a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F, fc, m',
      (LibRepA.lremsA (ZiEndA1S.ie_freesA s) (d_blocks d) LBL).
    split; [reflexivity|].
    split.
    -  
      split; [| split; [exact Y4 | split; [rewrite EBk; exact (gzi_NoDup_bremsA _ _ P3)|]]].
      + split; [exact LE|].
        split; [exact MI'|].
        split; [exact ST'|].
        split; [exact (K_RAUXV [] (bv_unsigned sp) m m' B P4 APN P5)|].
        split; [exact HA'|].
        split; [rewrite EBk; exact (LibBlkMapA.lbl_relA_rems (ZiEndA1S.ie_freesA s) (d_blocks d) LBL P2)|].
        split.
        { intros a Ha HC NX. apply KP; [exact Ha| |intros Wn; apply NX; left; right; exact Wn].
          apply (gzi_aclient_dropA _ LB LBL FK (ZiEndA1S.ie_freesA s) (d_blocks d) (bv_unsigned sp) a P3 P2 HC).
          intros HF. apply NX. left. left. destruct HF as (b0 & k0 & Hb0 & Hk0 & Hr0).
          exists b0, k0. split; [exact (proj1 (ie_gz_inA s b0) Hb0) | split; [exact Hk0 | exact Hr0]]. }
        split; [rewrite ETk; exact (K_SYS [] (bv_unsigned sp) m m' _ SC0 APN)|].
        split; [rewrite ETk; exact (K_ERRNO [] (bv_unsigned sp) m m' _ _ EC0 APN
                                     ltac:(rewrite GzCallInstSA.gzc_RATPA_eq; reflexivity))|].
        split; [exact (S_BLOCKS m' d _ (K_SCHED [] (bv_unsigned sp) m m' d P8 APN))|].
        split.
        { intros k0 Hk0. destruct (lremsA_orA (ZiEndA1S.ie_freesA s) (d_blocks d) LBL k0 P3 P2 Hk0) as [K | (b0 & Hb0 & Hm)];
            [left; exact K|].
          right. intros a Ha. left. unfold GzStateBlkA.gz_blks_fpA. exists b0, k0.
          split; [exact (proj1 (ie_gz_inA s b0) Hb0) | split; [exact Hm | exact Ha]]. }
        split; [exact (GzCallInstSA.gzc_rt_heapA AI gzc_aci_strerrA gzc_aheap_tp16A _ _ _ _ _ _ _ _ _ _ m m' P1 HA' APN P11)|].
        split; [exact (K_GLOB [] (bv_unsigned sp) m m' P12 APN)|].
        exact (K_STKSH [] (bv_unsigned sp) m m' (bv_unsigned sp) (64 + ABase.AFREE_STACK) P13 P14 APN
                 ltac:(unfold ABase.AFREE_STACK; lia) S47).
      + rewrite EBk, EAk. split; [| exact (gzi_NoDup_bremsA _ _ P3)].
        apply Forall_forall. intros x Hx.
        exact (proj1 (Forall_forall _ _) (proj1 Y11) x (bremsA_inclA _ _ _ Hx)).
    -  
      split; [| exact I].
      split; [rewrite EBk; reflexivity|].
      split.
      { intros x. rewrite EBk. rewrite <- ie_gz_existsbA. exact (bremsA_lookupA (ZiEndA1S.ie_freesA s) (d_blocks d) x P3). }
      split.
      { intros k0 Hk0 HF.
        exact (ZiEndZcA.lremsA_keepA (ZiEndA1S.ie_freesA s) (d_blocks d) LBL k0 P3 P2 Hk0
                 (fun b Hb => HF b (proj1 (ie_gz_inA s b) Hb))). }
      { intros x k0 NX Lk. rewrite EBk.
        assert (NXF : ~ In x (ZiEndA1S.ie_freesA s)) by (intros H; apply NX; exact (proj1 (ie_gz_inA s x) H)).
        rewrite <- Lk. exact (LibBlkMapA.bmapA_rems (ZiEndA1S.ie_freesA s) (d_blocks d) LBL x P3 NXF P2). }
  Qed.
End GzIEndZcBrA.
