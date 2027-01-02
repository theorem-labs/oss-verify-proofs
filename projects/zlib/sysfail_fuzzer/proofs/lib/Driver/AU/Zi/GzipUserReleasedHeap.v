(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserPlacement.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells Mem Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require InflA_CallF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwX1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).


Local Ltac kill_x5 D := first [ match goal with N : A_infwX1.hidx _ |- _ => unfold A_infwX1.hidx in N; clear - N D; lia end
                              | A_infwX1.kill_x ].
Local Ltac kill_not_x5 := try unfold FrameA.fake_out, stk_out, A_infwEntry.fk_scrA; cbn [MemRel.in_franges app];
  let D := fresh "D" in intros D; repeat (destruct D as [D|D]; [kill_x5 D|]);
  match type of D with False => destruct D | _ => kill_x5 D end.


Local Ltac kx5_pre := try unfold FrameA.fake_out, stk_out, A_infwEntry.fk_scrA; cbn [MemRel.in_franges app].
Local Ltac kx5_step D := destruct D as [D|D]; [kill_x5 D|].
Local Ltac kx5_end D := match type of D with False => destruct D | _ => kill_x5 D end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation FKBo0 F := (ABase.mkABlock (ABase.ABFake 0) F (AFake_iface.fk_fsize 0)).

Section XH.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (AMalloc_iface.AHEAP AI).
Local Notation CI := (AMalloc_iface.aci AI).

 
Definition frame_sh_aX : Prop :=
  forall L RNG st LB (m m' : mem) (W : list ivl),
    AHEAPa L RNG st LB m -> munch W m m' -> wmono AImg.asegs m m' ->
    Forall (fun iv => AMalloc_iface.aclient_range CI LB (ATOP + 4096) (fst iv) (snd iv - fst iv)
                      \/ (ABase.al_fake L <= fst iv /\ snd iv <= ABase.al_fake L + AFake_iface.FAKESZ)
                      \/ (AsanEmbed.shad (ABase.al_fake L) <= fst iv
                          /\ snd iv <= AsanEmbed.shad (ABase.al_fake L) + AsanEmbed.shlen AFake_iface.FAKESZ)) W ->
    (forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 -> m' (wa a) = m (wa a)) ->
    (forall c pos, 0 <= c < AFake_iface.FK_NCLS -> 0 <= pos < AFake_iface.fk_nframes c ->
       m' (wa (AFake_iface.fk_flag L c pos)) = m (wa (AFake_iface.fk_flag L c pos))) ->
    AHEAPa L RNG st LB m'.

Hypothesis FSH : frame_sh_aX.
Hypothesis FREL : FrameA.fake_release_a AHEAPa.

 
Definition inblkA (LB : list ABase.ablock) (P n : Z) : Prop :=
  exists b, In b LB /\ ABase.ab_addr b <= P /\ P + n <= ABase.ab_addr b + ABase.ab_size b.

Lemma x_heap : forall (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ABase.ablock)
    (m' M' m2 : mem) (R0 : bvmap 5 word) (sp lo pv S inp outp W n ocap WN flush TOT0 F flagp put1 : Z),
  let v := A_infwEntry.infw_cvA R0 sp pv S inp outp W n ocap WN flush TOT0 F L in
  AHEAPa L RNG st (FKBo0 F :: LBk) m' ->
  (forall x : word, ~ InflA_CallF.bodyXA v 0 put1 (bv_unsigned x) -> ~ (W <= bv_unsigned x < W + WN) -> M' x = m' x) ->
  (forall x, m' x <> None -> M' x <> None) ->
  (forall a, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 -> M' (wa a) = m' (wa a)) ->
  (forall c pos, 0 <= c < AFake_iface.FK_NCLS -> 0 <= pos < AFake_iface.fk_nframes c ->
     M' (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))) ->
  A_infwX1.xlayA L sp F flagp -> ATOP + 4096 <= lo -> lo + 17152 <= sp ->
  0 <= put1 <= ocap -> 0 <= WN ->
  inblkA (FKBo0 F :: LBk) S 7176 -> inblkA (FKBo0 F :: LBk) pv 112 ->
  (0 < ocap -> inblkA (FKBo0 F :: LBk) outp ocap \/ GzipUserPlacement.fixed CI outp ocap) -> (0 < WN -> inblkA (FKBo0 F :: LBk) W WN) ->
  MemRel.agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M' m2 -> (forall x, M' x <> None -> m2 x <> None) ->
  flagp = AFake_iface.fflag L 0 F -> m2 (Z_to_bv 64 flagp) = Some (Z_to_bv 8 0) ->
  AHEAPa L RNG st LBk m2.
Proof using FREL FSH.    
  intros L RNG st LBk m' M' m2 R0 sp lo pv S inp outp W n ocap WN flush TOT0 F flagp put1 v HP BF GR HS FS LY ALO LOSP
    PU WN0 BS BP BO BW AG GR2 EFL FL0.
  pose proof LY as (SP16 & SPr & F1 & F2 & F64 & FLr & AF0).
  pose proof (InflMem6a.fa_ofA_bounds sp) as (Fa1 & Fa2). unfold InflCtx6a.IA_SAVE in Fa1.
  set (FA := InflCtx6a.fa_ofA sp) in *.
  destruct (UncompressShadowA.mod_ex FA 32 ltac:(lia) Fa2) as (qa & Eqa).
  destruct (UncompressShadowA.mod_ex F 64 ltac:(lia) F64) as (qf & Eqf).
  destruct (UncompressShadowA.fake_al L) as (qk & Eqk).
  pose proof (UncompressShadowA.sh_rng (FA - 16384)) as RA. pose proof (UncompressShadowA.sh_rng F) as RF.
  pose proof (UncompressShadowA.sh_rng (ABase.al_fake L)) as RK.
  assert (E2048 : Z.of_nat (nshz (FA - 16384) 16384) = 2048).
  { replace (FA - 16384) with (8 * (4 * qa - 2048)) by lia. change 16384 with (8 * 2048).
    apply UncompressShadowA.nshz_al8; lia. }
  assert (EKS : AFake_iface.FAKESZ = 11571200) by reflexivity.
  assert (EKS8 : AFake_iface.FAKESZ / 8 = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  assert (ESL : AsanEmbed.shlen AFake_iface.FAKESZ = (addr! (AFake_iface.FAKESZ / 8))) by reflexivity.
  assert (ESH : AsanEmbed.shad (ABase.al_fake L) = shadow_of (ABase.al_fake L)) by apply UncompressShadowA.shad_shadow.
  set (IO := if 0 <? ocap then (outp, outp + ocap) else (FA - 16384, FA - 16384)).
  set (IW := if 0 <? WN then (W, W + WN) else (FA - 16384, FA - 16384)).
  set (WL := [(FA - 16384, sp); (shadow_of (FA - 16384), shadow_of (FA - 16384) + 2048);
              (ABase.al_fake L, ABase.al_fake L + AFake_iface.FAKESZ);
              (shadow_of (ABase.al_fake L), shadow_of (ABase.al_fake L) + (addr! (AFake_iface.FAKESZ / 8)));
              (S, S + 7176); (pv, pv + 112); IO; IW]).
  assert (HM : AHEAPa L RNG st (FKBo0 F :: LBk) M').
  { apply (FSH L RNG st (FKBo0 F :: LBk) m' M' WL HP).
    -  
      intros x Hout. apply BF.
      + unfold WL, IO, IW in Hout.
        destruct (Z.ltb_spec 0 ocap); destruct (Z.ltb_spec 0 WN).
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          unfold InflA_CallF.bodyXA; subst v;
          cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
               InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
          unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x.
          kx5_pre. intros DX5.
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          repeat kx5_step DX5.
          kx5_end DX5.
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          unfold InflA_CallF.bodyXA; subst v;
          cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
               InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
          unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x.
          kx5_pre. intros DX5.
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          repeat kx5_step DX5.
          kx5_end DX5.
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          unfold InflA_CallF.bodyXA; subst v;
          cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
               InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
          unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x.
          kx5_pre. intros DX5.
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          repeat kx5_step DX5.
          kx5_end DX5.
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          unfold InflA_CallF.bodyXA; subst v;
          cbn [A_infwEntry.infw_cvA InflCtx6a.ca_sp InflCtx6a.ca_NF InflCtx6a.ca_CSP InflCtx6a.ca_S InflCtx6a.ca_ZP
               InflCtx6a.ca_P0 InflCtx6a.ca_SCR];
          unfold InflCtx6a.IA_CSTK; fold FA; A_infwX1.hide_x.
          kx5_pre. intros DX5.
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          do 3 (try kx5_step DX5).
          repeat kx5_step DX5.
          kx5_end DX5.
      + unfold WL, IO, IW in Hout.
        destruct (Z.ltb_spec 0 ocap) as [Ho|Ho]; destruct (Z.ltb_spec 0 WN) as [Hw|Hw].
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          first [ (clear - Hw O8; lia) | lia ].
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          first [ (clear - Hw O8; lia) | lia ].
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          first [ (clear - Hw O8; lia) | lia ].
        * cbn [outside] in Hout; destruct Hout as (O1 & O2 & O3 & O4 & O5 & O6 & O7 & O8 & _);
          first [ (clear - Hw O8; lia) | lia ].
    - exact (ShadowKitA.wmono_grow AImg.asegs m' M' GR).
    -  
      unfold WL, IO, IW.
      repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd].
      + left. left. left. split; lia.
      + left. right. right. left.
        assert (E8 : 8 * (shadow_of (FA - 16384) - AsanEmbed.ASHOFF) = FA - 16384) by (unfold AsanEmbed.ASHOFF; lia).
        rewrite E8. split; lia.
      + right. left. lia.
      + right. right. rewrite ESH, ESL. lia.
      + destruct BS as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
      + destruct BP as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
      + destruct (Z.ltb_spec 0 ocap) as [H|H]; cbn [fst snd].
        * destruct (BO H) as [(b & Hb & B1 & B2)|fixed].
          -- left. right. left. exists b. split; [exact Hb|lia].
          -- left;eapply GzipUserPlacement.client_range;[exact fixed|lia|lia].
        * left. left. left. split; lia.
      + destruct (Z.ltb_spec 0 WN) as [H|H]; cbn [fst snd].
        * destruct (BW H) as (b & Hb & B1 & B2). left. right. left. exists b. split; [exact Hb| lia].
        * left. left. left. split; lia.
    - intros a Ha. exact (HS a Ha).
    - intros c pos Hc Hp. exact (FS c pos Hc Hp). }
  apply (FREL L RNG st LBk M' m2 0 F HM).
  - intros x Hx. apply AG. intros Hin. apply Hx. cbn [MemRel.in_franges] in Hin |- *.
    unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. change (64 / 8) with 8. rewrite <- EFL. lia.
  - exact GR2.
  - rewrite <- EFL. exact FL0.
Qed.
End XH.
